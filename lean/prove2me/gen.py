"""Phases 3-4: generate the platform tree by skeleton subtraction.

Every generated file is the original source minus unselected declaration
spans; positions come only from the Stage 2 facts. Output:

  Definitions/Def_ClassSep_<Module>.lean   one bundle per source module
  Theorems/Thm_<slug>.lean                 preamble + formal statement (stub)
  Solutions/Sol_<slug>.lean                inline helpers + `theorem solution`
  migrate/manifest.json                    what was generated, with dependencies
"""
import collections
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(__file__))
from load import load, mod_to_path, WS, MIG
from plan import plan, RENAMES

IDENT_CH = r"A-Za-z0-9_.'₀-₉"


def kind(c):
    return c["cmdKind"].split(".")[-1]


def squeeze(s):
    return re.sub(r"\n{3,}", "\n\n", s).strip() + "\n"


class Mod:
    def __init__(self, D, name):
        self.name = name
        self.b = open(mod_to_path(name), "rb").read()
        self.cmds = sorted(D["facts"][name]["cmd"], key=lambda c: c["start"]["offset"])
        self.units = D["units_by_mod"][name]
        self.unit_at = {u.start: u for u in self.units}
        self.refs = sorted(D["facts"][name]["ref"], key=lambda r: r["start"]["offset"])
        self.alts = [(a["start"]["offset"], a["end"]["offset"]) for a in D["facts"][name].get("altLHS", [])]
        self.header = self.b[: self.cmds[0]["start"]["offset"]].decode()
        imps = re.findall(r"^import\s+(\S+)", self.header, re.M)
        self.proj_imports = [m for m in imps if m.split(".")[0] == "ClassSeparations"]
        self.ext_imports = [m for m in imps if m.split(".")[0] != "ClassSeparations"]
        self.chain = []
        stack = []
        for i, c in enumerate(self.cmds):
            k = kind(c)
            self.chain.append(tuple(stack))
            if k in ("namespace", "section"):
                stack.append(i)
            elif k == "end":
                op = self.cmds[stack.pop()]
                assert c["ident"] is None or op["ident"] == c["ident"], (name, c, op)
        self.unclosed = list(stack)
        self.cmd_idx_of_unit = {}
        for i, c in enumerate(self.cmds):
            if kind(c) == "declaration":
                self.cmd_idx_of_unit[self.unit_at[c["start"]["offset"]].id] = i

    def text(self, c):
        return self.b[c["start"]["offset"]: c["end"]["offset"]].decode()

    def slice(self, a, b, edits=()):
        """Source bytes [a, b) with (start, end, replacement) edits applied."""
        out = []
        pos = a
        for s, e, rep in sorted(edits):
            if s < a or e > b:
                continue
            out.append(self.b[pos:s])
            out.append(rep.encode())
            pos = e
        out.append(self.b[pos:b])
        return b"".join(out).decode()

    def flat_ctx(self, idx):
        """Context commands in force at command `idx`, with namespaces turned into `open`."""
        chain = self.chain[idx]
        out, ns = [], []
        for j in range(idx):
            c = self.cmds[j]
            k = kind(c)
            if k == "namespace":
                if j in chain:
                    ns.append(c["ident"])
                    out.append("open " + ".".join(ns))
            elif k in ("section", "end", "moduleDoc", "declaration", "macro", "eoi"):
                continue
            elif self.chain[j] == chain[: len(self.chain[j])]:
                out.append(self.text(c))
        return out


class Gen:
    def __init__(self):
        self.D = load()
        self.P = plan(self.D)
        D, P = self.D, self.P
        self.by_id = P["by_id"]
        self.cls = P["cls"]
        self.bundle = P["bundle"]
        self.reach = P["reach"]
        self.mods = {m: Mod(D, m) for m in D["facts"]}
        # module order and import closures
        self.closure = {}
        for m in self.mods:
            seen, work = set(), [m]
            while work:
                x = work.pop()
                if x in seen:
                    continue
                seen.add(x)
                work.extend(self.mods[x].proj_imports)
            self.closure[m] = seen
        self.order = sorted(self.mods, key=lambda m: (len(self.closure[m]), m))
        self.rank = {m: i for i, m in enumerate(self.order)}
        self.has_bundle = {m for m in self.mods if any(u.id in self.bundle for u in self.mods[m].units)}
        self.rename = {}   # graph name -> new full name
        for u in D["units"]:
            if u.name in RENAMES:
                self.rename[u.main["name"]] = RENAMES[u.name]
        self.setup_macros()
        self.setup_deprivatize()

    # ---------- names ----------
    def platform_name(self, u):
        return RENAMES.get(u.name, u.name)

    def slug(self, u):
        return self.platform_name(u).replace(".", "_")

    def def_name(self, m):
        return "ClassSep_" + m.split(".", 1)[1].replace(".", "_")

    # ---------- macros ----------
    def setup_macros(self):
        by_user = {}
        for u in self.D["units"]:
            for r in u.rows:
                by_user.setdefault(r["userName"], u)
        self.macros = {}        # (mod, cmd idx) -> dict
        for m, M in self.mods.items():
            for i, c in enumerate(M.cmds):
                if kind(c) != "macro":
                    continue
                txt = M.text(c)
                name = re.search(r'macro\s+"([^"]+)"', txt).group(1)
                ns = [M.cmds[j]["ident"] for j in M.chain[i] if kind(M.cmds[j]) == "namespace"]
                deps = set()
                for tok in set(re.findall(r"[A-Za-z_][%s]*" % IDENT_CH, txt)):
                    for k in range(len(ns), -1, -1):
                        cand = ".".join(ns[:k] + [tok])
                        if cand in by_user:
                            deps.add(by_user[cand].id)
                            break
                    else:
                        # reached through an `open`: accept a unique project name with this suffix
                        cands = {by_user[n].id for n in by_user if n.endswith("." + tok)}
                        if len(cands) == 1 and "." not in tok and len(tok) > 3:
                            deps |= cands
                self.macros[(m, i)] = dict(name=name, deps=deps, text=txt, mod=m, idx=i)
        pat = {k: re.compile(r"(?<![%s])%s(?![%s])" % (IDENT_CH, re.escape(v["name"]), IDENT_CH))
               for k, v in self.macros.items()}
        for k, v in self.macros.items():
            v["macros"] = {k2 for k2 in self.macros if k2 != k and pat[k2].search(v["text"])
                           and (self.rank[k2[0]], k2[1]) < (self.rank[k[0]], k[1])}
        self.unit_macros = collections.defaultdict(set)
        for u in self.D["units"]:
            M = self.mods[u.mod]
            txt = M.b[u.start:u.end].decode()
            for k in self.macros:
                if (self.rank[k[0]], self.macros[k]["idx"]) < (self.rank[u.mod], M.cmd_idx_of_unit[u.id]) \
                        and k[0] in self.closure[u.mod] and pat[k].search(txt):
                    self.unit_macros[u.id].add(k)

    def macro_closure(self, ms):
        out, work = set(), list(ms)
        while work:
            k = work.pop()
            if k in out:
                continue
            out.add(k)
            work.extend(self.macros[k]["macros"])
        return out

    def full_deps(self, i):
        d = set(self.P["deps"][i])
        for k in self.macro_closure(self.unit_macros[i]):
            d |= self.macros[k]["deps"]
        d.discard(i)
        return d

    # ---------- privacy ----------
    def setup_deprivatize(self):
        self.depriv = set()
        for i in self.bundle:
            u = self.by_id[i]
            if u.is_private and any(x not in self.bundle and x in self.reach for x in self.P["users"][i]):
                self.depriv.add(i)

    # ---------- solution closure ----------
    def sol_closure(self, i):
        helpers, imports, macros = set(), set(), set(self.macro_closure(self.unit_macros[i]))
        seen, work = set(), list(self.full_deps(i))
        while work:
            d = work.pop()
            if d in seen or d in self.bundle:
                continue
            if d not in self.cls:
                # reachable only through a tactic macro that names it: paste it as a helper
                assert self.by_id[d].is_theorem, self.by_id[d]
            seen.add(d)
            if self.cls.get(d) == "node":
                imports.add(d)
            else:
                helpers.add(d)
                macros |= self.macro_closure(self.unit_macros[d])
                work.extend(self.full_deps(d))
        return helpers, imports, macros

    # ---------- text pieces ----------
    def rename_edits(self, M, a, b):
        """Rewrite references to renamed nodes inside [a, b)."""
        edits = []
        for rf in M.refs:
            s, e = rf["start"]["offset"], rf["end"]["offset"]
            if s < a or e > b:
                continue
            g = self.D["ref_to_graph"](M.name, rf["const"])
            if g in self.rename:
                old = M.b[s:e].decode()
                old_last = [k for k, v in RENAMES.items() if v == self.rename[g]][0].split(".")[-1]
                new_last = self.rename[g].split(".")[-1]
                assert old.endswith(old_last), (M.name, old, old_last)
                edits.append((s, e, old[: -len(old_last)] + new_last))
        return sorted(set(edits))

    def unit_text(self, u, drop_private=False):
        M = self.mods[u.mod]
        edits = self.rename_edits(M, u.start, u.end)
        if drop_private and u.fact.get("privateTok"):
            pt = u.fact["privateTok"]
            e = pt["end"]["offset"]
            while M.b[e:e + 1] == b" ":
                e += 1
            edits.append((pt["start"]["offset"], e, ""))
        return M.slice(u.start, u.end, edits)

    def qualify_edits(self, M, a, b):
        """Rewrite references to project constants inside [a, b) to fully qualified names.

        `theorem solution` is declared at top level, so the project namespace is only
        `open`ed there; a short name that also exists at root (Mathlib's `Tree`) would be
        ambiguous. Dot notation on a term (`T.depth`) is left alone: it is recognised by
        the source text not being a suffix of the constant's name."""
        edits = []
        last_end = -1
        for rf in M.refs:
            s, e = rf["start"]["offset"], rf["end"]["offset"]
            if s < a or e > b or s < last_end:
                continue
            if any(x <= s and e <= y for x, y in M.alts):
                continue    # constructor tag of an `induction … with` alternative
            g = self.D["ref_to_graph"](M.name, rf["const"])
            if g is None:
                continue
            row = self.D["by_name"][g]
            full = row["userName"]
            old = M.b[s:e].decode()
            if M.b[s - 1: s] == b"." or not ("." + full).endswith("." + old):
                assert g not in self.rename, (M.name, old, full)
                continue
            new = self.rename.get(g, full)
            if new != old:
                edits.append((s, e, new))
            last_end = e
        return edits

    def sig(self, u, qualify=False):
        M = self.mods[u.mod]
        a = u.fact["nameRange"]["end"]["offset"]
        b = u.fact["valStart"]["offset"]
        return M.slice(a, b, self.qualify_edits(M, a, b) if qualify else self.rename_edits(M, a, b))

    def body(self, u, qualify=False):
        M = self.mods[u.mod]
        a = u.fact["valStart"]["offset"]
        return M.slice(a, u.end, self.qualify_edits(M, a, u.end) if qualify else self.rename_edits(M, a, u.end))

    def wrappers(self, u):
        M = self.mods[u.mod]
        c = M.cmds[M.cmd_idx_of_unit[u.id]]
        return [M.b[w["range"]["start"]["offset"]: w["range"]["end"]["offset"]].decode() for w in c["wrappers"]]

    def bundles_for(self, m, include_self=True):
        """Bundles to import for a file generated from module m: the module's own bundle if
        it has one (it imports its predecessors), else those of its nearest imports."""
        def direct(x):
            out = []
            for y in self.mods[x].proj_imports:
                out.extend([y] if y in self.has_bundle else direct(y))
            return out
        ms = [m] if (include_self and m in self.has_bundle) else direct(m)
        # drop bundles already imported transitively by another one in the list
        ms = [x for x in dict.fromkeys(ms) if not any(x != y and x in self.closure[y] for y in ms)]
        return ["Definitions.Def_" + self.def_name(x) for x in sorted(ms, key=self.rank.get)]

    def ext_for(self, m):
        out = []
        for x in sorted(self.closure[m], key=self.rank.get):
            for e in self.mods[x].ext_imports:
                if e not in out:
                    out.append(e)
        return out

    def imports_block(self, mods_or_lines):
        return "\n".join("import " + x for x in mods_or_lines) + "\n"

    # ---------- generated files ----------
    def bundle_text(self, m):
        M = self.mods[m]
        edits = []
        for i, c in enumerate(M.cmds):
            k = kind(c)
            s, e = c["start"]["offset"], c["end"]["offset"]
            if k == "macro":
                edits.append((s, e, ""))
            elif k == "declaration":
                u = M.unit_at[s]
                if u.id not in self.bundle:
                    edits.append((s, e, ""))
                elif u.id in self.depriv:
                    pt = u.fact["privateTok"]
                    pe = pt["end"]["offset"]
                    while M.b[pe:pe + 1] == b" ":
                        pe += 1
                    edits.append((pt["start"]["offset"], pe, ""))
        a = M.cmds[0]["start"]["offset"]
        body = M.slice(a, len(M.b), edits)
        head = re.sub(r"^import\s+\S+\n", "", M.header, flags=re.M).strip()
        imps = self.imports_block(self.bundles_for(m, include_self=False) + self.ext_for(m))
        return squeeze(imps + ("\n" + head + "\n" if head else "") + "\n" + body)

    def ctx_block(self, u):
        M = self.mods[u.mod]
        return M.flat_ctx(M.cmd_idx_of_unit[u.id])

    def thm_parts(self, u):
        imps = self.imports_block(self.bundles_for(u.mod) + self.ext_for(u.mod))
        pre = imps + "\n" + "\n".join(self.ctx_block(u) + self.wrappers(u)) + "\n"
        stmt = "theorem " + self.platform_name(u) + self.sig(u).rstrip() + " := by sorry\n"
        return squeeze(pre), stmt

    def chunk(self, m, keep_units, keep_macros):
        M = self.mods[m]
        kept_idx = {M.cmd_idx_of_unit[i] for i in keep_units} | {k[1] for k in keep_macros}
        live = set()
        for i in kept_idx:
            live |= set(M.chain[i])
        parts = ["section"]
        open_stack = []
        for i, c in enumerate(M.cmds):
            k = kind(c)
            if k in ("moduleDoc", "eoi"):
                continue
            if k == "declaration":
                if i in kept_idx:
                    parts.append(self.unit_text(M.unit_at[c["start"]["offset"]]))
            elif k == "macro":
                if i in kept_idx:
                    parts.append(M.text(c))
            elif k in ("namespace", "section"):
                open_stack.append(i)
                if i in live:
                    parts.append(M.text(c))
            elif k == "end":
                op = open_stack.pop()
                if op in live:
                    parts.append(M.text(c))
            else:
                if all(j in live for j in M.chain[i]):
                    parts.append(M.text(c))
        for op in reversed(open_stack):
            if op in live:
                parts.append("end " + M.cmds[op]["ident"] if M.cmds[op]["ident"] else "end")
        parts.append("end")
        return "\n\n".join(parts)

    def sol_text(self, u):
        helpers, imports, macros = self.sol_closure(u.id)
        mods = {self.by_id[h].mod for h in helpers} | {k[0] for k in macros}
        lines = self.bundles_for(u.mod)
        lines += ["Theorems.Thm_" + self.slug(self.by_id[i]) for i in sorted(imports, key=lambda i: self.slug(self.by_id[i]))]
        lines += self.ext_for(u.mod)
        out = [self.imports_block(lines)]
        for m in sorted(mods, key=self.rank.get):
            out.append(self.chunk(m, {h for h in helpers if self.by_id[h].mod == m},
                                  {k for k in macros if k[0] == m}))
        out.append("\n".join(self.ctx_block(u)))
        M = self.mods[u.mod]
        c = M.cmds[M.cmd_idx_of_unit[u.id]]
        wrap = M.b[c["start"]["offset"]: c["innerStart"]["offset"]].decode()
        out.append(wrap + "theorem solution" + self.sig(u, qualify=True) + self.body(u, qualify=True))
        return squeeze("\n\n".join(out)), helpers, imports

    def run(self):
        for d in ("Definitions", "Theorems", "Solutions"):
            p = os.path.join(WS, d)
            for f in os.listdir(p):
                if f.startswith(("Def_", "Thm_", "Sol_")):
                    os.unlink(os.path.join(p, f))
        manifest = dict(definitions=[], theorems=[])
        for m in self.order:
            if m not in self.has_bundle:
                continue
            txt = self.bundle_text(m)
            name = self.def_name(m)
            open(os.path.join(WS, "Definitions", f"Def_{name}.lean"), "w").write(txt)
            us = [u for u in self.mods[m].units if u.id in self.bundle]
            manifest["definitions"].append(dict(
                definition_name=name, module=m, file=f"Definitions/Def_{name}.lean",
                imports=[x.split("Def_")[1] for x in self.bundles_for(m, include_self=False)],
                lines=txt.count("\n"), units=[u.name for u in us if u.name],
                embedded_theorems=[u.name for u in us if u.is_theorem]))
        nodes = sorted((i for i in self.cls if self.cls[i] == "node"),
                       key=lambda i: (self.rank[self.by_id[i].mod], self.by_id[i].start))
        for i in nodes:
            u = self.by_id[i]
            pre, stmt = self.thm_parts(u)
            slug = self.slug(u)
            open(os.path.join(WS, "Theorems", f"Thm_{slug}.lean"), "w").write(pre + "\n" + stmt)
            sol, helpers, imports = self.sol_text(u)
            open(os.path.join(WS, "Solutions", f"Sol_{slug}.lean"), "w").write(sol)
            manifest["theorems"].append(dict(
                theorem_name=self.platform_name(u), source_name=u.name, slug=slug, module=u.mod,
                start_line=u.l0, end_line=u.l1, proof_lines=u.proof_lines,
                preamble=pre, formal_statement=stmt,
                imports=sorted(self.platform_name(self.by_id[x]) for x in imports),
                helpers=sorted(self.by_id[x].name for x in helpers),
                sol_lines=sol.count("\n"),
                paper=self.P["paper"].get(i), target=i in self.P["targets"],
                docstring=(self.mods[u.mod].b[u.fact["docstring"]["start"]["offset"]:
                                               u.fact["docstring"]["end"]["offset"]].decode()
                           if u.fact.get("docstring") else None)))
        json.dump(manifest, open(os.path.join(MIG, "manifest.json"), "w"), indent=1, ensure_ascii=False)
        print("bundles", len(manifest["definitions"]), "nodes", len(manifest["theorems"]))
        print("deprivatized:", sorted(self.by_id[i].name for i in self.depriv))
        for k, v in self.macros.items():
            print("macro", v["name"], k[0].split(".", 1)[1], "deps:", sorted(self.by_id[d].name.replace("ClassSep.", "") for d in v["deps"]),
                  "macros:", sorted(self.macros[x]["name"] for x in v["macros"]))


if __name__ == "__main__":
    Gen().run()
