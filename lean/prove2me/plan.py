"""Phase 2: plan the node set from the declaration graph.

Classes (playbook table):
  node      theorem published as Thm_ + Sol_
  inline    theorem pasted into each consuming solution
  defmat    def/abbrev/structure/instance, kept in its module's Definitions bundle
  embedded  theorem needed by a bundle (cited by a def body or by a statement)
"""
import collections
import json
import os
import pickle
import re
import sys

sys.path.insert(0, os.path.dirname(__file__))
from load import load, MIG, WS

TARGETS = ["ClassSep.theorem_" + c for c in "ABCDEF"]
NODE_MIN = 40      # proof lines above which a theorem is always a node
INLINE_MAX = 10    # proof lines up to which a theorem is always inlined
FORCE_INLINE = {
    "ClassSep.IsSAFunOn₁.fderiv_apply",
    # proofs that call themselves recursively: renaming to `solution` would break the calls
    "ClassSep.Deriv.iteratedFDeriv_eq_iterPartial", "ClassSep.GraphAux.computes_sumSq",
    "ClassSep.IsSA.exists_fin", "ClassSep.SecondAux.Ex.comp_length",
    "ClassSep.SecondAux.Ex.comp_spec", "ClassSep.poly_eq_zero_of_isLittleO",
    "ClassSep.taylorSum_isLittleO",
}
# ASCII-safe platform names for nodes (the platform rejects primes and subscripts)
RENAMES = {
    "ClassSep.baur_strassen'": "ClassSep.baur_strassen_prime",
    "ClassSep.isSAFun₁₁_coord": "ClassSep.isSAFun11_coord",
    "ClassSep.Deriv.isSAFunOn₁_slice": "ClassSep.Deriv.isSAFunOn1_slice",
    "ClassSep.totalDegree_bind₁_le": "ClassSep.totalDegree_bind1_le",
    "ClassSep.bind₁_expansion": "ClassSep.bind1_expansion",
    "ClassSep.AMAux.counting_bound'": "ClassSep.AMAux.counting_bound_prime",
    "ClassSep.OnesidedAux.newtonPoly_eq_taylorPoly'": "ClassSep.OnesidedAux.newtonPoly_eq_taylorPoly_prime",
}


def paper_names():
    """Lean names in the correspondence table of the project's README."""
    here = os.path.dirname(os.path.abspath(__file__))
    txt = open(os.path.join(here, "..", "README.md")).read()
    sec = txt.split("## Correspondence with the paper")[1].split("## Conventions")[0]
    out = []
    for line in sec.splitlines():
        if not line.startswith("|") or line.startswith("| ---") or line.startswith("| Paper"):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        for tok in re.findall(r"`([^`]+)`", cells[1]):
            out.append((cells[0], tok))
    return out


def plan(D):
    units = D["units"]
    by_user = collections.defaultdict(list)
    for u in units:
        for r in u.rows:
            by_user[r["userName"]].append(u)

    def find(name):
        us = {x.id: x for x in by_user.get(name, [])}
        return list(us.values())

    targets = []
    for t in TARGETS:
        (u,) = find(t)
        targets.append(u)

    paper = {}   # unit id -> paper label
    unresolved = []
    toks = []
    for label, tok in paper_names():
        tok = tok.replace("…", "").strip()
        if "/" in tok and not tok.endswith(".lean"):
            # `lemma_6_3_a/b/c`, `threshold_theorem_le/ge`: alternatives for the last component
            first, *rest = tok.split("/")
            stem = first[:first.rindex("_") + 1]
            toks.append((label, first))
            toks.extend((label, stem + r) for r in rest)
        else:
            toks.append((label, tok))
    for label, tok in toks:
        cands = []
        for pref in ("ClassSep.", "ClassSep.SLData.", "ClassSep.SetupAux.", ""):
            cands = find(pref + tok)
            if cands:
                break
        if len(cands) == 1:
            paper.setdefault(cands[0].id, label)
        else:
            unresolved.append((label, tok, len(cands)))

    by_id = {u.id: u for u in units}
    deps = {u.id: {d.id for d in (u.type_deps | u.val_deps)} for u in units}
    tdeps = {u.id: {d.id for d in u.type_deps} for u in units}

    roots = {u.id for u in targets} | set(paper)
    roots |= {u.id for u in units if any(r["isInstance"] for r in u.rows)}
    # attribute-carrying theorems (`@[simp]` …) act on every later proof without being named in
    # it (rfl-lemmas leave no trace in proof terms), so they are kept like instances
    attributed = {u.id for u in units if u.is_theorem and u.fact.get("attrRange")}
    roots |= attributed
    reach = set()
    work = list(roots)
    while work:
        i = work.pop()
        if i in reach:
            continue
        reach.add(i)
        work.extend(deps[i] - reach)

    # bundle closure: def-like units, everything a statement mentions, and all they depend on
    bundle = {i for i in reach if not by_id[i].is_theorem} | attributed
    for i in reach:
        bundle |= tdeps[i]
    work = list(bundle)
    seen = set()
    while work:
        i = work.pop()
        if i in seen:
            continue
        seen.add(i)
        bundle.add(i)
        work.extend(deps[i] - seen)
    bundle &= reach | bundle

    thms = [i for i in reach if by_id[i].is_theorem and i not in bundle]
    users = collections.defaultdict(set)
    for i in reach:
        for d in deps[i]:
            users[d].add(i)

    forced = {u.id for u in targets} | {i for i in paper if by_id[i].is_theorem and i not in bundle}
    # never nodes: a stub cannot carry an attribute, and a rename cannot follow dot notation
    force_inline = {i for i in thms if by_id[i].name in FORCE_INLINE}
    # proofs that call themselves recursively: renaming to `solution` would break the calls
    for mod, d in D["facts"].items():
        for sr in d.get("selfRef", []):
            off = sr["start"]["offset"]
            for u in D["units_by_mod"][mod]:
                vs = u.fact.get("valStart")
                if u.is_theorem and vs and vs["offset"] <= off < u.end:
                    force_inline.add(u.id)
    cls = {}
    for i in thms:
        u = by_id[i]
        n = u.proof_lines
        if i in forced:
            cls[i] = "node"
        elif i in force_inline:
            cls[i] = "inline"
        elif n > NODE_MIN:
            cls[i] = "node"
        elif n <= INLINE_MAX:
            cls[i] = "inline"
        elif u.is_private:
            cls[i] = "inline"
        else:
            cross = any(by_id[x].mod != u.mod for x in users[i])
            doc = u.fact.get("docstring") is not None
            cls[i] = "node" if (cross or doc) else "maybe"

    def inline_closure(i):
        """Inline helpers pasted into node i's solution, and the nodes it imports."""
        helpers, imports = set(), set()
        work = [d for d in deps[i]]
        seen = set()
        while work:
            d = work.pop()
            if d in seen or d in bundle or d not in cls:
                continue
            seen.add(d)
            if cls[d] == "node":
                imports.add(d)
            else:
                helpers.add(d)
                work.extend(deps[d])
        return helpers, imports

    changed = True
    while changed:
        changed = False
        nodes = [i for i in thms if cls[i] == "node"]
        cnt = collections.Counter()
        for i in nodes:
            h, _ = inline_closure(i)
            for x in h:
                cnt[x] += 1
        for i in thms:
            if cls[i] == "maybe" and cnt[i] >= 2:
                cls[i] = "node"
                changed = True
    for i in thms:
        if cls[i] == "maybe":
            cls[i] = "inline"

    return dict(by_id=by_id, deps=deps, tdeps=tdeps, reach=reach, bundle=bundle, cls=cls,
                targets=[u.id for u in targets], paper=paper, unresolved=unresolved,
                users=users, inline_closure=inline_closure, find=find)


if __name__ == "__main__":
    D = load()
    P = plan(D)
    by_id, cls, bundle, reach = P["by_id"], P["cls"], P["bundle"], P["reach"]
    units = D["units"]
    print("units", len(units), "reachable", len(reach), "dead", len(units) - len(reach))
    print("unresolved paper names:", P["unresolved"])
    c = collections.Counter(cls.values())
    print("theorem classes:", dict(c))
    emb = [i for i in bundle if by_id[i].is_theorem]
    print("bundle units", len(bundle), "of which embedded theorems", len(emb),
          "max embedded proof lines", sorted((by_id[i].proof_lines for i in emb), reverse=True)[:10])
    nodes = [i for i in cls if cls[i] == "node"]
    print("private nodes:", [by_id[i].name for i in nodes if by_id[i].is_private])
    print("private inline:", len([i for i in cls if cls[i] == "inline" and by_id[i].is_private]))
    print("private in bundle:", len([i for i in bundle if by_id[i].is_private]))
    print("attributed nodes:", [(by_id[i].name, by_id[i].proof_lines) for i in nodes if by_id[i].fact.get("attrRange")])
    sizes = []
    for i in nodes:
        h, imp = P["inline_closure"](i)
        tot = by_id[i].l1 - by_id[i].l0 + 1 + sum(by_id[x].l1 - by_id[x].l0 + 1 for x in h)
        cross = sum(1 for x in h if by_id[x].mod != by_id[i].mod)
        sizes.append((tot, by_id[i].name, len(h), cross, len(imp)))
    sizes.sort(reverse=True)
    print("largest solutions (lines, node, helpers, cross-module helpers, imports):")
    for s in sizes[:12]:
        print("  ", s)
    print("solutions with cross-module helpers:", sum(1 for s in sizes if s[3]))
    bl = collections.Counter()
    for i in bundle:
        u = by_id[i]
        bl[u.mod] += u.l1 - u.l0 + 1
    print("bundle modules", len(bl), "largest:", bl.most_common(8))
    hist = collections.Counter()
    for i in nodes:
        n = by_id[i].proof_lines
        hist["<=10" if n <= 10 else "11-40" if n <= 40 else "41-100" if n <= 100 else "101-300" if n <= 300 else ">300"] += 1
    print("node proof-size histogram:", dict(hist))
    bad = [by_id[i].name for i in nodes if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", by_id[i].name)]
    print("nodes needing ASCII rename:", len(bad), bad)
