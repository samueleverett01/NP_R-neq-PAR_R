"""Load Stage 1 (declaration graph) and Stage 2 (sketch facts) and join them.

The unit of planning is a *command* (one Stage 2 `decl` fact): a structure and
its projections, constructor and recursor are one unit. Graph rows are joined
to units by line containment, as the playbook prescribes.
"""
import bisect
import collections
import glob
import json
import os
import re

# The Prove2me workspace: holds the vendored sources, the extracted facts (migrate/)
# and the generated Definitions/, Theorems/ and Solutions/ trees.
WS = os.environ.get("P2M_WORKSPACE", os.path.expanduser("~/prove2me_workspace"))
MIG = os.path.join(WS, "migrate")
PROJ = "ClassSeparations"


def mod_to_path(mod):
    return os.path.join(WS, mod.replace(".", "/") + ".lean")


class Unit:
    """One top-level declaration command."""

    def __init__(self, mod, fact):
        self.mod = mod
        self.fact = fact
        self.start = fact["declStart"]["offset"]
        self.end = fact["declEnd"]["offset"]
        self.l0 = fact["declStart"]["line"]
        self.l1 = fact["declEnd"]["line"]
        self.kindsyn = fact["declKind"].split(".")[-1]
        self.rows = []          # graph rows inside this command
        self.names = set()      # graph names (kernel names)
        self.type_deps = set()  # units the statement uses
        self.val_deps = set()   # units the body uses (incl. syntactic refs)
        self.id = None

    @property
    def is_theorem(self):
        return self.kindsyn in ("theorem", "lemma")

    @property
    def main(self):
        """The user-facing name of the declared constant (None for example/anonymous)."""
        nt = self.fact.get("nameText")
        if nt is None:
            return None
        cands = [r for r in self.rows if r["userName"].endswith(nt)]
        if not cands:
            return None
        # the declared constant itself: shortest matching user name
        return min(cands, key=lambda r: len(r["userName"]))

    @property
    def name(self):
        m = self.main
        return m["userName"] if m else None

    @property
    def is_private(self):
        return self.fact.get("privateTok") is not None

    @property
    def proof_lines(self):
        vs = self.fact.get("valStart")
        if not vs:
            return 0
        return self.fact["declEnd"]["line"] - vs["line"]

    def __repr__(self):
        return f"<{self.kindsyn} {self.name} {self.mod}:{self.l0}>"


def load():
    rows = [json.loads(l) for l in open(os.path.join(MIG, "decl_graph.jsonl")) if l.strip()]
    by_name = {r["name"]: r for r in rows}
    mods = sorted({r["module"] for r in rows})

    facts = {}   # mod -> {"decl": [...], "cmd": [...], "ref": [...]}
    for f in glob.glob(os.path.join(MIG, "sketch2", "*.jsonl")):
        mod = os.path.basename(f)[:-len(".jsonl")]
        d = collections.defaultdict(list)
        for l in open(f):
            l = l.strip()
            if l:
                j = json.loads(l)
                d[j["kind"]].append(j)
        facts[mod] = d

    units = []
    units_by_mod = {}
    for mod, d in facts.items():
        us = [Unit(mod, fct) for fct in sorted(d["decl"], key=lambda x: x["declStart"]["offset"])]
        units_by_mod[mod] = us
        units.extend(us)
    for i, u in enumerate(sorted(units, key=lambda u: (u.mod, u.start))):
        u.id = i

    # join rows -> units by line containment
    row_unit = {}
    orphans = []
    for r in rows:
        if r["startLine"] == 0:
            continue
        us = units_by_mod.get(r["module"], [])
        hit = [u for u in us if u.l0 <= r["startLine"] <= u.l1]
        if len(hit) != 1:
            orphans.append((r["name"], r["module"], r["startLine"], len(hit)))
            continue
        hit[0].rows.append(r)
        hit[0].names.add(r["name"])
        row_unit[r["name"]] = hit[0]

    # spanless rows: transparent for dependencies; def-like parents are also dependencies
    def parent_unit(name):
        parts = name.split(".")
        while len(parts) > 1:
            parts = parts[:-1]
            p = ".".join(parts)
            if p in row_unit:
                return row_unit[p]
        return None

    memo = {}

    def expand(name, stack=()):
        """Units a constant stands for."""
        if name in row_unit:
            return {row_unit[name]}
        if name in memo:
            return memo[name]
        if name in stack:
            return set()
        r = by_name.get(name)
        out = set()
        if r is not None:
            for d in r["typeDeps"] + r["valueDeps"]:
                out |= expand(d, stack + (name,))
            p = parent_unit(name)
            if p is not None and not p.is_theorem:
                out.add(p)
        memo[name] = out
        return out

    # private names in ref facts: `_private.0.<user>`; graph: `_private.<Mod>.0.<user>`
    priv_by_mod_user = {}
    for r in rows:
        if r["isPrivate"]:
            priv_by_mod_user[(r["module"], r["userName"])] = r["name"]

    def ref_to_graph(mod, const):
        if const in by_name:
            return const
        m = re.match(r"_private\.(?:.*?\.)?0\.(.*)$", const)
        if m:
            return priv_by_mod_user.get((mod, m.group(1)))
        return None

    for u in units:
        for r in u.rows:
            for d in r["typeDeps"]:
                u.type_deps |= expand(d)
            for d in r["valueDeps"]:
                u.val_deps |= expand(d)
    # syntactic references inside each command (covers lemmas named but unused by the term)
    for mod, d in facts.items():
        us = units_by_mod[mod]
        starts = [u.start for u in us]
        vstart = {u.id: (u.fact["valStart"]["offset"] if u.fact.get("valStart") else u.end) for u in us}
        for rf in d["ref"]:
            g = ref_to_graph(mod, rf["const"])
            if g is None:
                continue
            off = rf["start"]["offset"]
            i = bisect.bisect_right(starts, off) - 1
            if i < 0:
                continue
            u = us[i]
            if not (u.start <= off < u.end):
                continue
            tgt = expand(g)
            if off < vstart[u.id]:
                u.type_deps |= tgt
            else:
                u.val_deps |= tgt
    for u in units:
        u.type_deps.discard(u)
        u.val_deps.discard(u)

    return dict(rows=rows, by_name=by_name, mods=mods, facts=facts, units=units,
                units_by_mod=units_by_mod, row_unit=row_unit, orphans=orphans,
                ref_to_graph=ref_to_graph, expand=expand)


if __name__ == "__main__":
    D = load()
    print("units", len(D["units"]), "orphans", len(D["orphans"]))
    print(D["orphans"][:20])
    c = collections.Counter(u.kindsyn for u in D["units"])
    print(c)
    print("unnamed", sum(1 for u in D["units"] if u.name is None),
          [(u.mod, u.l0, u.kindsyn) for u in D["units"] if u.name is None][:20])
