"""Phase 5: compare each solution's elaborated type with the original theorem's type."""
import json, re
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from load import MIG
def norm(s):
    s = re.sub(r"\._@\.[^ \]\)]*", "", s)
    s = re.sub(r"_private\.[A-Za-z0-9_.]+?\.0\.", "", s)
    return s
def aux(s):
    # auto-generated auxiliary constants are named after the declaration that created them
    return re.sub(r"[A-Za-z0-9_.'₀-₉]+\.(_proof_\d+|match_\d+)", r"AUX.\1", s)
T = json.load(open(f"{MIG}/manifest.json"))["theorems"]
orig = {}
for l in open(f"{MIG}/t_orig.tsv"):
    p = l.rstrip("\n").split("\t"); orig[norm(p[1])] = norm("\t".join(p[2:]))
sol = {}
for k in range(4):
    for l in open(f"{MIG}/t_sol{k}.tsv"):
        p = l.rstrip("\n").split("\t"); sol[p[0]] = norm("\t".join(p[2:]))
same = auxonly = 0; bad = []
for t in T:
    a = orig.get(t["source_name"]); b = sol.get("Solutions.Sol_" + t["slug"])
    if a is None or b is None: bad.append((t["theorem_name"], "missing")); continue
    if a == b: same += 1
    elif aux(a) == aux(b): auxonly += 1
    else:
        i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), 0)
        bad.append((t["theorem_name"], a[max(0, i-60): i+100], b[max(0, i-60): i+100]))
print("solutions", len(T), "identical", same, "aux-name-only", auxonly, "different", len(bad))
for x in bad[:20]: print(x)
