"""Phase 5: compare elaborated types between the original project and the staged tree."""
import json, re, sys
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from load import MIG
def norm(s):
    s = re.sub(r"\._@\.[^ \]\)]*", "", s)                    # hygiene suffixes on binder names
    s = re.sub(r"_private\.[A-Za-z0-9_.]+?\.0\.", "", s)      # private-name mangling
    return s
def load(f):
    out = []
    for l in open(f"{MIG}/{f}"):
        p = l.rstrip("\n").split("\t")
        out.append((p[1], norm("\t".join(p[2:]))))
    return out
m = json.load(open(f"{MIG}/manifest.json"))["theorems"]
orig = load("t_orig.tsv"); other = load(sys.argv[1])
assert len(orig) == len(other) == len(m), (len(orig), len(other), len(m))
bad = 0
for t, (n1, ty1), (n2, ty2) in zip(m, orig, other):
    if ty1 != ty2:
        bad += 1
        i = next((k for k in range(min(len(ty1), len(ty2))) if ty1[k] != ty2[k]), min(len(ty1), len(ty2)))
        print("DIFF", t["theorem_name"], "\n   orig:", ty1[max(0, i-80): i+120], "\n   new :", ty2[max(0, i-80): i+120])
print("compared", len(m), "differences", bad)
