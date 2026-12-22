"""Attach the drafted proof explanations to the accepted submissions.

    explain.py [--check] [--limit N]

Reads explanations/batch_*.txt next to this script (blocks `=== ITEM <name>`
followed by Markdown), checks them, and sends each one with
PATCH /submissions/<id>.  Progress is kept in migrate/explain_state.json, so a
rerun sends only what is missing or changed.  `--check` validates without sending.
"""
import argparse, glob, hashlib, json, os, re, sys
from upload import http, MIG
from meta import normalize, check_math

HERE = os.path.dirname(os.path.abspath(__file__))
ESTATE = os.path.join(MIG, "explain_state.json")


def parse():
    out = {}
    for path in sorted(glob.glob(os.path.join(HERE, "explanations", "batch_*.txt"))):
        cur = None
        for line in open(path, encoding="utf-8").read().split("\n"):
            if line.startswith("=== ITEM "):
                cur = line[len("=== ITEM "):].strip()
                if cur in out:
                    raise SystemExit("duplicate item %s" % cur)
                out[cur] = []
            elif cur is None:
                if line.strip():
                    raise SystemExit("%s: text before first item" % path)
            else:
                out[cur].append(line)
    return {k: normalize("\n".join(v).strip()) for k, v in out.items()}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--partial", action="store_true", help="send what is drafted even if some items are missing")
    a = ap.parse_args()
    up = json.load(open(os.path.join(MIG, "upload_state.json")))
    man = json.load(open(os.path.join(MIG, "manifest.json")))
    ex = parse()
    ids = {r["theorem_id"] for r in up["thms"].values()}
    problems = []
    for t in man["theorems"]:
        n = t["theorem_name"]
        if n not in ex:
            if not a.partial:
                problems.append("missing %s" % n)
            continue
        e = ex[n]
        words = len(e.split())
        if words < 12 or words > 420:
            problems.append("%s: %d words" % (n, words))
        m = check_math(e)
        if m:
            problems.append("%s: %s" % (n, m))
        allowed = {up["thms"][d]["theorem_id"] for d in t["imports"]}
        for link in re.findall(r"p2m:theorem/([0-9a-f-]+)", e):
            if link not in ids:
                problems.append("%s: unknown link %s" % (n, link))
            elif link not in allowed:
                problems.append("%s: link to a theorem the proof does not import (%s)" % (n, link))
    extra = [n for n in ex if n not in up["sols"]]
    print("explanations %d of %d, problems %d, unknown items %d" % (
        len([n for n in ex if n in up["sols"]]), len(man["theorems"]), len(problems), len(extra)))
    for p in problems[:60]:
        print("  PROBLEM", p)
    if a.check or problems:
        return 1 if problems else 0
    st = json.load(open(ESTATE)) if os.path.exists(ESTATE) else {}
    sent = 0
    for n, e in ex.items():
        h = hashlib.sha256(e.encode()).hexdigest()
        if st.get(n) == h or n not in up["sols"]:
            continue
        if a.limit is not None and sent >= a.limit:
            break
        code, r = http("PATCH", "/submissions/" + up["sols"][n]["id"], body={"explanation": e})
        if code == 200:
            st[n] = h; sent += 1
            json.dump(st, open(ESTATE, "w"), indent=1)
        else:
            print("FAILED", n, code, str(r)[:300])
    print("sent %d, total attached %d" % (sent, len(st)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
