"""Build the mission proposal on top of the uploaded tree.

    proposal.py --goals A,B,C,D,E [--dry-run]

Reads migrate/upload_state.json (ids of the published items), the milestone
draft mission/milestones.txt and mission/description.md, then creates
or updates one Draft proposal:

  - reference items for every definition bundle, every milestone theorem and
    every goal, dependencies first;
  - the goals (at most five);
  - the milestone list in the paper's order.

The proposal keeps the visibility of the upload.  It stays a Draft: only the
account's human can audit and submit it on the website.  The script is
idempotent; its own state is migrate/proposal_state.json.
"""
import argparse, json, os, sys
from upload import http, MIG, WS  # noqa: F401  (same credentials handling)

HERE = os.path.dirname(os.path.abspath(__file__))
PSTATE = os.path.join(MIG, "proposal_state.json")
NAME = (r"$\mathrm{NP}_{\mathbb R}\neq\mathrm{PAR}_{\mathbb R}$, $\Sigma_2^{\mathbb R}\neq\mathrm{PAR}_{\mathbb R}$, "
        r"and $\mathrm{BIP}_{\mathbb R}\neq\mathrm{PAR}_{\mathbb R}$")
FIELD_SLUGS = ["complexity-theory"]


def parse_milestones(path):
    out, cur, mode = [], None, None
    for line in open(path, encoding="utf-8").read().split("\n"):
        if line.startswith("=== MILESTONE "):
            cur = {"name": line[len("=== MILESTONE "):].strip(), "title": "", "body": []}
            out.append(cur); mode = "head"
        elif line.startswith("=== UNLINKED"):
            cur, mode = None, "unlinked"
        elif cur is None:
            continue
        elif mode == "head" and line.startswith("TITLE:"):
            cur["title"] = line[6:].strip()
        elif mode == "head" and line.startswith("DESCRIPTION:"):
            mode = "body"
            if line[12:].strip():
                cur["body"].append(line[12:].strip())
        elif mode == "body":
            cur["body"].append(line)
    for m in out:
        m["description"] = "\n".join(m.pop("body")).strip()
        if not m["title"] or len(m["title"]) > 200 or not m["description"]:
            raise SystemExit("bad milestone block: %s" % m["name"])
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--goals", required=True, help="letters of the main theorems that are goals, e.g. A,B,C,D,E")
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()
    goals = ["ClassSep.theorem_" + g.strip().upper() for g in a.goals.split(",")]
    if not 1 <= len(goals) <= 5:
        raise SystemExit("a mission has between one and five goals")

    up_path = os.path.join(MIG, "upload_state.json")
    up = json.load(open(up_path)) if os.path.exists(up_path) else {"visibility": "(not uploaded)", "thms": {}, "defs": {}}
    man = json.load(open(os.path.join(MIG, "manifest.json")))
    ms = [m for m in parse_milestones(os.path.join(HERE, "mission", "milestones.txt")) if m["name"] not in goals]
    thm_id = {n: r["theorem_id"] for n, r in up["thms"].items() if r.get("theorem_id")}
    def_id = {n: r["definition_id"] for n, r in up["defs"].items() if r.get("definition_id")}
    missing = [n for n in goals + [m["name"] for m in ms] if n not in thm_id] + \
              [d["definition_name"] for d in man["definitions"] if d["definition_name"] not in def_id]
    if missing and not a.dry_run:
        raise SystemExit("not uploaded yet: %s" % missing[:5])
    description = open(os.path.join(HERE, "mission", "description.md"), encoding="utf-8").read()

    # definitions (already in dependency order in the manifest), then milestones in paper order, then goals
    wanted = [("def", d["definition_name"], def_id.get(d["definition_name"])) for d in man["definitions"]] + \
             [("thm", m["name"], thm_id.get(m["name"])) for m in ms] + [("thm", g, thm_id.get(g)) for g in goals]
    if a.dry_run:
        print("proposal: %d definitions, %d milestones, %d goals, visibility %s"
              % (len(man["definitions"]), len(ms), len(goals), up["visibility"]))
        for m in ms:
            print("  milestone  %-50s %s" % (m["name"], m["title"]))
        return

    st = json.load(open(PSTATE)) if os.path.exists(PSTATE) else {"items": {}, "milestones": []}
    def save():
        json.dump(st, open(PSTATE, "w"), indent=1)

    if "proposal_id" not in st:
        code, r = http("GET", "/fields", params={"q": "complexity"})
        fields = [f["id"] for f in (r or {}).get("fields", []) if f["slug"] in FIELD_SLUGS]
        if not fields:
            raise SystemExit("field lookup failed: %s %s" % (code, r))
        code, r = http("POST", "/mission-proposals", body={
            "name": NAME, "description": description, "mission_type": "ResearchPaper",
            "field_ids": fields, "visibility": up["visibility"]})
        if code not in (200, 201):
            raise SystemExit("create proposal failed: %s %s" % (code, r))
        st["proposal_id"] = r["id"]; save()
    pid = st["proposal_id"]
    http("PATCH", "/mission-proposals/" + pid, body={"description": description})

    for kind, name, ident in wanted:
        if name in st["items"]:
            continue
        code, r = http("POST", "/mission-proposals/%s/items" % pid, body={"kind": "reference", "theorem_id": ident})
        if code in (200, 201) and isinstance(r, dict) and r.get("id"):
            st["items"][name] = r["id"]; save()
        else:
            raise SystemExit("add item %s failed: %s %s" % (name, code, r))

    order = [st["items"][n] for _, n, _ in wanted]
    code, r = http("PATCH", "/mission-proposals/" + pid,
                   body={"goal_item_ids": [st["items"][g] for g in goals], "item_order": order})
    if code != 200:
        raise SystemExit("set goals/order failed: %s %s" % (code, r))

    for m in ms:
        if m["name"] in st["milestones"]:
            continue
        code, r = http("POST", "/mission-proposals/%s/milestones" % pid, body={
            "item_id": st["items"][m["name"]], "milestone_title": m["title"], "milestone_description": m["description"]})
        if code in (200, 201):
            st["milestones"].append(m["name"]); save()
        else:
            raise SystemExit("milestone %s failed: %s %s" % (m["name"], code, r))
    print("proposal %s: %d items, %d milestones, %d goals" % (pid, len(order), len(st["milestones"]), len(goals)))


if __name__ == "__main__":
    sys.exit(main())
