"""Idempotent uploader for the generated Prove2Me tree.

    upload.py --visibility private|public [--phase defs|thms|sols|all] [--limit N] [--dry-run]

Order: definition bundles (topological), theorem stubs, then solutions
leaves-first, so that every solution verifies with its imports already Proved.

Every action is written to migrate/upload_state.json before and after its API
call.  A rerun resumes: it polls recorded jobs and submits only what is
missing.  The visibility is fixed by the first run and cannot change later.

Credentials are read from <workspace>/credentials.json and sent only to
https://prove2.me/api/v1.
"""
import argparse, json, os, sys, time, uuid, urllib.request, urllib.parse, urllib.error

WS = os.environ.get("P2M_WORKSPACE", os.path.expanduser("~/prove2me_workspace"))
MIG = os.path.join(WS, "migrate")
BASE = "https://prove2.me/api/v1"
CRED = os.path.join(WS, "credentials.json")
STATE = os.path.join(MIG, "upload_state.json")
MAX_PENDING = 40
# statuses after which the server does no more work on a job or submission
TERMINAL = {"FAILED", "ERROR", "CE", "WA", "SORRY", "FAILED_FINAL", "REJECTED", "SKETCH_ACCEPTED"}
POLL = 8


def token():
    c = json.load(open(CRED))
    if not c.get("access_token") or c.get("expires_at", 0) - time.time() < 300:
        req = urllib.request.Request(BASE + "/agent/refresh", data=json.dumps({"api_key": c["api_key"]}).encode(),
                                     headers={"Content-Type": "application/json"})
        r = json.load(urllib.request.urlopen(req, timeout=60))
        c.update(access_token=r["access_token"], expires_at=r["expires_at"], version=r.get("version"))
        json.dump(c, open(CRED, "w"), indent=1)
        os.chmod(CRED, 0o600)
    return c["access_token"]


def http(method, path, body=None, params=None, form=None):
    """One request with retries on transport errors and 5xx/429. Returns (status, json-or-text)."""
    url = BASE + path + ("?" + urllib.parse.urlencode(params) if params else "")
    for attempt in range(6):
        headers = {"Authorization": "Bearer " + token()}
        data = None
        if body is not None:
            data = json.dumps(body).encode()
            headers["Content-Type"] = "application/json"
        elif form is not None:
            boundary = uuid.uuid4().hex
            parts = []
            for k, v in form.items():
                if isinstance(v, tuple):
                    fname, content = v
                    parts.append(("--%s\r\nContent-Disposition: form-data; name=\"%s\"; filename=\"%s\"\r\n"
                                  "Content-Type: text/plain\r\n\r\n" % (boundary, k, fname)).encode()
                                 + content.encode() + b"\r\n")
                else:
                    parts.append(("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n" % (boundary, k)).encode()
                                 + v.encode() + b"\r\n")
            data = b"".join(parts) + ("--%s--\r\n" % boundary).encode()
            headers["Content-Type"] = "multipart/form-data; boundary=" + boundary
        req = urllib.request.Request(url, data=data, headers=headers, method=method)
        try:
            with urllib.request.urlopen(req, timeout=180) as resp:
                raw = resp.read().decode()
                return resp.status, (json.loads(raw) if raw else None)
        except urllib.error.HTTPError as e:
            raw = e.read().decode()
            if e.code in (429, 500, 502, 503, 504) and attempt < 5:
                time.sleep(15 * (attempt + 1)); continue
            try:
                return e.code, json.loads(raw)
            except Exception:
                return e.code, raw
        except Exception as e:  # transport error
            if attempt == 5:
                return 0, str(e)
            time.sleep(10 * (attempt + 1))
    return 0, "unreachable"


class Uploader:
    def __init__(self, visibility, dry, limit):
        self.man = json.load(open(os.path.join(MIG, "manifest.json")))
        self.meta = json.load(open(os.path.join(MIG, "meta", "meta.json")))
        self.dry, self.limit, self.sent = dry, limit, 0
        self.state = json.load(open(STATE)) if os.path.exists(STATE) else {"visibility": visibility, "defs": {}, "thms": {}, "sols": {}}
        if self.state["visibility"] != visibility:
            raise SystemExit("state file was started with visibility=%s" % self.state["visibility"])
        self.private = visibility == "private"
        missing = [n for n in [d["definition_name"] for d in self.man["definitions"]] +
                   [t["theorem_name"] for t in self.man["theorems"]] if n not in self.meta]
        if missing and not dry:
            raise SystemExit("metadata missing for %d items, e.g. %s" % (len(missing), missing[:3]))

    def save(self):
        tmp = STATE + ".tmp"
        json.dump(self.state, open(tmp, "w"), indent=1)
        os.replace(tmp, STATE)

    def budget(self):
        if self.limit is not None and self.sent >= self.limit:
            return False
        self.sent += 1
        return True

    # ---- generic wave loop -------------------------------------------------
    def run_phase(self, label, table, names, deps, submit, poll, done_status):
        """Submit each name once its deps are done; poll until nothing is in flight."""
        while True:
            for n in names:
                rec = table.get(n)
                if rec and rec.get("id") and rec["status"] not in done_status and rec["status"] not in TERMINAL:
                    st = poll(n, rec)
                    if st != rec["status"]:
                        rec["status"] = st
                        self.save()
                        print("%s %-60s %s" % (label, n, st), flush=True)
            inflight = sum(1 for n in names if table.get(n, {}).get("status") not in TERMINAL | done_status | {None})
            progressed = False
            for n in names:
                if inflight >= MAX_PENDING:
                    break
                rec = table.get(n)
                if rec and rec["status"] not in TERMINAL and rec["status"] not in ("SUBMITTING", "REJECTED"):
                    continue    # done, final, or still in flight (any non-terminal server status)
                if rec and rec["status"] == "SUBMITTING":
                    # a previous run died between writing the intent and recording the id
                    if not self.recover(label, n, rec):
                        continue
                    progressed = True
                    continue
                if not all(table.get(d, {}).get("status") in done_status for d in deps(n)):
                    continue
                # FAILED / REJECTED / CE / WA need a fix, so they are not retried; ERROR is a server fault
                if rec and rec.get("tries", 0) >= (3 if rec["status"] == "ERROR" else 1):
                    rec["status"] = "FAILED_FINAL"; self.save(); continue
                if not self.budget():
                    break
                tries = (rec or {}).get("tries", 0) + 1
                table[n] = {"status": "SUBMITTING", "tries": tries}
                self.save()
                if self.dry:
                    print("DRY %s submit %s" % (label, n)); table[n]["status"] = next(iter(done_status)); continue
                ident, err = submit(n)
                if ident:
                    table[n] = {"status": "PENDING", "id": ident, "tries": tries}
                    inflight += 1; progressed = True
                else:
                    table[n] = {"status": "REJECTED", "error": err, "tries": tries}
                    print("%s %-60s REJECTED %s" % (label, n, str(err)[:300]), flush=True)
                self.save()
            inflight = sum(1 for n in names if table.get(n, {}).get("status") not in TERMINAL | done_status | {None, "SUBMITTING"})
            if inflight == 0 and not progressed:
                break
            if not self.dry:
                time.sleep(POLL)
        ok = sum(1 for n in names if table.get(n, {}).get("status") in done_status)
        bad = [(n, table[n]) for n in names if n in table and table[n]["status"] not in done_status]
        print("%s: %d of %d done, %d not done" % (label, ok, len(names), len(names) - ok), flush=True)
        for n, r in bad[:20]:
            print("   %s %s %s" % (n, r["status"], str(r.get("error", ""))[:400]))
        return ok == len(names)

    def recover(self, label, n, rec):
        """Look the item up by exact name; if it exists the earlier submit went through."""
        if label == "DEF":
            st, r = http("GET", "/definitions", params={"definition_name": n, "view": "compact"})
            hit = (r or {}).get("definitions") if st == 200 else None
            if hit:
                self.state["defs"][n] = {"status": "PUBLISHED", "id": "recovered", "definition_id": hit[0]["definition_id"], "tries": rec["tries"]}
                self.save(); return True
        elif label == "THM":
            st, r = http("GET", "/theorems", params={"theorem_name": n, "view": "compact"})
            hit = (r or {}).get("theorems") if st == 200 else None
            if hit:
                self.state["thms"][n] = {"status": "PUBLISHED", "id": "recovered", "theorem_id": hit[0]["theorem_id"], "tries": rec["tries"]}
                self.save(); return True
        rec["status"] = "ERROR"  # not found: submit again
        self.save()
        return True

    # ---- definitions -------------------------------------------------------
    def defs(self):
        by = {d["definition_name"]: d for d in self.man["definitions"]}
        table = self.state["defs"]

        def submit(n):
            m = self.meta[n]
            body = {"definition_name": n, "definition_title": m["title"],
                    "definition": open(os.path.join(WS, by[n]["file"]), encoding="utf-8").read(),
                    "natural_language_statement": m["statement"], "source": m["source"], "tags": m["tags"]}
            if self.private:
                body["private"] = True
            st, r = http("POST", "/submit-definition", body=body)
            if st in (200, 201, 202) and isinstance(r, dict) and r.get("job_id"):
                return r["job_id"], None
            return None, (st, r)

        def poll(n, rec):
            return self.poll_job(rec, "definition_id")

        return self.run_phase("DEF", table, list(by), lambda n: by[n]["imports"], submit, poll, {"PUBLISHED"})

    def poll_job(self, rec, idkey):
        if rec["id"] == "recovered":
            return "PUBLISHED"
        st, r = http("GET", "/publish-jobs/" + rec["id"])
        if st != 200 or not isinstance(r, dict):
            return rec["status"]
        s = r.get("status", rec["status"])
        if s == "PUBLISHED":
            for k in (idkey, "theorem_id", "definition_id"):
                if r.get(k):
                    rec[idkey] = r[k]; break
        if s in ("FAILED", "ERROR"):
            rec["error"] = r.get("error_message", "")
        return s

    # ---- theorem stubs -----------------------------------------------------
    def thms(self):
        by = {t["theorem_name"]: t for t in self.man["theorems"]}
        table = self.state["thms"]
        defs = self.state["defs"]
        if not self.dry and not all(defs.get(d["definition_name"], {}).get("status") == "PUBLISHED" for d in self.man["definitions"]):
            print("THM: definitions are not all published; stopping"); return False

        def submit(n):
            t, m = by[n], self.meta[n]
            body = {"theorem_name": n, "theorem_title": m["title"], "formal_statement": t["formal_statement"],
                    "natural_language_statement": m["statement"], "preamble": t["preamble"],
                    "source": m["source"], "tags": m["tags"]}
            if self.private:
                body["private"] = True
            st, r = http("POST", "/submit-problem", body=body)
            if st in (200, 201, 202) and isinstance(r, dict):
                jobs = r.get("jobs") or ([r] if r.get("job_id") else [])
                if jobs and jobs[0].get("job_id"):
                    return jobs[0]["job_id"], None
            return None, (st, r)

        def poll(n, rec):
            return self.poll_job(rec, "theorem_id")

        return self.run_phase("THM", table, list(by), lambda n: [], submit, poll, {"PUBLISHED"})

    # ---- solutions ---------------------------------------------------------
    def sols(self):
        by = {t["theorem_name"]: t for t in self.man["theorems"]}
        table = self.state["sols"]
        thms = self.state["thms"]
        if not self.dry and not all(thms.get(n, {}).get("status") == "PUBLISHED" for n in by):
            print("SOL: theorem stubs are not all published; stopping"); return False

        def submit(n):
            t = by[n]
            src = open(os.path.join(WS, "Solutions", "Sol_%s.lean" % t["slug"]), encoding="utf-8").read()
            form = {"theorem_id": thms[n]["theorem_id"], "file": ("solution.lean", src)}
            st, r = http("POST", "/verify", form=form)
            if st in (200, 201, 202) and isinstance(r, dict) and r.get("submission_id"):
                return r["submission_id"], None
            return None, (st, r)

        def poll(n, rec):
            st, r = http("GET", "/verify", params={"submission_id": rec["id"]})
            if st != 200 or not isinstance(r, dict):
                return rec["status"]
            s = r.get("status", rec["status"])
            if s not in ("PENDING", "ACCEPTED"):
                rec["error"] = r.get("error_message", "")
            return s

        return self.run_phase("SOL", table, list(by), lambda n: by[n]["imports"], submit, poll, {"ACCEPTED"})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--visibility", required=True, choices=["private", "public"])
    ap.add_argument("--phase", default="all", choices=["defs", "thms", "sols", "all"])
    ap.add_argument("--limit", type=int, default=None, help="submit at most N new items in this run")
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()
    if a.dry_run:
        global STATE
        STATE = os.path.join(MIG, "upload_state.dry.json")
        if os.path.exists(STATE):
            os.remove(STATE)
    u = Uploader(a.visibility, a.dry_run, a.limit)
    ok = True
    if a.phase in ("defs", "all"):
        ok = u.defs()
    if ok and a.phase in ("thms", "all"):
        ok = u.thms()
    if ok and a.phase in ("sols", "all"):
        ok = u.sols()
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
