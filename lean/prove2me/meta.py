"""Compile the drafted metadata (metadata/batch_*.txt next to this script) into migrate/meta/meta.json.

Each batch file holds blocks of the form

    === ITEM <name>
    TITLE: <one line>
    TAGS: <tag>, <tag>
    STATEMENT:
    <markdown>

The script checks that every manifest item has exactly one block, that titles
fit the platform limit, that tags come from the fixed vocabulary, and that
math delimiters balance.  It adds the shared project tag and the source field.
"""
import glob, json, os, re, sys

WS = os.environ.get("P2M_WORKSPACE", os.path.expanduser("~/prove2me_workspace"))
MIG = os.path.join(WS, "migrate")
PROJECT_TAG = "np-r-neq-par-r"
REPO = "https://github.com/samueleverett01/NP_R-neq-PAR_R"
PAPER = 'S. Everett, "NP_R ≠ PAR_R, Σ₂^R ≠ PAR_R, and BIP_R ≠ PAR_R"'
VOCAB = {"complexity-theory", "real-computation", "algebraic-complexity", "border-complexity",
         "arithmetic-circuits", "permanent", "semialgebraic-geometry", "real-analysis", "polynomials",
         "interactive-proofs", "polynomial-hierarchy", "machine-models", "probability", "combinatorics",
         "logic"}
MACROS = re.compile(r"\\(NPR|PARR|RR|CC|per|BIPR|coNPR|NN|ZZ|QQ|eps|label|ref|cite|begin\{align)\b")


def parse(path):
    items, cur = [], None
    for line in open(path, encoding="utf-8").read().split("\n"):
        if line.startswith("=== ITEM "):
            cur = {"name": line[len("=== ITEM "):].strip(), "title": None, "tags": None, "body": None}
            items.append(cur)
        elif cur is None:
            if line.strip():
                raise SystemExit("%s: text before first item: %r" % (path, line[:60]))
        elif cur["body"] is not None:
            cur["body"].append(line)
        elif line.startswith("TITLE:"):
            cur["title"] = line[6:].strip()
        elif line.startswith("TAGS:"):
            cur["tags"] = [t.strip() for t in line[5:].split(",") if t.strip()]
        elif line.startswith("STATEMENT:"):
            cur["body"] = [line[10:].strip()] if line[10:].strip() else []
        elif line.strip():
            raise SystemExit("%s: unexpected line in %s: %r" % (path, cur["name"], line[:60]))
    return items


# bibliography keys of the paper, replaced by readable citations
CITES = {
    "BSS89": "Blum–Shub–Smale 1989", "BCSS98": "Blum–Cucker–Shub–Smale 1998", "Cuc93": "Cucker 1993",
    "Cuc92": "Cucker 1992", "BM16": "Baartse–Meer 2016", "Cla26": "Claude 2026, VP ≠ VNP over every field",
    "BS83": "Baur–Strassen 1983", "Bur04": "Bürgisser 2004", "Bur01": "Bürgisser 2001", "Bur26": "Bürgisser 2026",
    "BCR98": "Bochnak–Coste–Roy 1998", "vdD98": "van den Dries 1998", "BPR06": "Basu–Pollack–Roy 2006",
    "Rys63": "Ryser 1963", "IdR99": "Ivanov–de Rougemont 1999", "LFKN92": "Lund–Fortnow–Karloff–Nisan 1992",
    "CKKLW95": "Cucker–Karpinski–Koiran–Lickteig–Werther 1995", "Hoe63": "Hoeffding 1963", "Koi94": "Koiran 1994",
    "KP07": "Koiran–Perifel 2007", "Ren92a": "Renegar 1992, Part I", "Ren92b": "Renegar 1992, Part II",
    "Ren92c": "Renegar 1992, Part III", "MM97": "Meer–Michaux 1997", "LL86": "Lasry–Lions 1986",
    "OAI26": "OpenAI 2026", "Val79": "Valiant 1979", "SS95": "Shub–Smale 1995", "BM88": "Babai–Moran 1988",
}
CITE = re.compile(r"(?<![A-Za-z0-9_`.])(" + "|".join(sorted(CITES, key=len, reverse=True)) + r")(?![A-Za-z0-9_`])")


def normalize(s):
    """Write set braces as \\lbrace / \\rbrace so that no Markdown pass can strip the backslash."""
    s = re.sub(r"(?<!\\)\\\{", r"\\lbrace ", s)
    s = re.sub(r"(?<!\\)\\\}", r"\\rbrace ", s)
    return CITE.sub(lambda m: CITES[m.group(0)], s)


def check_math(s):
    """Return an error string if `$` delimiters do not balance."""
    t = re.sub(r"```.*?```", "", s, flags=re.S)
    t = re.sub(r"`[^`\n]*`", "", t)
    t = t.replace("\\$", "")
    parts = t.split("$$")
    if len(parts) % 2 == 0:
        return "unbalanced $$"
    for i, p in enumerate(parts):
        if i % 2 == 0 and p.count("$") % 2:
            return "unbalanced $"
    return None


def main(sha):
    man = json.load(open(os.path.join(MIG, "manifest.json")))
    want = {d["definition_name"]: ("definition", d) for d in man["definitions"]}
    want.update({t["theorem_name"]: ("theorem", t) for t in man["theorems"]})
    out, problems = {}, []
    for path in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "metadata", "batch_*.txt"))):
        for it in parse(path):
            n = it["name"]
            if n not in want:
                problems.append("%s: unknown item %s" % (os.path.basename(path), n)); continue
            if n in out:
                problems.append("duplicate item %s" % n); continue
            body = normalize("\n".join(it["body"] or []).strip())
            title = normalize(it["title"] or "")
            tags = it["tags"] or []
            if not title or len(title) > 200:
                problems.append("%s: bad title length %d" % (n, len(title)))
            if not body:
                problems.append("%s: empty statement" % n)
            bad = [t for t in tags if t not in VOCAB]
            if bad or not tags:
                problems.append("%s: bad tags %s" % (n, bad))
            for label, s in (("title", title), ("statement", body)):
                e = check_math(s)
                if e:
                    problems.append("%s: %s in %s" % (n, e, label))
                mm = MACROS.search(s)
                if mm:
                    problems.append("%s: macro %s in %s" % (n, mm.group(0), label))
            kind, rec = want[n]
            path_in_repo = "lean/" + rec["module"].replace(".", "/") + ".lean"
            url = "%s/blob/%s/%s" % (REPO, sha, path_in_repo)
            if kind == "theorem":
                url += "#L%d-L%d" % (rec["start_line"], rec["end_line"])
                where = (rec.get("paper") or "").strip()
                src = PAPER + (", " + where if where else "") + "; Lean source `%s`: %s" % (rec["source_name"], url)
            else:
                src = PAPER + "; Lean source module `%s`: %s" % (rec["module"], url)
            out[n] = {"kind": kind, "title": title, "statement": body,
                      "tags": [PROJECT_TAG] + [t for t in tags if t in VOCAB], "source": src}
    missing = [n for n in want if n not in out]
    os.makedirs(os.path.join(MIG, "meta"), exist_ok=True)
    json.dump(out, open(os.path.join(MIG, "meta", "meta.json"), "w"), indent=1, ensure_ascii=False)
    print("items %d of %d, missing %d, problems %d" % (len(out), len(want), len(missing), len(problems)))
    for p in problems:
        print("  PROBLEM", p)
    for n in missing[:400]:
        print("  MISSING", n)
    return 0 if not missing and not problems else 1


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: meta.py <source commit sha>")
    sys.exit(main(sys.argv[1]))
