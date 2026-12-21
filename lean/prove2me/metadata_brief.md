# Metadata brief: Prove2Me upload of the ClassSep formalization

You write human-facing metadata for Lean 4 items that will be uploaded to the
Prove2Me platform. You write text only. Do not build Lean, do not make network
requests, do not start sub-agents, and do not create or edit any file other
than your one output file.

## Background

The paper "NP_R ≠ PAR_R, Σ₂^R ≠ PAR_R, and BIP_R ≠ PAR_R" (Samuel Everett)
works in the Blum–Shub–Smale model over the reals. It shows that the graph of
the real permanent lies in parallel polynomial time PAR_R and outside NP_R,
coNP_R, Σ₂^R, constant-round Arthur–Merlin proofs with real messages, and
Boolean-message interactive proofs. The Lean formalization (namespace
`ClassSep`) was split mechanically into

- definition bundles, one per source module (`Definitions/Def_*.lean`), and
- theorem nodes (`Theorems/Thm_*.lean`), each a single statement.

Paths:

- Paper: `/home/user/NP_R-neq-PAR_R/sections/*.tex`, macros in
  `/home/user/NP_R-neq-PAR_R/macros.tex`. Appendix A (`sections/lean.tex`) and
  `/home/user/NP_R-neq-PAR_R/lean/README.md` map paper items to Lean names.
- Original Lean sources: `/home/user/NP_R-neq-PAR_R/lean/ClassSeparations/`.
- Platform files: `/root/prove2me_workspace/Definitions/` and
  `/root/prove2me_workspace/Theorems/`. Each item's `platform_file` is
  relative to `/root/prove2me_workspace/`.
- Your batch: the JSON file named in your task. Each item's `source_file` is
  relative to `/home/user/NP_R-neq-PAR_R/`.

## What to read

1. Your batch file.
2. For each theorem item, its `platform_file` (the exact statement being
   uploaded) and enough of the source module to understand every definition
   the statement uses. Follow definitions into other modules when needed.
3. For each definition item, its `platform_file` in full.
4. The parts of the paper that the modules formalize. The Lean README table
   tells you which section. Read them so that your wording matches the paper's
   notation and so that you can say what each item is for.

## What to write, per theorem item

- `TITLE`: a short human title, at most 90 characters. Inline LaTeX in `$...$`
  is allowed. If the item has a `paper_item` label (for example `lemma_3_1`
  means Lemma 3.1, `thm_4_2` Theorem 4.2, `cor_4_7` Corollary 4.7, `prop_4_5`
  Proposition 4.5, `rem_4_3` Remark 4.3), work the paper number into the
  title, for example "Lemma 3.1: derivatives of semialgebraic families". Check
  the number against the README table; if the label and the table disagree,
  follow the table. For items without a paper label, describe the content.
- `TAGS`: two to four tags from this list, comma-separated:
  `complexity-theory`, `real-computation`, `algebraic-complexity`,
  `border-complexity`, `arithmetic-circuits`, `permanent`,
  `semialgebraic-geometry`, `real-analysis`, `polynomials`,
  `interactive-proofs`, `polynomial-hierarchy`, `machine-models`,
  `probability`, `combinatorics`, `logic`.
- `STATEMENT`: the natural-language statement, Markdown with KaTeX. Rules:
  - State exactly what the Lean theorem asserts: every hypothesis and the full
    conclusion, with the same quantifier structure and the same constants. Do
    not strengthen, weaken, or simplify. If the Lean statement takes a cited
    result as an explicit hypothesis (`SAFacts`, `PermLowerBound`,
    `BurgisserThm`, `EffectiveQE`, `CountingBound`, `ClassFacts`, `hPublic`),
    say so plainly: "Assume the facts (S2)–(S8) on semialgebraic sets
    (`SAFacts`). ..."
  - Write as in a paper or lecture note, not as a transcription of Lean
    syntax. Introduce every symbol before using it. Define in words each
    project-specific notion the statement uses (a short clause suffices), and
    give its Lean name in backticks once so a reader can find it.
  - Put the main formula or the main claim in display math `$$...$$`.
  - End with one short paragraph, starting "**Role.**", that says where the
    result is used: which paper item it is or supports, and what it feeds
    into.
  - Typical length: 80–250 words. Main theorems (`main_theorem: true`) may be
    longer and must spell out all hypotheses.
- KaTeX rules: use only standard commands (`\mathbb`, `\mathrm`,
  `\operatorname`, `\le`, `\exists`, ...). Do not use the paper's macros
  (`\NPR`, `\RR`, `\per`, ...); expand them (`\mathrm{NP}_{\mathbb R}`,
  `\mathbb R`, `\operatorname{per}`). No `\label`, `\ref`, `\cite`, `\begin{align}`
  (use `aligned` inside `$$`), no HTML. Write single backslashes; the file is
  plain text, not JSON.

## What to write, per definition item

- `TITLE`: at most 90 characters, naming the subject of the bundle, for example
  "Algebraic computation trees over $\mathbb R$ (Definition 2.1)".
- `TAGS`: as above.
- `STATEMENT`: describe what the bundle defines. Give each main definition a
  precise mathematical description (a list is fine), with its Lean name in
  backticks. Mention auxiliary definitions and the embedded basic lemmas in a
  sentence or two; do not list them all. If the bundle states a cited result as
  a hypothesis (a `def ... : Prop` or a structure of assumptions), say exactly
  what it assumes and which reference the paper cites for it. End with a
  "**Role.**" paragraph. Typical length: 100–350 words.

## Style

Clear, plain, direct prose in the manner of Strunk and White. No filler, no
figures of speech, no praise of the result. Say the thing.

## Output format

Write one plain-text file, the output path named in your task, with one block
per item, in the order of the batch file:

```
=== ITEM <name exactly as in the batch file>
TITLE: <one line>
TAGS: <tag>, <tag>, ...
STATEMENT:
<markdown, any number of lines>
```

No text before the first `=== ITEM` line. No line inside a statement may start
with `=== ITEM`. Every item in the batch must appear exactly once.

When you finish, check your file: every item present, every `$` balanced, no
paper macros left. Then reply with one line: the number of items written and
any item whose statement you were unsure how to render faithfully (name and
reason).
