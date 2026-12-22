# Brief: proof explanations for the ClassSep proofs on Prove2Me

You write short explanations of Lean 4 proofs that are already verified and
published. You write text only: do not build Lean, do not make network
requests, do not start sub-agents, and create exactly one file, your output file.

## Inputs

Your batch file (JSON) lists theorems. Each item has

- `name`, `title`, and `statement`: the published natural-language statement
  (Markdown + KaTeX). Use its notation.
- `solution_file`, relative to `/root/prove2me_workspace/`: the accepted proof.
  The file ends with `theorem solution … := by …`, which is the proof to
  explain. Declarations above it in the same file are supporting lemmas pasted
  from the source; read them as far as you need to follow the argument.
- `imported_theorems`: other published theorems the proof uses as lemmas, each
  with a `link`.

Definitions are in `/root/prove2me_workspace/Definitions/`. The paper is in
`/home/user/NP_R-neq-PAR_R/sections/*.tex`; consult it when it helps you name
the idea of a proof, but explain the Lean proof, which sometimes differs.

## What to write, per theorem

A crisp explanation of how the proof goes, for a mathematically trained reader
who has the statement in front of them. Short and clear is the requirement:

- **Length: 60–160 words** for most proofs; up to 250 for a proof longer than
  150 lines or one of `ClassSep.theorem_A` … `ClassSep.theorem_F`. A proof of a
  few lines gets two or three sentences.
- First sentence: what is shown, in one line. Do not restate the full
  statement or its hypotheses; the reader has them. Give the claim as a
  formula in display math `$$…$$` only when a short formula captures it.
- Then the idea: the one observation or technique that makes the proof work.
- Then the steps, in order, each saying what is established and why. Use a
  numbered list when there are three or more distinct steps; otherwise prose.
- When a step uses an imported theorem, cite it once as a Markdown link with
  the given target, e.g. `[the closure lemma](p2m:theorem/<id>)`; choose a
  short descriptive label. Say what the lemma provides. Imported theorems are
  proved results on the platform.
- Name which hypotheses are used where it matters (for example, where
  `SAFacts` or `PermLowerBound` enters).
- Be accurate. Describe only what the Lean proof does. If you cannot follow a
  step, describe it at the level you can verify (for example "a computation
  with `simp` and `ring` closes the remaining identity") and do not invent
  a reason.

Do not write: a tactic-by-tactic transcript, Lean syntax beyond an occasional
name in backticks, comments about yourself or the platform, or adjectives such
as "elegant" or "straightforward". Plain, direct prose in the manner of Strunk
and White.

KaTeX: `$…$` inline, `$$…$$` display, standard commands only (`\mathbb`,
`\mathrm`, `\operatorname`, …). Write set braces as `\lbrace … \rbrace`.
Separate paragraphs with a blank line. Write single backslashes; the file is
plain text, not JSON.

## Output format

One plain-text file, the output path named in your task, one block per item in
batch order:

```
=== ITEM <name exactly as in the batch file>
<markdown explanation>
```

No text before the first `=== ITEM` line. Every item exactly once. When done,
check: every item present, `$` balanced, links copied exactly. Reply with one
line: the number of items written and any proof you could not follow well
enough to explain with confidence (name and reason).
