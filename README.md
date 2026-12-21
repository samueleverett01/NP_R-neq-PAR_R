# NP_R ≠ PAR_R: the permanent has no short real certificates


> [!IMPORTANT]
> The results in this repository grew out of a conversation between Samuel Everett and Claude Fable 5.2. The initial prompts were inspired by a separate discussion between Sam and Deven Mithal, the latter of whom suggested combining the latest VP-VNP results with some of Sam's private work in the area. This is a work in progress in both the development and dissemination of mathematical research with AI tools, and any feedback is appreciated. Claude Fable 5.2 found the proofs through the conversation with Sam, and then wrote the paper under his guidance.
> That conversation started from initial ideas in a separate, earlier conversation Sam had with ChatGPT Astra 6.2, which proved $\mathrm{BIP}_{\mathbb R}^{\times}\subsetneq\mathrm{PAR}_{\mathbb R}^{\times}$ (Boolean-message interactive proofs against parallel polynomial time, in the real model with multiplication). The conversation with Claude Fable 5.2 extended that starting point to the further separations listed below.
> The [Lean formalization](#lean-formalization) proves the main implications under explicit hypotheses. The manuscript gives a separate argument for simulating private coins that is assumed in Lean. The results have not been peer reviewed and should be read with that in mind.

## Results

In the Blum–Shub–Smale (BSS) model, the graph `{Y = per_m(X)}` of the real permanent lies in parallel polynomial time PAR_ℝ and outside each of

- NP_ℝ and coNP_ℝ,
- the second existential level Σ₂ of the real polynomial hierarchy,
- constant-round Arthur–Merlin proofs with real messages,
- interactive proofs with Boolean messages (BIP_ℝ),

and over the complex numbers outside NP_ℂ and coNP_ℂ. Each of these classes is therefore strictly contained in PAR_ℝ (respectively PAR_ℂ).

Both closed thresholds, $Y \le \mathrm{per}_m(X)$ and $Y \ge \mathrm{per}_m(X)$, also lie in PAR_ℝ and outside NP_ℝ, coNP_ℝ and Σ₂^ℝ. Negating one matrix row and the claimed value interchanges the thresholds. Their intersection is the graph.

The separations use the superpolynomial lower bound for the border complexity of the permanent (Theorem 2.3 in the paper, cited from the Anthropic manuscript "VP ≠ VNP over every field" and its Lean formalization). Two families of results are independent of that lower bound.

- the graph theorems: a polynomial of polynomial degree whose graph has short existential, universal or ∃∀ real certificates has small border complexity;
- AM_ℝ[O(1)] = NP_ℝ ⊊ AM_ℝ[poly].

## Layout

| File | Content |
| --- | --- |
| `main.tex` | Title, abstract, section includes |
| `macros.tex` | Notation |
| `refs.bib` | Bibliography |
| `sections/intro.tex` | Introduction and statements of the main theorems |
| `sections/prelim.tex` | Model, classes, border complexity, semialgebraic tools, cells |
| `sections/core.tex` | Derivatives of semialgebraic families, Newton iteration as a circuit, the local theorem |
| `sections/certificates.tex` | Existential certificates: graph theorem, thresholds, value functions |
| `sections/universal.tex` | Universal certificates and the complex field |
| `sections/second-level.tex` | An existential and a universal block |
| `sections/interaction.tex` | Boolean messages, public-coin simulation and the round bounds |
| `sections/open.tex` | Open problems |
| `sections/lean.tex` | Appendix A: the Lean formalization, with the correspondence between results and Lean theorems |
| `lean/` | The Lean 4 formalization (see `lean/README.md`) |

## Building

```bash
latexmk -pdf main.tex
```

## Lean formalization

The directory `lean/` contains a formalization of the paper in Lean 4, about 36 000 lines. This branch pins Lean v4.33.1 and Mathlib commit `0df444a`, the environment of the Prove2Me platform; `main` pins Lean and Mathlib v4.36.0. To check it:

```bash
cd lean
lake exe cache get
lake build
```

- Theorems A–F and the supporting results listed in Appendix A have Lean statements. §8 and the public-coin simulation in §7.2 are outside the formalization.
- For Theorems A–F, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. The theorem types separately record their mathematical hypotheses.
  - `SAFacts` covers facts (S2)–(S8) on semialgebraic sets.
  - `PermLowerBound` is Theorem 2.3, the border-complexity lower bound for the permanent.
  - `BurgisserThm` is Theorem 2.5, with circuit inputs and constants counted.
  - `EffectiveQE` and `CountingBound` give the elimination and counting bounds used in §§6–7.
  - `ClassFacts` supplies the cited class inclusions.
  - `hPublic` supplies AM_ℝ[poly] = IP_ℝ for the final equality and strict inclusion of Theorem E. The fixed-round equality `am_eq_np` uses only `CountingBound`.
- The quantitative permanent lower bounds rely on `PermLowerBound`. The Lean proofs include Baur–Strassen, Ryser’s formula and machine unrolling, and use Hoeffding’s inequality from Mathlib.
- [Appendix A](sections/lean.tex) and [the Lean README](lean/README.md) map the results to their Lean names. [Pinned.lean](lean/ClassSeparations/Pinned.lean) checks the types of the main class conclusions, the graph cases of Theorem F and selected quantitative statements.

## Status

The paper is mostly AI-written and has not been peer reviewed. The cited external theorems remain separate from the Lean proofs. §8 discusses subsequent preprint claims about higher levels of the polynomial hierarchy and private-coin round bounds. The paper does not use those claims.
