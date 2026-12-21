## Motivation

In the model of Blum, Shub and Smale, a machine computes with real numbers at unit cost per arithmetic operation and comparison ([Blum–Shub–Smale 1989](https://doi.org/10.1090/S0273-0979-1989-15750-9); [Blum–Cucker–Shub–Smale 1998](https://doi.org/10.1007/978-1-4612-0701-6)). The model has its own complexity classes, which form a chain

$$\mathrm{P}_{\mathbb R}\ \subseteq\ \mathrm{NP}_{\mathbb R}\ \subseteq\ \Sigma_2^{\mathbb R}\ \subseteq\ \mathrm{PH}_{\mathbb R}\ \subseteq\ \mathrm{PAR}_{\mathbb R}.$$

Here $\mathrm{PAR}_{\mathbb R}$, parallel polynomial time, is the real counterpart of polynomial space. Whether $\mathrm{NP}_{\mathbb R}=\mathrm{PAR}_{\mathbb R}$ is the real analogue of the classical question whether $\mathrm{NP}=\mathrm{PSPACE}$.

Bürgisser showed that if the graph $\{Y=f(X)\}$ of a real polynomial is decided by a computation tree of small depth, then $f$ has small border complexity, and deduced that a superpolynomial lower bound on the border complexity of the permanent implies $\mathrm{P}_{\mathbb R}\ne\mathrm{PAR}_{\mathbb R}$ ([Bürgisser 2004](https://doi.org/10.1007/s10208-002-0059-5)). Such a lower bound is stated in the manuscript [*VP ≠ VNP over every field*](https://github.com/anthropics/formal-math/tree/main/vp-vnp) (2026), which comes with its own Lean formalization. The paper formalized here extends Bürgisser's graph theorem from deterministic trees to verification with real certificates, existential, universal, or an existential block followed by a universal block, and to interactive proofs. With the lower bound it separates $\mathrm{NP}_{\mathbb R}$, $\mathrm{coNP}_{\mathbb R}$, $\Sigma_2^{\mathbb R}$ and the Boolean-message interactive class $\mathrm{BIP}_{\mathbb R}$ from $\mathrm{PAR}_{\mathbb R}$.

## Setting

A **tree** (`Tree`) takes an input $w\in\mathbb R^N$. A computation node applies $+$, $-$, $\times$ or $/$ to two operands, each an earlier value, an input coordinate or a real constant. A test node branches on $v\ge 0$ or on $v=0$. Leaves accept or reject, and a division by zero rejects. The **depth** is the largest number of nodes on a path. A machine that runs in time $T$ unrolls, for each input size, into a tree of depth $O(T)$.

A language is a subset of $\mathbb R^\infty=\bigsqcup_n\mathbb R^n$. It is in $\mathrm{NP}_{\mathbb R}$ (`NP_R`) if a polynomial-time machine accepts $(x,z)$ for some real vector $z$ of polynomial length exactly when $x$ is in the language; $\mathrm{coNP}_{\mathbb R}$ (`coNP_R`) consists of the complements. It is in $\Sigma_2^{\mathbb R}$ (`Sigma2_R`) if membership is $\exists z\,\forall u$ over a polynomial-time machine. $\mathrm{PAR}_{\mathbb R}$ (`PAR_R`) consists of the languages decided by uniform families of algebraic circuits with sign gates of polynomial depth. Over $\mathbb C$, machines test only $v=0$, and $\mathrm{NP}_{\mathbb C}$, $\mathrm{coNP}_{\mathbb C}$, $\mathrm{PAR}_{\mathbb C}$ are defined in the same way.

In an **interactive proof** a polynomial-time real verifier with discrete coins exchanges messages with an unbounded prover, accepting inputs in the language with probability at least $2/3$ for some prover and inputs outside it with probability at most $1/3$ for every prover. In $\mathrm{BIP}_{\mathbb R}$ (`BIP_R`) all messages are Boolean; in $\mathrm{IP}_{\mathbb R}$ (`IP_R`) they are real. $\mathrm{AM}_{\mathbb R}[c]$ (`AM_R c`) is the public-coin class with $c$ rounds and real replies.

A **circuit** over a commutative ring is a list of polynomials, each a variable, a constant, or the sum or product of two earlier entries; its size is the length of the list. A circuit over the field $\mathbb R((\varepsilon))$ of Laurent series **approximates** $f\in\mathbb R[X]$ if it computes $f+\varepsilon g$ with all coefficients of $g$ in $\mathbb R[[\varepsilon]]$. The **border complexity** of $f$ is the least size of such a circuit (`BorderLE f s` says it is at most $s$).

The test language is the graph of the **permanent** $\operatorname{per}_m(X)=\sum_{\sigma\in S_m}\prod_{i=1}^m X_{i\sigma(i)}$,

$$\mathrm{PERM}=\{(X,Y)\in\mathbb R^{m^2}\times\mathbb R:\ Y=\operatorname{per}_m(X),\ m\ge 1\},$$

together with the two thresholds $\{Y\le\operatorname{per}_m(X)\}$ and $\{Y\ge\operatorname{per}_m(X)\}$ (`permLang r` for $r\in\{=,\le,\ge\}$), and its complex analogue (`cpermLang`).

## Formalization targets

The paper has six main theorems. The class separations are

$$\textbf{A.}\quad \mathrm{PERM}\in\mathrm{PAR}_{\mathbb R}\setminus\mathrm{NP}_{\mathbb R},\ \text{also for both thresholds, and}\quad \mathrm{NP}_{\mathbb R}\subsetneq\mathrm{PAR}_{\mathbb R};$$

$$\textbf{B.}\quad \mathrm{PERM}\ \text{and both thresholds lie outside}\ \mathrm{coNP}_{\mathbb R}\ \text{and}\ \Sigma_2^{\mathbb R},\quad \mathrm{coNP}_{\mathbb R}\subsetneq\mathrm{PAR}_{\mathbb R},\quad \Sigma_2^{\mathbb R}\subsetneq\mathrm{PAR}_{\mathbb R};$$

$$\textbf{C.}\quad \text{the complex permanent graph lies in}\ \mathrm{PAR}_{\mathbb C}\setminus(\mathrm{NP}_{\mathbb C}\cup\mathrm{coNP}_{\mathbb C}),\quad \mathrm{NP}_{\mathbb C}\subsetneq\mathrm{PAR}_{\mathbb C},\quad \mathrm{coNP}_{\mathbb C}\subsetneq\mathrm{PAR}_{\mathbb C};$$

$$\textbf{D.}\quad \mathrm{PERM}\notin\mathrm{BIP}_{\mathbb R},\quad \mathrm{BIP}_{\mathbb R}\subsetneq\mathrm{PAR}_{\mathbb R};$$

$$\textbf{E.}\quad \mathrm{AM}_{\mathbb R}[c]=\mathrm{NP}_{\mathbb R}\ \text{for every constant}\ c\ge 1,\quad \mathrm{NP}_{\mathbb R}\subsetneq\mathrm{AM}_{\mathbb R}[\mathrm{poly}]=\mathrm{IP}_{\mathbb R},\quad \mathrm{PERM}\notin\mathrm{AM}_{\mathbb R}[O(1)].$$

They rest on a theorem about arbitrary polynomials that uses no lower bound.

**F.** Let $f\in\mathbb R[X_1,\dots,X_n]$ have degree at most $d\ge1$ and let $U\subseteq\mathbb R^n$ be open and nonempty. Suppose a tree of depth $t$ verifies $y=f(x)$ on $U\times\mathbb R$ in one of three ways: (i) it accepts $(x,y,z)$ for some $z$; (ii) it accepts $(x,y,z)$ for all $z$; (iii) there is $z\in\mathbb R^k$ such that it accepts $(x,y,z,u)$ for all $u\in\mathbb R^l$. Then

$$\text{the border complexity of } f \text{ is at most } C\,(t+d+n+1)^e \text{ in cases (i), (ii), and at most } C\,(t+k+l+d+n+1)^e \text{ in case (iii)},$$

with absolute constants $C$ and $e$.

The milestone list follows the numbered results of the paper: the local theorem (Theorem 3.5), the graph and threshold theorems (Theorems 4.2 and 4.4), the one-sided theorem (Theorem 5.1), the complex case (Theorem 5.3), the second-level theorem (Theorem 6.1), the boundary-test lemma and the Boolean-message bound (Lemma 7.2, Theorem 7.3), and the round bounds (Theorems 7.6 and 7.8), with the quantitative tree bounds $2^{\Omega((\log m)^{4/3})}$ as corollaries.

## Significance

*The result.* Theorem A says that the value of a real permanent has no short proof: no vector of polynomially many real numbers certifies $Y=\operatorname{per}_m(X)$ to a polynomial-time real verifier. Theorem B says the same for refutations and for one alternation of real quantifiers. Theorem D makes the inclusion $\mathrm{BIP}_{\mathbb R}\subseteq\mathrm{PAR}_{\mathbb R}$ of [Ivanov–de Rougemont 1999](https://doi.org/10.1007/s000370050003) strict in the model with multiplication. Theorem E shows that a bounded number of public-coin rounds with real replies gives no more than $\mathrm{NP}_{\mathbb R}$. Theorem F transfers any border-complexity lower bound for a polynomial of polynomial degree to lower bounds for certificate verification of its graph.

*The formalization.* Every statement in this mission has a machine-checked proof: the tree was migrated from a complete Lean 4 development of about 36 000 lines. The proofs are conditional on cited results that enter as explicit hypotheses (next section), and the paper itself has not been peer reviewed. Remaining work includes proving the hypotheses in Lean, in particular the semialgebraic facts and the counting and elimination bounds, and connecting `PermLowerBound` to a formal proof of the border lower bound.

## Difficulty

Bürgisser's argument follows the generic computation path and finds a tested polynomial that vanishes on the graph. With a certificate this fails: the tested polynomials involve the certificate, and none of them needs to vanish on the graph. The accepted set near a certificate is a common zero set that may be degenerate to arbitrary order, so Newton iteration does not apply directly, and convergence of values of an approximating family does not give convergence of Taylor coefficients. With a universal certificate, or with $\exists\forall$, the natural object is a value function of an optimization problem, which need not be differentiable or even continuous. For Boolean messages with private coins the verifier's paths depend on a prover strategy that cannot be assumed continuous in the input.

## Formalization scope

All declarations live in the namespace `ClassSep`. $\mathbb R^n$ is `ι → ℝ` for a finite type `ι`, with the sup norm. A tree's run returns `Option Bool`, with `none` for division by zero. Machines are real random-access machines, which simulate BSS machines with polynomial overhead, and circuit families are polynomial-time uniform in the sense fixed by `UniformNat`. Semialgebraic sets are defined as the sets definable by first-order formulas over $(\mathbb R,+,\times,<)$.

The theorems take the following cited results as hypotheses, each a `Prop`-valued definition stated in the mission's definition files:

- `SAFacts`: facts (S2)–(S8) on semialgebraic sets ([Bochnak–Coste–Roy 1998](https://doi.org/10.1007/978-3-662-03718-8); [van den Dries 1998](https://doi.org/10.1017/CBO9780511525919));
- `PermLowerBound`: the border complexity of $\operatorname{per}_m$ over $\mathbb R$ exceeds $2^{c(\log m)^{4/3}}$ for large $m$;
- `BurgisserThm`: Bürgisser's theorem on the border complexity of a polynomial whose graph equation has a multiple with a short program;
- `EffectiveQE` and `CountingBound`: effective quantifier elimination and the bound on the number of sign conditions ([Basu–Pollack–Roy 2006](https://doi.org/10.1007/3-540-33099-2));
- `ClassFacts`: the known inclusions $\mathrm{NP}_{\mathbb R},\mathrm{coNP}_{\mathbb R},\Sigma_2^{\mathbb R}\subseteq\mathrm{PAR}_{\mathbb R}$, their complex analogues, $\mathrm{BIP}_{\mathbb R}\subseteq\mathrm{PAR}_{\mathbb R}$ and $\mathrm{PAR}_{\mathbb R}\subsetneq\mathrm{IP}_{\mathbb R}$ ([Baartse–Meer 2016](https://doi.org/10.4230/LIPIcs.MFCS.2016.14));
- in Theorem E, the equality $\mathrm{AM}_{\mathbb R}[\mathrm{poly}]=\mathrm{IP}_{\mathbb R}$, for which the paper gives a separate argument that is not formalized.

A statement that assumed its own conclusion through one of these hypotheses would be empty; each hypothesis is a fixed statement from the literature, independent of the permanent except for `PermLowerBound`, and none mentions certificates for the permanent graph. The theorem of Baur and Strassen, Ryser's formula, the unrolling of machines into trees and the membership $\mathrm{PERM}\in\mathrm{PAR}_{\mathbb R}$ are proved, not assumed.

Reusable beyond this mission: computation trees and their cell decomposition, border complexity with a closure lemma, Newton iteration as a circuit, the Baur–Strassen theorem for straight-line programs, and the real machine model with its classes. Proofs of the hypotheses above, and a formal treatment of the public-coin simulation, are welcome.

## Selected references

- S. Everett, *$\mathrm{NP}_{\mathbb R}\neq\mathrm{PAR}_{\mathbb R}$, $\Sigma_2^{\mathbb R}\neq\mathrm{PAR}_{\mathbb R}$, and $\mathrm{BIP}_{\mathbb R}\neq\mathrm{PAR}_{\mathbb R}$*, manuscript with Lean formalization, 2026. https://github.com/samueleverett01/NP_R-neq-PAR_R
- L. Blum, M. Shub, S. Smale, *On a theory of computation and complexity over the real numbers*, Bull. Amer. Math. Soc. 21 (1989). https://doi.org/10.1090/S0273-0979-1989-15750-9
- L. Blum, F. Cucker, M. Shub, S. Smale, *Complexity and Real Computation*, Springer, 1998. https://doi.org/10.1007/978-1-4612-0701-6
- P. Bürgisser, *The complexity of factors of multivariate polynomials*, Found. Comput. Math. 4 (2004). https://doi.org/10.1007/s10208-002-0059-5
- Claude, *VP ≠ VNP over every field*, Anthropic, 2026, with Lean formalization. https://github.com/anthropics/formal-math/tree/main/vp-vnp
- W. Baur, V. Strassen, *The complexity of partial derivatives*, Theoret. Comput. Sci. 22 (1983). https://doi.org/10.1016/0304-3975(83)90110-X
- S. Ivanov, M. de Rougemont, *Interactive protocols over the reals*, Comput. Complexity 8 (1999). https://doi.org/10.1007/s000370050003
- M. Baartse, K. Meer, *Real interactive proofs for VPSPACE*, MFCS 2016. https://doi.org/10.4230/LIPIcs.MFCS.2016.14
- S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer, 2006. https://doi.org/10.1007/3-540-33099-2
- J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998. https://doi.org/10.1007/978-3-662-03718-8
- L. van den Dries, *Tame Topology and O-minimal Structures*, Cambridge Univ. Press, 1998. https://doi.org/10.1017/CBO9780511525919
