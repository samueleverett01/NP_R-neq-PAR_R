import ClassSeparations.Main

/-!
# Pinned statements

These type checks cover the class conclusions of A–E, the graph cases of F and selected
supporting results. The check for Theorem 2.5 pins the type of an external hypothesis.
-/

noncomputable section

open MvPolynomial Set Filter Topology

namespace ClassSep.Pinned

open ClassSep

/-- Even the zero polynomial in no variables needs one gate. -/
example : ¬ BorderLE (0 : MvPolynomial Empty ℝ) 0 ∧ BorderLE (0 : MvPolynomial Empty ℝ) 1 := by
  constructor
  · rintro ⟨Γ, c, hΓ, P, hP, _⟩
    have : Γ = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hΓ)
    simp [this, Shape.Computes, Shape.values] at hP
  · refine ⟨[.const 0], fun _ => 0, le_rfl, 0, ?_, ?_⟩
    · simp [Shape.Computes, Shape.values, Gate.eval]
    · simp [IsApprox]

/-- Theorem 2.5 is a premise. Its cost must allow a gate even when ℓ = n = 0. -/
example (hB : BurgisserThm) :
    ∃ C : ℕ, ∀ {σ : Type} [Fintype σ] (d ℓ : ℕ) (f : MvPolynomial σ ℝ), 1 ≤ d →
      f.totalDegree ≤ d →
      (∃ G : MvPolynomial (Option σ) ℝ, G ≠ 0 ∧ HasSLP ((X none - rename some f) * G) ℓ) →
      BorderLE f (C * d ^ 3 * (ℓ + Fintype.card σ + 1)) :=
  hB

/-- Lemma 2.6. -/
example : ∀ {ι : Type} (T : Tree ι) (t : ℕ) (_ : T.depth ≤ t) (S : Set (Option Bool)),
    ∃ L : List (Cell ι), (∀ B ∈ L, B.Bounded t T.consts) ∧
      {w | T.run w ∈ S} = ⋃ B ∈ L, B.carrier :=
  fun T t hT S => cells T t hT S

/-- Theorem 4.2. -/
example (hS : SAFacts) :
    ∃ C : ℕ, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (d t k : ℕ) (f : MvPolynomial σ ℝ),
      1 ≤ d → f.totalDegree ≤ d →
      ∀ U : Set (σ → ℝ), IsOpen U → U.Nonempty →
      ∀ T : Tree (σ ⊕ Unit ⊕ Fin k), T.depth ≤ t →
      (∀ x ∈ U, ∀ y : ℝ, (∃ z, T.Accepts (inp3 x y z)) ↔ y = eval x f) →
      BorderLE f
        (C * ((d + 1) ^ 3 * t + (d + 1) ^ 2 * (min k (2 * t) + 2) ^ 2 + Fintype.card σ)) :=
  graph_theorem hS

/-- Theorem 5.1. -/
example (hS : SAFacts) :
    ∃ C : ℕ, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (d t k : ℕ) (f : MvPolynomial σ ℝ),
      1 ≤ d → f.totalDegree ≤ d →
      ∀ U : Set (σ → ℝ), IsOpen U → U.Nonempty →
      ∀ (T : Tree (σ ⊕ Unit ⊕ Fin k)) (M : Set (Option Bool)), T.depth ≤ t →
      (∀ x ∈ U, ∀ z, T.run (inp3 x (eval x f) z) ∉ M) →
      (∀ x ∈ U, ∃ ρ > 0, ∀ y, eval x f < y → y < eval x f + ρ →
        ∃ z, T.run (inp3 x y z) ∈ M) →
      BorderLE f (C * (d + 1) ^ 6 * ((t + 1) ^ 2 + Fintype.card σ)) :=
  onesided hS

/-- Theorem 6.1. -/
example (hS : SAFacts) (hQE : EffectiveQE) :
    ∃ C e : ℕ, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (d t k l : ℕ) (f : MvPolynomial σ ℝ),
      1 ≤ d → f.totalDegree ≤ d →
      ∀ U : Set (σ → ℝ), IsOpen U → U.Nonempty →
      ∀ T : Tree (σ ⊕ Unit ⊕ Fin k ⊕ Fin l), T.depth ≤ t →
      (∀ x ∈ U, ∀ y : ℝ, (∃ z, ∀ u, T.Accepts (inp4 x y z u)) ↔ y = eval x f) →
      BorderLE f (C * (t + k + l + d + Fintype.card σ + 1) ^ e) :=
  second_level hS hQE

/-- Corollary 4.7. -/
example (hS : SAFacts) (hLB : PermLowerBound) (r : PerRel)
    (hr : r = .eq ∨ r = .le ∨ r = .ge) (t k : ℕ → ℕ)
    (T : ∀ m, Tree ((Fin m × Fin m) ⊕ Unit ⊕ Fin (k m)))
    (hT : ∀ m, (T m).depth ≤ t m) (hdec : ∀ m, ExDecides (T m) (perLang r m)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (c * Real.logb 2 m ^ (4 / 3 : ℝ)) ≤ t m :=
  cor_np hS hLB r hr t k T hT hdec

/-- Theorem 7.3 (tree part). -/
example (hLB : PermLowerBound) (hB : BurgisserThm) (t : ℕ → ℕ)
    (V : ∀ m, VTree (Option (Fin m × Fin m))) (hV : ∀ m, (V m).depth ≤ t m)
    (hdec : ∀ m, (V m).DecidesOn {w | w none = eval (w ∘ some) (per m)} univ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (c * Real.logb 2 m ^ (4 / 3 : ℝ)) ≤ t m :=
  bip_lower hLB hB t V hV hdec

/-- Theorem 7.8. -/
example (hS : SAFacts) (hLB : PermLowerBound) (hC : CountingBound)
    (Pr : ∀ m, AMProtocol (Option (Fin m × Fin m))) (t : ℕ → ℕ) (B e : ℕ)
    (hpoly : ∀ m, (Pr m).ρ + (Pr m).μ + t m ≤ B * (m + 1) ^ e) (ht : ∀ m, (Pr m).V.depth ≤ t m)
    (hdec : ∀ m, (Pr m).Decides (perGraph m)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ m : ℕ in atTop, c' * Real.log (Real.log m) ≤ (Pr m).c :=
  am_rounds hS hLB hC Pr t B e hpoly ht hdec

/-- Theorem A. -/
example (hS : SAFacts) (hLB : PermLowerBound) (hF : ClassFacts) :
    (∀ r : PerRel, (r = .eq ∨ r = .le ∨ r = .ge) → permLang r ∈ PAR_R ∧ permLang r ∉ NP_R) ∧
      NP_R ⊂ PAR_R :=
  theorem_A hS hLB hF

/-- Theorem B. -/
example (hS : SAFacts) (hLB : PermLowerBound) (hQE : EffectiveQE) (hF : ClassFacts) :
    (∀ r : PerRel, (r = .eq ∨ r = .le ∨ r = .ge) →
      permLang r ∉ coNP_R ∧ permLang r ∉ Sigma2_R) ∧
    coNP_R ⊂ PAR_R ∧ Sigma2_R ⊂ PAR_R :=
  theorem_B hS hLB hQE hF

/-- Theorem C. -/
example (hS : SAFacts) (hLB : PermLowerBound) (hF : ClassFacts) :
    cpermLang ∈ PAR_C ∧ cpermLang ∉ NP_C ∧ cpermLang ∉ coNP_C ∧
      NP_C ⊂ PAR_C ∧ coNP_C ⊂ PAR_C :=
  theorem_C hS hLB hF

/-- Theorem D. -/
example (hLB : PermLowerBound) (hB : BurgisserThm) (hF : ClassFacts) :
    permLang .eq ∉ BIP_R ∧ BIP_R ⊂ PAR_R :=
  theorem_D hLB hB hF

/-- Theorem E. -/
example (hS : SAFacts) (hLB : PermLowerBound) (hC : CountingBound) (hF : ClassFacts)
    (hPublic : AM_R_poly = IP_R) :
    (∀ c, 1 ≤ c → AM_R c = NP_R) ∧ AM_R_const = NP_R ∧ NP_R ⊂ AM_R_poly ∧
      AM_R_poly = IP_R ∧ permLang .eq ∉ AM_R_const :=
  theorem_E hS hLB hC hF hPublic

/-- Theorem F (graph cases). -/
example (hS : SAFacts) (hQE : EffectiveQE) :
    ∃ C e : ℕ, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (d t k l : ℕ) (f : MvPolynomial σ ℝ),
      1 ≤ d → f.totalDegree ≤ d → ∀ U : Set (σ → ℝ), IsOpen U → U.Nonempty →
      (∀ T : Tree (σ ⊕ Unit ⊕ Fin k), T.depth ≤ t →
        (∀ x ∈ U, ∀ y : ℝ, (∃ z, T.Accepts (inp3 x y z)) ↔ y = eval x f) →
        BorderLE f (C * (t + d + Fintype.card σ + 1) ^ e)) ∧
      (∀ T : Tree (σ ⊕ Unit ⊕ Fin k), T.depth ≤ t →
        (∀ x ∈ U, ∀ y : ℝ, (∀ z, T.Accepts (inp3 x y z)) ↔ y = eval x f) →
        BorderLE f (C * (t + d + Fintype.card σ + 1) ^ e)) ∧
      (∀ T : Tree (σ ⊕ Unit ⊕ Fin k ⊕ Fin l), T.depth ≤ t →
        (∀ x ∈ U, ∀ y : ℝ, (∃ z, ∀ u, T.Accepts (inp4 x y z u)) ↔ y = eval x f) →
        BorderLE f (C * (t + k + l + d + Fintype.card σ + 1) ^ e)) :=
  theorem_F hS hQE

end ClassSep.Pinned
