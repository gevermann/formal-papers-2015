module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Aydemir and O. Sh. Mukhtarov,
   "$\alpha$-Parameterized Differential Transform Method", arXiv:1507.03803 (v1),
   https://arxiv.org/abs/1507.03803. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_03803.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Papers.arxiv_1507_03803.Operations

/-!
# Second-Order Constant-Coefficient Linear ODE Engine

Reusable one-dimensional constant-coefficient second-order linear differential equation theory
(`y'' + lam * y = 0`) across all real spectral parameters (`lam > 0`, `lam = 0`, `lam < 0`) for
Section 4 of K. Aydemir and O. Sh. Mukhtarov, *$\alpha$-Parameterized Differential Transform
Method* (`arXiv:1507.03803v1`, `Submision.tex`, lines 457–678).

## Main declarations

- **Two-step Helmholtz differential transform recurrence**:
  `Papers.arxiv_1507_03803.DiffTransform.IsHelmholtzRecurrence`,
  `Papers.arxiv_1507_03803.DiffTransform.isHelmholtzRecurrence_def`,
  `Papers.arxiv_1507_03803.DiffTransform.isHelmholtzRecurrence_iff_mul`,
  `Papers.arxiv_1507_03803.DiffTransform.IsHelmholtzRecurrence.even_term`,
  `Papers.arxiv_1507_03803.DiffTransform.IsHelmholtzRecurrence.odd_term`,
  `Papers.arxiv_1507_03803.DiffTransform.helmholtzSeq`,
  `Papers.arxiv_1507_03803.DiffTransform.helmholtzSeq_def`,
  `Papers.arxiv_1507_03803.DiffTransform.helmholtzSeq_zero`,
  `Papers.arxiv_1507_03803.DiffTransform.helmholtzSeq_one`,
  `Papers.arxiv_1507_03803.DiffTransform.helmholtzSeq_two_mul`,
  `Papers.arxiv_1507_03803.DiffTransform.helmholtzSeq_two_mul_add_one`,
  `Papers.arxiv_1507_03803.DiffTransform.isHelmholtzRecurrence_helmholtzSeq`,
  `Papers.arxiv_1507_03803.DiffTransform.eq_helmholtzSeq_of_isHelmholtzRecurrence`,
  `Papers.arxiv_1507_03803.DiffTransform.isHelmholtzRecurrence_alphaDTM_of_ode`.
- **Entire fundamental power series basis (`cosSeries`, `sinSeries`)**:
  `Papers.arxiv_1507_03803.DiffTransform.cosSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.cosSeries_def`,
  `Papers.arxiv_1507_03803.DiffTransform.sinSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.sinSeries_def`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_cosSeries_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.cosSeries_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_sinSeries_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.sinSeries_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.cosSeries_zero_left`,
  `Papers.arxiv_1507_03803.DiffTransform.sinSeries_zero_left`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_cosSeries_neg_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.cosSeries_neg_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_sinSeries_neg_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.sinSeries_neg_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.summable_cosSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.summable_sinSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.cosSeries_zero_right`,
  `Papers.arxiv_1507_03803.DiffTransform.sinSeries_zero_right`,
  `Papers.arxiv_1507_03803.DiffTransform.cosSeries_neg`,
  `Papers.arxiv_1507_03803.DiffTransform.sinSeries_neg`,
  `Papers.arxiv_1507_03803.DiffTransform.contDiff_cosSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.contDiff_sinSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.hasDerivAt_cosSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.deriv_cosSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.hasDerivAt_sinSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.deriv_sinSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.iteratedDeriv_two_cosSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.iteratedDeriv_two_sinSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.wronskian_cosSeries_sinSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.cosSeries_add`,
  `Papers.arxiv_1507_03803.DiffTransform.sinSeries_add`,
  `Papers.arxiv_1507_03803.DiffTransform.cosSeries_sub`,
  `Papers.arxiv_1507_03803.DiffTransform.sinSeries_sub`.
- **Inverse differential transform and termwise derivative series**:
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_helmholtz_powerSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.summable_helmholtz_powerSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.tsum_helmholtz_powerSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaInverseDTM_of_isHelmholtzRecurrence`,
  `Papers.arxiv_1507_03803.DiffTransform.hasDerivAt_alphaInverseDTM_of_isHelmholtzRecurrence`,
  `Papers.arxiv_1507_03803.DiffTransform.deriv_alphaInverseDTM_of_isHelmholtzRecurrence`,
  `Papers.arxiv_1507_03803.DiffTransform.deriv_alphaInverseDTM_eq_tsum_of_isHelmholtzRecurrence`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_helmholtz_derivSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.summable_helmholtz_derivSeries`,
  `Papers.arxiv_1507_03803.DiffTransform.tsum_helmholtz_derivSeries`.
- **General `C^2` solution theorems on `[a, b]` and `[0, 1]`**:
  `Papers.arxiv_1507_03803.DiffTransform.eq_cosSeries_add_sinSeries_of_ode`,
  `Papers.arxiv_1507_03803.DiffTransform.derivWithin_eq_of_ode`,
  `Papers.arxiv_1507_03803.DiffTransform.eq_cos_add_sin_of_ode_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.eq_affine_of_ode_zero`,
  `Papers.arxiv_1507_03803.DiffTransform.eq_cosh_add_sinh_of_ode_neg_sq`.

## Source correspondence

From `Submision.tex` (`arXiv:1507.03803v1`, Section 4, lines 457–678):
- Two-step differential transform recurrence (Eqs. (16), (25), (34)):
  `IsHelmholtzRecurrence`, `isHelmholtzRecurrence_iff_mul`, `IsHelmholtzRecurrence.even_term`,
  `IsHelmholtzRecurrence.odd_term`, `helmholtzSeq`, `isHelmholtzRecurrence_helmholtzSeq`,
  `eq_helmholtzSeq_of_isHelmholtzRecurrence`, `isHelmholtzRecurrence_alphaDTM_of_ode`.
- Inverse differential transform and formal derivative series (Eqs. (26)–(27)):
  `cosSeries`, `sinSeries`, `alphaInverseDTM_of_isHelmholtzRecurrence`,
  `hasDerivAt_alphaInverseDTM_of_isHelmholtzRecurrence`,
  `deriv_alphaInverseDTM_of_isHelmholtzRecurrence`,
  `deriv_alphaInverseDTM_eq_tsum_of_isHelmholtzRecurrence`, `tsum_helmholtz_derivSeries`.
- General solution of `y'' + lam * y = 0` across oscillatory, zero, and hyperbolic regimes
  (Eqs. (12), (21), (39)): `eq_cosSeries_add_sinSeries_of_ode`, `derivWithin_eq_of_ode`,
  `eq_cos_add_sin_of_ode_sq`, `eq_affine_of_ode_zero`, `eq_cosh_add_sinh_of_ode_neg_sq`.
-/

@[expose] public section

open scoped ContDiff Nat Topology

namespace Papers.arxiv_1507_03803.DiffTransform

section HelmholtzRecurrence

/-- Two-step differential transform recurrence
`D (k + 2) = -(lam * D k) / ((k + 1) * (k + 2))` associated with the linear differential equation
`y'' + lam * y = 0`. -/
def IsHelmholtzRecurrence (lam : ℝ) (D : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, D (k + 2) = -(lam * D k) / ((k + 1 : ℝ) * (k + 2 : ℝ))

/-- Unfolding lemma for `IsHelmholtzRecurrence`. -/
theorem isHelmholtzRecurrence_def (lam : ℝ) (D : ℕ → ℝ) :
    IsHelmholtzRecurrence lam D ↔
      ∀ k : ℕ, D (k + 2) = -(lam * D k) / ((k + 1 : ℝ) * (k + 2 : ℝ)) :=
  Iff.rfl

/-- Multiplicative polynomial-coefficient characterization of `IsHelmholtzRecurrence`. -/
theorem isHelmholtzRecurrence_iff_mul {lam : ℝ} {D : ℕ → ℝ} :
    IsHelmholtzRecurrence lam D ↔
      ∀ k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ)) * D (k + 2) + lam * D k = 0 := by
  rw [isHelmholtzRecurrence_def]
  refine forall_congr' fun k ↦ ?_
  have hne : ((k + 1 : ℝ) * (k + 2 : ℝ)) ≠ 0 := by positivity
  rw [eq_div_iff hne]
  constructor <;> intro h <;> linarith

/-- Closed form for even-index terms `D (2 * ℓ)` of a sequence satisfying
`IsHelmholtzRecurrence lam D`. -/
theorem IsHelmholtzRecurrence.even_term {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (ℓ : ℕ) :
    D (2 * ℓ) = D 0 * (-lam) ^ ℓ / (2 * ℓ)! := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hstep := hD (2 * ℓ)
    have hfact : ((2 * (ℓ + 1))! : ℝ) =
        ((2 * ℓ + 2 : ℝ) * ((2 * ℓ + 1 : ℝ) * (2 * ℓ)!)) := by
      have hnat : (2 * (ℓ + 1))! = (2 * ℓ + 2) * ((2 * ℓ + 1) * (2 * ℓ)!) := by
        change (2 * ℓ + 2)! = _
        rw [Nat.factorial_succ, Nat.factorial_succ]
      exact_mod_cast hnat
    change D (2 * ℓ + 2) = _
    rw [hstep, ih, pow_succ, hfact]
    have h1 : (2 * ℓ + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (2 * ℓ + 2 : ℝ) ≠ 0 := by positivity
    have h3 : ((2 * ℓ)! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

/-- Closed form for odd-index terms `D (2 * ℓ + 1)` of a sequence satisfying
`IsHelmholtzRecurrence lam D`. -/
theorem IsHelmholtzRecurrence.odd_term {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (ℓ : ℕ) :
    D (2 * ℓ + 1) = D 1 * (-lam) ^ ℓ / (2 * ℓ + 1)! := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hstep := hD (2 * ℓ + 1)
    have hfact : ((2 * (ℓ + 1) + 1)! : ℝ) =
        ((2 * ℓ + 3 : ℝ) * ((2 * ℓ + 2 : ℝ) * (2 * ℓ + 1)!)) := by
      have hnat : (2 * (ℓ + 1) + 1)! = (2 * ℓ + 3) * ((2 * ℓ + 2) * (2 * ℓ + 1)!) := by
        change (2 * ℓ + 3)! = _
        rw [Nat.factorial_succ, Nat.factorial_succ]
      exact_mod_cast hnat
    change D ((2 * ℓ + 1) + 2) = _
    rw [hstep, ih, pow_succ, hfact]
    have h1 : (((2 * ℓ + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (((2 * ℓ + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((2 * ℓ + 1)! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Canonical coefficient sequence solving `IsHelmholtzRecurrence lam` with initial values
`D 0 = A` and `D 1 = B`. -/
noncomputable def helmholtzSeq (lam A B : ℝ) (k : ℕ) : ℝ :=
  if Even k then A * (-lam) ^ (k / 2) / k ! else B * (-lam) ^ (k / 2) / k !

/-- Unfolding lemma for `helmholtzSeq`. -/
theorem helmholtzSeq_def (lam A B : ℝ) (k : ℕ) :
    helmholtzSeq lam A B k =
      if Even k then A * (-lam) ^ (k / 2) / k ! else B * (-lam) ^ (k / 2) / k ! :=
  rfl

/-- At `k = 0`, `helmholtzSeq lam A B 0` equals `A`. -/
@[simp, grind =]
theorem helmholtzSeq_zero (lam A B : ℝ) :
    helmholtzSeq lam A B 0 = A := by
  simp [helmholtzSeq]

/-- At `k = 1`, `helmholtzSeq lam A B 1` equals `B`. -/
@[simp, grind =]
theorem helmholtzSeq_one (lam A B : ℝ) :
    helmholtzSeq lam A B 1 = B := by
  simp [helmholtzSeq]

/-- Even-index evaluation of `helmholtzSeq`. -/
@[simp, grind =]
theorem helmholtzSeq_two_mul (lam A B : ℝ) (ℓ : ℕ) :
    helmholtzSeq lam A B (2 * ℓ) = A * (-lam) ^ ℓ / (2 * ℓ)! := by
  simp [helmholtzSeq]

/-- Odd-index evaluation of `helmholtzSeq`. -/
@[simp, grind =]
theorem helmholtzSeq_two_mul_add_one (lam A B : ℝ) (ℓ : ℕ) :
    helmholtzSeq lam A B (2 * ℓ + 1) = B * (-lam) ^ ℓ / (2 * ℓ + 1)! := by
  have hodd : ¬Even (2 * ℓ + 1) := Nat.not_even_two_mul_add_one ℓ
  have hdiv : (2 * ℓ + 1) / 2 = ℓ := by omega
  simp [helmholtzSeq, hodd, hdiv]

/-- The canonical sequence `helmholtzSeq lam A B` satisfies `IsHelmholtzRecurrence lam`. -/
theorem isHelmholtzRecurrence_helmholtzSeq (lam A B : ℝ) :
    IsHelmholtzRecurrence lam (helmholtzSeq lam A B) := by
  intro k
  rcases k.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · have hidx : 2 * ℓ + 2 = 2 * (ℓ + 1) := by ring
    have hfact : ((2 * (ℓ + 1))! : ℝ) =
        ((2 * ℓ + 2 : ℝ) * ((2 * ℓ + 1 : ℝ) * (2 * ℓ)!)) := by
      have hnat : (2 * (ℓ + 1))! = (2 * ℓ + 2) * ((2 * ℓ + 1) * (2 * ℓ)!) := by
        change (2 * ℓ + 2)! = _
        rw [Nat.factorial_succ, Nat.factorial_succ]
      exact_mod_cast hnat
    rw [hidx, helmholtzSeq_two_mul, helmholtzSeq_two_mul, pow_succ, hfact]
    have h1 : (2 * ℓ + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (2 * ℓ + 2 : ℝ) ≠ 0 := by positivity
    have h3 : ((2 * ℓ)! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  · have hidx : (2 * ℓ + 1) + 2 = 2 * (ℓ + 1) + 1 := by ring
    have hfact : ((2 * (ℓ + 1) + 1)! : ℝ) =
        ((2 * ℓ + 3 : ℝ) * ((2 * ℓ + 2 : ℝ) * (2 * ℓ + 1)!)) := by
      have hnat : (2 * (ℓ + 1) + 1)! = (2 * ℓ + 3) * ((2 * ℓ + 2) * (2 * ℓ + 1)!) := by
        change (2 * ℓ + 3)! = _
        rw [Nat.factorial_succ, Nat.factorial_succ]
      exact_mod_cast hnat
    rw [hidx, helmholtzSeq_two_mul_add_one, helmholtzSeq_two_mul_add_one, pow_succ, hfact]
    have h1 : (((2 * ℓ + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (((2 * ℓ + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((2 * ℓ + 1)! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Uniqueness of solutions to `IsHelmholtzRecurrence`: every sequence satisfying the two-step
recurrence agrees with `helmholtzSeq lam (D 0) (D 1)`. -/
theorem eq_helmholtzSeq_of_isHelmholtzRecurrence {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) :
    D = helmholtzSeq lam (D 0) (D 1) := by
  ext k
  rcases k.even_or_odd' with ⟨ℓ, rfl | rfl⟩
  · rw [hD.even_term, helmholtzSeq_two_mul]
  · rw [hD.odd_term, helmholtzSeq_two_mul_add_one]

/-- Applying the `α`-parameterized differential transform to any solution of
`y'' + lam * y = 0` on `[a, b]` (`a ≤ b`) produces a sequence satisfying
`IsHelmholtzRecurrence lam`. -/
theorem isHelmholtzRecurrence_alphaDTM_of_ode {a b lam α : ℝ} {y : ℝ → ℝ}
    (hab : a ≤ b)
    (hode : ∀ x ∈ Set.Icc a b, iteratedDerivWithin 2 y (Set.Icc a b) x + lam * y x = 0) :
    IsHelmholtzRecurrence lam (alphaDTM y a b α) := by
  rw [isHelmholtzRecurrence_iff_mul]
  intro k
  have heq : Set.EqOn (iteratedDerivWithin 2 y (Set.Icc a b)) (fun x ↦ (-lam) * y x)
      (Set.Icc a b) := fun x hx ↦ by
    linarith [hode x hx]
  have hdtm := alphaDTM_congr (α := α) (k := k) hab heq
  rw [alphaDTM_iteratedDerivWithin_ascFactorial, alphaDTM_const_mul] at hdtm
  have hasc : ((k + 1).ascFactorial 2 : ℝ) = ((k + 1 : ℝ) * (k + 2 : ℝ)) := by
    have hnat : (k + 1).ascFactorial 2 = (k + 1) * (k + 2) := by
      simp [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
      ring
    exact_mod_cast hnat
  rw [hasc] at hdtm
  linarith

end HelmholtzRecurrence

section FundamentalBasis

/-- Even entire power series solution `∑' ℓ : ℕ, (-lam) ^ ℓ / (2 * ℓ)! * z ^ (2 * ℓ)` of
`y'' + lam * y = 0` with initial values `y 0 = 1` and `deriv y 0 = 0`. -/
noncomputable def cosSeries (lam z : ℝ) : ℝ :=
  ∑' ℓ : ℕ, (-lam) ^ ℓ / (2 * ℓ)! * z ^ (2 * ℓ)

/-- Unfolding lemma for `cosSeries`. -/
theorem cosSeries_def (lam z : ℝ) :
    cosSeries lam z = ∑' ℓ : ℕ, (-lam) ^ ℓ / (2 * ℓ)! * z ^ (2 * ℓ) :=
  rfl

/-- Odd entire power series solution
`∑' ℓ : ℕ, (-lam) ^ ℓ / (2 * ℓ + 1)! * z ^ (2 * ℓ + 1)` of `y'' + lam * y = 0` with initial
values `y 0 = 0` and `deriv y 0 = 1`. -/
noncomputable def sinSeries (lam z : ℝ) : ℝ :=
  ∑' ℓ : ℕ, (-lam) ^ ℓ / (2 * ℓ + 1)! * z ^ (2 * ℓ + 1)

/-- Unfolding lemma for `sinSeries`. -/
theorem sinSeries_def (lam z : ℝ) :
    sinSeries lam z = ∑' ℓ : ℕ, (-lam) ^ ℓ / (2 * ℓ + 1)! * z ^ (2 * ℓ + 1) :=
  rfl

/-- Power series sum of `cosSeries (μ ^ 2) z` equals `Real.cos (μ * z)`. -/
theorem hasSum_cosSeries_sq (μ z : ℝ) :
    HasSum (fun ℓ : ℕ ↦ (-(μ ^ 2)) ^ ℓ / (2 * ℓ)! * z ^ (2 * ℓ)) (Real.cos (μ * z)) := by
  refine (Real.hasSum_cos (μ * z)).congr_fun fun ℓ ↦ ?_
  rw [neg_eq_neg_one_mul (μ ^ 2), mul_pow, ← pow_mul, mul_pow]
  ring

/-- Closed-form evaluation of `cosSeries` in the oscillatory regime `lam = μ ^ 2`. -/
theorem cosSeries_sq (μ z : ℝ) :
    cosSeries (μ ^ 2) z = Real.cos (μ * z) :=
  (hasSum_cosSeries_sq μ z).tsum_eq

/-- Power series sum of `sinSeries (μ ^ 2) z` equals `Real.sin (μ * z) / μ` when `μ ≠ 0`. -/
theorem hasSum_sinSeries_sq {μ : ℝ} (hμ : μ ≠ 0) (z : ℝ) :
    HasSum (fun ℓ : ℕ ↦ (-(μ ^ 2)) ^ ℓ / (2 * ℓ + 1)! * z ^ (2 * ℓ + 1))
      (Real.sin (μ * z) / μ) := by
  refine ((Real.hasSum_sin (μ * z)).div_const μ).congr_fun fun ℓ ↦ ?_
  symm
  rw [div_eq_iff hμ, neg_eq_neg_one_mul (μ ^ 2), mul_pow (-1) (μ ^ 2), ← pow_mul,
    mul_pow μ z, pow_succ μ (2 * ℓ)]
  ring

/-- Closed-form evaluation of `sinSeries` in the oscillatory regime `lam = μ ^ 2` (`μ ≠ 0`). -/
theorem sinSeries_sq {μ : ℝ} (hμ : μ ≠ 0) (z : ℝ) :
    sinSeries (μ ^ 2) z = Real.sin (μ * z) / μ :=
  (hasSum_sinSeries_sq hμ z).tsum_eq

private theorem hasSum_cosSeries_zero_left (z : ℝ) :
    HasSum (fun ℓ : ℕ ↦ (-0 : ℝ) ^ ℓ / (2 * ℓ)! * z ^ (2 * ℓ)) 1 := by
  have h := hasSum_single (f := fun ℓ : ℕ ↦ (-0 : ℝ) ^ ℓ / (2 * ℓ)! * z ^ (2 * ℓ)) 0
    fun ℓ hℓ ↦ by simp [zero_pow hℓ]
  simpa using h

/-- At `lam = 0`, `cosSeries 0 z` is identically `1`. -/
@[simp, grind =]
theorem cosSeries_zero_left (z : ℝ) :
    cosSeries 0 z = 1 := by
  simpa [cosSeries_def] using (hasSum_cosSeries_zero_left z).tsum_eq

private theorem hasSum_sinSeries_zero_left (z : ℝ) :
    HasSum (fun ℓ : ℕ ↦ (-0 : ℝ) ^ ℓ / (2 * ℓ + 1)! * z ^ (2 * ℓ + 1)) z := by
  have h := hasSum_single (f := fun ℓ : ℕ ↦ (-0 : ℝ) ^ ℓ / (2 * ℓ + 1)! * z ^ (2 * ℓ + 1)) 0
    fun ℓ hℓ ↦ by simp [zero_pow hℓ]
  simpa using h

/-- At `lam = 0`, `sinSeries 0 z` equals `z`. -/
@[simp, grind =]
theorem sinSeries_zero_left (z : ℝ) :
    sinSeries 0 z = z :=
  (hasSum_sinSeries_zero_left z).tsum_eq

/-- Power series sum of `cosSeries (-(κ ^ 2)) z` equals `Real.cosh (κ * z)`. -/
theorem hasSum_cosSeries_neg_sq (κ z : ℝ) :
    HasSum (fun ℓ : ℕ ↦ (- -(κ ^ 2)) ^ ℓ / (2 * ℓ)! * z ^ (2 * ℓ)) (Real.cosh (κ * z)) := by
  refine (Real.hasSum_cosh (κ * z)).congr_fun fun ℓ ↦ ?_
  rw [neg_neg, ← pow_mul, mul_pow]
  ring

/-- Closed-form evaluation of `cosSeries` in the hyperbolic regime `lam = -(κ ^ 2)`. -/
theorem cosSeries_neg_sq (κ z : ℝ) :
    cosSeries (-(κ ^ 2)) z = Real.cosh (κ * z) :=
  (hasSum_cosSeries_neg_sq κ z).tsum_eq

/-- Power series sum of `sinSeries (-(κ ^ 2)) z` equals `Real.sinh (κ * z) / κ` when `κ ≠ 0`. -/
theorem hasSum_sinSeries_neg_sq {κ : ℝ} (hκ : κ ≠ 0) (z : ℝ) :
    HasSum (fun ℓ : ℕ ↦ (- -(κ ^ 2)) ^ ℓ / (2 * ℓ + 1)! * z ^ (2 * ℓ + 1))
      (Real.sinh (κ * z) / κ) := by
  refine ((Real.hasSum_sinh (κ * z)).div_const κ).congr_fun fun ℓ ↦ ?_
  rw [neg_neg, ← pow_mul, mul_pow, pow_succ]
  field_simp [hκ]
  ring

/-- Closed-form evaluation of `sinSeries` in the hyperbolic regime `lam = -(κ ^ 2)` (`κ ≠ 0`). -/
theorem sinSeries_neg_sq {κ : ℝ} (hκ : κ ≠ 0) (z : ℝ) :
    sinSeries (-(κ ^ 2)) z = Real.sinh (κ * z) / κ :=
  (hasSum_sinSeries_neg_sq hκ z).tsum_eq

private theorem spectral_trichotomy (lam : ℝ) :
    lam = 0 ∨ (∃ μ : ℝ, μ ≠ 0 ∧ lam = μ ^ 2) ∨ (∃ κ : ℝ, κ ≠ 0 ∧ lam = -(κ ^ 2)) := by
  rcases lt_trichotomy lam 0 with hlt | rfl | hgt
  · right
    right
    refine ⟨Real.sqrt (-lam), Real.sqrt_ne_zero'.mpr (neg_pos.mpr hlt), ?_⟩
    rw [Real.sq_sqrt (neg_nonneg.mpr hlt.le), neg_neg]
  · exact Or.inl rfl
  · right
    left
    exact ⟨Real.sqrt lam, Real.sqrt_ne_zero'.mpr hgt, (Real.sq_sqrt hgt.le).symm⟩

/-- The defining series of `cosSeries lam z` is summable for all `lam z : ℝ`. -/
theorem summable_cosSeries (lam z : ℝ) :
    Summable (fun ℓ : ℕ ↦ (-lam) ^ ℓ / (2 * ℓ)! * z ^ (2 * ℓ)) := by
  rcases spectral_trichotomy lam with rfl | ⟨μ, _, rfl⟩ | ⟨κ, _, rfl⟩
  · exact (hasSum_cosSeries_zero_left z).summable
  · exact (hasSum_cosSeries_sq μ z).summable
  · exact (hasSum_cosSeries_neg_sq κ z).summable

/-- The defining series of `sinSeries lam z` is summable for all `lam z : ℝ`. -/
theorem summable_sinSeries (lam z : ℝ) :
    Summable (fun ℓ : ℕ ↦ (-lam) ^ ℓ / (2 * ℓ + 1)! * z ^ (2 * ℓ + 1)) := by
  rcases spectral_trichotomy lam with rfl | ⟨μ, hμ, rfl⟩ | ⟨κ, hκ, rfl⟩
  · exact (hasSum_sinSeries_zero_left z).summable
  · exact (hasSum_sinSeries_sq hμ z).summable
  · exact (hasSum_sinSeries_neg_sq hκ z).summable

/-- At `z = 0`, `cosSeries lam 0` equals `1`. -/
@[simp, grind =]
theorem cosSeries_zero_right (lam : ℝ) :
    cosSeries lam 0 = 1 := by
  rw [cosSeries_def, tsum_eq_single 0]
  · simp
  · intro ℓ hℓ
    have h2 : 2 * ℓ ≠ 0 := mul_ne_zero two_ne_zero hℓ
    simp [zero_pow h2]

/-- At `z = 0`, `sinSeries lam 0` equals `0`. -/
@[simp, grind =]
theorem sinSeries_zero_right (lam : ℝ) :
    sinSeries lam 0 = 0 := by
  simp [sinSeries_def]

/-- `cosSeries lam` is an even function of `z`. -/
@[simp]
theorem cosSeries_neg (lam z : ℝ) :
    cosSeries lam (-z) = cosSeries lam z := by
  simp only [cosSeries_def]
  congr 1
  ext ℓ
  rw [pow_mul, pow_mul, neg_sq]

/-- `sinSeries lam` is an odd function of `z`. -/
@[simp]
theorem sinSeries_neg (lam z : ℝ) :
    sinSeries lam (-z) = -sinSeries lam z := by
  rw [sinSeries_def, sinSeries_def, ← tsum_neg]
  congr 1
  ext ℓ
  rw [pow_succ (-z), pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ, mul_neg]

/-- `cosSeries lam` is `C^∞` on `ℝ` for every real spectral parameter `lam`. -/
theorem contDiff_cosSeries (lam : ℝ) :
    ContDiff ℝ ∞ (cosSeries lam) := by
  rcases spectral_trichotomy lam with rfl | ⟨μ, _, rfl⟩ | ⟨κ, _, rfl⟩
  · rw [funext cosSeries_zero_left]
    exact contDiff_const
  · rw [funext (cosSeries_sq μ)]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · rw [funext (cosSeries_neg_sq κ)]
    exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

/-- `sinSeries lam` is `C^∞` on `ℝ` for every real spectral parameter `lam`. -/
theorem contDiff_sinSeries (lam : ℝ) :
    ContDiff ℝ ∞ (sinSeries lam) := by
  rcases spectral_trichotomy lam with rfl | ⟨μ, hμ, rfl⟩ | ⟨κ, hκ, rfl⟩
  · rw [funext sinSeries_zero_left]
    exact contDiff_id
  · rw [funext (sinSeries_sq hμ)]
    exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const μ
  · rw [funext (sinSeries_neg_sq hκ)]
    exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const κ

/-- Pointwise derivative `HasDerivAt (cosSeries lam) (-lam * sinSeries lam z) z`. -/
theorem hasDerivAt_cosSeries (lam z : ℝ) :
    HasDerivAt (cosSeries lam) (-lam * sinSeries lam z) z := by
  rcases spectral_trichotomy lam with rfl | ⟨μ, hμ, rfl⟩ | ⟨κ, hκ, rfl⟩
  · rw [funext cosSeries_zero_left, neg_zero, zero_mul]
    exact hasDerivAt_const z 1
  · rw [funext (cosSeries_sq μ), sinSeries_sq hμ]
    have hd := (Real.hasDerivAt_cos (μ * z)).comp z ((hasDerivAt_id z).const_mul μ)
    refine hd.congr_deriv ?_
    field_simp [hμ]
  · rw [funext (cosSeries_neg_sq κ), sinSeries_neg_sq hκ]
    have hd := (Real.hasDerivAt_cosh (κ * z)).comp z ((hasDerivAt_id z).const_mul κ)
    refine hd.congr_deriv ?_
    field_simp [hκ]

/-- First derivative of `cosSeries lam` at `z`. -/
theorem deriv_cosSeries (lam z : ℝ) :
    deriv (cosSeries lam) z = -lam * sinSeries lam z :=
  (hasDerivAt_cosSeries lam z).deriv

/-- Pointwise derivative `HasDerivAt (sinSeries lam) (cosSeries lam z) z`. -/
theorem hasDerivAt_sinSeries (lam z : ℝ) :
    HasDerivAt (sinSeries lam) (cosSeries lam z) z := by
  rcases spectral_trichotomy lam with rfl | ⟨μ, hμ, rfl⟩ | ⟨κ, hκ, rfl⟩
  · rw [funext sinSeries_zero_left, cosSeries_zero_left]
    exact hasDerivAt_id z
  · rw [funext (sinSeries_sq hμ), cosSeries_sq]
    have hd := ((Real.hasDerivAt_sin (μ * z)).comp z ((hasDerivAt_id z).const_mul μ)).div_const μ
    refine hd.congr_deriv ?_
    field_simp [hμ]
  · rw [funext (sinSeries_neg_sq hκ), cosSeries_neg_sq]
    have hd := ((Real.hasDerivAt_sinh (κ * z)).comp z ((hasDerivAt_id z).const_mul κ)).div_const κ
    refine hd.congr_deriv ?_
    field_simp [hκ]

/-- First derivative of `sinSeries lam` at `z`. -/
theorem deriv_sinSeries (lam z : ℝ) :
    deriv (sinSeries lam) z = cosSeries lam z :=
  (hasDerivAt_sinSeries lam z).deriv

/-- `cosSeries lam` solves the differential equation `y'' + lam * y = 0` on `ℝ`. -/
theorem iteratedDeriv_two_cosSeries (lam z : ℝ) :
    iteratedDeriv 2 (cosSeries lam) z + lam * cosSeries lam z = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    funext (deriv_cosSeries lam),
    deriv_const_mul (-lam) (hasDerivAt_sinSeries lam z).differentiableAt, deriv_sinSeries]
  ring

/-- `sinSeries lam` solves the differential equation `y'' + lam * y = 0` on `ℝ`. -/
theorem iteratedDeriv_two_sinSeries (lam z : ℝ) :
    iteratedDeriv 2 (sinSeries lam) z + lam * sinSeries lam z = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    funext (deriv_sinSeries lam), deriv_cosSeries]
  ring

/-- Fundamental Wronskian identity `cosSeries lam z ^ 2 + lam * sinSeries lam z ^ 2 = 1` valid for
all real `lam` and `z`. -/
theorem wronskian_cosSeries_sinSeries (lam z : ℝ) :
    cosSeries lam z ^ 2 + lam * sinSeries lam z ^ 2 = 1 := by
  rcases spectral_trichotomy lam with rfl | ⟨μ, hμ, rfl⟩ | ⟨κ, hκ, rfl⟩
  · simp
  · rw [cosSeries_sq, sinSeries_sq hμ]
    have hsq : μ ^ 2 * (Real.sin (μ * z) / μ) ^ 2 = Real.sin (μ * z) ^ 2 := by
      field_simp [hμ]
    rw [hsq]
    exact Real.cos_sq_add_sin_sq (μ * z)
  · rw [cosSeries_neg_sq, sinSeries_neg_sq hκ]
    have hsq : -(κ ^ 2) * (Real.sinh (κ * z) / κ) ^ 2 = -(Real.sinh (κ * z) ^ 2) := by
      field_simp [hκ]
    rw [hsq, ← sub_eq_add_neg]
    exact Real.cosh_sq_sub_sinh_sq (κ * z)

/-- Addition formula for `cosSeries lam` across all real spectral parameters `lam`. -/
theorem cosSeries_add (lam z w : ℝ) :
    cosSeries lam (z + w) =
      cosSeries lam z * cosSeries lam w - lam * sinSeries lam z * sinSeries lam w := by
  rcases spectral_trichotomy lam with rfl | ⟨μ, hμ, rfl⟩ | ⟨κ, hκ, rfl⟩
  · simp
  · rw [cosSeries_sq, cosSeries_sq, cosSeries_sq, sinSeries_sq hμ, sinSeries_sq hμ,
      mul_add, Real.cos_add]
    field_simp [hμ]
  · rw [cosSeries_neg_sq, cosSeries_neg_sq, cosSeries_neg_sq, sinSeries_neg_sq hκ,
      sinSeries_neg_sq hκ, mul_add, Real.cosh_add]
    field_simp [hκ]
    ring

/-- Addition formula for `sinSeries lam` across all real spectral parameters `lam`. -/
theorem sinSeries_add (lam z w : ℝ) :
    sinSeries lam (z + w) =
      sinSeries lam z * cosSeries lam w + cosSeries lam z * sinSeries lam w := by
  rcases spectral_trichotomy lam with rfl | ⟨μ, hμ, rfl⟩ | ⟨κ, hκ, rfl⟩
  · simp
  · rw [sinSeries_sq hμ, sinSeries_sq hμ, sinSeries_sq hμ, cosSeries_sq, cosSeries_sq,
      mul_add, Real.sin_add]
    ring
  · rw [sinSeries_neg_sq hκ, sinSeries_neg_sq hκ, sinSeries_neg_sq hκ, cosSeries_neg_sq,
      cosSeries_neg_sq, mul_add, Real.sinh_add]
    ring

/-- Subtraction formula for `cosSeries lam` across all real spectral parameters `lam`. -/
theorem cosSeries_sub (lam z w : ℝ) :
    cosSeries lam (z - w) =
      cosSeries lam z * cosSeries lam w + lam * sinSeries lam z * sinSeries lam w := by
  rw [sub_eq_add_neg, cosSeries_add, cosSeries_neg, sinSeries_neg]
  ring

/-- Subtraction formula for `sinSeries lam` across all real spectral parameters `lam`. -/
theorem sinSeries_sub (lam z w : ℝ) :
    sinSeries lam (z - w) =
      sinSeries lam z * cosSeries lam w - cosSeries lam z * sinSeries lam w := by
  rw [sub_eq_add_neg, sinSeries_add, cosSeries_neg, sinSeries_neg]
  ring

end FundamentalBasis

section HelmholtzSeries

/-- Every sequence `D` satisfying `IsHelmholtzRecurrence lam D` generates a globally convergent
power series with sum `D 0 * cosSeries lam z + D 1 * sinSeries lam z`. -/
theorem hasSum_helmholtz_powerSeries {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (z : ℝ) :
    HasSum (fun k ↦ D k * z ^ k) (D 0 * cosSeries lam z + D 1 * sinSeries lam z) := by
  have heven : HasSum (fun ℓ ↦ D (2 * ℓ) * z ^ (2 * ℓ)) (D 0 * cosSeries lam z) := by
    rw [cosSeries_def]
    refine ((summable_cosSeries lam z).hasSum.mul_left (D 0)).congr_fun fun ℓ ↦ ?_
    rw [hD.even_term ℓ]
    ring
  have hodd : HasSum (fun ℓ ↦ D (2 * ℓ + 1) * z ^ (2 * ℓ + 1)) (D 1 * sinSeries lam z) := by
    rw [sinSeries_def]
    refine ((summable_sinSeries lam z).hasSum.mul_left (D 1)).congr_fun fun ℓ ↦ ?_
    rw [hD.odd_term ℓ]
    ring
  exact HasSum.even_add_odd heven hodd

/-- Summability of the power series `∑ k, D k * z ^ k` for any sequence satisfying
`IsHelmholtzRecurrence lam D`. -/
theorem summable_helmholtz_powerSeries {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (z : ℝ) :
    Summable (fun k ↦ D k * z ^ k) :=
  (hasSum_helmholtz_powerSeries hD z).summable

/-- Evaluation of `∑' k, D k * z ^ k` in terms of `cosSeries` and `sinSeries` for any sequence
satisfying `IsHelmholtzRecurrence lam D`. -/
theorem tsum_helmholtz_powerSeries {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (z : ℝ) :
    (∑' k : ℕ, D k * z ^ k) = D 0 * cosSeries lam z + D 1 * sinSeries lam z :=
  (hasSum_helmholtz_powerSeries hD z).tsum_eq

/-- Closed-form decomposition of `alphaInverseDTM D a b α x` into the shifted basis
`cosSeries lam (x - alphaCenter a b α)` and `sinSeries lam (x - alphaCenter a b α)` whenever `D`
satisfies `IsHelmholtzRecurrence lam D`. -/
theorem alphaInverseDTM_of_isHelmholtzRecurrence {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (a b α x : ℝ) :
    alphaInverseDTM D a b α x =
      D 0 * cosSeries lam (x - alphaCenter a b α) +
        D 1 * sinSeries lam (x - alphaCenter a b α) := by
  rw [alphaInverseDTM_def]
  exact tsum_helmholtz_powerSeries hD (x - alphaCenter a b α)

/-- Global convergence and closed-form sum of the termwise derivative series
`∑ k, k * D k * z ^ (k - 1)` for any sequence satisfying `IsHelmholtzRecurrence lam D`. -/
theorem hasSum_helmholtz_derivSeries {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (z : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * D k * z ^ (k - 1))
      (-lam * D 0 * sinSeries lam z + D 1 * cosSeries lam z) := by
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) * D k * z ^ (k - 1)
  have heven_shift : HasSum (fun ℓ ↦ g (2 * (ℓ + 1))) (-lam * D 0 * sinSeries lam z) := by
    rw [sinSeries_def]
    refine ((summable_sinSeries lam z).hasSum.mul_left (-lam * D 0)).congr_fun fun ℓ ↦ ?_
    have hsub : 2 * (ℓ + 1) - 1 = 2 * ℓ + 1 := by omega
    have hfact : ((2 * (ℓ + 1))! : ℝ) = (2 * (ℓ + 1) : ℝ) * (2 * ℓ + 1)! := by
      have hnat : (2 * (ℓ + 1))! = (2 * (ℓ + 1)) * (2 * ℓ + 1)! := by
        change (2 * ℓ + 2)! = (2 * ℓ + 2) * (2 * ℓ + 1)!
        exact Nat.factorial_succ (2 * ℓ + 1)
      exact_mod_cast hnat
    have hne : ((2 * (ℓ + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_f : ((2 * ℓ + 1)! : ℝ) ≠ 0 := by positivity
    dsimp [g]
    rw [hsub, hD.even_term (ℓ + 1), pow_succ, hfact]
    push_cast at hne ⊢
    field_simp
  have heven : HasSum (fun ℓ ↦ g (2 * ℓ)) (-lam * D 0 * sinSeries lam z) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [g] using heven_shift
  have hodd : HasSum (fun ℓ ↦ g (2 * ℓ + 1)) (D 1 * cosSeries lam z) := by
    rw [cosSeries_def]
    refine ((summable_cosSeries lam z).hasSum.mul_left (D 1)).congr_fun fun ℓ ↦ ?_
    have hfact : ((2 * ℓ + 1)! : ℝ) = ((2 * ℓ + 1 : ℕ) : ℝ) * (2 * ℓ)! := by
      exact_mod_cast Nat.factorial_succ (2 * ℓ)
    have hne : ((2 * ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_f : ((2 * ℓ)! : ℝ) ≠ 0 := by positivity
    dsimp [g]
    rw [hD.odd_term ℓ, hfact]
    push_cast at hne ⊢
    field_simp
  exact HasSum.even_add_odd heven hodd

/-- Summability of the termwise derivative series `∑ k, k * D k * z ^ (k - 1)` for any sequence
satisfying `IsHelmholtzRecurrence lam D`. -/
theorem summable_helmholtz_derivSeries {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (z : ℝ) :
    Summable (fun k : ℕ ↦ (k : ℝ) * D k * z ^ (k - 1)) :=
  (hasSum_helmholtz_derivSeries hD z).summable

/-- Evaluation of the termwise derivative series `∑' k, k * D k * z ^ (k - 1)` in terms of
`sinSeries` and `cosSeries` for any sequence satisfying `IsHelmholtzRecurrence lam D`. -/
theorem tsum_helmholtz_derivSeries {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (z : ℝ) :
    (∑' k : ℕ, (k : ℝ) * D k * z ^ (k - 1)) =
      -lam * D 0 * sinSeries lam z + D 1 * cosSeries lam z :=
  (hasSum_helmholtz_derivSeries hD z).tsum_eq

/-- Pointwise derivative of `alphaInverseDTM D a b α` whenever `D` satisfies
`IsHelmholtzRecurrence lam D`. -/
theorem hasDerivAt_alphaInverseDTM_of_isHelmholtzRecurrence {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (a b α x : ℝ) :
    HasDerivAt (alphaInverseDTM D a b α)
      (-lam * D 0 * sinSeries lam (x - alphaCenter a b α) +
        D 1 * cosSeries lam (x - alphaCenter a b α)) x := by
  have hfun : alphaInverseDTM D a b α = fun t ↦
      D 0 * cosSeries lam (t - alphaCenter a b α) +
        D 1 * sinSeries lam (t - alphaCenter a b α) :=
    funext (alphaInverseDTM_of_isHelmholtzRecurrence hD a b α)
  rw [hfun]
  have h1 := ((hasDerivAt_cosSeries lam (x - alphaCenter a b α)).comp_sub_const x
    (alphaCenter a b α)).const_mul (D 0)
  have h2 := ((hasDerivAt_sinSeries lam (x - alphaCenter a b α)).comp_sub_const x
    (alphaCenter a b α)).const_mul (D 1)
  convert h1.add h2 using 1
  ring

/-- First derivative of `alphaInverseDTM D a b α` in closed form whenever `D` satisfies
`IsHelmholtzRecurrence lam D`. -/
theorem deriv_alphaInverseDTM_of_isHelmholtzRecurrence {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (a b α x : ℝ) :
    deriv (alphaInverseDTM D a b α) x =
      -lam * D 0 * sinSeries lam (x - alphaCenter a b α) +
        D 1 * cosSeries lam (x - alphaCenter a b α) :=
  (hasDerivAt_alphaInverseDTM_of_isHelmholtzRecurrence hD a b α x).deriv

/-- Termwise series identity for `deriv (alphaInverseDTM D a b α) x` whenever `D` satisfies
`IsHelmholtzRecurrence lam D`. -/
theorem deriv_alphaInverseDTM_eq_tsum_of_isHelmholtzRecurrence {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (a b α x : ℝ) :
    deriv (alphaInverseDTM D a b α) x =
      ∑' k : ℕ, (k : ℝ) * D k * (x - alphaCenter a b α) ^ (k - 1) := by
  rw [deriv_alphaInverseDTM_of_isHelmholtzRecurrence hD, tsum_helmholtz_derivSeries hD]

end HelmholtzSeries

section GeneralSolution

private theorem wronskian_invariants_of_ode {a b lam x₀ x : ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hy : ContDiffOn ℝ 2 y (Set.Icc a b))
    (hode : ∀ t ∈ Set.Icc a b, iteratedDerivWithin 2 y (Set.Icc a b) t + lam * y t = 0)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    y x * cosSeries lam (x - x₀) - derivWithin y (Set.Icc a b) x * sinSeries lam (x - x₀) =
        y x₀ ∧
      lam * y x * sinSeries lam (x - x₀) +
          derivWithin y (Set.Icc a b) x * cosSeries lam (x - x₀) =
        derivWithin y (Set.Icc a b) x₀ := by
  let s : Set ℝ := Set.Icc a b
  have hs_ud : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hs_conv : Convex ℝ s := convex_Icc a b
  have hy0 : DifferentiableOn ℝ y s := by
    simpa using hy.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) hs_ud
  have hy1 : DifferentiableOn ℝ (derivWithin y s) s := by
    simpa using hy.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs_ud
  let W₁ : ℝ → ℝ := fun t ↦
    y t * cosSeries lam (t - x₀) - derivWithin y s t * sinSeries lam (t - x₀)
  let W₂ : ℝ → ℝ := fun t ↦
    lam * y t * sinSeries lam (t - x₀) + derivWithin y s t * cosSeries lam (t - x₀)
  have hW_deriv : ∀ t ∈ s, HasDerivWithinAt W₁ 0 s t ∧ HasDerivWithinAt W₂ 0 s t := fun t ht ↦ by
    have hdy : HasDerivWithinAt y (derivWithin y s t) s t := (hy0 t ht).hasDerivWithinAt
    have hddy : HasDerivWithinAt (derivWithin y s) (-lam * y t) s t := by
      have hd := (hy1 t ht).hasDerivWithinAt
      have heq : derivWithin (derivWithin y s) s t = -lam * y t := by
        have h2 : iteratedDerivWithin 2 y s t = derivWithin (derivWithin y s) s t := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
        linarith [hode t ht]
      exact heq ▸ hd
    have hdc : HasDerivWithinAt (fun u ↦ cosSeries lam (u - x₀))
        (-lam * sinSeries lam (t - x₀)) s t :=
      ((hasDerivAt_cosSeries lam (t - x₀)).comp_sub_const t x₀).hasDerivWithinAt
    have hds : HasDerivWithinAt (fun u ↦ sinSeries lam (u - x₀))
        (cosSeries lam (t - x₀)) s t :=
      ((hasDerivAt_sinSeries lam (t - x₀)).comp_sub_const t x₀).hasDerivWithinAt
    exact ⟨((hdy.mul hdc).sub (hddy.mul hds)).congr_deriv (by ring),
      (((hdy.const_mul lam).mul hds).add (hddy.mul hdc)).congr_deriv (by ring)⟩
  have hW₁_eq : W₁ x = W₁ x₀ := by
    have hle := hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun t ht ↦ (hW_deriv t ht).1) (fun _ _ ↦ by simp) hx₀ hx
    simpa [sub_eq_zero] using hle
  have hW₂_eq : W₂ x = W₂ x₀ := by
    have hle := hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun t ht ↦ (hW_deriv t ht).2) (fun _ _ ↦ by simp) hx₀ hx
    simpa [sub_eq_zero] using hle
  refine ⟨?_, ?_⟩
  · simpa [W₁, s] using hW₁_eq
  · simpa [W₂, s] using hW₂_eq

/-- Every `C^2` solution `y` of `y'' + lam * y = 0` on `[a, b]` (`a < b`) is uniquely determined
by its value and first derivative at any point `x₀ ∈ [a, b]` via `cosSeries` and `sinSeries`. -/
theorem eq_cosSeries_add_sinSeries_of_ode {a b lam x₀ x : ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hy : ContDiffOn ℝ 2 y (Set.Icc a b))
    (hode : ∀ t ∈ Set.Icc a b, iteratedDerivWithin 2 y (Set.Icc a b) t + lam * y t = 0)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    y x = y x₀ * cosSeries lam (x - x₀) +
      derivWithin y (Set.Icc a b) x₀ * sinSeries lam (x - x₀) := by
  obtain ⟨hW₁, hW₂⟩ := wronskian_invariants_of_ode hab hy hode hx₀ hx
  have hwr := wronskian_cosSeries_sinSeries lam (x - x₀)
  linear_combination cosSeries lam (x - x₀) * hW₁ + sinSeries lam (x - x₀) * hW₂ - y x * hwr

/-- Within-interval first derivative formula for any `C^2` solution `y` of `y'' + lam * y = 0`
on `[a, b]` (`a < b`) expanded around `x₀ ∈ [a, b]`. -/
theorem derivWithin_eq_of_ode {a b lam x₀ x : ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hy : ContDiffOn ℝ 2 y (Set.Icc a b))
    (hode : ∀ t ∈ Set.Icc a b, iteratedDerivWithin 2 y (Set.Icc a b) t + lam * y t = 0)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    derivWithin y (Set.Icc a b) x =
      -lam * y x₀ * sinSeries lam (x - x₀) +
        derivWithin y (Set.Icc a b) x₀ * cosSeries lam (x - x₀) := by
  obtain ⟨hW₁, hW₂⟩ := wronskian_invariants_of_ode hab hy hode hx₀ hx
  have hwr := wronskian_cosSeries_sinSeries lam (x - x₀)
  linear_combination -lam * sinSeries lam (x - x₀) * hW₁ + cosSeries lam (x - x₀) * hW₂ -
    derivWithin y (Set.Icc a b) x * hwr

/-- General `C^2` solution of `y'' + μ ^ 2 * y = 0` (`μ ≠ 0`) on `[0, 1]` in the trigonometric
basis `Real.cos (μ * x)` and `Real.sin (μ * x)`. -/
theorem eq_cos_add_sin_of_ode_sq {μ : ℝ} {y : ℝ → ℝ} (hμ : μ ≠ 0)
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 1))
    (hode : ∀ x ∈ Set.Icc 0 1, iteratedDerivWithin 2 y (Set.Icc 0 1) x + μ ^ 2 * y x = 0) :
    ∃ C D : ℝ, ∀ x ∈ Set.Icc 0 1, y x = C * Real.cos (μ * x) + D * Real.sin (μ * x) := by
  refine ⟨y 0, derivWithin y (Set.Icc 0 1) 0 / μ, fun x hx ↦ ?_⟩
  have h := eq_cosSeries_add_sinSeries_of_ode zero_lt_one hy hode
    (Set.left_mem_Icc.mpr zero_le_one) hx
  rw [sub_zero, cosSeries_sq, sinSeries_sq hμ] at h
  linarith [show derivWithin y (Set.Icc 0 1) 0 * (Real.sin (μ * x) / μ) =
    derivWithin y (Set.Icc 0 1) 0 / μ * Real.sin (μ * x) by ring]

/-- General `C^2` solution of `y'' = 0` on `[0, 1]` is affine. -/
theorem eq_affine_of_ode_zero {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 1))
    (hode : ∀ x ∈ Set.Icc 0 1, iteratedDerivWithin 2 y (Set.Icc 0 1) x = 0) :
    ∀ x ∈ Set.Icc 0 1, y x = y 0 + derivWithin y (Set.Icc 0 1) 0 * x := by
  intro x hx
  have h := eq_cosSeries_add_sinSeries_of_ode (lam := 0) zero_lt_one hy
    (fun t ht ↦ by simp [hode t ht]) (Set.left_mem_Icc.mpr zero_le_one) hx
  simpa using h

/-- General `C^2` solution of `y'' + -(κ ^ 2) * y = 0` (`κ ≠ 0`) on `[0, 1]` in the hyperbolic
basis `Real.cosh (κ * x)` and `Real.sinh (κ * x)`. -/
theorem eq_cosh_add_sinh_of_ode_neg_sq {κ : ℝ} {y : ℝ → ℝ} (hκ : κ ≠ 0)
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 1))
    (hode : ∀ x ∈ Set.Icc 0 1, iteratedDerivWithin 2 y (Set.Icc 0 1) x + -(κ ^ 2) * y x = 0) :
    ∃ C D : ℝ, ∀ x ∈ Set.Icc 0 1, y x = C * Real.cosh (κ * x) + D * Real.sinh (κ * x) := by
  refine ⟨y 0, derivWithin y (Set.Icc 0 1) 0 / κ, fun x hx ↦ ?_⟩
  have h := eq_cosSeries_add_sinSeries_of_ode zero_lt_one hy hode
    (Set.left_mem_Icc.mpr zero_le_one) hx
  rw [sub_zero, cosSeries_neg_sq, sinSeries_neg_sq hκ] at h
  linarith [show derivWithin y (Set.Icc 0 1) 0 * (Real.sinh (κ * x) / κ) =
    derivWithin y (Set.Icc 0 1) 0 / κ * Real.sinh (κ * x) by ring]

end GeneralSolution

end Papers.arxiv_1507_03803.DiffTransform
