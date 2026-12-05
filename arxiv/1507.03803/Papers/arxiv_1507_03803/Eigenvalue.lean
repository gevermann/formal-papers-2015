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

public import Papers.arxiv_1507_03803.LinearODE

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# General Sturm–Liouville Eigenvalue Problems via α-Parameterized DTM

Formalization of the general regular Sturm–Liouville eigenvalue analysis in Section 4, Example 2
of K. Aydemir and O. Sh. Mukhtarov, *$\alpha$-Parameterized Differential Transform Method*
(`arXiv:1507.03803v1`, `Submision.tex`, lines 516–649), covering the separated boundary-value
eigenvalue problem `y'' + λ y = 0` on `[0, 1]`, the infinite-order `α`-p DTM characteristic series
`P₁₁, P₁₂, P₂₁, P₂₂` and determinant `P(λ)`, `α`-independence, the exact spectral equivalence
theorem across all real `λ`, the oscillatory trigonometric characteristic equation, and the three
statement discrepancies in Eqs. (29), (39), and (41).

## Main declarations

- **Sturm–Liouville eigenvalue problem on `[0, 1]`**:
  `Papers.arxiv_1507_03803.DiffTransform.IsSLEigenpair`,
  `Papers.arxiv_1507_03803.DiffTransform.isSLEigenpair_def`,
  `Papers.arxiv_1507_03803.DiffTransform.IsRegularSLBC`,
  `Papers.arxiv_1507_03803.DiffTransform.isRegularSLBC_def`,
  `Papers.arxiv_1507_03803.DiffTransform.isHelmholtzRecurrence_alphaDTM_of_isSLEigenpair`.
- **Infinite-order α-p DTM characteristic series & determinant**:
  `Papers.arxiv_1507_03803.DiffTransform.slP11`,
  `Papers.arxiv_1507_03803.DiffTransform.slP11_def`,
  `Papers.arxiv_1507_03803.DiffTransform.slP12`,
  `Papers.arxiv_1507_03803.DiffTransform.slP12_def`,
  `Papers.arxiv_1507_03803.DiffTransform.slP21`,
  `Papers.arxiv_1507_03803.DiffTransform.slP21_def`,
  `Papers.arxiv_1507_03803.DiffTransform.slP22`,
  `Papers.arxiv_1507_03803.DiffTransform.slP22_def`,
  `Papers.arxiv_1507_03803.DiffTransform.slCharDet`,
  `Papers.arxiv_1507_03803.DiffTransform.slCharDet_def`,
  `Papers.arxiv_1507_03803.DiffTransform.slP11_eq`,
  `Papers.arxiv_1507_03803.DiffTransform.slP12_eq`,
  `Papers.arxiv_1507_03803.DiffTransform.slP21_eq`,
  `Papers.arxiv_1507_03803.DiffTransform.slP22_eq`,
  `Papers.arxiv_1507_03803.DiffTransform.sl_left_bc_alphaInverseDTM`,
  `Papers.arxiv_1507_03803.DiffTransform.sl_right_bc_alphaInverseDTM`,
  `Papers.arxiv_1507_03803.DiffTransform.slCharDet_eq`,
  `Papers.arxiv_1507_03803.DiffTransform.slCharDet_independent_alpha`,
  `Papers.arxiv_1507_03803.DiffTransform.isSLEigenvalue_iff_slCharDet_eq_zero`,
  `Papers.arxiv_1507_03803.DiffTransform.slCharDet_sq_eq_zero_iff`,
  `Papers.arxiv_1507_03803.DiffTransform.slCharDet_neg_sq_eq_zero_iff`.
- **Example 2 statement discrepancies & repairs**:
  `Papers.arxiv_1507_03803.DiffTransform.deriv_alphaInverseDTM_zero_neg_one_pow`,
  `Papers.arxiv_1507_03803.DiffTransform.counterexample_deriv_zero_sign`,
  `Papers.arxiv_1507_03803.DiffTransform.exists_neg_eigenvalue_not_trig`,
  `Papers.arxiv_1507_03803.DiffTransform.sl_right_bc_trig_coeffs`,
  `Papers.arxiv_1507_03803.DiffTransform.counterexample_sl_right_bc_typo`.

## Source correspondence

From `Submision.tex` (`arXiv:1507.03803v1`, Section 4, Example 2, lines 516–649):
- Sturm–Liouville problem (Eqs. (21)–(23)): `IsSLEigenpair`, `IsRegularSLBC`.
- Transformed ODE recurrence (Eqs. (24)–(25), (34)):
  `isHelmholtzRecurrence_alphaDTM_of_isSLEigenpair`.
- Transformed boundary series and characteristic determinant (Eqs. (26)–(38)):
  `slP11`, `slP12`, `slP21`, `slP22`, `slCharDet`, `sl_left_bc_alphaInverseDTM`,
  `sl_right_bc_alphaInverseDTM`, `slCharDet_eq`, `slCharDet_independent_alpha`,
  `isSLEigenvalue_iff_slCharDet_eq_zero`, `deriv_alphaInverseDTM_zero_neg_one_pow`,
  `counterexample_deriv_zero_sign`.
- Exact trigonometric characteristic equation (Eqs. (39)–(45)):
  `slCharDet_sq_eq_zero_iff`, `slCharDet_neg_sq_eq_zero_iff`,
  `exists_neg_eigenvalue_not_trig`, `sl_right_bc_trig_coeffs`,
  `counterexample_sl_right_bc_typo`.

## Formalization notes

Three statement discrepancies occur in `arXiv:1507.03803v1` Section 4, Example 2 (`Submision.tex`,
lines 543–631):
1. **Lines 543–545 (Eq. (29))**: Writes
   $\sum_{k=0}^{\infty} k D(y, \alpha; k) (\alpha - 1)^{k-1} =$
   $\sum_{k=0}^{\infty} (-1)^k k D(y, \alpha; k) (1 - \alpha)^{k-1}$;
   because $(\alpha - 1)^{k-1} = (-1)^{k-1} (1 - \alpha)^{k-1}$ for $k \ge 1$, the second sum
   has the opposite sign (`deriv_alphaInverseDTM_zero_neg_one_pow`, refuted for the linear mode
   $y(x) = x$ in `counterexample_deriv_zero_sign`).
2. **Lines 621–626 (Eq. (39))**: States that the general solution of `y'' + λ y = 0` has
   trigonometric form `y(x) = C cos(μ x) + D sin(μ x)` with `λ = μ^2`, omitting negative
   eigenvalues `λ < 0` (such as `λ = -1` with `y(x) = exp x` for
   `y(0) - y'(0) = 0, y(1) - y'(1) = 0`, proved in `exists_neg_eigenvalue_not_trig`) and affine
   modes `C + D x` at `λ = 0`.
3. **Lines 629–630 (Eq. (41))**: Prints the right boundary equation at `x = 1` as
   `(A₂₁ cos - μ A₂₂ sin μ) C + (A₂₁ cos - μ A₂₂ sin μ) D = 0`, duplicating the coefficient of
   `C` in place of `(A₂₁ sin μ + μ A₂₂ cos μ)` (and omitting the argument `μ` of `\cos`); the
   exact trigonometric system is established in `sl_right_bc_trig_coeffs` and the misprinted
   equation is refuted at `A₂₁ = 1, A₂₂ = 0, μ = π / 2, C = 0, D = 1` in
   `counterexample_sl_right_bc_typo`.
-/

@[expose] public section

open scoped ContDiff Nat Topology

namespace Papers.arxiv_1507_03803.DiffTransform

section GeneralSL

/-- Predicate stating that `(lam, y)` is a Sturm–Liouville eigenpair of `y'' + lam * y = 0` on
`[0, 1]` subject to separated boundary conditions `A₁₁ * y 0 + A₁₂ * y' 0 = 0` and
`A₂₁ * y 1 + A₂₂ * y' 1 = 0`, with `y` nontrivial on `[0, 1]`. -/
def IsSLEigenpair (A₁₁ A₁₂ A₂₁ A₂₂ lam : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 y (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc 0 1, iteratedDerivWithin 2 y (Set.Icc 0 1) x + lam * y x = 0) ∧
    A₁₁ * y 0 + A₁₂ * derivWithin y (Set.Icc 0 1) 0 = 0 ∧
    A₂₁ * y 1 + A₂₂ * derivWithin y (Set.Icc 0 1) 1 = 0 ∧
    ∃ x ∈ Set.Icc 0 1, y x ≠ 0

/-- Unfolding lemma for `IsSLEigenpair`. -/
theorem isSLEigenpair_def (A₁₁ A₁₂ A₂₁ A₂₂ lam : ℝ) (y : ℝ → ℝ) :
    IsSLEigenpair A₁₁ A₁₂ A₂₁ A₂₂ lam y ↔
      ContDiffOn ℝ 2 y (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc 0 1, iteratedDerivWithin 2 y (Set.Icc 0 1) x + lam * y x = 0) ∧
        A₁₁ * y 0 + A₁₂ * derivWithin y (Set.Icc 0 1) 0 = 0 ∧
        A₂₁ * y 1 + A₂₂ * derivWithin y (Set.Icc 0 1) 1 = 0 ∧
        ∃ x ∈ Set.Icc 0 1, y x ≠ 0 :=
  Iff.rfl

/-- Non-degeneracy of separated Sturm–Liouville boundary conditions at `x = 0` and `x = 1`. -/
def IsRegularSLBC (A₁₁ A₁₂ A₂₁ A₂₂ : ℝ) : Prop :=
  (A₁₁ ≠ 0 ∨ A₁₂ ≠ 0) ∧ (A₂₁ ≠ 0 ∨ A₂₂ ≠ 0)

/-- Unfolding lemma for `IsRegularSLBC`. -/
theorem isRegularSLBC_def (A₁₁ A₁₂ A₂₁ A₂₂ : ℝ) :
    IsRegularSLBC A₁₁ A₁₂ A₂₁ A₂₂ ↔ (A₁₁ ≠ 0 ∨ A₁₂ ≠ 0) ∧ (A₂₁ ≠ 0 ∨ A₂₂ ≠ 0) :=
  Iff.rfl

/-- Every Sturm–Liouville eigenfunction `y` for eigenvalue `lam` has an `α`-parameterized
differential transform on `[0, 1]` satisfying `IsHelmholtzRecurrence lam`. -/
theorem isHelmholtzRecurrence_alphaDTM_of_isSLEigenpair {A₁₁ A₁₂ A₂₁ A₂₂ lam : ℝ} {y : ℝ → ℝ}
    (hy : IsSLEigenpair A₁₁ A₁₂ A₂₁ A₂₂ lam y) (α : ℝ) :
    IsHelmholtzRecurrence lam (alphaDTM y 0 1 α) :=
  isHelmholtzRecurrence_alphaDTM_of_ode zero_le_one hy.2.1

/-- Infinite-order characteristic series `P₁₁(λ)` multiplying the initial constant `A` in the
transformed left boundary condition at `x = 0`. -/
noncomputable def slP11 (α A₁₁ A₁₂ lam : ℝ) : ℝ :=
  ∑' ℓ : ℕ,
    (A₁₁ * (α - 1) ^ (2 * ℓ) + ((2 * ℓ : ℕ) : ℝ) * A₁₂ * (α - 1) ^ (2 * ℓ - 1)) *
      ((-lam) ^ ℓ / (2 * ℓ)!)

/-- Unfolding lemma for `slP11`. -/
theorem slP11_def (α A₁₁ A₁₂ lam : ℝ) :
    slP11 α A₁₁ A₁₂ lam =
      ∑' ℓ : ℕ,
        (A₁₁ * (α - 1) ^ (2 * ℓ) + ((2 * ℓ : ℕ) : ℝ) * A₁₂ * (α - 1) ^ (2 * ℓ - 1)) *
          ((-lam) ^ ℓ / (2 * ℓ)!) :=
  rfl

/-- Infinite-order characteristic series `P₁₂(λ)` multiplying the initial slope `B` in the
transformed left boundary condition at `x = 0`. -/
noncomputable def slP12 (α A₁₁ A₁₂ lam : ℝ) : ℝ :=
  ∑' ℓ : ℕ,
    (A₁₁ * (α - 1) ^ (2 * ℓ + 1) + ((2 * ℓ + 1 : ℕ) : ℝ) * A₁₂ * (α - 1) ^ (2 * ℓ)) *
      ((-lam) ^ ℓ / (2 * ℓ + 1)!)

/-- Unfolding lemma for `slP12`. -/
theorem slP12_def (α A₁₁ A₁₂ lam : ℝ) :
    slP12 α A₁₁ A₁₂ lam =
      ∑' ℓ : ℕ,
        (A₁₁ * (α - 1) ^ (2 * ℓ + 1) + ((2 * ℓ + 1 : ℕ) : ℝ) * A₁₂ * (α - 1) ^ (2 * ℓ)) *
          ((-lam) ^ ℓ / (2 * ℓ + 1)!) :=
  rfl

/-- Infinite-order characteristic series `P₂₁(λ)` multiplying the initial constant `A` in the
transformed right boundary condition at `x = 1`. -/
noncomputable def slP21 (α A₂₁ A₂₂ lam : ℝ) : ℝ :=
  ∑' ℓ : ℕ,
    (A₂₁ * α ^ (2 * ℓ) + ((2 * ℓ : ℕ) : ℝ) * A₂₂ * α ^ (2 * ℓ - 1)) *
      ((-lam) ^ ℓ / (2 * ℓ)!)

/-- Unfolding lemma for `slP21`. -/
theorem slP21_def (α A₂₁ A₂₂ lam : ℝ) :
    slP21 α A₂₁ A₂₂ lam =
      ∑' ℓ : ℕ,
        (A₂₁ * α ^ (2 * ℓ) + ((2 * ℓ : ℕ) : ℝ) * A₂₂ * α ^ (2 * ℓ - 1)) *
          ((-lam) ^ ℓ / (2 * ℓ)!) :=
  rfl

/-- Infinite-order characteristic series `P₂₂(λ)` multiplying the initial slope `B` in the
transformed right boundary condition at `x = 1`. -/
noncomputable def slP22 (α A₂₁ A₂₂ lam : ℝ) : ℝ :=
  ∑' ℓ : ℕ,
    (A₂₁ * α ^ (2 * ℓ + 1) + ((2 * ℓ + 1 : ℕ) : ℝ) * A₂₂ * α ^ (2 * ℓ)) *
      ((-lam) ^ ℓ / (2 * ℓ + 1)!)

/-- Unfolding lemma for `slP22`. -/
theorem slP22_def (α A₂₁ A₂₂ lam : ℝ) :
    slP22 α A₂₁ A₂₂ lam =
      ∑' ℓ : ℕ,
        (A₂₁ * α ^ (2 * ℓ + 1) + ((2 * ℓ + 1 : ℕ) : ℝ) * A₂₂ * α ^ (2 * ℓ)) *
          ((-lam) ^ ℓ / (2 * ℓ + 1)!) :=
  rfl

/-- Infinite-order `α`-p DTM characteristic determinant `P(λ) = P₁₁ P₂₂ - P₁₂ P₂₁`. -/
noncomputable def slCharDet (α A₁₁ A₁₂ A₂₁ A₂₂ lam : ℝ) : ℝ :=
  slP11 α A₁₁ A₁₂ lam * slP22 α A₂₁ A₂₂ lam - slP12 α A₁₁ A₁₂ lam * slP21 α A₂₁ A₂₂ lam

/-- Unfolding lemma for `slCharDet`. -/
theorem slCharDet_def (α A₁₁ A₁₂ A₂₁ A₂₂ lam : ℝ) :
    slCharDet α A₁₁ A₁₂ A₂₁ A₂₂ lam =
      slP11 α A₁₁ A₁₂ lam * slP22 α A₂₁ A₂₂ lam - slP12 α A₁₁ A₁₂ lam * slP21 α A₂₁ A₂₂ lam :=
  rfl

private theorem sl_even_row_sum (c₁ c₂ z lam : ℝ) :
    (∑' ℓ : ℕ,
        (c₁ * z ^ (2 * ℓ) + ((2 * ℓ : ℕ) : ℝ) * c₂ * z ^ (2 * ℓ - 1)) *
          ((-lam) ^ ℓ / (2 * ℓ)!)) =
      c₁ * cosSeries lam z - lam * c₂ * sinSeries lam z := by
  have h1 : HasSum (fun ℓ : ℕ ↦ c₁ * z ^ (2 * ℓ) * ((-lam) ^ ℓ / (2 * ℓ)!))
      (c₁ * cosSeries lam z) := by
    rw [cosSeries_def]
    refine ((summable_cosSeries lam z).hasSum.mul_left c₁).congr_fun fun ℓ ↦ ?_
    ring
  have h2_shift : HasSum
      (fun ℓ : ℕ ↦
        ((2 * (ℓ + 1) : ℕ) : ℝ) * c₂ * z ^ (2 * (ℓ + 1) - 1) * ((-lam) ^ (ℓ + 1) / (2 * (ℓ + 1))!))
      (-lam * c₂ * sinSeries lam z) := by
    rw [sinSeries_def]
    refine ((summable_sinSeries lam z).hasSum.mul_left (-lam * c₂)).congr_fun fun ℓ ↦ ?_
    have hsub : 2 * (ℓ + 1) - 1 = 2 * ℓ + 1 := by omega
    have hfact : ((2 * (ℓ + 1))! : ℝ) = (2 * (ℓ + 1) : ℝ) * (2 * ℓ + 1)! := by
      have hnat : (2 * (ℓ + 1))! = (2 * (ℓ + 1)) * (2 * ℓ + 1)! := by
        change (2 * ℓ + 2)! = (2 * ℓ + 2) * (2 * ℓ + 1)!
        exact Nat.factorial_succ (2 * ℓ + 1)
      exact_mod_cast hnat
    have hne : ((2 * (ℓ + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_f : ((2 * ℓ + 1)! : ℝ) ≠ 0 := by positivity
    rw [hsub, pow_succ (-lam), hfact]
    push_cast at hne ⊢
    field_simp
  have h2 : HasSum
      (fun ℓ : ℕ ↦ ((2 * ℓ : ℕ) : ℝ) * c₂ * z ^ (2 * ℓ - 1) * ((-lam) ^ ℓ / (2 * ℓ)!))
      (-lam * c₂ * sinSeries lam z) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using h2_shift
  have hsum : HasSum
      (fun ℓ : ℕ ↦
        (c₁ * z ^ (2 * ℓ) + ((2 * ℓ : ℕ) : ℝ) * c₂ * z ^ (2 * ℓ - 1)) *
          ((-lam) ^ ℓ / (2 * ℓ)!))
      (c₁ * cosSeries lam z + -lam * c₂ * sinSeries lam z) := by
    refine (h1.add h2).congr_fun fun ℓ ↦ ?_
    ring
  simpa [sub_eq_add_neg] using hsum.tsum_eq

private theorem sl_odd_row_sum (c₁ c₂ z lam : ℝ) :
    (∑' ℓ : ℕ,
        (c₁ * z ^ (2 * ℓ + 1) + ((2 * ℓ + 1 : ℕ) : ℝ) * c₂ * z ^ (2 * ℓ)) *
          ((-lam) ^ ℓ / (2 * ℓ + 1)!)) =
      c₁ * sinSeries lam z + c₂ * cosSeries lam z := by
  have h1 : HasSum (fun ℓ : ℕ ↦ c₁ * z ^ (2 * ℓ + 1) * ((-lam) ^ ℓ / (2 * ℓ + 1)!))
      (c₁ * sinSeries lam z) := by
    rw [sinSeries_def]
    refine ((summable_sinSeries lam z).hasSum.mul_left c₁).congr_fun fun ℓ ↦ ?_
    ring
  have h2 : HasSum
      (fun ℓ : ℕ ↦ ((2 * ℓ + 1 : ℕ) : ℝ) * c₂ * z ^ (2 * ℓ) * ((-lam) ^ ℓ / (2 * ℓ + 1)!))
      (c₂ * cosSeries lam z) := by
    rw [cosSeries_def]
    refine ((summable_cosSeries lam z).hasSum.mul_left c₂).congr_fun fun ℓ ↦ ?_
    have hfact : ((2 * ℓ + 1)! : ℝ) = ((2 * ℓ + 1 : ℕ) : ℝ) * (2 * ℓ)! := by
      exact_mod_cast Nat.factorial_succ (2 * ℓ)
    have hne : ((2 * ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_f : ((2 * ℓ)! : ℝ) ≠ 0 := by positivity
    rw [hfact]
    push_cast at hne ⊢
    field_simp
  have hsum : HasSum
      (fun ℓ : ℕ ↦
        (c₁ * z ^ (2 * ℓ + 1) + ((2 * ℓ + 1 : ℕ) : ℝ) * c₂ * z ^ (2 * ℓ)) *
          ((-lam) ^ ℓ / (2 * ℓ + 1)!))
      (c₁ * sinSeries lam z + c₂ * cosSeries lam z) := by
    refine (h1.add h2).congr_fun fun ℓ ↦ ?_
    ring
  exact hsum.tsum_eq

/-- Closed-form evaluation of `slP11` in terms of `cosSeries` and `sinSeries`. -/
theorem slP11_eq (α A₁₁ A₁₂ lam : ℝ) :
    slP11 α A₁₁ A₁₂ lam = A₁₁ * cosSeries lam (α - 1) - lam * A₁₂ * sinSeries lam (α - 1) :=
  sl_even_row_sum A₁₁ A₁₂ (α - 1) lam

/-- Closed-form evaluation of `slP12` in terms of `cosSeries` and `sinSeries`. -/
theorem slP12_eq (α A₁₁ A₁₂ lam : ℝ) :
    slP12 α A₁₁ A₁₂ lam = A₁₁ * sinSeries lam (α - 1) + A₁₂ * cosSeries lam (α - 1) :=
  sl_odd_row_sum A₁₁ A₁₂ (α - 1) lam

/-- Closed-form evaluation of `slP21` in terms of `cosSeries` and `sinSeries`. -/
theorem slP21_eq (α A₂₁ A₂₂ lam : ℝ) :
    slP21 α A₂₁ A₂₂ lam = A₂₁ * cosSeries lam α - lam * A₂₂ * sinSeries lam α :=
  sl_even_row_sum A₂₁ A₂₂ α lam

/-- Closed-form evaluation of `slP22` in terms of `cosSeries` and `sinSeries`. -/
theorem slP22_eq (α A₂₁ A₂₂ lam : ℝ) :
    slP22 α A₂₁ A₂₂ lam = A₂₁ * sinSeries lam α + A₂₂ * cosSeries lam α :=
  sl_odd_row_sum A₂₁ A₂₂ α lam

/-- Evaluating the left Sturm–Liouville boundary operator at `x = 0` on the infinite-order
`α`-p DTM inverse transform generated by `helmholtzSeq lam A B` yields
`A * slP11 α A₁₁ A₁₂ lam + B * slP12 α A₁₁ A₁₂ lam`. -/
theorem sl_left_bc_alphaInverseDTM (α A₁₁ A₁₂ lam A B : ℝ) :
    A₁₁ * alphaInverseDTM (helmholtzSeq lam A B) 0 1 α 0 +
        A₁₂ * deriv (alphaInverseDTM (helmholtzSeq lam A B) 0 1 α) 0 =
      A * slP11 α A₁₁ A₁₂ lam + B * slP12 α A₁₁ A₁₂ lam := by
  have hrec := isHelmholtzRecurrence_helmholtzSeq lam A B
  rw [alphaInverseDTM_of_isHelmholtzRecurrence hrec,
    deriv_alphaInverseDTM_of_isHelmholtzRecurrence hrec,
    helmholtzSeq_zero, helmholtzSeq_one, alphaCenter_zero_one, slP11_eq, slP12_eq]
  have hsub : (0 : ℝ) - (1 - α) = α - 1 := by ring
  rw [hsub]
  ring

/-- Evaluating the right Sturm–Liouville boundary operator at `x = 1` on the infinite-order
`α`-p DTM inverse transform generated by `helmholtzSeq lam A B` yields
`A * slP21 α A₂₁ A₂₂ lam + B * slP22 α A₂₁ A₂₂ lam`. -/
theorem sl_right_bc_alphaInverseDTM (α A₂₁ A₂₂ lam A B : ℝ) :
    A₂₁ * alphaInverseDTM (helmholtzSeq lam A B) 0 1 α 1 +
        A₂₂ * deriv (alphaInverseDTM (helmholtzSeq lam A B) 0 1 α) 1 =
      A * slP21 α A₂₁ A₂₂ lam + B * slP22 α A₂₁ A₂₂ lam := by
  have hrec := isHelmholtzRecurrence_helmholtzSeq lam A B
  rw [alphaInverseDTM_of_isHelmholtzRecurrence hrec,
    deriv_alphaInverseDTM_of_isHelmholtzRecurrence hrec,
    helmholtzSeq_zero, helmholtzSeq_one, alphaCenter_zero_one, slP21_eq, slP22_eq]
  have hsub : (1 : ℝ) - (1 - α) = α := by ring
  rw [hsub]
  ring

/-- Closed-form evaluation of the infinite-order `α`-p DTM characteristic determinant `slCharDet`
for all real `α` and `λ`. -/
theorem slCharDet_eq (α A₁₁ A₁₂ A₂₁ A₂₂ lam : ℝ) :
    slCharDet α A₁₁ A₁₂ A₂₁ A₂₂ lam =
      (A₁₁ * A₂₁ + lam * A₁₂ * A₂₂) * sinSeries lam 1 -
        (A₁₂ * A₂₁ - A₁₁ * A₂₂) * cosSeries lam 1 := by
  rw [slCharDet_def, slP11_eq, slP12_eq, slP21_eq, slP22_eq]
  have hcos : cosSeries lam 1 =
      cosSeries lam α * cosSeries lam (α - 1) + lam * sinSeries lam α * sinSeries lam (α - 1) := by
    have h1 : (1 : ℝ) = α - (α - 1) := by ring
    nth_rw 1 [h1]
    exact cosSeries_sub lam α (α - 1)
  have hsin : sinSeries lam 1 =
      sinSeries lam α * cosSeries lam (α - 1) - cosSeries lam α * sinSeries lam (α - 1) := by
    have h1 : (1 : ℝ) = α - (α - 1) := by ring
    nth_rw 1 [h1]
    exact sinSeries_sub lam α (α - 1)
  rw [hcos, hsin]
  ring

/-- The infinite-order `α`-p DTM characteristic determinant `slCharDet α A₁₁ A₁₂ A₂₁ A₂₂ lam` is
completely independent of the homotopy parameter `α : ℝ`. -/
theorem slCharDet_independent_alpha (α₁ α₂ A₁₁ A₁₂ A₂₁ A₂₂ lam : ℝ) :
    slCharDet α₁ A₁₁ A₁₂ A₂₁ A₂₂ lam = slCharDet α₂ A₁₁ A₁₂ A₂₁ A₂₂ lam := by
  rw [slCharDet_eq, slCharDet_eq]

/-- Master spectral equivalence theorem: for any regular Sturm–Liouville boundary conditions on
`[0, 1]`, a real number `lam` is an eigenvalue (`∃ y, IsSLEigenpair A₁₁ A₁₂ A₂₁ A₂₂ lam y`) if
and only if the infinite-order `α`-p DTM characteristic determinant `slCharDet` vanishes at `lam`.
-/
theorem isSLEigenvalue_iff_slCharDet_eq_zero {A₁₁ A₁₂ A₂₁ A₂₂ : ℝ}
    (hreg : IsRegularSLBC A₁₁ A₁₂ A₂₁ A₂₂) (α lam : ℝ) :
    (∃ y : ℝ → ℝ, IsSLEigenpair A₁₁ A₁₂ A₂₁ A₂₂ lam y) ↔
      slCharDet α A₁₁ A₁₂ A₂₁ A₂₂ lam = 0 := by
  rw [slCharDet_eq]
  constructor
  · rintro ⟨y, hcd, hode, hbc0, hbc1, x₀, hx₀, hyx₀⟩
    have hy_eq : ∀ x ∈ Set.Icc 0 1,
        y x = y 0 * cosSeries lam x + derivWithin y (Set.Icc 0 1) 0 * sinSeries lam x := by
      intro x hx
      simpa using eq_cosSeries_add_sinSeries_of_ode zero_lt_one hcd hode
        (Set.left_mem_Icc.mpr zero_le_one) hx
    have hdy_eq : ∀ x ∈ Set.Icc 0 1,
        derivWithin y (Set.Icc 0 1) x =
          -lam * y 0 * sinSeries lam x + derivWithin y (Set.Icc 0 1) 0 * cosSeries lam x := by
      intro x hx
      simpa using derivWithin_eq_of_ode zero_lt_one hcd hode
        (Set.left_mem_Icc.mpr zero_le_one) hx
    set C := y 0
    set D := derivWithin y (Set.Icc 0 1) 0
    have hCD : C ≠ 0 ∨ D ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have h0 := hy_eq x₀ hx₀
      rw [hzero.1, hzero.2, zero_mul, zero_mul, add_zero] at h0
      exact hyx₀ h0
    have hbc1' : (A₂₁ * cosSeries lam 1 - lam * A₂₂ * sinSeries lam 1) * C +
        (A₂₁ * sinSeries lam 1 + A₂₂ * cosSeries lam 1) * D = 0 := by
      have hy1 := hy_eq 1 (Set.right_mem_Icc.mpr zero_le_one)
      have hdy1 := hdy_eq 1 (Set.right_mem_Icc.mpr zero_le_one)
      rw [hy1, hdy1] at hbc1
      linarith [show A₂₁ * (C * cosSeries lam 1 + D * sinSeries lam 1) +
        A₂₂ * (-lam * C * sinSeries lam 1 + D * cosSeries lam 1) =
        (A₂₁ * cosSeries lam 1 - lam * A₂₂ * sinSeries lam 1) * C +
          (A₂₁ * sinSeries lam 1 + A₂₂ * cosSeries lam 1) * D by ring]
    have hdetC : ((A₁₁ * A₂₁ + lam * A₁₂ * A₂₂) * sinSeries lam 1 -
        (A₁₂ * A₂₁ - A₁₁ * A₂₂) * cosSeries lam 1) * C = 0 := by
      linear_combination (A₂₁ * sinSeries lam 1 + A₂₂ * cosSeries lam 1) * hbc0 - A₁₂ * hbc1'
    have hdetD : ((A₁₁ * A₂₁ + lam * A₁₂ * A₂₂) * sinSeries lam 1 -
        (A₁₂ * A₂₁ - A₁₁ * A₂₂) * cosSeries lam 1) * D = 0 := by
      linear_combination -(A₂₁ * cosSeries lam 1 - lam * A₂₂ * sinSeries lam 1) * hbc0 +
        A₁₁ * hbc1'
    rcases hCD with hC | hD
    · exact (mul_eq_zero.mp hdetC).resolve_right hC
    · exact (mul_eq_zero.mp hdetD).resolve_right hD
  · intro hdet
    rcases hreg with ⟨hreg1, hreg2⟩
    let M₂₁ : ℝ := A₂₁ * cosSeries lam 1 - lam * A₂₂ * sinSeries lam 1
    let M₂₂ : ℝ := A₂₁ * sinSeries lam 1 + A₂₂ * cosSeries lam 1
    have hdet_mat : A₁₁ * M₂₂ - A₁₂ * M₂₁ = 0 := by
      dsimp [M₂₁, M₂₂]
      linarith [show A₁₁ * (A₂₁ * sinSeries lam 1 + A₂₂ * cosSeries lam 1) -
        A₁₂ * (A₂₁ * cosSeries lam 1 - lam * A₂₂ * sinSeries lam 1) =
        (A₁₁ * A₂₁ + lam * A₁₂ * A₂₂) * sinSeries lam 1 -
          (A₁₂ * A₂₁ - A₁₁ * A₂₂) * cosSeries lam 1 by ring]
    have hex_CD : ∃ C D : ℝ, (C ≠ 0 ∨ D ≠ 0) ∧ A₁₁ * C + A₁₂ * D = 0 ∧ M₂₁ * C + M₂₂ * D = 0 := by
      refine ⟨-A₁₂, A₁₁, ?_, by ring, ?_⟩
      · rcases hreg1 with h11 | h12
        · exact Or.inr h11
        · exact Or.inl (neg_ne_zero.mpr h12)
      · linear_combination hdet_mat
    obtain ⟨C, D, hCD, hbc0, hbc1_mat⟩ := hex_CD
    let y : ℝ → ℝ := fun x ↦ C * cosSeries lam x + D * sinSeries lam x
    have hy_cd : ContDiff ℝ ∞ y :=
      (contDiff_const.mul (contDiff_cosSeries lam)).add
        (contDiff_const.mul (contDiff_sinSeries lam))
    have hy_hasDeriv : ∀ x : ℝ,
        HasDerivAt y (-lam * C * sinSeries lam x + D * cosSeries lam x) x := by
      intro x
      have h1 := (hasDerivAt_cosSeries lam x).const_mul C
      have h2 := (hasDerivAt_sinSeries lam x).const_mul D
      convert h1.add h2 using 1
      ring
    refine ⟨y, hy_cd.contDiffOn.of_le (by simp), ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hy_cd.contDiffAt.of_le (by simp)) hx]
      have h2 : iteratedDeriv 2 y x =
          C * iteratedDeriv 2 (cosSeries lam) x + D * iteratedDeriv 2 (sinSeries lam) x := by
        have hc_cd : ContDiffAt ℝ (2 : ℕ) (fun t ↦ C * cosSeries lam t) x :=
          ((contDiff_const.mul (contDiff_cosSeries lam)).contDiffAt).of_le (by simp)
        have hs_cd : ContDiffAt ℝ (2 : ℕ) (fun t ↦ D * sinSeries lam t) x :=
          ((contDiff_const.mul (contDiff_sinSeries lam)).contDiffAt).of_le (by simp)
        dsimp [y]
        rw [iteratedDeriv_fun_add hc_cd hs_cd,
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      rw [h2]
      dsimp [y]
      linear_combination C * iteratedDeriv_two_cosSeries lam x +
        D * iteratedDeriv_two_sinSeries lam x
    · have hud0 : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
        uniqueDiffOn_Icc zero_lt_one _ (Set.left_mem_Icc.mpr zero_le_one)
      have hdy0 : derivWithin y (Set.Icc 0 1) 0 = D := by
        rw [(hy_hasDeriv 0).hasDerivWithinAt.derivWithin hud0]
        simp
      have hy0 : y 0 = C := by simp [y]
      rw [hy0, hdy0]
      exact hbc0
    · have hud1 : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 1 :=
        uniqueDiffOn_Icc zero_lt_one _ (Set.right_mem_Icc.mpr zero_le_one)
      have hdy1 : derivWithin y (Set.Icc 0 1) 1 =
          -lam * C * sinSeries lam 1 + D * cosSeries lam 1 :=
        (hy_hasDeriv 1).hasDerivWithinAt.derivWithin hud1
      rw [hdy1]
      dsimp [y, M₂₁, M₂₂] at hbc1_mat ⊢
      linarith
    · by_cases hC : C ≠ 0
      · exact ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [y, hC]⟩
      · have hD : D ≠ 0 := hCD.resolve_left hC
        have hC0 : C = 0 := not_ne_iff.mp hC
        have hud0 : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
          uniqueDiffOn_Icc zero_lt_one _ (Set.left_mem_Icc.mpr zero_le_one)
        by_contra hall
        push Not at hall
        have hcongr : derivWithin y (Set.Icc 0 1) 0 =
            derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) 0 :=
          derivWithin_congr hall (hall 0 (Set.left_mem_Icc.mpr zero_le_one))
        rw [(hy_hasDeriv 0).hasDerivWithinAt.derivWithin hud0,
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.derivWithin hud0,
          hC0, mul_zero, zero_mul, zero_add, cosSeries_zero_right, mul_one] at hcongr
        exact hD hcongr

/-- In the oscillatory regime `lam = μ ^ 2` (`μ ≠ 0`), vanishing of `slCharDet` is equivalent to
the trigonometric characteristic equation
`(A₁₁ * A₂₁ + μ ^ 2 * A₁₂ * A₂₂) * sin μ - μ * (A₁₂ * A₂₁ - A₁₁ * A₂₂) * cos μ = 0`. -/
theorem slCharDet_sq_eq_zero_iff (α A₁₁ A₁₂ A₂₁ A₂₂ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    slCharDet α A₁₁ A₁₂ A₂₁ A₂₂ (μ ^ 2) = 0 ↔
      (A₁₁ * A₂₁ + μ ^ 2 * A₁₂ * A₂₂) * Real.sin μ -
        μ * (A₁₂ * A₂₁ - A₁₁ * A₂₂) * Real.cos μ = 0 := by
  rw [slCharDet_eq, cosSeries_sq, sinSeries_sq hμ, mul_one]
  constructor
  · intro h
    have hmul : μ * ((A₁₁ * A₂₁ + μ ^ 2 * A₁₂ * A₂₂) * (Real.sin μ / μ) -
        (A₁₂ * A₂₁ - A₁₁ * A₂₂) * Real.cos μ) = 0 := by
      rw [h, mul_zero]
    convert hmul using 1
    field_simp [hμ]
  · intro h
    have hdiv : ((A₁₁ * A₂₁ + μ ^ 2 * A₁₂ * A₂₂) * Real.sin μ -
        μ * (A₁₂ * A₂₁ - A₁₁ * A₂₂) * Real.cos μ) / μ = 0 := by
      rw [h, zero_div]
    convert hdiv using 1
    field_simp [hμ]

/-- In the hyperbolic regime `lam = -(κ ^ 2)` (`κ ≠ 0`), vanishing of `slCharDet` is equivalent
to `(A₁₁ * A₂₁ - κ ^ 2 * A₁₂ * A₂₂) * sinh κ - κ * (A₁₂ * A₂₁ - A₁₁ * A₂₂) * cosh κ = 0`. -/
theorem slCharDet_neg_sq_eq_zero_iff (α A₁₁ A₁₂ A₂₁ A₂₂ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    slCharDet α A₁₁ A₁₂ A₂₁ A₂₂ (-(κ ^ 2)) = 0 ↔
      (A₁₁ * A₂₁ - κ ^ 2 * A₁₂ * A₂₂) * Real.sinh κ -
        κ * (A₁₂ * A₂₁ - A₁₁ * A₂₂) * Real.cosh κ = 0 := by
  rw [slCharDet_eq, cosSeries_neg_sq, sinSeries_neg_sq hκ, mul_one]
  constructor
  · intro h
    have hmul : κ * ((A₁₁ * A₂₁ + -(κ ^ 2) * A₁₂ * A₂₂) * (Real.sinh κ / κ) -
        (A₁₂ * A₂₁ - A₁₁ * A₂₂) * Real.cosh κ) = 0 := by
      rw [h, mul_zero]
    convert hmul using 1
    field_simp [hκ]
    ring
  · intro h
    have hdiv : ((A₁₁ * A₂₁ - κ ^ 2 * A₁₂ * A₂₂) * Real.sinh κ -
        κ * (A₁₂ * A₂₁ - A₁₁ * A₂₂) * Real.cosh κ) / κ = 0 := by
      rw [h, zero_div]
    convert hdiv using 1
    field_simp [hκ]
    ring

end GeneralSL

section Example2Errata

/-- Corrected sign formula at `x = 0` for the derivative of `alphaInverseDTM D 0 1 α`:
`deriv (alphaInverseDTM D 0 1 α) 0 = ∑' k, (-1) ^ (k - 1) * k * D k * (1 - α) ^ (k - 1)`
whenever `D` satisfies `IsHelmholtzRecurrence lam D`. -/
theorem deriv_alphaInverseDTM_zero_neg_one_pow {lam : ℝ} {D : ℕ → ℝ}
    (hD : IsHelmholtzRecurrence lam D) (α : ℝ) :
    deriv (alphaInverseDTM D 0 1 α) 0 =
      ∑' k : ℕ, (-1 : ℝ) ^ (k - 1) * (k : ℝ) * D k * (1 - α) ^ (k - 1) := by
  rw [deriv_alphaInverseDTM_eq_tsum_of_isHelmholtzRecurrence hD, alphaCenter_zero_one]
  refine tsum_congr fun k ↦ ?_
  have hneg : (0 : ℝ) - (1 - α) = (-1 : ℝ) * (1 - α) := by ring
  rw [hneg, mul_pow]
  ring

/-- Counterexample on the linear mode `y(x) = x` (`D = helmholtzSeq 0 (1 - α) 1`) showing that
the derivative series `∑' k, k * D k * (α - 1) ^ (k - 1)` equals `1`, whereas replacing
`(α - 1) ^ (k - 1)` by `(-1) ^ k * (1 - α) ^ (k - 1)` yields `-1 ≠ 1`. -/
theorem counterexample_deriv_zero_sign (α : ℝ) :
    (∑' k : ℕ, (k : ℝ) * helmholtzSeq 0 (1 - α) 1 k * (α - 1) ^ (k - 1)) = 1 ∧
      (∑' k : ℕ, (-1 : ℝ) ^ k * (k : ℝ) * helmholtzSeq 0 (1 - α) 1 k * (1 - α) ^ (k - 1)) =
        -1 ∧
      (∑' k : ℕ, (k : ℝ) * helmholtzSeq 0 (1 - α) 1 k * (α - 1) ^ (k - 1)) ≠
        ∑' k : ℕ, (-1 : ℝ) ^ k * (k : ℝ) * helmholtzSeq 0 (1 - α) 1 k * (1 - α) ^ (k - 1) := by
  have hzero : ∀ k : ℕ, 2 ≤ k → helmholtzSeq 0 (1 - α) 1 k = 0 := fun k hk ↦ by
    rcases k.even_or_odd' with ⟨ℓ, rfl | rfl⟩
    · have hℓ : ℓ ≠ 0 := by omega
      rw [helmholtzSeq_two_mul, neg_zero, zero_pow hℓ, mul_zero, zero_div]
    · have hℓ : ℓ ≠ 0 := by omega
      rw [helmholtzSeq_two_mul_add_one, neg_zero, zero_pow hℓ, mul_zero, zero_div]
  have h1 : (∑' k : ℕ, (k : ℝ) * helmholtzSeq 0 (1 - α) 1 k * (α - 1) ^ (k - 1)) = 1 := by
    rw [tsum_eq_single 1]
    · simp
    · intro k hk
      rcases k with _ | _ | k
      · simp
      · exact absurd rfl hk
      · rw [hzero (k + 2) (by omega), mul_zero, zero_mul]
  have h2 :
      (∑' k : ℕ, (-1 : ℝ) ^ k * (k : ℝ) * helmholtzSeq 0 (1 - α) 1 k * (1 - α) ^ (k - 1)) =
        -1 := by
    rw [tsum_eq_single 1]
    · simp
    · intro k hk
      rcases k with _ | _ | k
      · simp
      · exact absurd rfl hk
      · rw [hzero (k + 2) (by omega), mul_zero, zero_mul]
  exact ⟨h1, h2, by linarith⟩

/-- Counterexample showing that a regular Sturm–Liouville problem on `[0, 1]` can admit a negative
eigenvalue `lam = -1` whose eigenfunction `Real.exp` cannot be represented as
`fun x ↦ C * Real.cos (μ * x) + D * Real.sin (μ * x)` for any real `μ, C, D`. -/
theorem exists_neg_eigenvalue_not_trig :
    ∃ A₁₁ A₁₂ A₂₁ A₂₂ lam : ℝ, ∃ y : ℝ → ℝ,
      lam < 0 ∧ IsRegularSLBC A₁₁ A₁₂ A₂₁ A₂₂ ∧
        IsSLEigenpair A₁₁ A₁₂ A₂₁ A₂₂ lam y ∧
        (∀ α : ℝ, slCharDet α A₁₁ A₁₂ A₂₁ A₂₂ lam = 0) ∧
        ¬∃ μ C D : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          y x = C * Real.cos (μ * x) + D * Real.sin (μ * x) := by
  refine ⟨1, -1, 1, -1, -1, Real.exp, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩
  · refine ⟨Real.contDiff_exp.contDiffOn, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hexp2 : ContDiffAt ℝ (2 : ℕ) Real.exp x := Real.contDiff_exp.contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hexp2 hx]
      have h2 : iteratedDeriv 2 Real.exp x = Real.exp x := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp,
          Real.deriv_exp]
      rw [h2]
      ring
    · have hud0 : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
        uniqueDiffOn_Icc zero_lt_one _ (Set.left_mem_Icc.mpr zero_le_one)
      rw [(Real.hasDerivAt_exp 0).hasDerivWithinAt.derivWithin hud0]
      ring
    · have hud1 : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 1 :=
        uniqueDiffOn_Icc zero_lt_one _ (Set.right_mem_Icc.mpr zero_le_one)
      rw [(Real.hasDerivAt_exp 1).hasDerivWithinAt.derivWithin hud1]
      ring
    · exact ⟨0, Set.left_mem_Icc.mpr zero_le_one, Real.exp_ne_zero 0⟩
  · intro α
    rw [slCharDet_eq, show (-1 : ℝ) = -(1 ^ 2) by norm_num, cosSeries_neg_sq,
      sinSeries_neg_sq one_ne_zero]
    ring
  · rintro ⟨μ, C, D, hrepr⟩
    have hderiv_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        Real.exp x = -C * μ * Real.sin (μ * x) + D * μ * Real.cos (μ * x) := by
      intro x hx
      have hcongr : derivWithin Real.exp (Set.Icc 0 1) x =
          derivWithin (fun t ↦ C * Real.cos (μ * t) + D * Real.sin (μ * t)) (Set.Icc 0 1) x :=
        derivWithin_congr hrepr (hrepr x (Set.Ioo_subset_Icc_self hx))
      have hud : UniqueDiffWithinAt ℝ (Set.Icc 0 1) x :=
        uniqueDiffOn_Icc zero_lt_one x (Set.Ioo_subset_Icc_self hx)
      rw [(Real.hasDerivAt_exp x).hasDerivWithinAt.derivWithin hud] at hcongr
      have hd : HasDerivAt (fun t ↦ C * Real.cos (μ * t) + D * Real.sin (μ * t))
          (-C * μ * Real.sin (μ * x) + D * μ * Real.cos (μ * x)) x := by
        have h1 : HasDerivAt (fun t ↦ C * Real.cos (μ * t))
            (C * (-Real.sin (μ * x) * (μ * 1))) x :=
          ((Real.hasDerivAt_cos (μ * x)).comp x ((hasDerivAt_id x).const_mul μ)).const_mul C
        have h2 : HasDerivAt (fun t ↦ D * Real.sin (μ * t))
            (D * (Real.cos (μ * x) * (μ * 1))) x :=
          ((Real.hasDerivAt_sin (μ * x)).comp x ((hasDerivAt_id x).const_mul μ)).const_mul D
        exact (h1.fun_add h2).congr_deriv (by ring)
      rw [hd.hasDerivWithinAt.derivWithin hud] at hcongr
      exact hcongr
    have h2_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        Real.exp x = -μ ^ 2 * (C * Real.cos (μ * x) + D * Real.sin (μ * x)) := by
      intro x hx
      have hcongr : derivWithin Real.exp (Set.Ioo 0 1) x =
          derivWithin (fun t ↦ -C * μ * Real.sin (μ * t) + D * μ * Real.cos (μ * t))
            (Set.Ioo 0 1) x :=
        derivWithin_congr hderiv_eq (hderiv_eq x hx)
      have hud : UniqueDiffWithinAt ℝ (Set.Ioo 0 1) x := isOpen_Ioo.uniqueDiffWithinAt hx
      rw [(Real.hasDerivAt_exp x).hasDerivWithinAt.derivWithin hud] at hcongr
      have hd : HasDerivAt (fun t ↦ -C * μ * Real.sin (μ * t) + D * μ * Real.cos (μ * t))
          (-μ ^ 2 * (C * Real.cos (μ * x) + D * Real.sin (μ * x))) x := by
        have h1 : HasDerivAt (fun t ↦ -C * μ * Real.sin (μ * t))
            (-C * μ * (Real.cos (μ * x) * (μ * 1))) x :=
          ((Real.hasDerivAt_sin (μ * x)).comp x
            ((hasDerivAt_id x).const_mul μ)).const_mul (-C * μ)
        have h2 : HasDerivAt (fun t ↦ D * μ * Real.cos (μ * t))
            (D * μ * (-Real.sin (μ * x) * (μ * 1))) x :=
          ((Real.hasDerivAt_cos (μ * x)).comp x ((hasDerivAt_id x).const_mul μ)).const_mul (D * μ)
        exact (h1.fun_add h2).congr_deriv (by ring)
      rw [hd.hasDerivWithinAt.derivWithin hud] at hcongr
      exact hcongr
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have he1 := hrepr (1 / 2) (Set.Ioo_subset_Icc_self hhalf)
    have he2 := h2_eq (1 / 2) hhalf
    rw [← he1] at he2
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos (1 / 2)
    have hmu_sq : 0 ≤ μ ^ 2 := sq_nonneg μ
    nlinarith

/-- Exact right-boundary linear equation at `x = 1` for `y(x) = C cos(μ x) + D sin(μ x)`:
`A₂₁ y(1) + A₂₂ y'(1) = (A₂₁ cos μ - μ A₂₂ sin μ) C + (A₂₁ sin μ + μ A₂₂ cos μ) D`. -/
theorem sl_right_bc_trig_coeffs (A₂₁ A₂₂ μ C D : ℝ) :
    let y : ℝ → ℝ := fun x ↦ C * Real.cos (μ * x) + D * Real.sin (μ * x)
    A₂₁ * y 1 + A₂₂ * deriv y 1 =
      (A₂₁ * Real.cos μ - μ * A₂₂ * Real.sin μ) * C +
        (A₂₁ * Real.sin μ + μ * A₂₂ * Real.cos μ) * D := by
  intro y
  have hd : HasDerivAt y (-C * μ * Real.sin (μ * 1) + D * μ * Real.cos (μ * 1)) 1 := by
    have h1 : HasDerivAt (fun t ↦ C * Real.cos (μ * t))
        (C * (-Real.sin (μ * 1) * (μ * 1))) 1 :=
      ((Real.hasDerivAt_cos (μ * 1)).comp (1 : ℝ)
        ((hasDerivAt_id (1 : ℝ)).const_mul μ)).const_mul C
    have h2 : HasDerivAt (fun t ↦ D * Real.sin (μ * t))
        (D * (Real.cos (μ * 1) * (μ * 1))) 1 :=
      ((Real.hasDerivAt_sin (μ * 1)).comp (1 : ℝ)
        ((hasDerivAt_id (1 : ℝ)).const_mul μ)).const_mul D
    exact (h1.fun_add h2).congr_deriv (by ring)
  rw [hd.deriv]
  dsimp [y]
  simp only [mul_one]
  ring

/-- Counterexample at `A₂₁ = 1, A₂₂ = 0, μ = π / 2, C = 0, D = 1` showing that duplicating the
`C`-coefficient `(A₂₁ cos μ - μ A₂₂ sin μ)` onto `D` yields `0` even though
`A₂₁ y(1) + A₂₂ y'(1) = 1 ≠ 0`. -/
theorem counterexample_sl_right_bc_typo :
    let A₂₁ : ℝ := 1
    let A₂₂ : ℝ := 0
    let μ : ℝ := Real.pi / 2
    let C : ℝ := 0
    let D : ℝ := 1
    let y : ℝ → ℝ := fun x ↦ C * Real.cos (μ * x) + D * Real.sin (μ * x)
    (A₂₁ * Real.cos μ - μ * A₂₂ * Real.sin μ) * C +
        (A₂₁ * Real.cos μ - μ * A₂₂ * Real.sin μ) * D = 0 ∧
      A₂₁ * y 1 + A₂₂ * deriv y 1 = 1 := by
  intro A₂₁ A₂₂ μ C D y
  rw [sl_right_bc_trig_coeffs]
  simp [A₂₁, A₂₂, μ, C, D, Real.cos_pi_div_two, Real.sin_pi_div_two]

end Example2Errata

end Papers.arxiv_1507_03803.DiffTransform
