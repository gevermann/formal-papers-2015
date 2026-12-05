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

/-!
# Boundary-Value Problem Justification for the α-Parameterized DTM

Formalization of Section 4, Example 1 of K. Aydemir and O. Sh. Mukhtarov,
*$\alpha$-Parameterized Differential Transform Method* (`arXiv:1507.03803v1`, `Submision.tex`,
lines 457–515), covering the exact Dirichlet boundary-value problem `y'' + μ^2 y = 0` on `[0, 1]`,
the $\alpha$-p differential transform recurrence, infinite-order $\alpha$-p DTM recovery of
`sin(μ x) / sin μ`, and the `N = 5` truncated $\alpha$-p DTM polynomial system and Cramer formulas.

## Main declarations

- **Exact Dirichlet boundary-value problem**:
  `Papers.arxiv_1507_03803.DiffTransform.IsBVP1Sol`,
  `Papers.arxiv_1507_03803.DiffTransform.isBVP1Sol_def`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1ExactSol`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1ExactSol_def`,
  `Papers.arxiv_1507_03803.DiffTransform.isBVP1Sol_bvp1ExactSol`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1_eq_bvp1ExactSol`,
  `Papers.arxiv_1507_03803.DiffTransform.not_exists_isBVP1Sol_of_sin_eq_zero`,
  `Papers.arxiv_1507_03803.DiffTransform.isBVP1Sol_zero_iff`,
  `Papers.arxiv_1507_03803.DiffTransform.isHelmholtzRecurrence_alphaDTM_of_isBVP1Sol`.
- **Infinite-order α-p DTM boundary-value recovery**:
  `Papers.arxiv_1507_03803.DiffTransform.bvp1InfiniteA`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1InfiniteA_def`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1InfiniteB`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1InfiniteB_def`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaInverseDTM_bvp1Infinite_bc`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaInverseDTM_bvp1Infinite_eq_exact`.
- **`N = 5` truncated α-p DTM approximation and Cramer system**:
  `Papers.arxiv_1507_03803.DiffTransform.bvp1Approx5`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1Approx5_def`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1Approx5_eq`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1Approx5_zero_eq_sum`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1Approx5_one_eq_sum`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1DetPoly5`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1DetPoly5_def`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1Det5_mul_eq_bvp1DetPoly5`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1ExactA5`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1ExactA5_def`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1ExactB5`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1ExactB5_def`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1Approx5_bc_of_exact5`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1Approx5_bc_unique`,
  `Papers.arxiv_1507_03803.DiffTransform.bvp1DetPoly5_half_one_ne_zero`.

## Source correspondence

From `Submision.tex` (`arXiv:1507.03803v1`, Section 4, Example 1, lines 457–515):
- Dirichlet problem (Eqs. (12)–(13)) and exact solution (Eq. (14)) `y(x) = sin(μ x) / sin μ`:
  `IsBVP1Sol`, `bvp1ExactSol`, `isBVP1Sol_bvp1ExactSol`, `bvp1_eq_bvp1ExactSol`,
  `not_exists_isBVP1Sol_of_sin_eq_zero`, `isBVP1Sol_zero_iff`.
- Transformed recurrence (Eqs. (15)–(16)) and boundary conditions (Eq. (17)):
  `isHelmholtzRecurrence_alphaDTM_of_isBVP1Sol`, `bvp1InfiniteA`, `bvp1InfiniteB`,
  `alphaInverseDTM_bvp1Infinite_bc`, `alphaInverseDTM_bvp1Infinite_eq_exact`,
  `bvp1Approx5_zero_eq_sum`, `bvp1Approx5_one_eq_sum`.
- `N = 5` approximate solution (Eq. (18)): `bvp1Approx5`, `bvp1Approx5_eq`.
- `N = 5` Cramer coefficients (Eqs. (19)–(20) with `x₀ = x_α = 1 - α`):
  `bvp1DetPoly5`, `bvp1Det5_mul_eq_bvp1DetPoly5`, `bvp1ExactA5`, `bvp1ExactB5`,
  `bvp1Approx5_bc_of_exact5`, `bvp1Approx5_bc_unique`, `bvp1DetPoly5_half_one_ne_zero`.

## Implementation notes

In Eqs. (19)–(20), `x₀` denotes the expansion center `x_α = 1 - α`, and the printed formulas
`(2880 (P(x₀, μ))⁻¹) × (...)` coincide identically with the exact Cramer solution `bvp1ExactA5`
and `bvp1ExactB5`.
-/

@[expose] public section

open scoped ContDiff Nat Topology

namespace Papers.arxiv_1507_03803.DiffTransform

section ExactBVP

/-- Predicate stating that `y : ℝ → ℝ` is a `C^2` solution on `[0, 1]` of the Dirichlet boundary
value problem `y'' + μ ^ 2 * y = 0` with `y 0 = 0` and `y 1 = 1`. -/
def IsBVP1Sol (μ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 y (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc 0 1, iteratedDerivWithin 2 y (Set.Icc 0 1) x + μ ^ 2 * y x = 0) ∧
    y 0 = 0 ∧ y 1 = 1

/-- Unfolding lemma for `IsBVP1Sol`. -/
theorem isBVP1Sol_def (μ : ℝ) (y : ℝ → ℝ) :
    IsBVP1Sol μ y ↔
      ContDiffOn ℝ 2 y (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc 0 1, iteratedDerivWithin 2 y (Set.Icc 0 1) x + μ ^ 2 * y x = 0) ∧
        y 0 = 0 ∧ y 1 = 1 :=
  Iff.rfl

/-- Exact analytical candidate solution `y(x) = sin(μ * x) / sin μ` of the Dirichlet problem
`y'' + μ ^ 2 * y = 0`, `y(0) = 0`, `y(1) = 1`. -/
noncomputable def bvp1ExactSol (μ x : ℝ) : ℝ :=
  Real.sin (μ * x) / Real.sin μ

/-- Unfolding lemma for `bvp1ExactSol`. -/
theorem bvp1ExactSol_def (μ x : ℝ) :
    bvp1ExactSol μ x = Real.sin (μ * x) / Real.sin μ :=
  rfl

/-- Whenever `Real.sin μ ≠ 0`, `bvp1ExactSol μ` satisfies `IsBVP1Sol μ`. -/
theorem isBVP1Sol_bvp1ExactSol {μ : ℝ} (hsin : Real.sin μ ≠ 0) :
    IsBVP1Sol μ (bvp1ExactSol μ) := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    simp at hsin
  have hcd : ContDiff ℝ ∞ (bvp1ExactSol μ) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const (Real.sin μ)
  refine ⟨hcd.contDiffOn.of_le (by simp), ?_, ?_, ?_⟩
  · intro x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hcd.contDiffAt.of_le (by simp)) hx]
    have hfun : bvp1ExactSol μ = fun t ↦ (Real.sin μ)⁻¹ * (μ * sinSeries (μ ^ 2) t) := by
      ext t
      rw [bvp1ExactSol_def, sinSeries_sq hμ]
      field_simp [hμ]
    have h2 : iteratedDeriv 2 (bvp1ExactSol μ) x =
        (Real.sin μ)⁻¹ * (μ * iteratedDeriv 2 (sinSeries (μ ^ 2)) x) := by
      rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    have hode := iteratedDeriv_two_sinSeries (μ ^ 2) x
    rw [h2, hfun]
    linear_combination (Real.sin μ)⁻¹ * μ * hode
  · simp [bvp1ExactSol_def]
  · simp [bvp1ExactSol_def, div_self hsin]

/-- Uniqueness of solutions to the Dirichlet problem: whenever `Real.sin μ ≠ 0`, any `C^2`
solution `y` of `IsBVP1Sol μ y` coincides with `bvp1ExactSol μ` on `[0, 1]`. -/
theorem bvp1_eq_bvp1ExactSol {μ : ℝ} {y : ℝ → ℝ} (hsin : Real.sin μ ≠ 0) (hy : IsBVP1Sol μ y) :
    ∀ x ∈ Set.Icc 0 1, y x = bvp1ExactSol μ x := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    simp at hsin
  rcases hy with ⟨hcd, hode, hy0, hy1⟩
  obtain ⟨C, D, hrepr⟩ := eq_cos_add_sin_of_ode_sq hμ hcd hode
  have hC : C = 0 := by
    have h0 := hrepr 0 (Set.left_mem_Icc.mpr zero_le_one)
    simpa [hy0] using h0.symm
  have hD : D = (Real.sin μ)⁻¹ := by
    have h1 := hrepr 1 (Set.right_mem_Icc.mpr zero_le_one)
    rw [hy1, hC, zero_mul, zero_add, mul_one] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  intro x hx
  rw [hrepr x hx, hC, hD, zero_mul, zero_add, bvp1ExactSol_def, div_eq_inv_mul, mul_comm]

/-- At nonzero resonant parameters (`μ ≠ 0` with `Real.sin μ = 0`), the Dirichlet boundary-value
problem `IsBVP1Sol μ` admits no solution. -/
theorem not_exists_isBVP1Sol_of_sin_eq_zero {μ : ℝ} (hμ : μ ≠ 0) (hsin : Real.sin μ = 0) :
    ¬∃ y : ℝ → ℝ, IsBVP1Sol μ y := by
  rintro ⟨y, hcd, hode, hy0, hy1⟩
  obtain ⟨C, D, hrepr⟩ := eq_cos_add_sin_of_ode_sq hμ hcd hode
  have hC : C = 0 := by
    have h0 := hrepr 0 (Set.left_mem_Icc.mpr zero_le_one)
    simpa [hy0] using h0.symm
  have h1 := hrepr 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [hy1, hC, zero_mul, zero_add, mul_one, hsin, mul_zero] at h1
  exact one_ne_zero h1

/-- At the degenerate parameter `μ = 0`, `IsBVP1Sol 0 y` holds if and only if `y` is `C^2` on
`[0, 1]` and agrees with the identity function `fun x ↦ x` on `[0, 1]`. -/
theorem isBVP1Sol_zero_iff {y : ℝ → ℝ} :
    IsBVP1Sol 0 y ↔ ContDiffOn ℝ 2 y (Set.Icc 0 1) ∧ ∀ x ∈ Set.Icc 0 1, y x = x := by
  constructor
  · rintro ⟨hcd, hode, hy0, hy1⟩
    refine ⟨hcd, fun x hx ↦ ?_⟩
    have haff := eq_affine_of_ode_zero hcd (fun t ht ↦ by simpa using hode t ht)
    have h1 := haff 1 (Set.right_mem_Icc.mpr zero_le_one)
    rw [hy1, hy0, zero_add, mul_one] at h1
    rw [haff x hx, hy0, ← h1, zero_add, one_mul]
  · rintro ⟨hcd, heq⟩
    refine ⟨hcd, ?_, ?_, ?_⟩
    · intro x hx
      have hcongr : iteratedDerivWithin 2 y (Set.Icc 0 1) x =
          iteratedDerivWithin 2 (id : ℝ → ℝ) (Set.Icc 0 1) x :=
        iteratedDerivWithin_congr heq hx
      have hid : ContDiffAt ℝ (2 : ℕ) (id : ℝ → ℝ) x := contDiff_id.contDiffAt
      rw [hcongr, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hid hx,
        show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      simp
    · exact heq 0 (Set.left_mem_Icc.mpr zero_le_one)
    · exact heq 1 (Set.right_mem_Icc.mpr zero_le_one)

/-- Every solution of `IsBVP1Sol μ y` has an `α`-parameterized differential transform on `[0, 1]`
satisfying the two-step Helmholtz recurrence `IsHelmholtzRecurrence (μ ^ 2)`. -/
theorem isHelmholtzRecurrence_alphaDTM_of_isBVP1Sol {μ : ℝ} {y : ℝ → ℝ}
    (hy : IsBVP1Sol μ y) (α : ℝ) :
    IsHelmholtzRecurrence (μ ^ 2) (alphaDTM y 0 1 α) :=
  isHelmholtzRecurrence_alphaDTM_of_ode zero_le_one hy.2.1

end ExactBVP

section InfiniteAlphaDTM

/-- Exact initial coefficient `A = sin(μ * (1 - α)) / sin μ` for the infinite-order `α`-p DTM
expansion of the Dirichlet problem on `[0, 1]`. -/
noncomputable def bvp1InfiniteA (α μ : ℝ) : ℝ :=
  Real.sin (μ * (1 - α)) / Real.sin μ

/-- Unfolding lemma for `bvp1InfiniteA`. -/
theorem bvp1InfiniteA_def (α μ : ℝ) :
    bvp1InfiniteA α μ = Real.sin (μ * (1 - α)) / Real.sin μ :=
  rfl

/-- Exact first-derivative coefficient `B = μ * cos(μ * (1 - α)) / sin μ` for the infinite-order
`α`-p DTM expansion of the Dirichlet problem on `[0, 1]`. -/
noncomputable def bvp1InfiniteB (α μ : ℝ) : ℝ :=
  μ * Real.cos (μ * (1 - α)) / Real.sin μ

/-- Unfolding lemma for `bvp1InfiniteB`. -/
theorem bvp1InfiniteB_def (α μ : ℝ) :
    bvp1InfiniteB α μ = μ * Real.cos (μ * (1 - α)) / Real.sin μ :=
  rfl

/-- For every `α, x : ℝ`, the infinite-order `α`-p DTM series generated by `helmholtzSeq (μ ^ 2)`
with initial coefficients `bvp1InfiniteA α μ` and `bvp1InfiniteB α μ` equals `bvp1ExactSol μ x`. -/
theorem alphaInverseDTM_bvp1Infinite_eq_exact {μ : ℝ} (hsin : Real.sin μ ≠ 0) (α x : ℝ) :
    alphaInverseDTM (helmholtzSeq (μ ^ 2) (bvp1InfiniteA α μ) (bvp1InfiniteB α μ)) 0 1 α x =
      bvp1ExactSol μ x := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    simp at hsin
  rw [alphaInverseDTM_of_isHelmholtzRecurrence (isHelmholtzRecurrence_helmholtzSeq _ _ _),
    helmholtzSeq_zero, helmholtzSeq_one, alphaCenter_zero_one, cosSeries_sq, sinSeries_sq hμ,
    bvp1InfiniteA_def, bvp1InfiniteB_def, bvp1ExactSol_def]
  have hangle : μ * (1 - α) + μ * (x - (1 - α)) = μ * x := by ring
  rw [← hangle, Real.sin_add]
  field_simp [hμ, hsin]

/-- The infinite-order `α`-p DTM approximation with `bvp1InfiniteA α μ` and `bvp1InfiniteB α μ`
satisfies both Dirichlet boundary conditions `y(0) = 0` and `y(1) = 1`. -/
theorem alphaInverseDTM_bvp1Infinite_bc {μ : ℝ} (hsin : Real.sin μ ≠ 0) (α : ℝ) :
    alphaInverseDTM (helmholtzSeq (μ ^ 2) (bvp1InfiniteA α μ) (bvp1InfiniteB α μ)) 0 1 α 0 = 0 ∧
      alphaInverseDTM (helmholtzSeq (μ ^ 2) (bvp1InfiniteA α μ) (bvp1InfiniteB α μ)) 0 1 α 1 =
        1 := by
  rw [alphaInverseDTM_bvp1Infinite_eq_exact hsin α 0,
    alphaInverseDTM_bvp1Infinite_eq_exact hsin α 1]
  simp [bvp1ExactSol_def, div_self hsin]

end InfiniteAlphaDTM

section TruncatedOrder5

/-- `N = 5` truncated `α`-p DTM approximation for `y'' + μ ^ 2 * y = 0` on `[0, 1]`. -/
noncomputable def bvp1Approx5 (α μ A B x : ℝ) : ℝ :=
  alphaInverseDTMTrunc (helmholtzSeq (μ ^ 2) A B) 0 1 α 5 x

/-- Unfolding lemma for `bvp1Approx5`. -/
theorem bvp1Approx5_def (α μ A B x : ℝ) :
    bvp1Approx5 α μ A B x = alphaInverseDTMTrunc (helmholtzSeq (μ ^ 2) A B) 0 1 α 5 x :=
  rfl

/-- Explicit 6-term polynomial expansion of `bvp1Approx5` centered at `x_α = 1 - α`. -/
theorem bvp1Approx5_eq (α μ A B x : ℝ) :
    bvp1Approx5 α μ A B x =
      A + (x - (1 - α)) * B - μ ^ 2 * (x - (1 - α)) ^ 2 * A / 2 -
        μ ^ 2 * (x - (1 - α)) ^ 3 * B / 6 + μ ^ 4 * (x - (1 - α)) ^ 4 * A / 24 +
        μ ^ 4 * (x - (1 - α)) ^ 5 * B / 120 := by
  rw [bvp1Approx5_def, alphaInverseDTMTrunc_def, alphaCenter_zero_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : helmholtzSeq (μ ^ 2) A B 0 = A := helmholtzSeq_zero _ _ _
  have h1 : helmholtzSeq (μ ^ 2) A B 1 = B := helmholtzSeq_one _ _ _
  have h2 : helmholtzSeq (μ ^ 2) A B 2 = A * (-(μ ^ 2)) ^ 1 / (2 * 1)! :=
    helmholtzSeq_two_mul _ _ _ 1
  have h3 : helmholtzSeq (μ ^ 2) A B 3 = B * (-(μ ^ 2)) ^ 1 / (2 * 1 + 1)! :=
    helmholtzSeq_two_mul_add_one _ _ _ 1
  have h4 : helmholtzSeq (μ ^ 2) A B 4 = A * (-(μ ^ 2)) ^ 2 / (2 * 2)! :=
    helmholtzSeq_two_mul _ _ _ 2
  have h5 : helmholtzSeq (μ ^ 2) A B 5 = B * (-(μ ^ 2)) ^ 2 / (2 * 2 + 1)! :=
    helmholtzSeq_two_mul_add_one _ _ _ 2
  rw [h0, h1, h2, h3, h4, h5]
  norm_num [Nat.factorial]
  ring

/-- Transformed left boundary evaluation of `bvp1Approx5` at `x = 0` as a finite sum in
`(α - 1) ^ k`. -/
theorem bvp1Approx5_zero_eq_sum (α μ A B : ℝ) :
    bvp1Approx5 α μ A B 0 =
      ∑ k ∈ Finset.range 6, helmholtzSeq (μ ^ 2) A B k * (α - 1) ^ k := by
  rw [bvp1Approx5_def, alphaInverseDTMTrunc_def, alphaCenter_zero_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Transformed right boundary evaluation of `bvp1Approx5` at `x = 1` as a finite sum in
`α ^ k`. -/
theorem bvp1Approx5_one_eq_sum (α μ A B : ℝ) :
    bvp1Approx5 α μ A B 1 =
      ∑ k ∈ Finset.range 6, helmholtzSeq (μ ^ 2) A B k * α ^ k := by
  rw [bvp1Approx5_def, alphaInverseDTMTrunc_def, alphaCenter_zero_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private noncomputable def bvp1M11 (α μ : ℝ) : ℝ :=
  1 - μ ^ 2 * (α - 1) ^ 2 / 2 + μ ^ 4 * (α - 1) ^ 4 / 24

private noncomputable def bvp1M12 (α μ : ℝ) : ℝ :=
  (α - 1) - μ ^ 2 * (α - 1) ^ 3 / 6 + μ ^ 4 * (α - 1) ^ 5 / 120

private noncomputable def bvp1M21 (α μ : ℝ) : ℝ :=
  1 - μ ^ 2 * α ^ 2 / 2 + μ ^ 4 * α ^ 4 / 24

private noncomputable def bvp1M22 (α μ : ℝ) : ℝ :=
  α - μ ^ 2 * α ^ 3 / 6 + μ ^ 4 * α ^ 5 / 120

private theorem bvp1Approx5_zero_eq (α μ A B : ℝ) :
    bvp1Approx5 α μ A B 0 = bvp1M11 α μ * A + bvp1M12 α μ * B := by
  rw [bvp1Approx5_eq]
  simp only [bvp1M11, bvp1M12]
  ring

private theorem bvp1Approx5_one_eq (α μ A B : ℝ) :
    bvp1Approx5 α μ A B 1 = bvp1M21 α μ * A + bvp1M22 α μ * B := by
  rw [bvp1Approx5_eq]
  simp only [bvp1M21, bvp1M22]
  ring

/-- Integer-coefficient determinant polynomial `P(x₀, μ)` of the `N = 5` Dirichlet boundary system,
evaluated at `x₀ = 1 - α`. -/
def bvp1DetPoly5 (x₀ μ : ℝ) : ℝ :=
  x₀ ^ 4 * μ ^ 8 - 4 * x₀ ^ 5 * μ ^ 8 + 6 * x₀ ^ 6 * μ ^ 8 + 24 * μ ^ 4 -
    4 * x₀ ^ 7 * μ ^ 8 - 480 * μ ^ 2 + x₀ ^ 8 * μ ^ 8 + 2880 - 12 * x₀ ^ 2 * μ ^ 6 +
    40 * x₀ ^ 3 * μ ^ 6 - 60 * x₀ ^ 4 * μ ^ 6 + 48 * x₀ ^ 5 * μ ^ 6 - 16 * x₀ ^ 6 * μ ^ 6

/-- Unfolding lemma for `bvp1DetPoly5`. -/
theorem bvp1DetPoly5_def (x₀ μ : ℝ) :
    bvp1DetPoly5 x₀ μ =
      x₀ ^ 4 * μ ^ 8 - 4 * x₀ ^ 5 * μ ^ 8 + 6 * x₀ ^ 6 * μ ^ 8 + 24 * μ ^ 4 -
        4 * x₀ ^ 7 * μ ^ 8 - 480 * μ ^ 2 + x₀ ^ 8 * μ ^ 8 + 2880 - 12 * x₀ ^ 2 * μ ^ 6 +
        40 * x₀ ^ 3 * μ ^ 6 - 60 * x₀ ^ 4 * μ ^ 6 + 48 * x₀ ^ 5 * μ ^ 6 - 16 * x₀ ^ 6 * μ ^ 6 :=
  rfl

/-- Exact polynomial identity linking the `2 × 2` Cramer determinant of the `N = 5` boundary system
to `bvp1DetPoly5 (1 - α) μ`: `2880 * det = bvp1DetPoly5 (1 - α) μ`. -/
theorem bvp1Det5_mul_eq_bvp1DetPoly5 (α μ : ℝ) :
    2880 *
        ((1 - μ ^ 2 * (α - 1) ^ 2 / 2 + μ ^ 4 * (α - 1) ^ 4 / 24) *
            (α - μ ^ 2 * α ^ 3 / 6 + μ ^ 4 * α ^ 5 / 120) -
          ((α - 1) - μ ^ 2 * (α - 1) ^ 3 / 6 + μ ^ 4 * (α - 1) ^ 5 / 120) *
            (1 - μ ^ 2 * α ^ 2 / 2 + μ ^ 4 * α ^ 4 / 24)) =
      bvp1DetPoly5 (1 - α) μ := by
  rw [bvp1DetPoly5_def]
  ring

/-- Exact Cramer-rule coefficient `A = (2880 * P(1 - α, μ)⁻¹) * (x₀ - μ² x₀³ / 6 + μ⁴ x₀⁵ / 120)`
solving the `N = 5` boundary system with `x₀ = 1 - α`. -/
noncomputable def bvp1ExactA5 (α μ : ℝ) : ℝ :=
  (2880 * (bvp1DetPoly5 (1 - α) μ)⁻¹) *
    ((1 - α) - μ ^ 2 * (1 - α) ^ 3 / 6 + μ ^ 4 * (1 - α) ^ 5 / 120)

/-- Unfolding lemma for `bvp1ExactA5`. -/
theorem bvp1ExactA5_def (α μ : ℝ) :
    bvp1ExactA5 α μ =
      (2880 * (bvp1DetPoly5 (1 - α) μ)⁻¹) *
        ((1 - α) - μ ^ 2 * (1 - α) ^ 3 / 6 + μ ^ 4 * (1 - α) ^ 5 / 120) :=
  rfl

/-- Exact Cramer-rule coefficient `B = (2880 * P(1 - α, μ)⁻¹) * (1 - μ² x₀² / 2 + μ⁴ x₀⁴ / 24)`
solving the `N = 5` boundary system with `x₀ = 1 - α`. -/
noncomputable def bvp1ExactB5 (α μ : ℝ) : ℝ :=
  (2880 * (bvp1DetPoly5 (1 - α) μ)⁻¹) *
    (1 - μ ^ 2 * (1 - α) ^ 2 / 2 + μ ^ 4 * (1 - α) ^ 4 / 24)

/-- Unfolding lemma for `bvp1ExactB5`. -/
theorem bvp1ExactB5_def (α μ : ℝ) :
    bvp1ExactB5 α μ =
      (2880 * (bvp1DetPoly5 (1 - α) μ)⁻¹) *
        (1 - μ ^ 2 * (1 - α) ^ 2 / 2 + μ ^ 4 * (1 - α) ^ 4 / 24) :=
  rfl

/-- Whenever `bvp1DetPoly5 (1 - α) μ ≠ 0`, the exact Cramer constants `bvp1ExactA5 α μ` and
`bvp1ExactB5 α μ` satisfy both `N = 5` boundary conditions `bvp1Approx5 α μ A B 0 = 0` and
`bvp1Approx5 α μ A B 1 = 1`. -/
theorem bvp1Approx5_bc_of_exact5 {α μ : ℝ} (hdet : bvp1DetPoly5 (1 - α) μ ≠ 0) :
    bvp1Approx5 α μ (bvp1ExactA5 α μ) (bvp1ExactB5 α μ) 0 = 0 ∧
      bvp1Approx5 α μ (bvp1ExactA5 α μ) (bvp1ExactB5 α μ) 1 = 1 := by
  rw [bvp1Approx5_zero_eq, bvp1Approx5_one_eq, bvp1ExactA5_def, bvp1ExactB5_def]
  simp only [bvp1M11, bvp1M12, bvp1M21, bvp1M22]
  have hpoly := bvp1Det5_mul_eq_bvp1DetPoly5 α μ
  constructor
  · field_simp [hdet]
    ring
  · field_simp [hdet]
    linarith [show 2880 * ((1 - μ ^ 2 * (α - 1) ^ 2 / 2 + μ ^ 4 * (α - 1) ^ 4 / 24) *
        (α - μ ^ 2 * α ^ 3 / 6 + μ ^ 4 * α ^ 5 / 120) -
        ((α - 1) - μ ^ 2 * (α - 1) ^ 3 / 6 + μ ^ 4 * (α - 1) ^ 5 / 120) *
        (1 - μ ^ 2 * α ^ 2 / 2 + μ ^ 4 * α ^ 4 / 24)) =
      (1 - μ ^ 2 * α ^ 2 / 2 + μ ^ 4 * α ^ 4 / 24) *
        (2880 * ((1 - α) - μ ^ 2 * (1 - α) ^ 3 / 6 + μ ^ 4 * (1 - α) ^ 5 / 120)) +
        (α - μ ^ 2 * α ^ 3 / 6 + μ ^ 4 * α ^ 5 / 120) *
        (2880 * (1 - μ ^ 2 * (1 - α) ^ 2 / 2 + μ ^ 4 * (1 - α) ^ 4 / 24)) by ring]

/-- Uniqueness of `(A, B)` solving the `N = 5` boundary system when `bvp1DetPoly5 (1 - α) μ ≠ 0`. -/
theorem bvp1Approx5_bc_unique {α μ A B : ℝ} (hdet : bvp1DetPoly5 (1 - α) μ ≠ 0)
    (hbc0 : bvp1Approx5 α μ A B 0 = 0) (hbc1 : bvp1Approx5 α μ A B 1 = 1) :
    A = bvp1ExactA5 α μ ∧ B = bvp1ExactB5 α μ := by
  rw [bvp1Approx5_zero_eq] at hbc0
  rw [bvp1Approx5_one_eq] at hbc1
  have hdet' : 2880 * (bvp1M11 α μ * bvp1M22 α μ - bvp1M12 α μ * bvp1M21 α μ) =
      bvp1DetPoly5 (1 - α) μ := bvp1Det5_mul_eq_bvp1DetPoly5 α μ
  constructor
  · have hA : (bvp1M11 α μ * bvp1M22 α μ - bvp1M12 α μ * bvp1M21 α μ) * A = -bvp1M12 α μ := by
      linear_combination bvp1M22 α μ * hbc0 - bvp1M12 α μ * hbc1
    have hneg : -2880 * bvp1M12 α μ =
        2880 * ((1 - α) - μ ^ 2 * (1 - α) ^ 3 / 6 + μ ^ 4 * (1 - α) ^ 5 / 120) := by
      simp only [bvp1M12]
      ring
    have hmul : A * bvp1DetPoly5 (1 - α) μ =
        2880 * ((1 - α) - μ ^ 2 * (1 - α) ^ 3 / 6 + μ ^ 4 * (1 - α) ^ 5 / 120) := by
      linear_combination -A * hdet' + 2880 * hA + hneg
    rw [bvp1ExactA5_def, mul_assoc, mul_comm (bvp1DetPoly5 (1 - α) μ)⁻¹, ← mul_assoc,
      ← div_eq_mul_inv, eq_div_iff hdet]
    exact hmul
  · have hB : (bvp1M11 α μ * bvp1M22 α μ - bvp1M12 α μ * bvp1M21 α μ) * B = bvp1M11 α μ := by
      linear_combination -bvp1M21 α μ * hbc0 + bvp1M11 α μ * hbc1
    have hpos : 2880 * bvp1M11 α μ =
        2880 * (1 - μ ^ 2 * (1 - α) ^ 2 / 2 + μ ^ 4 * (1 - α) ^ 4 / 24) := by
      simp only [bvp1M11]
      ring
    have hmul : B * bvp1DetPoly5 (1 - α) μ =
        2880 * (1 - μ ^ 2 * (1 - α) ^ 2 / 2 + μ ^ 4 * (1 - α) ^ 4 / 24) := by
      linear_combination -B * hdet' + 2880 * hB + hpos
    rw [bvp1ExactB5_def, mul_assoc, mul_comm (bvp1DetPoly5 (1 - α) μ)⁻¹, ← mul_assoc,
      ← div_eq_mul_inv, eq_div_iff hdet]
    exact hmul

/-- Non-vacuity witness at `α = 1 / 2`, `μ = 1`: the `N = 5` determinant polynomial is nonzero
and `bvp1ExactA5 (1 / 2) 1`, `bvp1ExactB5 (1 / 2) 1` solve the boundary system. -/
theorem bvp1DetPoly5_half_one_ne_zero :
    bvp1DetPoly5 (1 - 1 / 2) 1 ≠ 0 ∧
      bvp1Approx5 (1 / 2) 1 (bvp1ExactA5 (1 / 2) 1) (bvp1ExactB5 (1 / 2) 1) 0 = 0 ∧
      bvp1Approx5 (1 / 2) 1 (bvp1ExactA5 (1 / 2) 1) (bvp1ExactB5 (1 / 2) 1) 1 = 1 := by
  have hdet : bvp1DetPoly5 (1 - 1 / 2) 1 ≠ 0 := by
    rw [bvp1DetPoly5_def]
    norm_num
  exact ⟨hdet, bvp1Approx5_bc_of_exact5 hdet⟩

end TruncatedOrder5

end Papers.arxiv_1507_03803.DiffTransform
