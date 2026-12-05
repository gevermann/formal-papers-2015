module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, David W. Casbeer, Meir
   Pachter, "Active Target Defense Differential Game with a Fast Defender", arXiv:1502.02747 (v1),
   https://arxiv.org/abs/1502.02747. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_1502_02747.PolarGameSetup

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact

/-!
# Active Target Defense Differential Game: Polar Sextic Polynomial

This module formalizes the polar objectives `outsidePolarCost` and `insidePolarCost`, the exact
sixth-order complex exponential polynomial `interceptionSexticPoly` characterizing optimal
interception angles on the Defender–Attacker Apollonius circle, its non-triviality and root-count
bound `≤ 6`, and the optimal polar angle characterizations in both regimes in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-1502.02747».outsidePolarCost`,
  `Papers.«arxiv-1502.02747».insidePolarCost`: center-based polar cost functions for the
  outside-circle and inside-circle games.
* `Papers.«arxiv-1502.02747».interceptionSexticExpr`,
  `Papers.«arxiv-1502.02747».interceptionSexticPoly`,
  `Papers.«arxiv-1502.02747».interceptionSexticExpr_eq_factored`,
  `Papers.«arxiv-1502.02747».interceptionSexticExpr_exp_eq_zero_iff`,
  `Papers.«arxiv-1502.02747».interceptionSexticPoly_ne_zero`,
  `Papers.«arxiv-1502.02747».card_roots_interceptionSexticPoly_le_six`: exact algebraic equivalence
  between the squared trigonometric stationarity equations and the nonzero sixth-order complex
  polynomial.
* `Papers.«arxiv-1502.02747».exists_outsideOptimalPolarAngle`,
  `Papers.«arxiv-1502.02747».exists_insideOptimalPolarAngle`: existence of an optimal polar angle
  `φ* ∈ (-π, π]` satisfying first-order stationarity and the sextic root equation.

## Source correspondence

* Section V-A, Theorem 1 (`eq:fderJ2`, `eq:Jvp`, `eq:fdervp`, `eq:fdervp2`, `eq:fderJ`):
  `outsidePolarCost`, `hasDerivAt_outsidePolarCost`, `deriv_outsidePolarCost_eq_zero_iff`,
  `interceptionSexticExpr`, `interceptionSexticPoly`, `interceptionSexticExpr_eq_factored`,
  `interceptionSexticExpr_exp_eq_zero_iff`, `interceptionSexticPoly_ne_zero`,
  `card_roots_interceptionSexticPoly_le_six`, `exists_outsideOptimalPolarAngle`.
* Section V-B, Theorem 2 (`eq:Jvpin`, `eq:fdervpin`): `insidePolarCost`,
  `hasDerivAt_insidePolarCost`, `deriv_insidePolarCost_eq_zero_iff`,
  `exists_insideOptimalPolarAngle`.

## Formalization Notes

* In Section V, Equations (43) and (49), the displayed expressions for `dJ/dφ` omit the common
  positive radius factor `r_A` in the numerators; because `r_A > 0` for `x_A > 0` and `0 < γ < 1`,
  dividing `dJ/dφ = 0` by `r_A` leaves stationarity Equation (44) and the resulting sextic
  Equation (41) unchanged.
-/

@[expose] public section

open scoped Affine EuclideanSpace Real Polynomial

namespace Papers.arxiv_1502_02747

/-! ### Polar Cost Objectives and Sixth-Order Complex Exponential Polynomial -/

/-- Polar objective `J(φ) = √(r_A² + N² - 2 N r_A cos(φ - λ)) + α √(r_A² + M² - 2 M r_A cos φ)`
for the Target-outside-Apollonius-circle interception problem. -/
noncomputable def outsidePolarCost (r_A M N α lam φ : ℝ) : ℝ :=
  Real.sqrt (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam)) +
    α * Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ)

@[simp, grind =] theorem outsidePolarCost_def (r_A M N α lam φ : ℝ) :
    outsidePolarCost r_A M N α lam φ =
      Real.sqrt (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam)) +
        α * Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) := rfl

private theorem polar_radicand_target_eq (x_A x_T y_T γ φ : ℝ) :
    let I := apolloniusPolarPoint x_A γ φ
    let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
    let N := apolloniusTargetCenterDist x_A x_T y_T γ
    let lam := apolloniusTargetAngle x_A x_T y_T γ
    (I 0 - x_T) ^ 2 + (I 1 - y_T) ^ 2 = r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam) := by
  intro I r_A N lam
  obtain ⟨hxT, hyT⟩ := apolloniusTargetCenterDist_mul_cos_sin x_A x_T y_T γ
  have hI0 : I 0 - x_T = N * Real.cos lam - r_A * Real.cos φ := by
    dsimp [I, r_A]; linarith
  have hI1 : I 1 - y_T = r_A * Real.sin φ - N * Real.sin lam := by
    dsimp [I, r_A]; linarith
  rw [hI0, hI1, Real.cos_sub]
  linear_combination N ^ 2 * Real.cos_sq_add_sin_sq lam + r_A ^ 2 * Real.cos_sq_add_sin_sq φ

private theorem polar_radicand_attacker_eq (x_A : ℝ) {γ : ℝ} (hγ : γ ^ 2 ≠ 1) (φ : ℝ) :
    let I := apolloniusPolarPoint x_A γ φ
    let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
    let M := apolloniusAttackerCenterDist x_A γ
    (x_A - I 0) ^ 2 + (I 1) ^ 2 = r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ := by
  intro I r_A M
  have hM := sub_attackerAbscissa_eq_apolloniusAttackerCenterDist x_A hγ
  have hI0 : x_A - I 0 = r_A * Real.cos φ - M := by dsimp [I, r_A, M] at *; linarith
  have hI1 : I 1 = r_A * Real.sin φ := rfl
  rw [hI0, hI1]
  linear_combination r_A ^ 2 * Real.cos_sq_add_sin_sq φ

/-- Exact equivalence between `outsideCartesianCost` at `apolloniusPolarPoint x_A γ φ` and
`outsidePolarCost` whenever `γ ^ 2 ≠ 1`. -/
theorem outsideCartesianCost_apolloniusPolarPoint_eq (x_A x_T y_T : ℝ) {γ : ℝ}
    (hγ : γ ^ 2 ≠ 1) (α φ : ℝ) :
    let I := apolloniusPolarPoint x_A γ φ
    outsideCartesianCost x_A x_T y_T α (I 0) (I 1) =
      outsidePolarCost ((2 * γ / (1 - γ ^ 2)) * x_A) (apolloniusAttackerCenterDist x_A γ)
        (apolloniusTargetCenterDist x_A x_T y_T γ) α
        (apolloniusTargetAngle x_A x_T y_T γ) φ := by
  dsimp only
  rw [outsideCartesianCost_def, outsidePolarCost_def,
    polar_radicand_target_eq x_A x_T y_T γ φ, polar_radicand_attacker_eq x_A hγ φ]

/-- Strict positivity of the law-of-cosines radicand `r_A² + L² - 2 L r_A cos θ` whenever
`0 ≤ r_A`, `0 ≤ L`, and `L ≠ r_A`. -/
theorem cosine_law_radicand_pos {r_A L : ℝ} (hr : 0 ≤ r_A) (hL : 0 ≤ L) (hne : L ≠ r_A)
    (θ : ℝ) : 0 < r_A ^ 2 + L ^ 2 - 2 * L * r_A * Real.cos θ := by
  have hdiff : 0 < (r_A - L) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith [mul_nonneg hL hr]

/-- Exact first derivative of `outsidePolarCost` with respect to `φ` whenever both square-root
radicands are nonzero. -/
theorem hasDerivAt_outsidePolarCost {r_A M N α lam φ : ℝ}
    (hN : r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam) ≠ 0)
    (hM : r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ ≠ 0) :
    HasDerivAt (outsidePolarCost r_A M N α lam)
      (r_A * ((N * Real.sin (φ - lam)) /
          Real.sqrt (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam)) +
        (α * M * Real.sin φ) /
          Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ))) φ := by
  have hsub : HasDerivAt (fun s ↦ s - lam) 1 φ := (hasDerivAt_id φ).sub_const lam
  have hcosN : HasDerivAt (fun s ↦ Real.cos (s - lam)) (-Real.sin (φ - lam)) φ := by
    have hcomp := (Real.hasDerivAt_cos (φ - lam)).comp φ hsub
    simpa [Function.comp_def, mul_one] using hcomp
  have hradN : HasDerivAt (fun s ↦ r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (s - lam))
      (2 * N * r_A * Real.sin (φ - lam)) φ := by
    convert (hasDerivAt_const φ (r_A ^ 2 + N ^ 2)).sub (hcosN.const_mul (2 * N * r_A)) using 1
    ring
  have hradM : HasDerivAt (fun s ↦ r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos s)
      (2 * M * r_A * Real.sin φ) φ := by
    convert (hasDerivAt_const φ (r_A ^ 2 + M ^ 2)).sub
      ((Real.hasDerivAt_cos φ).const_mul (2 * M * r_A)) using 1
    ring
  unfold outsidePolarCost
  convert (hradN.sqrt hN).add ((hradM.sqrt hM).const_mul α) using 1
  field_simp [two_ne_zero]

/-- Stationarity equivalence for `outsidePolarCost` when `r_A ≠ 0` and both radicands are nonzero:
`deriv (outsidePolarCost r_A M N α lam) φ = 0` holds if and only if the `r_A`-rescaled first-order
expression vanishes. -/
theorem deriv_outsidePolarCost_eq_zero_iff {r_A M N α lam φ : ℝ} (hr : r_A ≠ 0)
    (hN : r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam) ≠ 0)
    (hM : r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ ≠ 0) :
    deriv (outsidePolarCost r_A M N α lam) φ = 0 ↔
      (N * Real.sin (φ - lam)) /
          Real.sqrt (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam)) +
        (α * M * Real.sin φ) /
          Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) = 0 := by
  rw [(hasDerivAt_outsidePolarCost hN hM).deriv, mul_eq_zero, or_iff_right hr]

/-- Sixth-order complex polynomial expression in `z = e^{iφ}` (with target angle parameter
`l = e^{iλ}`) characterizing optimal interception points on the Defender–Attacker Apollonius
circle. -/
noncomputable def interceptionSexticExpr (r_A M N α : ℝ) (l z : ℂ) : ℂ :=
  ((N * r_A : ℂ) / l) * (1 - (N : ℂ) / ((α : ℂ) ^ 2 * M * l)) * z ^ 6 +
    (((N : ℂ) / ((α : ℂ) * M * l)) ^ 2 * ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2) -
      (r_A : ℂ) ^ 2 - (N : ℂ) ^ 2) * z ^ 5 +
    (N * r_A : ℂ) * (((N : ℂ) / ((α : ℂ) ^ 2 * M * l ^ 2)) * (2 * l ^ 2 - 1) +
      l - 2 / l) * z ^ 4 +
    2 * ((r_A : ℂ) ^ 2 + (N : ℂ) ^ 2 -
      ((N : ℂ) / ((α : ℂ) * M)) ^ 2 * ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2)) * z ^ 3 +
    (N * r_A : ℂ) * (((N : ℂ) / ((α : ℂ) ^ 2 * M)) * (2 - l ^ 2) -
      2 * l + 1 / l) * z ^ 2 +
    (((N : ℂ) * l / ((α : ℂ) * M)) ^ 2 * ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2) -
      (r_A : ℂ) ^ 2 - (N : ℂ) ^ 2) * z +
    (N * r_A : ℂ) * l * (1 - (N : ℂ) * l / ((α : ℂ) ^ 2 * M))

/-- Definitional formula for `interceptionSexticExpr`. -/
theorem interceptionSexticExpr_def (r_A M N α : ℝ) (l z : ℂ) :
    interceptionSexticExpr r_A M N α l z =
      ((N * r_A : ℂ) / l) * (1 - (N : ℂ) / ((α : ℂ) ^ 2 * M * l)) * z ^ 6 +
        (((N : ℂ) / ((α : ℂ) * M * l)) ^ 2 * ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2) -
          (r_A : ℂ) ^ 2 - (N : ℂ) ^ 2) * z ^ 5 +
        (N * r_A : ℂ) * (((N : ℂ) / ((α : ℂ) ^ 2 * M * l ^ 2)) * (2 * l ^ 2 - 1) +
          l - 2 / l) * z ^ 4 +
        2 * ((r_A : ℂ) ^ 2 + (N : ℂ) ^ 2 -
          ((N : ℂ) / ((α : ℂ) * M)) ^ 2 * ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2)) * z ^ 3 +
        (N * r_A : ℂ) * (((N : ℂ) / ((α : ℂ) ^ 2 * M)) * (2 - l ^ 2) -
          2 * l + 1 / l) * z ^ 2 +
        (((N : ℂ) * l / ((α : ℂ) * M)) ^ 2 * ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2) -
          (r_A : ℂ) ^ 2 - (N : ℂ) ^ 2) * z +
        (N * r_A : ℂ) * l * (1 - (N : ℂ) * l / ((α : ℂ) ^ 2 * M)) := rfl

/-- Formal `Polynomial ℂ` representation of the sixth-order interception polynomial. -/
noncomputable def interceptionSexticPoly (r_A M N α : ℝ) (l : ℂ) : ℂ[X] :=
  Polynomial.C (((N * r_A : ℂ) / l) * (1 - (N : ℂ) / ((α : ℂ) ^ 2 * M * l))) * Polynomial.X ^ 6 +
    Polynomial.C ((((N : ℂ) / ((α : ℂ) * M * l)) ^ 2 * ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2) -
      (r_A : ℂ) ^ 2 - (N : ℂ) ^ 2)) * Polynomial.X ^ 5 +
    Polynomial.C ((N * r_A : ℂ) * (((N : ℂ) / ((α : ℂ) ^ 2 * M * l ^ 2)) * (2 * l ^ 2 - 1) +
      l - 2 / l)) * Polynomial.X ^ 4 +
    Polynomial.C (2 * ((r_A : ℂ) ^ 2 + (N : ℂ) ^ 2 -
      ((N : ℂ) / ((α : ℂ) * M)) ^ 2 * ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2))) * Polynomial.X ^ 3 +
    Polynomial.C ((N * r_A : ℂ) * (((N : ℂ) / ((α : ℂ) ^ 2 * M)) * (2 - l ^ 2) -
      2 * l + 1 / l)) * Polynomial.X ^ 2 +
    Polynomial.C ((((N : ℂ) * l / ((α : ℂ) * M)) ^ 2 * ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2) -
      (r_A : ℂ) ^ 2 - (N : ℂ) ^ 2)) * Polynomial.X +
    Polynomial.C ((N * r_A : ℂ) * l * (1 - (N : ℂ) * l / ((α : ℂ) ^ 2 * M)))

/-- Evaluating `interceptionSexticPoly` at `z : ℂ` yields `interceptionSexticExpr`. -/
@[simp, grind =] theorem eval_interceptionSexticPoly (r_A M N α : ℝ) (l z : ℂ) :
    (interceptionSexticPoly r_A M N α l).eval z = interceptionSexticExpr r_A M N α l z := by
  simp [interceptionSexticPoly, interceptionSexticExpr]

/-- Degree bound `natDegree ≤ 6` for `interceptionSexticPoly`. -/
theorem natDegree_interceptionSexticPoly_le (r_A M N α : ℝ) (l : ℂ) :
    (interceptionSexticPoly r_A M N α l).natDegree ≤ 6 := by
  unfold interceptionSexticPoly
  compute_degree!

/-- Exact Laurent-to-polynomial algebraic identity over `ℂ` connecting `interceptionSexticExpr` to
the complex-exponential stationarity difference whenever `α ≠ 0`, `M ≠ 0`, `l ≠ 0`, and `z ≠ 0`. -/
theorem interceptionSexticExpr_eq_factored {r_A M N α : ℝ} {l z : ℂ}
    (hα : α ≠ 0) (hM : M ≠ 0) (hl : l ≠ 0) (hz : z ≠ 0) :
    interceptionSexticExpr r_A M N α l z =
      (4 / ((α : ℂ) ^ 2 * (M : ℂ) ^ 2)) * z ^ 3 *
        (((N : ℂ) ^ 2 / 4) * (z / l - l / z) ^ 2 *
            ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2 - (M : ℂ) * r_A * (z + 1 / z)) -
          ((α : ℂ) ^ 2 * (M : ℂ) ^ 2 / 4) * (z - 1 / z) ^ 2 *
            ((r_A : ℂ) ^ 2 + (N : ℂ) ^ 2 - (N : ℂ) * r_A * (z / l + l / z))) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  rw [interceptionSexticExpr_def]
  field_simp [hαc, hMc, hl, hz]
  ring

private theorem exp_add_inv_eq_two_cos (θ : ℝ) :
    Complex.exp (θ * Complex.I) + 1 / Complex.exp (θ * Complex.I) = 2 * (Real.cos θ : ℂ) := by
  have h1 : Complex.exp ((-θ : ℝ) * Complex.I) = 1 / Complex.exp (θ * Complex.I) := by
    rw [one_div, ← Complex.exp_neg]; congr 1; push_cast; ring
  rw [← h1, Complex.exp_mul_I, Complex.exp_mul_I]
  norm_cast
  rw [Real.cos_neg, Real.sin_neg]
  push_cast; ring

private theorem exp_sub_inv_sq_eq_neg_four_sin_sq (θ : ℝ) :
    (Complex.exp (θ * Complex.I) - 1 / Complex.exp (θ * Complex.I)) ^ 2 =
      -4 * (Real.sin θ : ℂ) ^ 2 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1 : Complex.exp ((-θ : ℝ) * Complex.I) = 1 / Complex.exp (θ * Complex.I) := by
    rw [one_div, ← Complex.exp_neg]; congr 1; push_cast; ring
  rw [← h1, Complex.exp_mul_I, Complex.exp_mul_I]
  have hc : (Real.cos (-θ) : ℂ) = Real.cos θ := by rw [Real.cos_neg]
  have hs : (Real.sin (-θ) : ℂ) = -(Real.sin θ : ℂ) := by rw [Real.sin_neg, Complex.ofReal_neg]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin] at *
  rw [show Complex.cos ↑(-θ) = Real.cos θ from by exact_mod_cast Real.cos_neg θ,
    show Complex.sin ↑(-θ) = -(Real.sin θ : ℂ) from by exact_mod_cast Real.sin_neg θ,
    show Complex.cos ↑θ = Real.cos θ from (Complex.ofReal_cos θ).symm,
    show Complex.sin ↑θ = Real.sin θ from (Complex.ofReal_sin θ).symm]
  linear_combination 4 * (Real.sin θ : ℂ) ^ 2 * hI2

/-- Equivalence between `interceptionSexticExpr` vanishing at `l = e^{iλ}, z = e^{iφ}` and the
squared trigonometric stationarity equation whenever `α ≠ 0`, `M ≠ 0`, and both radicands are
nonzero. -/
theorem interceptionSexticExpr_exp_eq_zero_iff {r_A M N α lam φ : ℝ}
    (hα : α ≠ 0) (hM : M ≠ 0)
    (hN_rad : r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam) ≠ 0)
    (hM_rad : r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ ≠ 0) :
    interceptionSexticExpr r_A M N α (Complex.exp (lam * Complex.I))
        (Complex.exp (φ * Complex.I)) = 0 ↔
      (N ^ 2 * Real.sin (φ - lam) ^ 2) /
          (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam)) =
        (α ^ 2 * M ^ 2 * Real.sin φ ^ 2) /
          (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) := by
  let l := Complex.exp (lam * Complex.I)
  let z := Complex.exp (φ * Complex.I)
  have hl : l ≠ 0 := Complex.exp_ne_zero _
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hzl : z / l = Complex.exp ((φ - lam : ℝ) * Complex.I) := by
    dsimp [z, l]; rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have hlz : l / z = 1 / Complex.exp ((φ - lam : ℝ) * Complex.I) := by
    rw [← hzl, one_div_div]
  rw [interceptionSexticExpr_eq_factored hα hM hl hz, hzl, hlz,
    exp_add_inv_eq_two_cos φ, exp_sub_inv_sq_eq_neg_four_sin_sq φ,
    exp_add_inv_eq_two_cos (φ - lam), exp_sub_inv_sq_eq_neg_four_sin_sq (φ - lam)]
  have hpref : (4 / ((α : ℂ) ^ 2 * (M : ℂ) ^ 2)) * z ^ 3 ≠ 0 :=
    mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hαc) (pow_ne_zero 2 hMc)))
      (pow_ne_zero 3 hz)
  rw [mul_eq_zero, or_iff_right hpref]
  have hcast :
      (((N : ℂ) ^ 2 / 4) * (-4 * (Real.sin (φ - lam) : ℂ) ^ 2) *
          ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2 - (M : ℂ) * r_A * (2 * (Real.cos φ : ℂ))) -
        ((α : ℂ) ^ 2 * (M : ℂ) ^ 2 / 4) * (-4 * (Real.sin φ : ℂ) ^ 2) *
          ((r_A : ℂ) ^ 2 + (N : ℂ) ^ 2 - (N : ℂ) * r_A * (2 * (Real.cos (φ - lam) : ℂ)))) =
      (((α ^ 2 * M ^ 2 * Real.sin φ ^ 2 *
          (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam)) -
        N ^ 2 * Real.sin (φ - lam) ^ 2 *
          (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_eq_zero, div_eq_div_iff hN_rad hM_rad]
  constructor <;> intro h <;> linarith

/-- Non-triviality of `interceptionSexticPoly`: whenever `0 < r_A`, `0 < M < r_A`, `0 < α < 1`,
and `‖l‖ = 1`, the sixth-order interception polynomial is nonzero (for every `N : ℝ`, including
`N = 0`). -/
theorem interceptionSexticPoly_ne_zero {r_A M : ℝ} (N : ℝ) {α : ℝ} {l : ℂ}
    (hr : 0 < r_A) (hM0 : 0 < M) (hMr : M < r_A) (hα0 : 0 < α) (hα1 : α < 1)
    (hl : ‖l‖ = 1) :
    interceptionSexticPoly r_A M N α l ≠ 0 := by
  intro hp0
  have hl_ne : l ≠ 0 := fun h ↦ by simp [h] at hl
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0.ne'
  have hc6 : (interceptionSexticPoly r_A M N α l).coeff 6 = 0 := by rw [hp0, Polynomial.coeff_zero]
  have hc5 : (interceptionSexticPoly r_A M N α l).coeff 5 = 0 := by rw [hp0, Polynomial.coeff_zero]
  have hc6_val : (interceptionSexticPoly r_A M N α l).coeff 6 =
      ((N * r_A : ℂ) / l) * (1 - (N : ℂ) / ((α : ℂ) ^ 2 * M * l)) := by
    unfold interceptionSexticPoly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      Polynomial.coeff_X_pow]
    norm_num
  have hc5_val : (interceptionSexticPoly r_A M N α l).coeff 5 =
      (((N : ℂ) / ((α : ℂ) * M * l)) ^ 2 * ((r_A : ℂ) ^ 2 + (M : ℂ) ^ 2) -
        (r_A : ℂ) ^ 2 - (N : ℂ) ^ 2) := by
    unfold interceptionSexticPoly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      Polynomial.coeff_X_pow]
    norm_num
  rw [hc6_val] at hc6
  rw [hc5_val] at hc5
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Complex.ofReal_zero, zero_div, zero_pow two_ne_zero, zero_mul, zero_sub,
      sub_zero, neg_eq_zero, pow_eq_zero_iff', Complex.ofReal_eq_zero] at hc5
    exact hr.ne' hc5.1
  · have hNr_ne : ((N * r_A : ℂ) / l) ≠ 0 :=
      div_ne_zero (by exact_mod_cast mul_ne_zero hN0 hr.ne') hl_ne
    have h1 : 1 - (N : ℂ) / ((α : ℂ) ^ 2 * M * l) = 0 := (mul_eq_zero.mp hc6).resolve_left hNr_ne
    have hl_eq : l = (N : ℂ) / ((α : ℂ) ^ 2 * M) := by
      have h2 : (N : ℂ) / ((α : ℂ) ^ 2 * M * l) = 1 := (sub_eq_zero.mp h1).symm
      have h3 := (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hαc) hMc) hl_ne)).mp h2
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hαc) hMc), mul_comm l, h3]
    have hN_abs : |N| = α ^ 2 * M := by
      have hn := congrArg norm hl_eq
      rw [hl, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hα0.le,
        Real.norm_of_nonneg hM0.le] at hn
      exact (div_eq_iff (by positivity)).mp hn.symm |>.symm ▸ by ring
    have hN_sq : N ^ 2 = α ^ 4 * M ^ 2 := by
      have hsq : |N| ^ 2 = (α ^ 2 * M) ^ 2 := by rw [hN_abs]
      rw [sq_abs] at hsq; linear_combination hsq
    have hratio : (N : ℂ) / ((α : ℂ) * M * l) = α := by
      rw [hl_eq]
      have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0
      field_simp [hNc, hαc, hMc]
    rw [hratio] at hc5
    have hc5_real : α ^ 2 * (r_A ^ 2 + M ^ 2) - r_A ^ 2 - N ^ 2 = 0 := by
      exact_mod_cast hc5
    have hαM_lt : α ^ 2 * M ^ 2 < r_A ^ 2 := by
      have h1' : α * M < 1 * r_A := mul_lt_mul'' hα1 hMr hα0.le hM0.le
      nlinarith [mul_pos hα0 hM0]
    have h1α : 0 < 1 - α ^ 2 := by nlinarith
    have hprod_pos : 0 < (1 - α ^ 2) * (r_A ^ 2 - α ^ 2 * M ^ 2) :=
      mul_pos h1α (sub_pos.mpr hαM_lt)
    nlinarith

/-- Under `0 < r_A`, `0 < M < r_A`, `0 < α < 1`, and `‖l‖ = 1`, `interceptionSexticPoly` has at
most six complex roots (counting multiplicity), and there are at most six candidate angles in
`(-π, π]` whose unit-circle exponentials `e^{iφ}` satisfy `interceptionSexticExpr`. -/
theorem card_roots_interceptionSexticPoly_le_six {r_A M : ℝ} (N : ℝ) {α : ℝ} {l : ℂ}
    (hr : 0 < r_A) (hM0 : 0 < M) (hMr : M < r_A) (hα0 : 0 < α) (hα1 : α < 1)
    (hl : ‖l‖ = 1) :
    (interceptionSexticPoly r_A M N α l).roots.card ≤ 6 ∧
      ∃ S : Finset ℝ, S.card ≤ 6 ∧
        ∀ φ ∈ Set.Ioc (-Real.pi) Real.pi,
          interceptionSexticExpr r_A M N α l (Complex.exp (φ * Complex.I)) = 0 → φ ∈ S := by
  let P := interceptionSexticPoly r_A M N α l
  have hP_ne : P ≠ 0 := interceptionSexticPoly_ne_zero N hr hM0 hMr hα0 hα1 hl
  have hcard : P.roots.card ≤ 6 :=
    (Polynomial.card_roots' P).trans (natDegree_interceptionSexticPoly_le r_A M N α l)
  classical
  let R : Finset ℂ := P.roots.toFinset
  have hR_card : R.card ≤ 6 := (Multiset.toFinset_card_le P.roots).trans hcard
  refine ⟨hcard, R.image Complex.arg, Finset.card_image_le.trans hR_card, ?_⟩
  intro φ hφ hzero
  have hmem_roots : Complex.exp (φ * Complex.I) ∈ P.roots := by
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, eval_interceptionSexticPoly]
    exact hzero
  have harg : Complex.arg (Complex.exp (φ * Complex.I)) = φ := by
    rw [Complex.exp_mul_I]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I hφ
  exact Finset.mem_image.mpr
    ⟨Complex.exp (φ * Complex.I), Multiset.mem_toFinset.mpr hmem_roots, harg⟩

/-- Complete polar sextic characterization when the Target is not on the Defender–Attacker
Apollonius circle (`Target` outside-circle objective): for `0 < x_A`, `0 < γ < 1`, and `0 < α < 1`,
there exists an optimal angle `φ* ∈ (-π, π]` such that `I* = apolloniusPolarPoint x_A γ φ*`
minimizes `outsideCartesianCost` on `C_DA`, `φ*` minimizes `outsidePolarCost` over `ℝ`,
`deriv (outsidePolarCost ...) φ* = 0`, and `e^{iφ*}` is a root of the nonzero sixth-order polynomial
`interceptionSexticPoly`. -/
theorem exists_outsideOptimalPolarAngle {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hT : (WithLp.toLp 2 ![x_T, y_T] : EuclideanSpace ℝ (Fin 2)) ∉
      EuclideanGeometry.apolloniusSphere
        (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ) :
    let s := EuclideanGeometry.apolloniusSphere
      (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ
    let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
    let M := apolloniusAttackerCenterDist x_A γ
    let N := apolloniusTargetCenterDist x_A x_T y_T γ
    let lam := apolloniusTargetAngle x_A x_T y_T γ
    let l := Complex.exp (lam * Complex.I)
    interceptionSexticPoly r_A M N α l ≠ 0 ∧
      ∃ φStar ∈ Set.Ioc (-Real.pi) Real.pi,
        (∀ I ∈ s, outsideCartesianCost x_A x_T y_T α
            (apolloniusPolarPoint x_A γ φStar 0) (apolloniusPolarPoint x_A γ φStar 1) ≤
          outsideCartesianCost x_A x_T y_T α (I 0) (I 1)) ∧
        (∀ φ : ℝ, outsidePolarCost r_A M N α lam φStar ≤ outsidePolarCost r_A M N α lam φ) ∧
        deriv (outsidePolarCost r_A M N α lam) φStar = 0 ∧
        (interceptionSexticPoly r_A M N α l).IsRoot (Complex.exp (φStar * Complex.I)) := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let T : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_T, y_T]
  let s := EuclideanGeometry.apolloniusSphere A D γ
  let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
  let M := apolloniusAttackerCenterDist x_A γ
  let N := apolloniusTargetCenterDist x_A x_T y_T γ
  let lam := apolloniusTargetAngle x_A x_T y_T γ
  let l := Complex.exp (lam * Complex.I)
  have hγ2 : γ ^ 2 ≠ 1 := by nlinarith
  have hr_pos : 0 < r_A := mul_pos (div_pos (by linarith) (by nlinarith)) hxA
  obtain ⟨hM_pos, hM_lt⟩ := apolloniusAttackerCenterDist_pos_and_lt_radius hxA hγ0 hγ1
  have hl_norm : ‖l‖ = 1 := Complex.norm_exp_ofReal_mul_I lam
  have hP_ne : interceptionSexticPoly r_A M N α l ≠ 0 :=
    interceptionSexticPoly_ne_zero N hr_pos hM_pos hM_lt hα0 hα1 hl_norm
  have hN_nonneg : 0 ≤ N := Real.sqrt_nonneg _
  have hN_ne_r : N ≠ r_A := by
    intro hNr; apply hT
    rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius,
      EuclideanGeometry.apolloniusRadius_symm_xAxis hxA.le hγ0.le hγ1,
      ← apolloniusTargetCenterDist_eq_dist x_A x_T y_T hγ2]
    exact hNr
  have hs_comp : IsCompact (s : Set (EuclideanSpace ℝ (Fin 2))) :=
    isCompact_sphere s.center s.radius
  have hs_ne : (s : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨apolloniusPolarPoint x_A γ 0, apolloniusPolarPoint_mem_apolloniusSphere hxA.le hγ0.le hγ1 0⟩
  have hcont : Continuous (fun I : EuclideanSpace ℝ (Fin 2) ↦
      outsideCartesianCost x_A x_T y_T α (I 0) (I 1)) := by
    have h_eq : (fun I : EuclideanSpace ℝ (Fin 2) ↦
        outsideCartesianCost x_A x_T y_T α (I 0) (I 1)) =
        fun I ↦ dist I T + α * dist I A := by
      ext I; exact outsideCartesianCost_eq_dist x_A T α I
    rw [h_eq]
    exact (continuous_id.dist continuous_const).add
      (continuous_const.mul (continuous_id.dist continuous_const))
  obtain ⟨IStar, hIStar_mem, hIStar_min⟩ := hs_comp.exists_isMinOn hs_ne hcont.continuousOn
  obtain ⟨φStar, hφStar_Ioc, hφStar_eq⟩ :=
    exists_apolloniusPolarPoint_eq hxA.le hγ0.le hγ1 hIStar_mem
  have hcart_min : ∀ I ∈ s, outsideCartesianCost x_A x_T y_T α
      (apolloniusPolarPoint x_A γ φStar 0) (apolloniusPolarPoint x_A γ φStar 1) ≤
      outsideCartesianCost x_A x_T y_T α (I 0) (I 1) := by
    intro I hI; rw [hφStar_eq]; exact hIStar_min hI
  have hpolar_min : ∀ φ : ℝ,
      outsidePolarCost r_A M N α lam φStar ≤ outsidePolarCost r_A M N α lam φ := by
    intro φ
    rw [← outsideCartesianCost_apolloniusPolarPoint_eq x_A x_T y_T hγ2 α φStar,
      ← outsideCartesianCost_apolloniusPolarPoint_eq x_A x_T y_T hγ2 α φ]
    exact hcart_min (apolloniusPolarPoint x_A γ φ)
      (apolloniusPolarPoint_mem_apolloniusSphere hxA.le hγ0.le hγ1 φ)
  have hN_rad : 0 < r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φStar - lam) :=
    cosine_law_radicand_pos hr_pos.le hN_nonneg hN_ne_r (φStar - lam)
  have hM_rad : 0 < r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φStar :=
    cosine_law_radicand_pos hr_pos.le hM_pos.le hM_lt.ne φStar
  have hloc : IsLocalMin (outsidePolarCost r_A M N α lam) φStar :=
    Filter.Eventually.of_forall hpolar_min
  have hderiv_at := hasDerivAt_outsidePolarCost (α := α) hN_rad.ne' hM_rad.ne'
  have hderiv_zero : deriv (outsidePolarCost r_A M N α lam) φStar = 0 := by
    rw [hderiv_at.deriv]
    exact hloc.hasDerivAt_eq_zero hderiv_at
  have hstat := (deriv_outsidePolarCost_eq_zero_iff hr_pos.ne' hN_rad.ne' hM_rad.ne').mp hderiv_zero
  have hsq_stat :
      (N ^ 2 * Real.sin (φStar - lam) ^ 2) /
          (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φStar - lam)) =
        (α ^ 2 * M ^ 2 * Real.sin φStar ^ 2) /
          (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φStar) := by
    have heq_neg : (N * Real.sin (φStar - lam)) /
          Real.sqrt (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φStar - lam)) =
        -((α * M * Real.sin φStar) /
          Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φStar)) := by linarith
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq_neg
    rw [neg_sq, div_pow, div_pow, Real.sq_sqrt hN_rad.le, Real.sq_sqrt hM_rad.le] at hsq
    simpa [mul_pow] using hsq
  have hroot : (interceptionSexticPoly r_A M N α l).IsRoot (Complex.exp (φStar * Complex.I)) := by
    rw [Polynomial.IsRoot.def, eval_interceptionSexticPoly]
    exact (interceptionSexticExpr_exp_eq_zero_iff hα0.ne' hM_pos.ne' hN_rad.ne' hM_rad.ne').mpr
      hsq_stat
  exact ⟨hP_ne, φStar, hφStar_Ioc, hcart_min, hpolar_min, hderiv_zero, hroot⟩

/-- Polar objective `J(φ) = α √(r_A² + M² - 2 M r_A cos φ) - √(r_A² + N² - 2 N r_A cos(φ - λ))`
for the Target-inside-Apollonius-circle interception problem. -/
noncomputable def insidePolarCost (r_A M N α lam φ : ℝ) : ℝ :=
  α * Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) -
    Real.sqrt (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam))

@[simp, grind =] theorem insidePolarCost_def (r_A M N α lam φ : ℝ) :
    insidePolarCost r_A M N α lam φ =
      α * Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) -
        Real.sqrt (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam)) := rfl

/-- Exact equivalence between `insideCartesianCost` at `apolloniusPolarPoint x_A γ φ` and
`insidePolarCost` whenever `γ ^ 2 ≠ 1`. -/
theorem insideCartesianCost_apolloniusPolarPoint_eq (x_A x_T y_T : ℝ) {γ : ℝ}
    (hγ : γ ^ 2 ≠ 1) (α φ : ℝ) :
    let I := apolloniusPolarPoint x_A γ φ
    insideCartesianCost x_A x_T y_T α (I 0) (I 1) =
      insidePolarCost ((2 * γ / (1 - γ ^ 2)) * x_A) (apolloniusAttackerCenterDist x_A γ)
        (apolloniusTargetCenterDist x_A x_T y_T γ) α
        (apolloniusTargetAngle x_A x_T y_T γ) φ := by
  dsimp only
  rw [insideCartesianCost_def, insidePolarCost_def,
    polar_radicand_target_eq x_A x_T y_T γ φ, polar_radicand_attacker_eq x_A hγ φ]

/-- Exact first derivative of `insidePolarCost` with respect to `φ` whenever both square-root
radicands are nonzero. -/
theorem hasDerivAt_insidePolarCost {r_A M N α lam φ : ℝ}
    (hN : r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam) ≠ 0)
    (hM : r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ ≠ 0) :
    HasDerivAt (insidePolarCost r_A M N α lam)
      (r_A * ((α * M * Real.sin φ) /
          Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) -
        (N * Real.sin (φ - lam)) /
          Real.sqrt (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam)))) φ := by
  have hsub : HasDerivAt (fun s ↦ s - lam) 1 φ := (hasDerivAt_id φ).sub_const lam
  have hcosN : HasDerivAt (fun s ↦ Real.cos (s - lam)) (-Real.sin (φ - lam)) φ := by
    have hcomp := (Real.hasDerivAt_cos (φ - lam)).comp φ hsub
    simpa [Function.comp_def, mul_one] using hcomp
  have hradN : HasDerivAt (fun s ↦ r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (s - lam))
      (2 * N * r_A * Real.sin (φ - lam)) φ := by
    convert (hasDerivAt_const φ (r_A ^ 2 + N ^ 2)).sub (hcosN.const_mul (2 * N * r_A)) using 1
    ring
  have hradM : HasDerivAt (fun s ↦ r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos s)
      (2 * M * r_A * Real.sin φ) φ := by
    convert (hasDerivAt_const φ (r_A ^ 2 + M ^ 2)).sub
      ((Real.hasDerivAt_cos φ).const_mul (2 * M * r_A)) using 1
    ring
  unfold insidePolarCost
  convert ((hradM.sqrt hM).const_mul α).sub (hradN.sqrt hN) using 1
  field_simp [two_ne_zero]

/-- Stationarity equivalence for `insidePolarCost` when `r_A ≠ 0` and both radicands are nonzero. -/
theorem deriv_insidePolarCost_eq_zero_iff {r_A M N α lam φ : ℝ} (hr : r_A ≠ 0)
    (hN : r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam) ≠ 0)
    (hM : r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ ≠ 0) :
    deriv (insidePolarCost r_A M N α lam) φ = 0 ↔
      (α * M * Real.sin φ) /
          Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) -
        (N * Real.sin (φ - lam)) /
          Real.sqrt (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φ - lam)) = 0 := by
  rw [(hasDerivAt_insidePolarCost hN hM).deriv, mul_eq_zero, or_iff_right hr]

/-- Complete polar sextic characterization when maximizing `insideCartesianCost` over the
Defender–Attacker Apollonius circle: for `0 < x_A`, `0 < γ < 1`, `0 < α < 1`, and `T` not on the
circle, there exists an optimal angle `φ* ∈ (-π, π]` such that `I* = apolloniusPolarPoint x_A γ φ*`
maximizes `insideCartesianCost` on `C_DA`, `φ*` maximizes `insidePolarCost` over `ℝ`,
`deriv (insidePolarCost ...) φ* = 0`, and `e^{iφ*}` is a root of the same nonzero sixth-order
polynomial `interceptionSexticPoly`. -/
theorem exists_insideOptimalPolarAngle {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hT : (WithLp.toLp 2 ![x_T, y_T] : EuclideanSpace ℝ (Fin 2)) ∉
      EuclideanGeometry.apolloniusSphere
        (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ) :
    let s := EuclideanGeometry.apolloniusSphere
      (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ
    let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
    let M := apolloniusAttackerCenterDist x_A γ
    let N := apolloniusTargetCenterDist x_A x_T y_T γ
    let lam := apolloniusTargetAngle x_A x_T y_T γ
    let l := Complex.exp (lam * Complex.I)
    interceptionSexticPoly r_A M N α l ≠ 0 ∧
      ∃ φStar ∈ Set.Ioc (-Real.pi) Real.pi,
        (∀ I ∈ s, insideCartesianCost x_A x_T y_T α (I 0) (I 1) ≤
          insideCartesianCost x_A x_T y_T α
            (apolloniusPolarPoint x_A γ φStar 0) (apolloniusPolarPoint x_A γ φStar 1)) ∧
        (∀ φ : ℝ, insidePolarCost r_A M N α lam φ ≤ insidePolarCost r_A M N α lam φStar) ∧
        deriv (insidePolarCost r_A M N α lam) φStar = 0 ∧
        (interceptionSexticPoly r_A M N α l).IsRoot (Complex.exp (φStar * Complex.I)) := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let T : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_T, y_T]
  let s := EuclideanGeometry.apolloniusSphere A D γ
  let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
  let M := apolloniusAttackerCenterDist x_A γ
  let N := apolloniusTargetCenterDist x_A x_T y_T γ
  let lam := apolloniusTargetAngle x_A x_T y_T γ
  let l := Complex.exp (lam * Complex.I)
  have hγ2 : γ ^ 2 ≠ 1 := by nlinarith
  have hr_pos : 0 < r_A := mul_pos (div_pos (by linarith) (by nlinarith)) hxA
  obtain ⟨hM_pos, hM_lt⟩ := apolloniusAttackerCenterDist_pos_and_lt_radius hxA hγ0 hγ1
  have hl_norm : ‖l‖ = 1 := Complex.norm_exp_ofReal_mul_I lam
  have hP_ne : interceptionSexticPoly r_A M N α l ≠ 0 :=
    interceptionSexticPoly_ne_zero N hr_pos hM_pos hM_lt hα0 hα1 hl_norm
  have hN_nonneg : 0 ≤ N := Real.sqrt_nonneg _
  have hN_ne_r : N ≠ r_A := by
    intro hNr; apply hT
    rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius,
      EuclideanGeometry.apolloniusRadius_symm_xAxis hxA.le hγ0.le hγ1,
      ← apolloniusTargetCenterDist_eq_dist x_A x_T y_T hγ2]
    exact hNr
  have hs_comp : IsCompact (s : Set (EuclideanSpace ℝ (Fin 2))) :=
    isCompact_sphere s.center s.radius
  have hs_ne : (s : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨apolloniusPolarPoint x_A γ 0, apolloniusPolarPoint_mem_apolloniusSphere hxA.le hγ0.le hγ1 0⟩
  have hcont : Continuous (fun I : EuclideanSpace ℝ (Fin 2) ↦
      insideCartesianCost x_A x_T y_T α (I 0) (I 1)) := by
    have h_eq : (fun I : EuclideanSpace ℝ (Fin 2) ↦
        insideCartesianCost x_A x_T y_T α (I 0) (I 1)) =
        fun I ↦ α * dist I A - dist I T := by
      ext I; exact insideCartesianCost_eq_dist x_A T α I
    rw [h_eq]
    exact (continuous_const.mul (continuous_id.dist continuous_const)).sub
      (continuous_id.dist continuous_const)
  obtain ⟨IStar, hIStar_mem, hIStar_max⟩ := hs_comp.exists_isMaxOn hs_ne hcont.continuousOn
  obtain ⟨φStar, hφStar_Ioc, hφStar_eq⟩ :=
    exists_apolloniusPolarPoint_eq hxA.le hγ0.le hγ1 hIStar_mem
  have hcart_max : ∀ I ∈ s, insideCartesianCost x_A x_T y_T α (I 0) (I 1) ≤
      insideCartesianCost x_A x_T y_T α
        (apolloniusPolarPoint x_A γ φStar 0) (apolloniusPolarPoint x_A γ φStar 1) := by
    intro I hI; rw [hφStar_eq]; exact hIStar_max hI
  have hpolar_max : ∀ φ : ℝ,
      insidePolarCost r_A M N α lam φ ≤ insidePolarCost r_A M N α lam φStar := by
    intro φ
    rw [← insideCartesianCost_apolloniusPolarPoint_eq x_A x_T y_T hγ2 α φStar,
      ← insideCartesianCost_apolloniusPolarPoint_eq x_A x_T y_T hγ2 α φ]
    exact hcart_max (apolloniusPolarPoint x_A γ φ)
      (apolloniusPolarPoint_mem_apolloniusSphere hxA.le hγ0.le hγ1 φ)
  have hN_rad : 0 < r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φStar - lam) :=
    cosine_law_radicand_pos hr_pos.le hN_nonneg hN_ne_r (φStar - lam)
  have hM_rad : 0 < r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φStar :=
    cosine_law_radicand_pos hr_pos.le hM_pos.le hM_lt.ne φStar
  have hloc : IsLocalMax (insidePolarCost r_A M N α lam) φStar :=
    Filter.Eventually.of_forall hpolar_max
  have hderiv_at := hasDerivAt_insidePolarCost (α := α) hN_rad.ne' hM_rad.ne'
  have hderiv_zero : deriv (insidePolarCost r_A M N α lam) φStar = 0 := by
    rw [hderiv_at.deriv]
    exact hloc.hasDerivAt_eq_zero hderiv_at
  have hstat := (deriv_insidePolarCost_eq_zero_iff hr_pos.ne' hN_rad.ne' hM_rad.ne').mp hderiv_zero
  have hsq_stat :
      (N ^ 2 * Real.sin (φStar - lam) ^ 2) /
          (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φStar - lam)) =
        (α ^ 2 * M ^ 2 * Real.sin φStar ^ 2) /
          (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φStar) := by
    have heq_pos : (N * Real.sin (φStar - lam)) /
          Real.sqrt (r_A ^ 2 + N ^ 2 - 2 * N * r_A * Real.cos (φStar - lam)) =
        (α * M * Real.sin φStar) /
          Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φStar) := by linarith
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq_pos
    rw [div_pow, div_pow, Real.sq_sqrt hN_rad.le, Real.sq_sqrt hM_rad.le] at hsq
    simpa [mul_pow] using hsq
  have hroot : (interceptionSexticPoly r_A M N α l).IsRoot (Complex.exp (φStar * Complex.I)) := by
    rw [Polynomial.IsRoot.def, eval_interceptionSexticPoly]
    exact (interceptionSexticExpr_exp_eq_zero_iff hα0.ne' hM_pos.ne' hN_rad.ne' hM_rad.ne').mpr
      hsq_stat
  exact ⟨hP_ne, φStar, hφStar_Ioc, hcart_max, hpolar_max, hderiv_zero, hroot⟩

end Papers.arxiv_1502_02747
