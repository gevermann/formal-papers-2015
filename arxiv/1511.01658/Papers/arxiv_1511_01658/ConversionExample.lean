/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fiedler, Fabian J. Theis, Jan
   Hasenauer, "A simulation-based approach for solving optimisation problems with ODE-type
   steady state constraints", arXiv:1511.01658v1, https://arxiv.org/abs/1511.01658. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1511_01658.ManifoldGeometry

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 1: Reversible Biochemical Conversion Reaction

This module formalizes Section 4 ("Example 1: Conversion reaction") of Anna Fiedler, Fabian J.
Theis, and Jan Hasenauer (`arXiv:1511.01658v1`, `SimualtionbasedOptiODE.tex`, lines 285–359):

1. **Pathway ODE and steady state (Equations 14–15)**:
   `crField`, global Lipschitz trajectory existence `existsUnique_crTrajectory`, unique steady
   state `crSteadyState` (`isSteadyState_crSteadyState_iff`), and global exponential convergence
   `crTrajectory_exp_decay` whenever `θ₁ + θ₂ > 0`.
2. **Weighted least-squares parameter estimation (Equation 16)**: objective
   `crObjective`, exact analytical state/parameter Jacobians and gradients (`jacX_crField`,
   `jacTheta_crField`, `sensitivity_crField`, `gradX_crObjective`, `gradTheta_crObjective`,
   `totalGrad_crObjective`), and a concrete rational joint non-vacuity witness
   `cr_rational_globalMin_witness`.
3. **Retraction typographical note (Equation 17, line 343)**: formalization of
   the printed system `crPaperTypoField` with `θ₁² + θ₂` in place of `θ₁ + θ₂`, exact discrepancy
   identity `crPaperTypoField_snd_sub_optimizerField_snd`, and steady-state failure witness
   `crPaperTypoField_erratum_witness`.

## Main declarations

- `Papers.arxiv_1511_01658.crField`, `Papers.arxiv_1511_01658.crSteadyState`,
  `Papers.arxiv_1511_01658.crObjective`, `Papers.arxiv_1511_01658.crPaperTypoField`.
- `Papers.arxiv_1511_01658.lipschitzWith_crField`,
  `Papers.arxiv_1511_01658.existsUnique_crTrajectory`,
  `Papers.arxiv_1511_01658.isSteadyState_crSteadyState_iff`,
  `Papers.arxiv_1511_01658.crTrajectory_exp_decay`.
- `Papers.arxiv_1511_01658.jacX_crField`, `Papers.arxiv_1511_01658.isUnit_jacX_crField`,
  `Papers.arxiv_1511_01658.isHurwitzStable_jacX_crField`,
  `Papers.arxiv_1511_01658.jacTheta_crField`, `Papers.arxiv_1511_01658.sensitivity_crField`,
  `Papers.arxiv_1511_01658.gradX_crObjective`, `Papers.arxiv_1511_01658.gradTheta_crObjective`,
  `Papers.arxiv_1511_01658.totalGrad_crObjective`.
- `Papers.arxiv_1511_01658.cr_rational_globalMin_witness`,
  `Papers.arxiv_1511_01658.crPaperTypoField_snd_sub_optimizerField_snd`,
  `Papers.arxiv_1511_01658.crPaperTypoField_erratum_witness`.

## Source correspondence

Anchored to `SimualtionbasedOptiODE.tex` (`arXiv:1511.01658v1`), Section 4 (Equations 14–17;
lines 285–359).

## Formalization notes

- **Note 3 (Equation 17, line 343)**: the `dx_s/dr` equation prints
  `+ lam * (θ₂ * ξ - (θ₁² + θ₂) * x_s)` with `θ₁²` instead of `θ₁` from Equation 14 (line 299).
  Formalized in `crPaperTypoField`, `crPaperTypoField_snd_sub_optimizerField_snd`, and
  `crPaperTypoField_erratum_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1511_01658

open Matrix
open scoped Matrix NNReal

/-! ### 1. Pathway Model, Steady State, and Weighted Least-Squares Problem -/

section ConversionModel

/-- Conversion reaction vector field (Equation 14):
`dx/dt = θ₂ * ξ - (θ₁ + θ₂) * x`, with `θ = ![θ₁, θ₂]` and `x = ![x]`. -/
def crField (ξ : ℝ) (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ θ 1 * ξ - (θ 0 + θ 1) * x 0

theorem crField_def (ξ : ℝ) (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    crField ξ θ x = fun _ ↦ θ 1 * ξ - (θ 0 + θ 1) * x 0 := rfl

@[simp, grind =]
theorem crField_apply (ξ : ℝ) (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    crField ξ θ x i = θ 1 * ξ - (θ 0 + θ 1) * x 0 := rfl

/-- Analytical steady state (Equation 15): `x_s(θ) = (θ₂ * ξ) / (θ₁ + θ₂)`. -/
noncomputable def crSteadyState (ξ : ℝ) (θ : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (θ 1 * ξ) / (θ 0 + θ 1)

theorem crSteadyState_def (ξ : ℝ) (θ : Fin 2 → ℝ) :
    crSteadyState ξ θ = fun _ ↦ (θ 1 * ξ) / (θ 0 + θ 1) := rfl

@[simp, grind =]
theorem crSteadyState_apply (ξ : ℝ) (θ : Fin 2 → ℝ) (i : Fin 1) :
    crSteadyState ξ θ i = (θ 1 * ξ) / (θ 0 + θ 1) := rfl

/-- Weighted least-squares objective (Equation 16):
`J(θ, x) = (1/2) * 10 * (x - xBar)^2 + (1/2) * ((θ₁ - θBar₁)^2 + (θ₂ - θBar₂)^2)`. -/
noncomputable def crObjective (xBar : ℝ) (θBar : Fin 2 → ℝ) (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * 10 * (x 0 - xBar) ^ 2 +
    (1 / 2 : ℝ) * ((θ 0 - θBar 0) ^ 2 + (θ 1 - θBar 1) ^ 2)

theorem crObjective_def (xBar : ℝ) (θBar : Fin 2 → ℝ) (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    crObjective xBar θBar θ x =
      (1 / 2 : ℝ) * 10 * (x 0 - xBar) ^ 2 +
        (1 / 2 : ℝ) * ((θ 0 - θBar 0) ^ 2 + (θ 1 - θBar 1) ^ 2) := rfl

@[simp, grind =]
theorem crObjective_apply (xBar : ℝ) (θBar : Fin 2 → ℝ) (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    crObjective xBar θBar θ x =
      (1 / 2 : ℝ) * 10 * (x 0 - xBar) ^ 2 +
        (1 / 2 : ℝ) * ((θ 0 - θBar 0) ^ 2 + (θ 1 - θBar 1) ^ 2) := rfl

private lemma norm_fin_one_eq (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_) ?_
  · fin_cases i; simp [Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0

/-- `crField ξ θ` is globally Lipschitz with constant `‖θ 0 + θ 1‖₊`. -/
theorem lipschitzWith_crField (ξ : ℝ) (θ : Fin 2 → ℝ) :
    LipschitzWith ‖θ 0 + θ 1‖₊ (crField ξ θ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have h0 : |x 0 - y 0| ≤ dist x y := by
    simpa [Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (x - y) 0
  rw [dist_eq_norm, norm_fin_one_eq]
  simp only [Pi.sub_apply, crField_apply]
  have heq : θ 1 * ξ - (θ 0 + θ 1) * x 0 - (θ 1 * ξ - (θ 0 + θ 1) * y 0) =
      -(θ 0 + θ 1) * (x 0 - y 0) := by ring
  rw [heq, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)

/-- Global existence and uniqueness of trajectories for the conversion reaction ODE. -/
theorem existsUnique_crTrajectory (ξ : ℝ) (θ : Fin 2 → ℝ) (x₀ : Fin 1 → ℝ) :
    ∃! x : ℝ → Fin 1 → ℝ, IsOdeTrajectory (crField ξ) θ x₀ x :=
  existsUnique_isOdeTrajectory_of_lipschitzWith (lipschitzWith_crField ξ θ) x₀

/-- Whenever `θ₁ + θ₂ ≠ 0`, `crSteadyState ξ θ` is the unique steady state of `crField ξ θ`. -/
theorem isSteadyState_crSteadyState_iff {ξ : ℝ} {θ : Fin 2 → ℝ} (hsum : θ 0 + θ 1 ≠ 0)
    (x : Fin 1 → ℝ) :
    IsSteadyState (crField ξ) θ x ↔ x = crSteadyState ξ θ := by
  rw [isSteadyState_iff, funext_iff, Fin.forall_fin_one, Pi.zero_apply, crField_apply]
  constructor
  · intro h
    ext i
    rcases Subsingleton.elim i 0 with rfl
    rw [crSteadyState_apply]
    exact eq_div_of_mul_eq hsum (by linarith)
  · rintro rfl
    rw [crSteadyState_apply, mul_div_cancel₀ _ hsum, sub_self]

/-- **Global exponential convergence to `crSteadyState ξ θ`**: whenever `θ₁ + θ₂ > 0`, every
trajectory `x` of `crField ξ θ` decays exponentially to `crSteadyState ξ θ` at rate `θ₁ + θ₂`. -/
theorem crTrajectory_exp_decay {ξ : ℝ} {θ : Fin 2 → ℝ} {x₀ : Fin 1 → ℝ} {x : ℝ → Fin 1 → ℝ}
    (hsum : 0 < θ 0 + θ 1) (hx : IsOdeTrajectory (crField ξ) θ x₀ x) (t : ℝ) :
    ‖x t - crSteadyState ξ θ‖ ≤ ‖x 0 - crSteadyState ξ θ‖ * Real.exp (-(θ 0 + θ 1) * t) := by
  let a : ℝ := θ 0 + θ 1
  let xs0 : ℝ := (θ 1 * ξ) / a
  let φ : ℝ → ℝ := fun s ↦ Real.exp (a * s) * (x s 0 - xs0)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hx_s : HasDerivAt (fun r ↦ x r 0) (θ 1 * ξ - a * x s 0) s := by
      simpa [Function.comp_def, ContinuousLinearMap.proj_apply, crField_apply, a] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp s
          (hx.2 s)).hasDerivAt
    have hexp : HasDerivAt (fun r ↦ Real.exp (a * r)) (Real.exp (a * s) * a) s := by
      have h1 : HasDerivAt (Real.exp ∘ fun r ↦ a * r) (Real.exp (a * s) * a) s :=
        (Real.hasDerivAt_exp (a * s)).comp s
          (((hasDerivAt_id s).const_mul a).congr_deriv (mul_one a))
      exact h1
    have hprod := hexp.mul (hx_s.sub_const xs0)
    refine hprod.congr_deriv ?_
    have hcancel : a * xs0 = θ 1 * ξ := mul_div_cancel₀ _ hsum.ne'
    dsimp only [a, xs0] at hcancel ⊢
    calc Real.exp (a * s) * a * (x s 0 - xs0) + Real.exp (a * s) * (θ 1 * ξ - a * x s 0)
        = Real.exp (a * s) * (θ 1 * ξ - a * xs0) := by ring
      _ = 0 := by rw [hcancel, sub_self, mul_zero]
  have hφ_const : φ t = φ 0 := is_const_of_deriv_eq_zero (fun s ↦ (hφ_deriv s).differentiableAt)
    (fun s ↦ (hφ_deriv s).deriv) t 0
  have hxt : x t 0 - xs0 = Real.exp (-a * t) * (x 0 0 - xs0) := by
    have h1 : Real.exp (a * t) * (x t 0 - xs0) = x 0 0 - xs0 := by
      simpa [φ] using hφ_const
    calc x t 0 - xs0
        = Real.exp (-a * t) * (Real.exp (a * t) * (x t 0 - xs0)) := by
            rw [← mul_assoc, ← Real.exp_add]
            have : -a * t + a * t = 0 := by ring
            rw [this, Real.exp_zero, one_mul]
      _ = Real.exp (-a * t) * (x 0 0 - xs0) := by rw [h1]
  rw [norm_fin_one_eq, norm_fin_one_eq]
  simp only [Pi.sub_apply, crSteadyState_apply, ← show a = θ 0 + θ 1 from rfl,
    ← show xs0 = (θ 1 * ξ) / a from rfl]
  rw [hxt, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]

end ConversionModel

/-! ### 2. Analytical Jacobians, Sensitivities, and Gradients -/

section ConversionDerivatives

private abbrev proj1 (i : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i

private abbrev proj2 (j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j

/-- State Jacobian `jacX (crField ξ) θ x = [[-(θ₁ + θ₂)]]`. -/
theorem jacX_crField (ξ : ℝ) (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    jacX (crField ξ) θ x = Matrix.of fun (_ _ : Fin 1) ↦ -(θ 0 + θ 1) := by
  ext i j
  rcases Subsingleton.elim i 0 with rfl
  rcases Subsingleton.elim j 0 with rfl
  rw [jacX_apply]
  have hd : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ crField ξ θ x' 0)
      (-(θ 0 + θ 1) • proj1 0) x := by
    have hraw : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ θ 1 * ξ - (θ 0 + θ 1) * x' 0)
        (0 - (θ 0 + θ 1) • proj1 0) x :=
      (hasFDerivAt_const (θ 1 * ξ) x).sub ((proj1 0).hasFDerivAt.const_mul (θ 0 + θ 1))
    refine hraw.congr_fderiv ?_
    ext v; simp [sub_eq_add_neg]; ring
  rw [hd.fderiv]
  simp

/-- When `θ₁ + θ₂ ≠ 0`, `jacX (crField ξ) θ x` is invertible. -/
theorem isUnit_jacX_crField {ξ : ℝ} {θ : Fin 2 → ℝ} (hsum : θ 0 + θ 1 ≠ 0) (x : Fin 1 → ℝ) :
    IsUnit (jacX (crField ξ) θ x) := by
  rw [Matrix.isUnit_iff_isUnit_det, jacX_crField, Matrix.det_fin_one]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hsum)

/-- When `θ₁ + θ₂ > 0`, `jacX (crField ξ) θ x` is Hurwitz stable. -/
theorem isHurwitzStable_jacX_crField {ξ : ℝ} {θ : Fin 2 → ℝ} (hsum : 0 < θ 0 + θ 1)
    (x : Fin 1 → ℝ) :
    (jacX (crField ξ) θ x).IsHurwitzStable := by
  rw [jacX_crField]
  have heq : (Matrix.of fun (_ _ : Fin 1) ↦ -(θ 0 + θ 1)) =
      (-(θ 0 + θ 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [heq, Matrix.isHurwitzStable_smul_one_iff]
  linarith

/-- Parameter Jacobian `jacTheta (crField ξ) θ x = [[-x, ξ - x]]`. -/
theorem jacTheta_crField (ξ : ℝ) (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    jacTheta (crField ξ) θ x =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then -x 0 else ξ - x 0 := by
  ext i j
  rcases Subsingleton.elim i 0 with rfl
  rw [jacTheta_apply]
  have hp0 : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ θ' 0) (proj2 0) θ := (proj2 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ θ' 1) (proj2 1) θ := (proj2 1).hasFDerivAt
  have hd : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ crField ξ θ' x 0)
      (ξ • proj2 1 - (x 0) • (proj2 0 + proj2 1)) θ := by
    have hfun : (fun θ' : Fin 2 → ℝ ↦ crField ξ θ' x 0) =
        fun θ' : Fin 2 → ℝ ↦ ξ * θ' 1 - (x 0) * (θ' 0 + θ' 1) := by
      ext θ'; dsimp [crField_apply]; ring
    rw [hfun]
    exact (hp1.const_mul ξ).sub ((hp0.add hp1).const_mul (x 0))
  rw [hd.fderiv]
  fin_cases j <;> simp [sub_eq_add_neg, add_comm]

/-- Analytical steady-state sensitivity (Section 4.3, line 335):
`S(θ, x) = [-x / (θ₁ + θ₂), (ξ - x) / (θ₁ + θ₂)]`. -/
theorem sensitivity_crField {ξ : ℝ} {θ : Fin 2 → ℝ} (hsum : θ 0 + θ 1 ≠ 0) (x : Fin 1 → ℝ) :
    sensitivity (crField ξ) θ x =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 0 then -x 0 / (θ 0 + θ 1) else (ξ - x 0) / (θ 0 + θ 1) := by
  have hJ := isUnit_jacX_crField (ξ := ξ) hsum x
  have hmul := jacX_mul_sensitivity_add_jacTheta (f := crField ξ) (θ := θ) (x := x) hJ
  ext i j
  rcases Subsingleton.elim i 0 with rfl
  have hij := congrFun (congrFun hmul 0) j
  rw [Matrix.zero_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
    jacX_crField, jacTheta_crField] at hij
  have heq : (θ 0 + θ 1) * sensitivity (crField ξ) θ x 0 j =
      if j = 0 then -x 0 else ξ - x 0 := by
    dsimp only [Matrix.of_apply] at hij
    linarith
  fin_cases j
  · change sensitivity (crField ξ) θ x 0 0 =
      Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 0 then -x 0 / (θ 0 + θ 1) else (ξ - x 0) / (θ 0 + θ 1)) 0 0
    simp only [Fin.zero_eta, Matrix.of_apply, ↓reduceIte] at heq ⊢
    exact eq_div_of_mul_eq hsum (by linarith)
  · change sensitivity (crField ξ) θ x 0 1 =
      Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 0 then -x 0 / (θ 0 + θ 1) else (ξ - x 0) / (θ 0 + θ 1)) 0 1
    simp only [Fin.mk_one, Matrix.of_apply, one_ne_zero, ↓reduceIte] at heq ⊢
    exact eq_div_of_mul_eq hsum (by linarith)

/-- State partial gradient `gradX (crObjective xBar θBar) θ x = ![10 * (x - xBar)]`. -/
theorem gradX_crObjective (xBar : ℝ) (θBar : Fin 2 → ℝ) (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    gradX (crObjective xBar θBar) θ x = fun _ ↦ 10 * (x 0 - xBar) := by
  ext i
  rcases Subsingleton.elim i 0 with rfl
  rw [gradX_apply]
  have hsub : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ x' 0 - xBar) (proj1 0) x :=
    (proj1 0).hasFDerivAt.sub_const xBar
  have hsq : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ (x' 0 - xBar) ^ 2)
      ((2 * (x 0 - xBar)) • proj1 0) x := by
    have hmul : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ (x' 0 - xBar) * (x' 0 - xBar))
        ((x 0 - xBar) • proj1 0 + (x 0 - xBar) • proj1 0) x := hsub.mul hsub
    have hfun : (fun x' : Fin 1 → ℝ ↦ (x' 0 - xBar) ^ 2) =
        fun x' : Fin 1 → ℝ ↦ (x' 0 - xBar) * (x' 0 - xBar) := by ext x'; ring
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v; simp; ring
  have hd : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ crObjective xBar θBar θ x')
      (((1 / 2 : ℝ) * 10 * (2 * (x 0 - xBar))) • proj1 0) x := by
    simpa [crObjective_apply, smul_smul] using
      (hsq.const_mul ((1 / 2 : ℝ) * 10)).add_const
        ((1 / 2 : ℝ) * ((θ 0 - θBar 0) ^ 2 + (θ 1 - θBar 1) ^ 2))
  rw [hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul]
  ring

/-- Parameter partial gradient `gradTheta (crObjective xBar θBar) θ x j = θ j - θBar j`. -/
theorem gradTheta_crObjective (xBar : ℝ) (θBar : Fin 2 → ℝ) (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    gradTheta (crObjective xBar θBar) θ x = fun j ↦ θ j - θBar j := by
  ext j
  rw [gradTheta_apply]
  have hsub0 : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ θ' 0 - θBar 0) (proj2 0) θ :=
    (proj2 0).hasFDerivAt.sub_const (θBar 0)
  have hsub1 : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ θ' 1 - θBar 1) (proj2 1) θ :=
    (proj2 1).hasFDerivAt.sub_const (θBar 1)
  have h0 : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ (θ' 0 - θBar 0) ^ 2)
      ((2 * (θ 0 - θBar 0)) • proj2 0) θ := by
    have hmul := hsub0.mul hsub0
    have hfun : (fun θ' : Fin 2 → ℝ ↦ (θ' 0 - θBar 0) ^ 2) =
        fun θ' : Fin 2 → ℝ ↦ (θ' 0 - θBar 0) * (θ' 0 - θBar 0) := by ext θ'; ring
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v; simp; ring
  have h1 : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ (θ' 1 - θBar 1) ^ 2)
      ((2 * (θ 1 - θBar 1)) • proj2 1) θ := by
    have hmul := hsub1.mul hsub1
    have hfun : (fun θ' : Fin 2 → ℝ ↦ (θ' 1 - θBar 1) ^ 2) =
        fun θ' : Fin 2 → ℝ ↦ (θ' 1 - θBar 1) * (θ' 1 - θBar 1) := by ext θ'; ring
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v; simp; ring
  have hd : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ crObjective xBar θBar θ' x)
      ((1 / 2 : ℝ) • (((2 * (θ 0 - θBar 0)) • proj2 0) +
        ((2 * (θ 1 - θBar 1)) • proj2 1))) θ := by
    have hraw := (hasFDerivAt_const ((1 / 2 : ℝ) * 10 * (x 0 - xBar) ^ 2) θ).add
      ((h0.add h1).const_mul (1 / 2 : ℝ))
    refine hraw.congr_fderiv ?_
    ext v; simp
  rw [hd.fderiv]
  fin_cases j <;>
    simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      smul_eq_mul] <;>
    norm_num <;> ring

/-- Total parameter gradient (Section 4.3, lines 329–330):
`totalGrad j = (θ j - θBar j) + 10 * (x - xBar) * S(θ, x) 0 j`. -/
theorem totalGrad_crObjective (ξ xBar : ℝ) (θBar : Fin 2 → ℝ) (θ : Fin 2 → ℝ)
    (x : Fin 1 → ℝ) (j : Fin 2) :
    totalGrad (crObjective xBar θBar) (crField ξ) θ x j =
      (θ j - θBar j) + 10 * (x 0 - xBar) * sensitivity (crField ξ) θ x 0 j := by
  rw [totalGrad_def, Pi.add_apply, gradTheta_crObjective, gradX_crObjective,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply]
  ring

end ConversionDerivatives

/-! ### 3. Joint Non-Vacuity Witness and Retraction Discrepancy Witness -/

section ConversionWitnesses

/-- **Joint non-vacuity witness for Section 4**: for `ξ = 1`, `xBar = 1/5`, `θBar = ![4, 1]`, the
point `(θ*, xs*) = (![4, 1], ![1/5])` is a constrained global minimum of `crObjective` subject to
`crField 1 θ xs = 0`, has Hurwitz-stable invertible state Jacobian `jacX`, has vanishing total
gradient, and is an equilibrium of `optimizerField` for every retraction factor `lam : ℝ`. -/
theorem cr_rational_globalMin_witness (lam : ℝ) :
    let J := crObjective (1 / 5) ![4, 1]
    let f := crField 1
    let θStar : Fin 2 → ℝ := ![4, 1]
    let xsStar : Fin 1 → ℝ := ![1 / 5]
    IsConstrainedGlobalMin J f θStar xsStar ∧
      IsUnit (jacX f θStar xsStar) ∧
      (jacX f θStar xsStar).IsHurwitzStable ∧
      totalGrad J f θStar xsStar = 0 ∧
      optimizerField J f lam (θStar, xsStar) = 0 := by
  dsimp only
  set J := crObjective (1 / 5) ![4, 1]
  set f := crField 1
  set θStar : Fin 2 → ℝ := ![4, 1]
  set xsStar : Fin 1 → ℝ := ![1 / 5]
  have hsum : (0 : ℝ) < θStar 0 + θStar 1 := by simp [θStar]; norm_num
  have hss : IsSteadyState f θStar xsStar := by
    rw [isSteadyState_iff]; ext i; fin_cases i; simp [f, crField_apply, θStar, xsStar]; norm_num
  have hJ : IsUnit (jacX f θStar xsStar) := isUnit_jacX_crField hsum.ne' xsStar
  have hHur : (jacX f θStar xsStar).IsHurwitzStable := isHurwitzStable_jacX_crField hsum xsStar
  have hgrad : totalGrad J f θStar xsStar = 0 := by
    ext j
    rw [totalGrad_crObjective]
    fin_cases j <;> simp [θStar, xsStar]
  refine ⟨⟨hss, fun θ xs _ ↦ ?_⟩, hJ, hHur, hgrad,
    optimizerField_eq_zero_of_isSteadyState lam hss hJ hgrad⟩
  have hJ0 : J θStar xsStar = 0 := by simp [J, crObjective_apply, θStar, xsStar]
  rw [hJ0]
  dsimp only [J, crObjective_apply]
  positivity

/-- The printed ODE system (Equation 17, line 343) in Section 4, which contains a
typographical `θ₁²` in place of `θ₁` inside the retraction term `lam * (θ₂ * ξ - (θ₁² + θ₂) * x)`.
-/
noncomputable def crPaperTypoField (ξ xBar : ℝ) (θBar : Fin 2 → ℝ) (lam : ℝ) :
    (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
  fun p ↦
    (-pseudoTotalGrad (crObjective xBar θBar) (crField ξ) p.1 p.2,
      -(pseudoSensitivity (crField ξ) p.1 p.2 *ᵥ
          pseudoTotalGrad (crObjective xBar θBar) (crField ξ) p.1 p.2) +
        fun _ ↦ lam * (p.1 1 * ξ - (p.1 0 ^ 2 + p.1 1) * p.2 0))

/-- **Exact discrepancy between Equation 17 and Equation 11**:
the state-component difference equals `-lam * θ₁ * (θ₁ - 1) * x`. -/
theorem crPaperTypoField_snd_sub_optimizerField_snd (ξ xBar : ℝ) (θBar : Fin 2 → ℝ) (lam : ℝ)
    (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    (crPaperTypoField ξ xBar θBar lam (θ, x)).2 0 -
        (optimizerField (crObjective xBar θBar) (crField ξ) lam (θ, x)).2 0 =
      -lam * θ 0 * (θ 0 - 1) * x 0 := by
  dsimp only [crPaperTypoField, optimizerField_apply, Pi.add_apply, Pi.smul_apply, crField_apply,
    smul_eq_mul]
  ring

/-- **Formalization Note 3 witness (Section 4, Equation 17, line 343)**: at the paper's benchmark
parameters `ξ = 1`, `xBar = 0.2`, `θBar = ![3.9, 1.5]`, `lam = 1`, and a point
`(![4, 1], ![0.2])` on the true steady-state manifold `IsSteadyState (crField 1) ![4, 1] ![0.2]`,
the retraction term in the printed Equation 17 is `-2.4 ≠ 0` whereas
`lam • crField 1 ![4, 1] ![0.2] = 0`. -/
theorem crPaperTypoField_erratum_witness :
    let θ : Fin 2 → ℝ := ![4, 1]
    let x : Fin 1 → ℝ := ![0.2]
    IsSteadyState (crField 1) θ x ∧
      (crPaperTypoField 1 0.2 ![3.9, 1.5] 1 (θ, x)).2 0 ≠
        (optimizerField (crObjective 0.2 ![3.9, 1.5]) (crField 1) 1 (θ, x)).2 0 := by
  dsimp only
  set θ : Fin 2 → ℝ := ![4, 1]
  set x : Fin 1 → ℝ := ![0.2]
  refine ⟨by rw [isSteadyState_iff]; ext i; fin_cases i; simp [crField_apply, θ, x]; norm_num, ?_⟩
  intro heq
  have hdiff := crPaperTypoField_snd_sub_optimizerField_snd 1 0.2 ![3.9, 1.5] 1 θ x
  rw [heq, sub_self] at hdiff
  simp [θ, x] at hdiff
  norm_num at hdiff

end ConversionWitnesses

end Papers.arxiv_1511_01658
