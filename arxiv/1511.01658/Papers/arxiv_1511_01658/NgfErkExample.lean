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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1511_01658.ManifoldGeometry
public import Papers.arxiv_1511_01658.MultiExperiment

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 2: NGF-Induced Erk Activation Pathway and Structural Non-Identifiability

This module formalizes Section 5 ("Example 2: NGF-induced Erk activation") of Anna Fiedler,
Fabian J. Theis, and Jan Hasenauer (`arXiv:1511.01658v1`, `SimualtionbasedOptiODE.tex`,
lines 363–446):

1. **Pathway ODE and analytical steady state (Equations 18–19)**:
   `ngfErkField`, `ngfErkSteadyState1`, `ngfErkSteadyState`, and unique steady-state equivalence
   `isSteadyState_ngfErkSteadyState_iff` for all `u ≥ 0`.
2. **State Jacobian and Hurwitz stability**: exact lower-triangular state Jacobian
   `jacX_ngfErkField`, invertibility `isUnit_jacX_ngfErkField`, single-dose Hurwitz stability
   `isHurwitzStable_jacX_ngfErkField`, and multi-dose block-diagonal Hurwitz stability
   `isHurwitzStable_jacX_concat_ngfErkField`.
3. **26-to-6 variable reduction equivalence (Equations 20–21)**: constrained multi-dose objective
   `ngfErkConstrainedObj`, reduced 6-parameter objective `ngfErkReducedObj`, and exact
   global-minimum equivalence `isConstrainedGlobalMin_ngfErkConstrainedObj_iff`.
4. **Structural parameter non-identifiability (Section 5.4, line 436)**: translational shift
   `ngfErkShift c θ = (θ₁ + c, θ₂ + c, θ₃, θ₄, θ₅, θ₆)` leaves `ngfErkSteadyState` and
   `ngfErkReducedObj` identically invariant (`ngfErkSteadyState_ngfErkShift`,
   `ngfErkReducedObj_ngfErkShift`), refuting local strict convexity on every neighborhood
   (`not_strictConvexOn_ngfErkReducedObj`).

## Main declarations

- `Papers.arxiv_1511_01658.ngfErkField`, `Papers.arxiv_1511_01658.ngfErkSteadyState1`,
  `Papers.arxiv_1511_01658.ngfErkSteadyState`,
  `Papers.arxiv_1511_01658.isSteadyState_ngfErkSteadyState_iff`.
- `Papers.arxiv_1511_01658.jacX_ngfErkField`, `Papers.arxiv_1511_01658.isUnit_jacX_ngfErkField`,
  `Papers.arxiv_1511_01658.isHurwitzStable_jacX_ngfErkField`,
  `Papers.arxiv_1511_01658.isHurwitzStable_jacX_concat_ngfErkField`.
- `Papers.arxiv_1511_01658.ngfErkConstrainedObj`,
  `Papers.arxiv_1511_01658.ngfErkReducedObj`,
  `Papers.arxiv_1511_01658.ngfErkReducedObj_eq_reducedObjective`,
  `Papers.arxiv_1511_01658.isConstrainedGlobalMin_ngfErkConstrainedObj_iff`.
- `Papers.arxiv_1511_01658.ngfErkShift`,
  `Papers.arxiv_1511_01658.ngfErkSteadyState_ngfErkShift`,
  `Papers.arxiv_1511_01658.ngfErkReducedObj_ngfErkShift`,
  `Papers.arxiv_1511_01658.not_strictConvexOn_ngfErkReducedObj`.

## Source correspondence

Anchored to `SimualtionbasedOptiODE.tex` (`arXiv:1511.01658v1`), Section 5 (Equations 18–21 and
Section 5.4; lines 363–446).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1511_01658

open Matrix
open scoped Matrix

/-! ### 1. Pathway Model, Steady State, and State Jacobian Stability -/

section NgfErkModel

/-- NGF-induced Erk activation ODE vector field (Equation 18), with log10 rate
parameters `θ : Fin 6 → ℝ`, state `x = ![x₁, x₂]` (`TrkA`, `Erk`), and NGF dose `u : ℝ`. -/
noncomputable def ngfErkField (u : ℝ) (θ : Fin 6 → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => (10 : ℝ) ^ (θ 0) * u * ((10 : ℝ) ^ (θ 4) - x 0) - (10 : ℝ) ^ (θ 1) * x 0
  | 1 => (x 0 + (10 : ℝ) ^ (θ 2)) * ((10 : ℝ) ^ (θ 5) - x 1) - (10 : ℝ) ^ (θ 3) * x 1

@[simp, grind =]
theorem ngfErkField_zero (u : ℝ) (θ : Fin 6 → ℝ) (x : Fin 2 → ℝ) :
    ngfErkField u θ x 0 =
      (10 : ℝ) ^ (θ 0) * u * ((10 : ℝ) ^ (θ 4) - x 0) - (10 : ℝ) ^ (θ 1) * x 0 := rfl

@[simp, grind =]
theorem ngfErkField_one (u : ℝ) (θ : Fin 6 → ℝ) (x : Fin 2 → ℝ) :
    ngfErkField u θ x 1 =
      (x 0 + (10 : ℝ) ^ (θ 2)) * ((10 : ℝ) ^ (θ 5) - x 1) - (10 : ℝ) ^ (θ 3) * x 1 := rfl

/-- Analytical TrkA steady state (Equation 19, first component):
`x_{s,1}(θ) = 10^{θ₁ + θ₅} u / (10^{θ₁} u + 10^{θ₂})`. -/
noncomputable def ngfErkSteadyState1 (u : ℝ) (θ : Fin 6 → ℝ) : ℝ :=
  (10 : ℝ) ^ (θ 0 + θ 4) * u / ((10 : ℝ) ^ (θ 0) * u + (10 : ℝ) ^ (θ 1))

/-- Analytical steady state (Equation 19) for `(TrkA, Erk)`. -/
noncomputable def ngfErkSteadyState (u : ℝ) (θ : Fin 6 → ℝ) : Fin 2 → ℝ
  | 0 => ngfErkSteadyState1 u θ
  | 1 => (10 : ℝ) ^ (θ 5) * (ngfErkSteadyState1 u θ + (10 : ℝ) ^ (θ 2)) /
      (ngfErkSteadyState1 u θ + (10 : ℝ) ^ (θ 2) + (10 : ℝ) ^ (θ 3))

@[simp, grind =]
theorem ngfErkSteadyState_zero (u : ℝ) (θ : Fin 6 → ℝ) :
    ngfErkSteadyState u θ 0 = ngfErkSteadyState1 u θ := rfl

@[simp, grind =]
theorem ngfErkSteadyState_one (u : ℝ) (θ : Fin 6 → ℝ) :
    ngfErkSteadyState u θ 1 =
      (10 : ℝ) ^ (θ 5) * (ngfErkSteadyState1 u θ + (10 : ℝ) ^ (θ 2)) /
        (ngfErkSteadyState1 u θ + (10 : ℝ) ^ (θ 2) + (10 : ℝ) ^ (θ 3)) := rfl

private lemma rpow10_pos (r : ℝ) : 0 < (10 : ℝ) ^ r :=
  Real.rpow_pos_of_pos (by norm_num) r

private lemma ngfErkDenom1_pos {u : ℝ} (hu : 0 ≤ u) (θ : Fin 6 → ℝ) :
    0 < (10 : ℝ) ^ (θ 0) * u + (10 : ℝ) ^ (θ 1) := by
  have h1 : 0 ≤ (10 : ℝ) ^ (θ 0) * u := mul_nonneg (rpow10_pos _).le hu
  have h2 : 0 < (10 : ℝ) ^ (θ 1) := rpow10_pos _
  linarith

private lemma ngfErkSteadyState1_nonneg {u : ℝ} (hu : 0 ≤ u) (θ : Fin 6 → ℝ) :
    0 ≤ ngfErkSteadyState1 u θ :=
  div_nonneg (mul_nonneg (rpow10_pos _).le hu) (ngfErkDenom1_pos hu θ).le

private lemma ngfErkDenom2_pos {u : ℝ} (hu : 0 ≤ u) (θ : Fin 6 → ℝ) :
    0 < ngfErkSteadyState1 u θ + (10 : ℝ) ^ (θ 2) + (10 : ℝ) ^ (θ 3) := by
  have h1 : 0 ≤ ngfErkSteadyState1 u θ := ngfErkSteadyState1_nonneg hu θ
  have h2 : 0 < (10 : ℝ) ^ (θ 2) := rpow10_pos _
  have h3 : 0 < (10 : ℝ) ^ (θ 3) := rpow10_pos _
  linarith

/-- For every nonnegative NGF dose `u ≥ 0` and parameter vector `θ : Fin 6 → ℝ`,
`ngfErkSteadyState u θ` is the unique steady state of `ngfErkField u θ`. -/
theorem isSteadyState_ngfErkSteadyState_iff {u : ℝ} (hu : 0 ≤ u) (θ : Fin 6 → ℝ)
    (x : Fin 2 → ℝ) :
    IsSteadyState (ngfErkField u) θ x ↔ x = ngfErkSteadyState u θ := by
  have hd1 := ngfErkDenom1_pos hu θ
  have hd2 := ngfErkDenom2_pos hu θ
  have hadd : (10 : ℝ) ^ (θ 0 + θ 4) = (10 : ℝ) ^ (θ 0) * (10 : ℝ) ^ (θ 4) :=
    Real.rpow_add (by norm_num : (0 : ℝ) < 10) (θ 0) (θ 4)
  rw [isSteadyState_iff, funext_iff, Fin.forall_fin_two, Pi.zero_apply, Pi.zero_apply,
    ngfErkField_zero, ngfErkField_one]
  constructor
  · rintro ⟨h0, h1⟩
    have hx0 : x 0 = ngfErkSteadyState1 u θ := by
      rw [ngfErkSteadyState1, hadd]
      exact eq_div_of_mul_eq hd1.ne' (by linarith)
    ext i
    fin_cases i
    · change x 0 = ngfErkSteadyState u θ 0
      exact hx0
    · change x 1 = ngfErkSteadyState u θ 1
      rw [ngfErkSteadyState_one, ← hx0]
      exact eq_div_of_mul_eq (hx0 ▸ hd2).ne' (by linarith)
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [ngfErkSteadyState_zero, ngfErkSteadyState1, hadd]
      have hmul := div_mul_cancel₀ ((10 : ℝ) ^ (θ 0) * (10 : ℝ) ^ (θ 4) * u) hd1.ne'
      linarith
    · rw [ngfErkSteadyState_zero, ngfErkSteadyState_one]
      have hmul := div_mul_cancel₀
        ((10 : ℝ) ^ (θ 5) * (ngfErkSteadyState1 u θ + (10 : ℝ) ^ (θ 2))) hd2.ne'
      linarith

private abbrev proj2Fin (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

private lemma hasFDerivAt_proj2Fin (i : Fin 2) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' i) (proj2Fin i) x :=
  (proj2Fin i).hasFDerivAt

/-- Exact lower-triangular `2 × 2` state Jacobian `jacX (ngfErkField u) θ x`. -/
theorem jacX_ngfErkField (u : ℝ) (θ : Fin 6 → ℝ) (x : Fin 2 → ℝ) :
    jacX (ngfErkField u) θ x =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => -((10 : ℝ) ^ (θ 0) * u + (10 : ℝ) ^ (θ 1))
        | 0, 1 => 0
        | 1, 0 => (10 : ℝ) ^ (θ 5) - x 1
        | 1, 1 => -(x 0 + (10 : ℝ) ^ (θ 2) + (10 : ℝ) ^ (θ 3)) := by
  ext i j
  rw [jacX_apply]
  fin_cases i
  · change fderiv ℝ (fun x' : Fin 2 → ℝ ↦ ngfErkField u θ x' 0) x (Pi.single j 1) = _
    have hd0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ ngfErkField u θ x' 0)
        (-((10 : ℝ) ^ (θ 0) * u + (10 : ℝ) ^ (θ 1)) • proj2Fin 0) x := by
      have hraw : HasFDerivAt (fun x' : Fin 2 → ℝ ↦
          (10 : ℝ) ^ (θ 0) * u * ((10 : ℝ) ^ (θ 4) - x' 0) - (10 : ℝ) ^ (θ 1) * x' 0)
          (((10 : ℝ) ^ (θ 0) * u) • (0 - proj2Fin 0) -
            ((10 : ℝ) ^ (θ 1)) • proj2Fin 0) x :=
        ((hasFDerivAt_const ((10 : ℝ) ^ (θ 4)) x).sub (hasFDerivAt_proj2Fin 0 x)).const_mul
          ((10 : ℝ) ^ (θ 0) * u) |>.sub
          ((hasFDerivAt_proj2Fin 0 x).const_mul ((10 : ℝ) ^ (θ 1)))
      refine hraw.congr_fderiv ?_
      ext v
      simp [sub_eq_add_neg, add_mul]
      ring
    rw [hd0.fderiv]
    fin_cases j <;> simp
  · change fderiv ℝ (fun x' : Fin 2 → ℝ ↦ ngfErkField u θ x' 1) x (Pi.single j 1) = _
    have hd1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ ngfErkField u θ x' 1)
        (((10 : ℝ) ^ (θ 5) - x 1) • proj2Fin 0 +
          (-(x 0 + (10 : ℝ) ^ (θ 2) + (10 : ℝ) ^ (θ 3))) • proj2Fin 1) x := by
      have hprod := (hasFDerivAt_proj2Fin 0 x).add_const ((10 : ℝ) ^ (θ 2)) |>.mul
        ((hasFDerivAt_const ((10 : ℝ) ^ (θ 5)) x).sub (hasFDerivAt_proj2Fin 1 x))
      have hsub := hprod.sub ((hasFDerivAt_proj2Fin 1 x).const_mul ((10 : ℝ) ^ (θ 3)))
      refine hsub.congr_fderiv ?_
      ext v
      simp [sub_eq_add_neg]
      ring
    rw [hd1.fderiv]
    fin_cases j <;> simp

/-- **Single-dose Hurwitz stability of the NGF--Erk state Jacobian**: for every `u ≥ 0` and
`θ : Fin 6 → ℝ`, `jacX (ngfErkField u) θ (ngfErkSteadyState u θ)` is Hurwitz stable. -/
theorem isHurwitzStable_jacX_ngfErkField {u : ℝ} (hu : 0 ≤ u) (θ : Fin 6 → ℝ) :
    (jacX (ngfErkField u) θ (ngfErkSteadyState u θ)).IsHurwitzStable := by
  have hd1 := ngfErkDenom1_pos hu θ
  have hd2 := ngfErkDenom2_pos hu θ
  rw [Matrix.isHurwitzStable_fin_two_iff, jacX_ngfErkField, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, ngfErkSteadyState_zero]
  constructor
  · linarith
  · nlinarith

/-- Invertibility of the NGF--Erk state Jacobian at `ngfErkSteadyState u θ` for every `u ≥ 0`. -/
theorem isUnit_jacX_ngfErkField {u : ℝ} (hu : 0 ≤ u) (θ : Fin 6 → ℝ) :
    IsUnit (jacX (ngfErkField u) θ (ngfErkSteadyState u θ)) :=
  isUnit_of_isHurwitzStable (isHurwitzStable_jacX_ngfErkField hu θ)

/-- **Multi-dose Hurwitz stability (Equation 20)**: for any finite dose index type
`MIdx` (e.g. `Fin 10`) and nonnegative doses `u : MIdx → ℝ`, the concatenated state Jacobian
`jacX (concatField fun k ↦ ngfErkField (u k))` at the steady-state branch is Hurwitz stable and
invertible. -/
theorem isHurwitzStable_jacX_concat_ngfErkField {MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    {u : MIdx → ℝ} (hu : ∀ k : MIdx, 0 ≤ u k) (θ : Fin 6 → ℝ) :
    (jacX (concatField fun k ↦ ngfErkField (u k)) θ
      (fun ik ↦ ngfErkSteadyState (u ik.2) θ ik.1)).IsHurwitzStable ∧
    IsUnit (jacX (concatField fun k ↦ ngfErkField (u k)) θ
      (fun ik ↦ ngfErkSteadyState (u ik.2) θ ik.1)) := by
  have hdiff : ∀ k : MIdx, DifferentiableAt ℝ (fun x' ↦ ngfErkField (u k) θ x')
      (fun i ↦ ngfErkSteadyState (u k) θ i) := by
    intro k
    let xs := ngfErkSteadyState (u k) θ
    have hx0 : DifferentiableAt ℝ (fun x' : Fin 2 → ℝ ↦ x' 0) xs :=
      (hasFDerivAt_proj2Fin 0 xs).differentiableAt
    have hx1 : DifferentiableAt ℝ (fun x' : Fin 2 → ℝ ↦ x' 1) xs :=
      (hasFDerivAt_proj2Fin 1 xs).differentiableAt
    have h0 : DifferentiableAt ℝ (fun x' : Fin 2 → ℝ ↦ ngfErkField (u k) θ x' 0) xs :=
      ((differentiableAt_const _).sub hx0).const_mul _ |>.sub (hx0.const_mul _)
    have h1 : DifferentiableAt ℝ (fun x' : Fin 2 → ℝ ↦ ngfErkField (u k) θ x' 1) xs :=
      ((hx0.add_const _).mul ((differentiableAt_const _).sub hx1)).sub (hx1.const_mul _)
    rw [differentiableAt_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hjac : jacX (concatField fun k ↦ ngfErkField (u k)) θ
      (fun ik ↦ ngfErkSteadyState (u ik.2) θ ik.1) =
      Matrix.blockDiagonal fun k ↦ jacX (ngfErkField (u k)) θ (ngfErkSteadyState (u k) θ) := by
    simpa using jacX_concatField (f := fun k ↦ ngfErkField (u k)) (θ := θ)
      (x := fun ik ↦ ngfErkSteadyState (u ik.2) θ ik.1) hdiff
  have hHur : (jacX (concatField fun k ↦ ngfErkField (u k)) θ
      (fun ik ↦ ngfErkSteadyState (u ik.2) θ ik.1)).IsHurwitzStable := by
    rw [hjac, isHurwitzStable_blockDiagonal_iff]
    exact fun k ↦ isHurwitzStable_jacX_ngfErkField (hu k) θ
  exact ⟨hHur, isUnit_of_isHurwitzStable hHur⟩

end NgfErkModel

/-! ### 2. 26-to-6 Variable Reduction Equivalence and Structural Non-Identifiability -/

section NgfErkOptimizationAndIdentifiability

/-- Full constrained multi-dose least-squares objective (Equation 20):
`J(θ, {x_s^k}) = (1/2) ∑ k, (x_{s,2}^k - xBar_{s,2}^k)^2` (`26` variables for `MIdx = Fin 10`). -/
noncomputable def ngfErkConstrainedObj {MIdx : Type*} [Fintype MIdx] (_u : MIdx → ℝ)
    (xBar2 : MIdx → ℝ) (_θ : Fin 6 → ℝ) (x : Fin 2 × MIdx → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : MIdx, (x (1, k) - xBar2 k) ^ 2

/-- Reduced 6-parameter unconstrained objective (Equation 21) obtained by
substituting the analytical steady state `ngfErkSteadyState (u k) θ` into `ngfErkConstrainedObj`.
-/
noncomputable def ngfErkReducedObj {MIdx : Type*} [Fintype MIdx] (u : MIdx → ℝ) (xBar2 : MIdx → ℝ)
    (θ : Fin 6 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : MIdx, (ngfErkSteadyState (u k) θ 1 - xBar2 k) ^ 2

/-- `ngfErkReducedObj` equals `reducedObjective` of `ngfErkConstrainedObj` along the steady-state
manifold. -/
theorem ngfErkReducedObj_eq_reducedObjective {MIdx : Type*} [Fintype MIdx]
    (u : MIdx → ℝ) (xBar2 : MIdx → ℝ) :
    ngfErkReducedObj u xBar2 =
      reducedObjective (ngfErkConstrainedObj u xBar2)
        (fun θ ik ↦ ngfErkSteadyState (u ik.2) θ ik.1) := by
  ext θ
  simp [ngfErkReducedObj, reducedObjective_apply, ngfErkConstrainedObj]

/-- **26-to-6 variable reduction equivalence (Equation 20 ↔ Equation 21)**:
for nonnegative doses `u k ≥ 0`, `(θStar, xStar)` is a global minimum of the constrained multi-dose
problem iff `xStar` is the concatenated analytical steady state at `θStar` and `θStar` is an
unconstrained global minimum of `ngfErkReducedObj`. -/
theorem isConstrainedGlobalMin_ngfErkConstrainedObj_iff {MIdx : Type*} [Fintype MIdx]
    {u : MIdx → ℝ} (hu : ∀ k : MIdx, 0 ≤ u k) (xBar2 : MIdx → ℝ)
    (θStar : Fin 6 → ℝ) (xStar : Fin 2 × MIdx → ℝ) :
    IsConstrainedGlobalMin (ngfErkConstrainedObj u xBar2)
      (concatField fun k ↦ ngfErkField (u k)) θStar xStar ↔
      xStar = (fun ik ↦ ngfErkSteadyState (u ik.2) θStar ik.1) ∧
        ∀ θ : Fin 6 → ℝ, ngfErkReducedObj u xBar2 θStar ≤ ngfErkReducedObj u xBar2 θ := by
  have hss_iff : ∀ (θ : Fin 6 → ℝ) (x : Fin 2 × MIdx → ℝ),
      IsSteadyState (concatField fun k ↦ ngfErkField (u k)) θ x ↔
        x = (fun ik ↦ ngfErkSteadyState (u ik.2) θ ik.1) := by
    intro θ x
    rw [isSteadyState_concatField_iff]
    simp only [isSteadyState_ngfErkSteadyState_iff (hu _)]
    constructor
    · intro h
      ext ⟨i, k⟩
      exact congrFun (h k) i
    · rintro rfl k
      ext i
      rfl
  rw [isConstrainedGlobalMin_iff, hss_iff]
  constructor
  · rintro ⟨rfl, hmin⟩
    refine ⟨rfl, fun θ ↦ ?_⟩
    simpa [ngfErkReducedObj, ngfErkConstrainedObj] using
      hmin θ (fun ik ↦ ngfErkSteadyState (u ik.2) θ ik.1) ((hss_iff θ _).mpr rfl)
  · rintro ⟨rfl, hred⟩
    refine ⟨rfl, fun θ x hx ↦ ?_⟩
    rw [hss_iff] at hx
    subst hx
    simpa [ngfErkReducedObj, ngfErkConstrainedObj] using hred θ

/-- Translational parameter shift `(θ₁, θ₂, θ₃, θ₄, θ₅, θ₆) ↦ (θ₁ + c, θ₂ + c, θ₃, θ₄, θ₅, θ₆)`
along the structural non-identifiability direction of Equation 19. -/
def ngfErkShift (c : ℝ) (θ : Fin 6 → ℝ) : Fin 6 → ℝ
  | 0 => θ 0 + c
  | 1 => θ 1 + c
  | 2 => θ 2
  | 3 => θ 3
  | 4 => θ 4
  | 5 => θ 5

/-- Shifting `θ₁` and `θ₂` by any `c : ℝ` leaves `ngfErkSteadyState1 u θ` unchanged. -/
theorem ngfErkSteadyState1_ngfErkShift (c u : ℝ) (θ : Fin 6 → ℝ) :
    ngfErkSteadyState1 u (ngfErkShift c θ) = ngfErkSteadyState1 u θ := by
  have hc : (10 : ℝ) ^ c ≠ 0 := (rpow10_pos c).ne'
  have hnum : (10 : ℝ) ^ ((θ 0 + c) + θ 4) = (10 : ℝ) ^ c * (10 : ℝ) ^ (θ 0 + θ 4) := by
    have heq : (θ 0 + c) + θ 4 = c + (θ 0 + θ 4) := by ring
    rw [heq, Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
  have hden0 : (10 : ℝ) ^ (θ 0 + c) = (10 : ℝ) ^ c * (10 : ℝ) ^ (θ 0) := by
    rw [add_comm, Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
  have hden1 : (10 : ℝ) ^ (θ 1 + c) = (10 : ℝ) ^ c * (10 : ℝ) ^ (θ 1) := by
    rw [add_comm, Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
  dsimp only [ngfErkSteadyState1, ngfErkShift]
  rw [hnum, hden0, hden1]
  have hfac_num : (10 : ℝ) ^ c * (10 : ℝ) ^ (θ 0 + θ 4) * u =
      (10 : ℝ) ^ c * ((10 : ℝ) ^ (θ 0 + θ 4) * u) := by ring
  have hfac_den : (10 : ℝ) ^ c * (10 : ℝ) ^ (θ 0) * u + (10 : ℝ) ^ c * (10 : ℝ) ^ (θ 1) =
      (10 : ℝ) ^ c * ((10 : ℝ) ^ (θ 0) * u + (10 : ℝ) ^ (θ 1)) := by ring
  rw [hfac_num, hfac_den, mul_div_mul_left _ _ hc]

/-- Shifting `θ₁` and `θ₂` by any `c : ℝ` leaves the full steady state `ngfErkSteadyState u θ`
unchanged. -/
theorem ngfErkSteadyState_ngfErkShift (c u : ℝ) (θ : Fin 6 → ℝ) :
    ngfErkSteadyState u (ngfErkShift c θ) = ngfErkSteadyState u θ := by
  ext i
  fin_cases i
  · exact ngfErkSteadyState1_ngfErkShift c u θ
  · simp [ngfErkSteadyState_one, ngfErkSteadyState1_ngfErkShift, ngfErkShift]

/-- **Structural invariance of the reduced objective (Section 5.4, line 436)**:
`ngfErkReducedObj u xBar2 (ngfErkShift c θ) = ngfErkReducedObj u xBar2 θ` for every `c : ℝ`. -/
theorem ngfErkReducedObj_ngfErkShift {MIdx : Type*} [Fintype MIdx]
    (u : MIdx → ℝ) (xBar2 : MIdx → ℝ) (c : ℝ) (θ : Fin 6 → ℝ) :
    ngfErkReducedObj u xBar2 (ngfErkShift c θ) = ngfErkReducedObj u xBar2 θ := by
  simp [ngfErkReducedObj, ngfErkSteadyState_one, ngfErkSteadyState1_ngfErkShift, ngfErkShift]

/-- **Refutation of local strict convexity for the NGF--Erk reduced objective (Section 5.4,
line 436)**: because `ngfErkReducedObj u xBar2` is constant along every line
`c ↦ ngfErkShift c θStar`, it is not strictly convex on any open ball `Metric.ball θStar δ`
(`δ > 0`). -/
theorem not_strictConvexOn_ngfErkReducedObj {MIdx : Type*} [Fintype MIdx]
    (u : MIdx → ℝ) (xBar2 : MIdx → ℝ) (θStar : Fin 6 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ StrictConvexOn ℝ (Metric.ball θStar δ) (ngfErkReducedObj u xBar2) := by
  intro hsc
  let c : ℝ := δ / 2
  have hc : 0 < c := half_pos hδ
  let θ₁ : Fin 6 → ℝ := ngfErkShift c θStar
  have hmem0 : θStar ∈ Metric.ball θStar δ := Metric.mem_ball_self hδ
  have hdist : dist θ₁ θStar = c := by
    have hle : dist θ₁ θStar ≤ c := by
      rw [dist_pi_le_iff hc.le]
      intro i
      fin_cases i <;> simp [θ₁, ngfErkShift, abs_of_pos hc, hc.le]
    have hge : c ≤ dist θ₁ θStar := by
      have h0 : dist (θ₁ 0) (θStar 0) ≤ dist θ₁ θStar := dist_le_pi_dist θ₁ θStar 0
      simpa [θ₁, ngfErkShift, Real.dist_eq, abs_of_pos hc] using h0
    linarith
  have hmem1 : θ₁ ∈ Metric.ball θStar δ := by
    rw [Metric.mem_ball, hdist]
    dsimp [c]; linarith
  have hne : θStar ≠ θ₁ := by
    intro heq
    have h0 := congrFun heq 0
    simp [θ₁, ngfErkShift] at h0
    linarith
  have hmid_eq : (1 / 2 : ℝ) • θStar + (1 / 2 : ℝ) • θ₁ = ngfErkShift (c / 2) θStar := by
    ext i
    fin_cases i <;> simp [θ₁, ngfErkShift] <;> ring
  have hlt := hsc.2 hmem0 hmem1 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid_eq, ngfErkReducedObj_ngfErkShift] at hlt
  have hinv : ngfErkReducedObj u xBar2 θ₁ = ngfErkReducedObj u xBar2 θStar :=
    ngfErkReducedObj_ngfErkShift u xBar2 c θStar
  rw [hinv] at hlt
  simp only [smul_eq_mul] at hlt
  linarith

end NgfErkOptimizationAndIdentifiability

end Papers.arxiv_1511_01658
