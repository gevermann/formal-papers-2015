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

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1511_01658.ManifoldGeometry

import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Local Exponential Convergence via Singular-Perturbation Linearization

This module formalizes the Section 3.2 ("Analysis of simulation-based optimisation method")
assumptions, shifted singular-perturbation system, and spectral Hurwitz stability lemmas of Anna
Fiedler, Fabian J. Theis, and Jan Hasenauer (`arXiv:1511.01658v1`, `SimualtionbasedOptiODE.tex`,
lines 172–232); Theorem 3.1 (`local_exponential_convergence`) and the Note 2 quartic witness
(`quartic_strictlyConvex_not_expStable_witness`) are proved in `LocalConvergence.lean`:

1. **Assumptions 3.1–3.4**: local steady-state manifold `HasLocalSteadyStateManifold`,
   uniform local exponential stability `IsUniformlyLocallyExpStable`, local strict convexity
   `IsLocallyStrictlyConvexOn` and positive-definite reduced Hessian `HasPosDefReducedHessian`,
   and bounded second derivatives `HasBoundedSecondDerivatives`.
2. **Shifted singular-perturbation system (Equation 13)**:
   `shiftedSlowField`, `shiftedFastField`, and `shiftedOptimizerField` in deviance coordinates
   `(dθ, dx) = (θ - θ*, x_s - x_s*)`, together with properties (i), (ii), and (iv) on the
   regular steady-state manifold.
3. **Spectral Hurwitz stability lemmas for Theorem 3.1**:
   negative positive-definite Hurwitz stability `neg_posDef_isHurwitzStable`, state-Jacobian
   Hurwitz stability from uniform exponential stability
   `isHurwitzStable_jacX_of_isUniformlyLocallyExpStable`, and block-triangular similarity of the
   linearized optimizer field via the boundary-layer shear transformation
   `isHurwitzStable_linearizedOptimizerField`.

## Main declarations

- `Papers.arxiv_1511_01658.HasLocalSteadyStateManifold`,
  `Papers.arxiv_1511_01658.IsUniformlyLocallyExpStable`,
  `Papers.arxiv_1511_01658.IsLocallyStrictlyConvexOn`,
  `Papers.arxiv_1511_01658.reducedHessian`,
  `Papers.arxiv_1511_01658.HasPosDefReducedHessian`,
  `Papers.arxiv_1511_01658.HasBoundedSecondDerivatives`.
- `Papers.arxiv_1511_01658.shiftedSlowField`, `Papers.arxiv_1511_01658.shiftedFastField`,
  `Papers.arxiv_1511_01658.shiftedOptimizerField`,
  `Papers.arxiv_1511_01658.shiftedOptimizerField_eq_optimizerField`.
- `Papers.arxiv_1511_01658.neg_posDef_isHurwitzStable`,
  `Papers.arxiv_1511_01658.isHurwitzStable_jacX_of_isUniformlyLocallyExpStable`,
  `Papers.arxiv_1511_01658.isHurwitzStable_linearizedOptimizerField`.

## Source correspondence

Anchored to `SimualtionbasedOptiODE.tex` (`arXiv:1511.01658v1`), Section 3.2 (Assumptions 3.1–3.4,
Equation 13, and spectral lemmas for Theorem 3.1; lines 172–232).

## Formalization notes

- **Note 2 (Section 3.2, Assumption 3.3 and Theorem 3.1, lines 183 and 217)**: Assumption 3.3
  assumes only that the reduced objective `J(θ, x_s(θ))` is locally strictly convex in `θ`, and
  item (iv) of the proof of Theorem 3.1 (line 217) deduces local exponential stability of the
  reduced gradient system directly from strict local convexity alone. As formalized in
  `LocalConvergence.lean` (`quartic_strictlyConvex_not_expStable_witness`), `J(θ, x) = θ⁴ + x²`,
  `f(θ, x) = -x` has strictly convex `J(θ, 0) = θ⁴` on `ℝ` yet `d²J/dθ²(0) = 0` and exponential
  stability fails; Theorem 3.1 (`local_exponential_convergence` in `LocalConvergence.lean`)
  therefore requires `HasPosDefReducedHessian`.
-/

@[expose] public section

namespace Papers.arxiv_1511_01658

open Filter Matrix Metric Topology
open scoped Matrix

/-! ### 1. Section 3.2 Assumptions and Shifted Singular-Perturbation System -/

section AssumptionsAndShiftedSystem

variable {UIdx XIdx : Type*}

/-- **Assumption 3.1**: there exists a locally
isolated steady-state branch `xMap` satisfying `xMap θStar = xsStar` and `f θ (xMap θ) = 0` for all
`‖θ - θStar‖ ≤ c`. -/
def HasLocalSteadyStateManifold [Fintype UIdx] [Fintype XIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (c : ℝ) : Prop :=
  0 < c ∧ xMap θStar = xsStar ∧
    (∀ θ : UIdx → ℝ, ‖θ - θStar‖ ≤ c → IsSteadyState f θ (xMap θ)) ∧
    (∃ ζIso > (0 : ℝ), ∀ θ : UIdx → ℝ, ‖θ - θStar‖ ≤ c →
      ∀ xs : XIdx → ℝ, ‖xs - xMap θ‖ < ζIso → IsSteadyState f θ xs → xs = xMap θ)

/-- **Assumption 3.2**: the steady state `xMap θ`
of `dx/dt = f θ x` is locally exponentially stable uniformly in `θ` for `‖θ - θStar‖ ≤ c`: there
exist uniform `ζ₀ > 0`, `k ≥ 1`, and `γ > 0` such that for every `θ` with `‖θ - θStar‖ ≤ c`,
every initial state `x₀` with `‖x₀ - xMap θ‖ < ζ₀` admits a forward trajectory on `[0, ∞)` and
every forward trajectory on `[0, ∞)` starting in that ball decays exponentially with rate `γ`. -/
def IsUniformlyLocallyExpStable [Fintype UIdx] [Fintype XIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (c : ℝ) : Prop :=
  ∃ ζ₀ > (0 : ℝ), ∃ k ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
    ∀ θ : UIdx → ℝ, ‖θ - θStar‖ ≤ c →
      (∀ x₀ : XIdx → ℝ, ‖x₀ - xMap θ‖ < ζ₀ →
        ∃ x : ℝ → XIdx → ℝ, x 0 = x₀ ∧ ContinuousOn x (Set.Ici 0) ∧
          ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f θ (x t)) (Set.Ici 0) t) ∧
      ∀ x : ℝ → XIdx → ℝ,
        ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f θ (x t)) (Set.Ici 0) t) →
        ‖x 0 - xMap θ‖ < ζ₀ →
        ∀ t ≥ (0 : ℝ), ‖x t - xMap θ‖ ≤ k * ‖x 0 - xMap θ‖ * Real.exp (-γ * t)

/-- **Assumption 3.3**: the reduced objective
`reducedObjective J xMap` is strictly convex on a neighborhood of `θStar`. -/
def IsLocallyStrictlyConvexOn [Fintype UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (θStar : UIdx → ℝ) (c : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), δ ≤ c ∧ StrictConvexOn ℝ (ball θStar δ) (reducedObjective J xMap)

/-- Hessian matrix `∇²_θ (J(θ, xMap θ))` of the reduced objective at `θ`, defined as the
coordinate Jacobian of `coordGrad (reducedObjective J xMap)`. -/
noncomputable def reducedHessian [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) : Matrix UIdx UIdx ℝ :=
  AdjointSensitivity.coordJacobian (AdjointSensitivity.coordGrad (reducedObjective J xMap)) θ

theorem reducedHessian_def [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) :
    reducedHessian J xMap θ =
      AdjointSensitivity.coordJacobian
        (AdjointSensitivity.coordGrad (reducedObjective J xMap)) θ := rfl

/-- Strong local convexity / positive-definite reduced Hessian `∇²_θ (J(θ*, xMap θ*)) > 0`
(Section 3.2, lines 183 and 217). -/
def HasPosDefReducedHessian [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (θStar : UIdx → ℝ) : Prop :=
  (reducedHessian J xMap θStar).PosDef

theorem hasPosDefReducedHessian_def [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (θStar : UIdx → ℝ) :
    HasPosDefReducedHessian J xMap θStar = (reducedHessian J xMap θStar).PosDef := rfl

@[simp, grind =]
theorem hasPosDefReducedHessian_iff [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (θStar : UIdx → ℝ) :
    HasPosDefReducedHessian J xMap θStar ↔ (reducedHessian J xMap θStar).PosDef := Iff.rfl

/-- **Assumption 3.4**: $C^2$ regularity of `J`, `f`, and
`xMap` on the compact neighborhood `closedBall θStar c ×ˢ closedBall (xMap θStar) ζ` (which
guarantees boundedness of all derivatives up to order `2`). -/
def HasBoundedSecondDerivatives [Fintype UIdx] [Fintype XIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (θStar : UIdx → ℝ) (c ζ : ℝ) : Prop :=
  0 < c ∧ 0 < ζ ∧
    ContDiffOn ℝ 2 (Function.uncurry J) (closedBall θStar c ×ˢ closedBall (xMap θStar) ζ) ∧
    ContDiffOn ℝ 2 (Function.uncurry f) (closedBall θStar c ×ˢ closedBall (xMap θStar) ζ) ∧
    ContDiffOn ℝ 2 xMap (closedBall θStar c)

/-- Shifted slow vector field `F̃(dθ, dx) = -pseudoTotalGrad J f (dθ + θ*) (dx + xs*)`
(Equation 13). -/
noncomputable def shiftedSlowField [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ)
    (dθ : UIdx → ℝ) (dx : XIdx → ℝ) : UIdx → ℝ :=
  -pseudoTotalGrad J f (dθ + θStar) (dx + xsStar)

/-- Shifted fast vector field `G̃(dθ, dx, eps) = -eps • (Ŝ *ᵥ pseudoTotalGrad) + f`
(Equation 13). -/
noncomputable def shiftedFastField [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ) (eps : ℝ)
    (dθ : UIdx → ℝ) (dx : XIdx → ℝ) : XIdx → ℝ :=
  -(eps • (pseudoSensitivity f (dθ + θStar) (dx + xsStar) *ᵥ
      pseudoTotalGrad J f (dθ + θStar) (dx + xsStar))) +
    f (dθ + θStar) (dx + xsStar)

/-- Combined shifted singular-perturbation vector field `(F̃, G̃)` (Equation 13). -/
noncomputable def shiftedOptimizerField [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ) (eps : ℝ) :
    ((UIdx → ℝ) × (XIdx → ℝ)) → ((UIdx → ℝ) × (XIdx → ℝ)) :=
  fun p ↦ (shiftedSlowField J f θStar xsStar p.1 p.2,
    shiftedFastField J f θStar xsStar eps p.1 p.2)

/-- For `lam ≠ 0`, `shiftedOptimizerField J f θStar xsStar lam⁻¹ (dθ, dx)` agrees with
`optimizerField J f lam (dθ + θStar, dx + xsStar)` after scaling the state equation by `lam⁻¹`. -/
theorem shiftedOptimizerField_eq_optimizerField [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (dθ : UIdx → ℝ) (dx : XIdx → ℝ) :
    shiftedOptimizerField J f θStar xsStar lam⁻¹ (dθ, dx) =
      ((optimizerField J f lam (dθ + θStar, dx + xsStar)).1,
        lam⁻¹ • (optimizerField J f lam (dθ + θStar, dx + xsStar)).2) := by
  simp only [shiftedOptimizerField, shiftedSlowField, shiftedFastField, optimizerField_apply,
    smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hlam, one_smul]

/-- **Property (i) of Equation 13**: at a regular constrained stationary
point `(θStar, xsStar)`, `shiftedSlowField` and `shiftedFastField` vanish at `(0, 0)` for every
`eps : ℝ`. -/
theorem shiftedSlowField_and_shiftedFastField_zero [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx] {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ}
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)} {θStar : UIdx → ℝ} {xsStar : XIdx → ℝ}
    (hss : IsSteadyState f θStar xsStar) (hJ : IsUnit (jacX f θStar xsStar))
    (hgrad : totalGrad J f θStar xsStar = 0) (eps : ℝ) :
    shiftedSlowField J f θStar xsStar 0 0 = 0 ∧
      shiftedFastField J f θStar xsStar eps 0 0 = 0 := by
  simp only [shiftedSlowField, shiftedFastField, zero_add,
    pseudoTotalGrad_eq_totalGrad_of_isUnit hJ, hgrad, Matrix.mulVec_zero, smul_zero, neg_zero,
    (isSteadyState_iff f θStar xsStar).mp hss, add_zero, and_self]

/-- **Property (ii) of Equation 13**: for `eps = 0`,
`shiftedFastField J f θStar xsStar 0 dθ dx = 0` iff `IsSteadyState f (dθ + θStar) (dx + xsStar)`. -/
theorem shiftedFastField_zero_eps_eq_zero_iff [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ) (dθ : UIdx → ℝ) (dx : XIdx → ℝ) :
    shiftedFastField J f θStar xsStar 0 dθ dx = 0 ↔
      IsSteadyState f (dθ + θStar) (dx + xsStar) := by
  simp [shiftedFastField, isSteadyState_iff]

/-- **Property (iv) of Equation 13**: along a regular steady-state branch
`xMap`, the reduced shifted slow vector field equals `-coordGrad (reducedObjective J xMap)`. -/
theorem reducedShiftedSlowField_eq_neg_coordGrad [Finite UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ} {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {θStar : UIdx → ℝ} {xsStar : XIdx → ℝ} {dθ : UIdx → ℝ}
    (hf_ev : ∀ᶠ θ' in 𝓝 (dθ + θStar), IsSteadyState f θ' (xMap θ'))
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (dθ + θStar, xMap (dθ + θStar)))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (dθ + θStar, xMap (dθ + θStar)))
    (hx : DifferentiableAt ℝ xMap (dθ + θStar))
    (hunit : IsUnit (jacX f (dθ + θStar) (xMap (dθ + θStar)))) :
    shiftedSlowField J f θStar xsStar dθ (xMap (dθ + θStar) - xsStar) =
      -AdjointSensitivity.coordGrad (reducedObjective J xMap) (dθ + θStar) := by
  have : Fintype UIdx := Fintype.ofFinite UIdx
  simp only [shiftedSlowField, sub_add_cancel, pseudoTotalGrad_eq_totalGrad_of_isUnit hunit,
    coordGrad_reducedObjective_eq_totalGrad hf_ev hJ hf hx hunit]

end AssumptionsAndShiftedSystem

/-! ### 2. Spectral Hurwitz Stability and Block-Triangular Similarity -/

section SpectralAndSimilarity

/-- If `H : Matrix UIdx UIdx ℝ` is positive definite, then `-H` is Hurwitz stable. -/
theorem neg_posDef_isHurwitzStable {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    {H : Matrix UIdx UIdx ℝ} (hH : H.PosDef) : (-H).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  let a : UIdx → ℝ := fun i ↦ (v i).re
  let b : UIdx → ℝ := fun i ↦ (v i).im
  have ha_or_hb : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  have hquad_pos : ∀ w : UIdx → ℝ, w ≠ 0 → 0 < ∑ i : UIdx, ∑ j : UIdx, w i * H i j * w j := by
    intro w hw
    let wF : UIdx →₀ ℝ := Finsupp.equivFunOnFinite.symm w
    have hwF : wF ≠ 0 := fun h0 ↦ hw (by
      ext i
      have hi := DFunLike.congr_fun h0 i
      simpa [wF] using hi)
    have hpos := hH.2 hwF
    simpa [wF, Finsupp.sum_fintype] using hpos
  have hquad_nonneg : ∀ w : UIdx → ℝ, 0 ≤ ∑ i : UIdx, ∑ j : UIdx, w i * H i j * w j := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp
    · exact (hquad_pos w hw).le
  have hsum_pos :
      0 < (∑ i : UIdx, ∑ j : UIdx, a i * H i j * a j) +
        (∑ i : UIdx, ∑ j : UIdx, b i * H i j * b j) := by
    rcases ha_or_hb with ha | hb
    · linarith [hquad_pos a ha, hquad_nonneg b]
    · linarith [hquad_nonneg a, hquad_pos b hb]
  have hre_alg : ∀ r : ℝ, (algebraMap ℝ ℂ r).re = r := fun _ ↦ rfl
  have him_alg : ∀ r : ℝ, (algebraMap ℝ ℂ r).im = 0 := fun _ ↦ rfl
  have hre_quad :
      (∑ i : UIdx, star (v i) * (((-H).map (algebraMap ℝ ℂ)) *ᵥ v) i).re =
        -((∑ i : UIdx, ∑ j : UIdx, a i * H i j * a j) +
          (∑ i : UIdx, ∑ j : UIdx, b i * H i j * b j)) := by
    have hsum_ij :
        (∑ i : UIdx, ∑ j : UIdx, a i * H i j * a j) +
          (∑ i : UIdx, ∑ j : UIdx, b i * H i j * b j) =
        ∑ i : UIdx, ∑ j : UIdx, (a i * H i j * a j + b i * H i j * b j) := by
      simp only [Finset.sum_add_distrib]
    rw [hsum_ij, ← Finset.sum_neg_distrib]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.neg_apply, map_neg,
      Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.neg_re, Complex.neg_im, hre_alg, him_alg]
    simp only [a, b, zero_mul, sub_zero, neg_zero, neg_mul, sub_neg_eq_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : (-((algebraMap ℝ ℂ) (H i j) * v j)).im = -(H i j * (v j).im) := by simp
    rw [hterm]
    ring
  have hre_eig :
      (∑ i : UIdx, star (v i) * (((-H).map (algebraMap ℝ ℂ)) *ᵥ v) i).re =
        z.re * ∑ i : UIdx, Complex.normSq (v i) := by
    have h1 : (∑ i : UIdx, star (v i) * (((-H).map (algebraMap ℝ ℂ)) *ᵥ v) i) =
        z * ∑ i : UIdx, (star (v i) * v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [congrFun hmv i, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    have hnorm : ∀ i : UIdx, star (v i) * v i = (Complex.normSq (v i) : ℂ) := fun i ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp only [hnorm, ← Complex.ofReal_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hnorm_pos : 0 < ∑ i : UIdx, Complex.normSq (v i) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  nlinarith

private lemma gronwall_exp_bound {K ε s T : ℝ} (hK : 0 < K) (hε : 0 ≤ ε)
    (hs : s ≤ T) (hT : 0 ≤ T) :
    gronwallBound 0 K ε s ≤ ε * T * Real.exp (K * T) := by
  have h1 : gronwallBound 0 K ε s = ε / K * (Real.exp (K * s) - 1) := by
    rw [gronwallBound_of_K_ne_0 hK.ne']
    dsimp only
    rw [zero_mul, zero_add]
  have h2 : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by
    have hadd := Real.add_one_le_exp (-K * s)
    have hmul := mul_le_mul_of_nonneg_right hadd (Real.exp_pos (K * s)).le
    rw [add_mul, one_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have h3 : ε / K * (Real.exp (K * s) - 1) ≤ ε * s * Real.exp (K * s) := by
    calc ε / K * (Real.exp (K * s) - 1)
        ≤ ε / K * (K * s * Real.exp (K * s)) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hε hK.le)
      _ = ε * s * Real.exp (K * s) := by field_simp [hK.ne']
  have h4 : ε * s * Real.exp (K * s) ≤ ε * T * Real.exp (K * T) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left hs hε)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hK.le))
      (Real.exp_pos _).le (mul_nonneg hε hT)
  exact (le_of_eq h1).trans (h3.trans h4)

private lemma exists_eigensolution_of_not_isHurwitzStable
    {XIdx : Type*} [Fintype XIdx] [DecidableEq XIdx]
    {M : Matrix XIdx XIdx ℝ} (hnot : ¬ M.IsHurwitzStable) :
    ∃ (z : ℂ) (a₀ b₀ : XIdx → ℝ) (step : ℝ) (y : ℝ → XIdx → ℝ),
      0 ≤ z.re ∧ a₀ ≠ 0 ∧ 0 < step ∧ y 0 = a₀ ∧
      (∀ t : ℝ, HasDerivAt y (M *ᵥ y t) t) ∧
      (∀ m : ℕ, ‖a₀‖ ≤ ‖y ((m : ℝ) * step)‖) ∧
      (∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ Real.exp (z.re * t) * (‖a₀‖ + ‖b₀‖)) := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hnot
  push Not at hnot
  obtain ⟨z, v, hv, hmv, hz_re⟩ := hnot
  let a : XIdx → ℝ := fun i ↦ (v i).re
  let b : XIdx → ℝ := fun i ↦ (v i).im
  have ha_or_hb : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  have hre_alg : ∀ r : ℝ, (algebraMap ℝ ℂ r).re = r := fun _ ↦ rfl
  have him_alg : ∀ r : ℝ, (algebraMap ℝ ℂ r).im = 0 := fun _ ↦ rfl
  have hMa_raw : M *ᵥ a = z.re • a - z.im • b := by
    ext i
    have hi := congrArg Complex.re (congrFun hmv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      hre_alg, him_alg, zero_mul, sub_zero, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    exact hi
  have hMb_raw : M *ᵥ b = z.im • a + z.re • b := by
    ext i
    have hi := congrArg Complex.im (congrFun hmv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
      hre_alg, him_alg, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢
    dsimp only [a, b]
    rw [hi]
    ring
  let a₀ : XIdx → ℝ := if a = 0 then b else a
  let b₀ : XIdx → ℝ := if a = 0 then -a else b
  have ha₀ : a₀ ≠ 0 := by
    dsimp only [a₀]
    split_ifs with ha0
    · exact ha_or_hb.resolve_left (not_not.mpr ha0)
    · exact ha0
  have hMa₀ : M *ᵥ a₀ = z.re • a₀ - z.im • b₀ := by
    dsimp only [a₀, b₀]
    split_ifs with ha0
    · rw [hMb_raw, ha0]; ext i; simp [sub_eq_add_neg, add_comm]
    · exact hMa_raw
  have hMb₀ : M *ᵥ b₀ = z.im • a₀ + z.re • b₀ := by
    dsimp only [a₀, b₀]
    split_ifs with ha0
    · rw [Matrix.mulVec_neg, hMa_raw, ha0]; ext i; simp
    · exact hMb_raw
  let y : ℝ → XIdx → ℝ := fun t ↦
    Real.exp (z.re * t) • (Real.cos (z.im * t) • a₀ - Real.sin (z.im * t) • b₀)
  let step : ℝ := if z.im = 0 then 1 else 2 * Real.pi / |z.im|
  have hstep_pos : 0 < step := by
    dsimp only [step]
    split_ifs with him
    · exact zero_lt_one
    · exact div_pos (by positivity) (abs_pos.mpr him)
  refine ⟨z, a₀, b₀, step, y, hz_re, ha₀, hstep_pos, by simp [y], ?_, ?_, ?_⟩
  · intro t
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (z.re * s)) (Real.exp (z.re * t) * z.re) t :=
      (Real.hasDerivAt_exp (z.re * t)).comp t
        (((hasDerivAt_id t).const_mul z.re).congr_deriv (mul_one z.re))
    have hcos_d : HasDerivAt (fun s ↦ Real.cos (z.im * s)) (-Real.sin (z.im * t) * z.im) t :=
      (Real.hasDerivAt_cos (z.im * t)).comp t
        (((hasDerivAt_id t).const_mul z.im).congr_deriv (mul_one z.im))
    have hsin_d : HasDerivAt (fun s ↦ Real.sin (z.im * s)) (Real.cos (z.im * t) * z.im) t :=
      (Real.hasDerivAt_sin (z.im * t)).comp t
        (((hasDerivAt_id t).const_mul z.im).congr_deriv (mul_one z.im))
    have hcomb := hexp_d.smul ((hcos_d.smul_const a₀).sub (hsin_d.smul_const b₀))
    refine hcomb.congr_deriv ?_
    ext i
    have hMi := congrFun (by
      calc M *ᵥ y t
          = Real.exp (z.re * t) • (Real.cos (z.im * t) • (M *ᵥ a₀) -
              Real.sin (z.im * t) • (M *ᵥ b₀)) := by
            simp only [y, Matrix.mulVec_smul, Matrix.mulVec_sub]
        _ = Real.exp (z.re * t) •
              (Real.cos (z.im * t) • (z.re • a₀ - z.im • b₀) -
                Real.sin (z.im * t) • (z.im • a₀ + z.re • b₀)) := by
            rw [hMa₀, hMb₀]) i
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hMi ⊢
    rw [hMi]
    ring
  · intro m
    let T : ℝ := (m : ℝ) * step
    have hT_nonneg : 0 ≤ T := mul_nonneg (Nat.cast_nonneg m) hstep_pos.le
    have hcosT : Real.cos (z.im * T) = 1 := by
      dsimp only [T, step]
      split_ifs with him
      · simp [him]
      · rcases lt_or_gt_of_ne him with hneg | hpos
        · rw [abs_of_neg hneg]
          have heq : z.im * ((m : ℝ) * (2 * Real.pi / -z.im)) = -((m : ℝ) * (2 * Real.pi)) := by
            field_simp [him]
          rw [heq, Real.cos_neg, Real.cos_nat_mul_two_pi]
        · rw [abs_of_pos hpos]
          have heq : z.im * ((m : ℝ) * (2 * Real.pi / z.im)) = (m : ℝ) * (2 * Real.pi) := by
            field_simp [him]
          rw [heq, Real.cos_nat_mul_two_pi]
    have hsinT : Real.sin (z.im * T) = 0 := by
      have hsin2m : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
        simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using Real.sin_nat_mul_pi (2 * m)
      dsimp only [T, step]
      split_ifs with him
      · simp [him]
      · rcases lt_or_gt_of_ne him with hneg | hpos
        · rw [abs_of_neg hneg]
          have heq : z.im * ((m : ℝ) * (2 * Real.pi / -z.im)) = -((m : ℝ) * (2 * Real.pi)) := by
            field_simp [him]
          rw [heq, Real.sin_neg, hsin2m, neg_zero]
        · rw [abs_of_pos hpos]
          have heq : z.im * ((m : ℝ) * (2 * Real.pi / z.im)) = (m : ℝ) * (2 * Real.pi) := by
            field_simp [him]
          rw [heq, hsin2m]
    have hyT : y T = Real.exp (z.re * T) • a₀ := by
      simp [y, hcosT, hsinT]
    change ‖a₀‖ ≤ ‖y T‖
    rw [hyT, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp1 : 1 ≤ Real.exp (z.re * T) := Real.one_le_exp (mul_nonneg hz_re hT_nonneg)
    nlinarith [norm_nonneg a₀]
  · intro t _
    have hvec_le : ‖Real.cos (z.im * t) • a₀ - Real.sin (z.im * t) • b₀‖ ≤ ‖a₀‖ + ‖b₀‖ := by
      calc ‖Real.cos (z.im * t) • a₀ - Real.sin (z.im * t) • b₀‖
          ≤ ‖Real.cos (z.im * t) • a₀‖ + ‖Real.sin (z.im * t) • b₀‖ := norm_sub_le _ _
        _ = |Real.cos (z.im * t)| * ‖a₀‖ + |Real.sin (z.im * t)| * ‖b₀‖ := by
            simp [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖a₀‖ + 1 * ‖b₀‖ := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = ‖a₀‖ + ‖b₀‖ := by ring
    calc ‖y t‖ = Real.exp (z.re * t) * ‖Real.cos (z.im * t) • a₀ - Real.sin (z.im * t) • b₀‖ := by
          simp [y, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (z.re * t) * (‖a₀‖ + ‖b₀‖) :=
          mul_le_mul_of_nonneg_left hvec_le (Real.exp_pos _).le

private lemma gronwall_linearization_remainder_bound
    {XIdx : Type*} [Fintype XIdx]
    {f₀ : (XIdx → ℝ) → (XIdx → ℝ)} {xsStar : XIdx → ℝ}
    {M : Matrix XIdx XIdx ℝ} {y x : ℝ → XIdx → ℝ}
    {T My L_M K_gron η r₁ δ norm_a₀ b : ℝ}
    (hf₀_zero : f₀ xsStar = 0)
    (hr₁_bound : ∀ u : XIdx → ℝ, dist u xsStar < r₁ →
      ‖f₀ u - f₀ xsStar - M *ᵥ (u - xsStar)‖ ≤ η * ‖u - xsStar‖)
    (hL_M : L_M = ‖LinearMap.toContinuousLinearMap M.mulVecLin‖)
    (hK_gron_pos : 0 < K_gron) (hK_gron_def : K_gron = L_M + 1)
    (hη_pos : 0 < η) (hη_def : η = min 1 (norm_a₀ / (8 * My * T * Real.exp (K_gron * T))))
    (hMy_pos : 0 < My) (hy_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t‖ ≤ My)
    (hT_pos : 0 < T) (hδ_pos : 0 < δ)
    (hx0 : x 0 = xsStar + δ • y 0)
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f₀ (x t)) (Set.Ici 0) t)
    (hy_deriv : ∀ t : ℝ, HasDerivAt y (M *ᵥ y t) t)
    (hb : b ∈ Set.Icc (0 : ℝ) T)
    (hlt_before : ∀ t ∈ Set.Ico (0 : ℝ) b, ‖x t - xsStar‖ < r₁) :
    ‖x b - xsStar - δ • y b‖ ≤ (norm_a₀ / 8) * δ := by
  classical
  let w : ℝ → XIdx → ℝ := fun t ↦ x t - xsStar - δ • y t
  have hw0 : w 0 = 0 := by simp [w, hx0]
  have hw_cont : ContinuousOn w (Set.Icc 0 T) := fun t ht ↦
    ((hx_cont.mono Set.Icc_subset_Ici_self t ht).sub continuousWithinAt_const).sub
      ((hy_deriv t).continuousAt.const_smul δ).continuousWithinAt
  have hw_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt w (f₀ (x t) - M *ᵥ (δ • y t)) (Set.Ici t) t := by
    intro t ht
    have hxt : HasDerivWithinAt (fun s ↦ x s - xsStar) (f₀ (x t)) (Set.Ici t) t :=
      ((hx_deriv t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)).sub_const xsStar
    have hyt : HasDerivWithinAt (fun s ↦ δ • y s) (M *ᵥ (δ • y t)) (Set.Ici t) t := by
      have h1 := ((hy_deriv t).const_smul δ).hasDerivWithinAt (s := Set.Ici t)
      refine h1.congr_deriv ?_
      simp [Matrix.mulVec_smul]
    exact hxt.sub hyt
  have hηδMy_pos : 0 < η * δ * My := mul_pos (mul_pos hη_pos hδ_pos) hMy_pos
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := w) (f' := fun t ↦ f₀ (x t) - M *ᵥ (δ • y t))
    (δ := 0) (K := K_gron) (ε := η * δ * My) (a := 0) (b := b)
    (hw_cont.mono (Set.Icc_subset_Icc_right hb.2))
    (fun t ht ↦ hw_deriv t ⟨ht.1, ht.2.le.trans hb.2⟩)
    (by simp [hw0])
    (fun t ht ↦ by
      have hlt := hlt_before t ht
      have hres := hr₁_bound (x t) (by simpa [dist_eq_norm] using hlt)
      rw [hf₀_zero, sub_zero] at hres
      have hdecomp : f₀ (x t) - M *ᵥ (δ • y t) =
          (f₀ (x t) - M *ᵥ (x t - xsStar)) + M *ᵥ w t := by
        simp [w, Matrix.mulVec_sub]
      have hMw : ‖M *ᵥ w t‖ ≤ L_M * ‖w t‖ := by
        rw [hL_M]
        exact (LinearMap.toContinuousLinearMap M.mulVecLin).le_opNorm (w t)
      have hxt_le : ‖x t - xsStar‖ ≤ ‖w t‖ + δ * My := by
        have hy_t := hy_bound t ⟨ht.1, ht.2.le.trans hb.2⟩
        calc ‖x t - xsStar‖ = ‖w t + δ • y t‖ := by simp [w]
          _ ≤ ‖w t‖ + ‖δ • y t‖ := norm_add_le _ _
          _ ≤ ‖w t‖ + δ * My := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
              gcongr
      have hη1 : η ≤ 1 := hη_def ▸ min_le_left _ _
      have hwnn : 0 ≤ ‖w t‖ := norm_nonneg (w t)
      calc ‖f₀ (x t) - M *ᵥ (δ • y t)‖
          ≤ ‖f₀ (x t) - M *ᵥ (x t - xsStar)‖ + ‖M *ᵥ w t‖ := by
            rw [hdecomp]; exact norm_add_le _ _
        _ ≤ η * ‖x t - xsStar‖ + L_M * ‖w t‖ := add_le_add hres hMw
        _ ≤ η * (‖w t‖ + δ * My) + L_M * ‖w t‖ := by gcongr
        _ ≤ K_gron * ‖w t‖ + η * δ * My := by
            nlinarith only [hη1, hK_gron_def, hwnn])
    b (Set.right_mem_Icc.mpr hb.1)
  rw [sub_zero] at hgron
  have hgb := gronwall_exp_bound hK_gron_pos hηδMy_pos.le hb.2 hT_pos.le
  have hη_le : η ≤ norm_a₀ / (8 * My * T * Real.exp (K_gron * T)) := hη_def ▸ min_le_right _ _
  have hden_pos : 0 < 8 * My * T * Real.exp (K_gron * T) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hMy_pos) hT_pos) (Real.exp_pos _)
  have hprod_le : η * (8 * My * T * Real.exp (K_gron * T)) ≤ norm_a₀ :=
    (le_div_iff₀ hden_pos).mp hη_le
  have hle_gb : ‖w b‖ ≤ η * δ * My * T * Real.exp (K_gron * T) := hgron.trans hgb
  change ‖w b‖ ≤ (norm_a₀ / 8) * δ
  nlinarith only [hle_gb, hprod_le, hδ_pos]

/-- **State-Jacobian Hurwitz stability from uniform local exponential stability**: if `xsStar` is
uniformly locally exponentially stable for `dx/dt = f θ x` near `θStar` (Assumption 3.2) and
`f θStar` is differentiable at `xsStar`, then `jacX f θStar xsStar` is Hurwitz stable. -/
theorem isHurwitzStable_jacX_of_isUniformlyLocallyExpStable
    {UIdx XIdx : Type*} [Fintype UIdx] [Fintype XIdx] [DecidableEq XIdx]
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {θStar : UIdx → ℝ} {xsStar : XIdx → ℝ} {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {c : ℝ}
    (hc : 0 < c) (hx0 : xMap θStar = xsStar) (hss : IsSteadyState f θStar xsStar)
    (hexp : IsUniformlyLocallyExpStable f θStar xMap c)
    (hf_diff : DifferentiableAt ℝ (f θStar) xsStar) :
    (jacX f θStar xsStar).IsHurwitzStable := by
  by_contra hnot
  let M : Matrix XIdx XIdx ℝ := jacX f θStar xsStar
  obtain ⟨z, a₀, b₀, step, y, hz_re, ha₀, hstep_pos, hy0, hy_deriv, hy_rec, hy_le⟩ :=
    exists_eigensolution_of_not_isHurwitzStable (M := M) hnot
  have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀
  obtain ⟨ζ₀, hζ₀, k, hk1, γ, hγ, huni⟩ := hexp
  obtain ⟨htraj, hdecay⟩ := huni θStar (by simp [hc.le])
  obtain ⟨T, hT_pos, hT_decay, hyT_norm⟩ :
      ∃ T > (0 : ℝ), k * Real.exp (-γ * T) ≤ 1 / 4 ∧ ‖a₀‖ ≤ ‖y T‖ := by
    let m : ℕ := Nat.ceil ((Real.log (4 * k) + 1) / (γ * step)) + 1
    let T₀ : ℝ := (m : ℝ) * step
    have hT_pos : 0 < T₀ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hstep_pos
    have hT_decay : k * Real.exp (-γ * T₀) ≤ 1 / 4 := by
      have hm_ge : (Real.log (4 * k) + 1) / (γ * step) ≤ (m : ℝ) := by
        calc (Real.log (4 * k) + 1) / (γ * step)
            ≤ (Nat.ceil ((Real.log (4 * k) + 1) / (γ * step)) : ℝ) := Nat.le_ceil _
          _ ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ _
      have hγT : Real.log (4 * k) ≤ γ * T₀ := by
        have hmul := (div_le_iff₀ (mul_pos hγ hstep_pos)).mp hm_ge
        dsimp only [T₀]
        nlinarith only [hmul]
      have hexp_ge : 4 * k ≤ Real.exp (γ * T₀) := by
        calc 4 * k = Real.exp (Real.log (4 * k)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (γ * T₀) := Real.exp_le_exp.mpr hγT
      have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-γ * T₀)).le
      have hzero : γ * T₀ + -γ * T₀ = 0 := by ring
      rw [mul_assoc, ← Real.exp_add, hzero, Real.exp_zero] at hmul
      linarith only [hmul]
    exact ⟨T₀, hT_pos, hT_decay, hy_rec m⟩
  obtain ⟨My, hMy_pos, hMy_def⟩ : ∃ My > (0 : ℝ), My = Real.exp (z.re * T) * (‖a₀‖ + ‖b₀‖) + 1 :=
    ⟨Real.exp (z.re * T) * (‖a₀‖ + ‖b₀‖) + 1, by positivity, rfl⟩
  have hy_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t‖ ≤ My := by
    intro t ht
    have hexp_le : Real.exp (z.re * t) ≤ Real.exp (z.re * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hz_re)
    have h1 := hy_le t ht.1
    have h2 : Real.exp (z.re * t) * (‖a₀‖ + ‖b₀‖) ≤ Real.exp (z.re * T) * (‖a₀‖ + ‖b₀‖) :=
      mul_le_mul_of_nonneg_right hexp_le (by positivity)
    linarith only [h1, h2, hMy_def]
  let L_M : ℝ := ‖LinearMap.toContinuousLinearMap M.mulVecLin‖
  obtain ⟨K_gron, hK_gron_pos, hK_gron_def⟩ : ∃ K_gron > (0 : ℝ), K_gron = L_M + 1 :=
    ⟨L_M + 1, by positivity, rfl⟩
  obtain ⟨η, hη_pos, hη_def⟩ :
      ∃ η > (0 : ℝ), η = min 1 (‖a₀‖ / (8 * My * T * Real.exp (K_gron * T))) :=
    ⟨min 1 (‖a₀‖ / (8 * My * T * Real.exp (K_gron * T))), lt_min zero_lt_one (by positivity), rfl⟩
  have hf_fderiv : HasFDerivAt (f θStar) (LinearMap.toContinuousLinearMap M.mulVecLin) xsStar := by
    refine hf_diff.hasFDerivAt.congr_fderiv ?_
    ext u i
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : XIdx ↦ ℝ)
      i).hasFDerivAt.comp xsStar hf_diff.hasFDerivAt
    have hci_eq : (fderiv ℝ (f θStar) xsStar u) i = fderiv ℝ (fun x' ↦ f θStar x' i) xsStar u := by
      have hfd := congrArg (fun L : (XIdx → ℝ) →L[ℝ] ℝ ↦ L u) hcomp.fderiv
      exact hfd.symm
    rw [hci_eq]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, M, jacX_apply]
    have hu : u = ∑ j : XIdx, u j • Pi.single j 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hlittle := hf_fderiv.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlittle
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := Metric.eventually_nhds_iff.mp (hlittle hη_pos)
  obtain ⟨r_safe, hr_safe_pos, hr_safe_def⟩ :
      ∃ r_safe > (0 : ℝ), r_safe = min r₁ (ζ₀ / 2) :=
    ⟨min r₁ (ζ₀ / 2), lt_min hr₁ (half_pos hζ₀), rfl⟩
  obtain ⟨δ, hδ_pos, hδ_def⟩ :
      ∃ δ > (0 : ℝ), δ = r_safe / (2 * (My + ‖a₀‖ + 1)) :=
    ⟨r_safe / (2 * (My + ‖a₀‖ + 1)), div_pos hr_safe_pos (by positivity), rfl⟩
  have hδ_a₀ : δ * ‖a₀‖ < r_safe := by
    have h1 : δ * ‖a₀‖ < δ * (2 * (My + ‖a₀‖ + 1)) :=
      mul_lt_mul_of_pos_left (by linarith only [hMy_pos, ha₀_pos]) hδ_pos
    have h2 : δ * (2 * (My + ‖a₀‖ + 1)) = r_safe := by
      rw [hδ_def]; exact div_mul_cancel₀ _ (by positivity)
    linarith only [h1, h2]
  have hx_init_ball : ‖(xsStar + δ • a₀) - xMap θStar‖ < ζ₀ := by
    rw [hx0, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hrs : r_safe ≤ ζ₀ / 2 := hr_safe_def ▸ min_le_right _ _
    linarith only [hrs, hδ_a₀, hζ₀]
  obtain ⟨x, hx0_eq, hx_cont, hx_deriv⟩ := htraj (xsStar + δ • a₀) hx_init_ball
  have hx_init_ball' : ‖x 0 - xMap θStar‖ < ζ₀ := by rwa [hx0_eq]
  have hx_exp_T : ‖x T - xsStar‖ ≤ (1 / 4) * (δ * ‖a₀‖) := by
    have hdec := hdecay x hx_cont hx_deriv hx_init_ball' T hT_pos.le
    rw [hx0, hx0_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos] at hdec
    calc ‖x T - xsStar‖
        ≤ k * (δ * ‖a₀‖) * Real.exp (-γ * T) := hdec
      _ = (k * Real.exp (-γ * T)) * (δ * ‖a₀‖) := by ring
      _ ≤ (1 / 4) * (δ * ‖a₀‖) := mul_le_mul_of_nonneg_right hT_decay (by positivity)
  have hf₀_zero : f θStar xsStar = 0 := (isSteadyState_iff f θStar xsStar).mp hss
  have hx0_y0 : x 0 = xsStar + δ • y 0 := by rw [hx0_eq, hy0]
  have hw_stay : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖x t - xsStar‖ < r₁ := by
    by_contra hleave
    push Not at hleave
    obtain ⟨t₁, ht₁, hge⟩ := hleave
    let S_bad : Set ℝ := {t ∈ Set.Icc (0 : ℝ) T | r₁ ≤ ‖x t - xsStar‖}
    have hS_ne : S_bad.Nonempty := ⟨t₁, ht₁, hge⟩
    have hS_bdd : BddBelow S_bad := ⟨0, fun _ h ↦ h.1.1⟩
    have hcont_norm : ContinuousOn (fun t ↦ ‖x t - xsStar‖) (Set.Icc 0 T) := fun t ht ↦
      ((hx_cont.mono Set.Icc_subset_Ici_self t ht).sub continuousWithinAt_const).norm
    have hcl : IsClosed S_bad :=
      hcont_norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tStar : ℝ := sInf S_bad
    have htStar_in : tStar ∈ S_bad := hcl.csInf_mem hS_ne hS_bdd
    have htStar_mem : tStar ∈ Set.Icc (0 : ℝ) T := htStar_in.1
    have htStar_ge : r₁ ≤ ‖x tStar - xsStar‖ := htStar_in.2
    have hlt_before : ∀ t ∈ Set.Ico (0 : ℝ) tStar, ‖x t - xsStar‖ < r₁ := fun t ht ↦ by
      by_contra hge_t
      have hmem : t ∈ S_bad := ⟨⟨ht.1, ht.2.le.trans htStar_mem.2⟩, not_lt.mp hge_t⟩
      exact (csInf_le hS_bdd hmem).not_gt ht.2
    have hw_tStar : ‖x tStar - xsStar - δ • y tStar‖ ≤ (‖a₀‖ / 8) * δ :=
      gronwall_linearization_remainder_bound hf₀_zero hr₁_bound rfl hK_gron_pos hK_gron_def
        hη_pos hη_def hMy_pos hy_bound hT_pos hδ_pos hx0_y0 hx_cont hx_deriv hy_deriv
        htStar_mem hlt_before
    have hxt_lt : ‖x tStar - xsStar‖ < r₁ := by
      have hy_tS := hy_bound tStar htStar_mem
      have hδ_eq : δ * (2 * (My + ‖a₀‖ + 1)) = r_safe := by
        rw [hδ_def]; exact div_mul_cancel₀ _ (by positivity)
      have hr_le : r_safe ≤ r₁ := hr_safe_def ▸ min_le_left _ _
      calc ‖x tStar - xsStar‖ = ‖(x tStar - xsStar - δ • y tStar) + δ • y tStar‖ := by
            simp [sub_add_cancel]
        _ ≤ ‖x tStar - xsStar - δ • y tStar‖ + ‖δ • y tStar‖ := norm_add_le _ _
        _ ≤ (‖a₀‖ / 8) * δ + δ * My := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
            gcongr
        _ < δ * (2 * (My + ‖a₀‖ + 1)) := by nlinarith only [hδ_pos, hMy_pos, ha₀_pos]
        _ = r_safe := hδ_eq
        _ ≤ r₁ := hr_le
    linarith only [htStar_ge, hxt_lt]
  have hw_T : ‖x T - xsStar - δ • y T‖ ≤ (‖a₀‖ / 8) * δ :=
    gronwall_linearization_remainder_bound hf₀_zero hr₁_bound rfl hK_gron_pos hK_gron_def
      hη_pos hη_def hMy_pos hy_bound hT_pos hδ_pos hx0_y0 hx_cont hx_deriv hy_deriv
      (Set.right_mem_Icc.mpr hT_pos.le) (fun t ht ↦ hw_stay t ⟨ht.1, ht.2.le⟩)
  have hδa₀_pos : 0 < δ * ‖a₀‖ := mul_pos hδ_pos ha₀_pos
  have hxT_lower : (7 / 8) * (δ * ‖a₀‖) ≤ ‖x T - xsStar‖ := by
    have h1 : δ * ‖a₀‖ ≤ δ * ‖y T‖ := mul_le_mul_of_nonneg_left hyT_norm hδ_pos.le
    have htri : δ * ‖y T‖ ≤ ‖x T - xsStar‖ + ‖x T - xsStar - δ • y T‖ := by
      have hnorm_sm : δ * ‖y T‖ = ‖δ • y T‖ := by
        rw [norm_smul (α := ℝ) δ (y T), Real.norm_eq_abs, abs_of_pos hδ_pos]
      calc δ * ‖y T‖ = ‖δ • y T‖ := hnorm_sm
        _ = ‖(x T - xsStar) - (x T - xsStar - δ • y T)‖ := by simp [sub_sub_cancel]
        _ ≤ ‖x T - xsStar‖ + ‖x T - xsStar - δ • y T‖ := norm_sub_le _ _
    linarith only [h1, htri, hw_T]
  linarith only [hx_exp_T, hxT_lower, hδa₀_pos]

/-- **Block-triangular similarity of the linearized optimizer field**: conjugating the
block linearization
`M_lam = [[ -A_θθ, -A_θx ], [ -S* A_θθ + lam J_θ, -S* A_θx + lam J_x ]]`
by the boundary-layer shear matrix `P = [[ I, 0 ], [ -S*, I ]]` yields the block upper-triangular
matrix `[[ -(A_θθ + A_θx S*), -A_θx ], [ 0, lam J_x ]]`, which is Hurwitz stable for every
`lam > 0` whenever `A_θθ + A_θx S*` is positive definite and `J_x` is Hurwitz stable. -/
theorem isHurwitzStable_linearizedOptimizerField
    {UIdx XIdx : Type*} [Fintype UIdx] [Fintype XIdx] [DecidableEq UIdx] [DecidableEq XIdx]
    {Aθθ H : Matrix UIdx UIdx ℝ} {Aθx : Matrix UIdx XIdx ℝ}
    {Jx : Matrix XIdx XIdx ℝ} {Jθ SStar : Matrix XIdx UIdx ℝ}
    (hS_id : Jx * SStar + Jθ = 0)
    (hH_eq : Aθθ + Aθx * SStar = H)
    (hH_pos : H.PosDef) (hJx_hur : Jx.IsHurwitzStable)
    {lam : ℝ} (hlam : 0 < lam) :
    (Matrix.fromBlocks (-Aθθ) (-Aθx) (-SStar * Aθθ + lam • Jθ)
      (-SStar * Aθx + lam • Jx)).IsHurwitzStable := by
  let P : Matrix (UIdx ⊕ XIdx) (UIdx ⊕ XIdx) ℝ := Matrix.fromBlocks 1 0 (-SStar) 1
  let Pinv : Matrix (UIdx ⊕ XIdx) (UIdx ⊕ XIdx) ℝ := Matrix.fromBlocks 1 0 SStar 1
  have hPPinv : P * Pinv = 1 := by
    simp only [P, Pinv, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_add_cancel,
      Matrix.fromBlocks_one]
  have hPinvP : Pinv * P = 1 := by
    simp only [P, Pinv, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, add_neg_cancel,
      Matrix.fromBlocks_one]
  have hPinv_det : Pinv.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det Pinv).mp ⟨⟨Pinv, P, hPinvP, hPPinv⟩, rfl⟩).ne_zero
  have hPinv_inv : Pinv⁻¹ = P := Matrix.inv_eq_right_inv hPinvP
  let M_lam : Matrix (UIdx ⊕ XIdx) (UIdx ⊕ XIdx) ℝ :=
    Matrix.fromBlocks (-Aθθ) (-Aθx) (-SStar * Aθθ + lam • Jθ) (-SStar * Aθx + lam • Jx)
  let U_lam : Matrix (UIdx ⊕ XIdx) (UIdx ⊕ XIdx) ℝ :=
    Matrix.fromBlocks (-H) (-Aθx) 0 (lam • Jx)
  have hconj : Pinv⁻¹ * M_lam * Pinv = U_lam := by
    rw [hPinv_inv]
    simp only [P, Pinv, M_lam, U_lam, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · rw [← hH_eq]; ext i j; simp [add_comm]
    · calc -SStar * -Aθθ + (-SStar * Aθθ + lam • Jθ) +
            (-SStar * -Aθx + (-SStar * Aθx + lam • Jx)) * SStar
        = lam • Jθ + (lam • Jx) * SStar := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_neg_cancel_left]
      _ = lam • (Jx * SStar + Jθ) := by
            rw [Matrix.smul_mul, ← smul_add, add_comm]
      _ = 0 := by rw [hS_id, smul_zero]
    · ext i j; simp [add_comm]
  rw [← Matrix.isHurwitzStable_conj_iff hPinv_det, hconj, Matrix.isHurwitzStable_def,
    Matrix.charpoly_fromBlocks_zero₂₁]
  intro z hz
  rw [map_mul] at hz
  rcases mul_eq_zero.mp hz with hzH | hzJx
  · exact (Matrix.isHurwitzStable_def (-H)).mp (neg_posDef_isHurwitzStable hH_pos) z hzH
  · exact (Matrix.isHurwitzStable_def (lam • Jx)).mp
      ((Matrix.isHurwitzStable_smul_iff hlam Jx).mpr hJx_hur) z hzJx

end SpectralAndSimilarity

end Papers.arxiv_1511_01658
