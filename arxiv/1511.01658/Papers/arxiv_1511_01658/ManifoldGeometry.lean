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
public import Papers.arxiv_1511_01658.Formulation

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Steady-State Manifold Geometry, Forward Sensitivities, and Unretracted Flows

This module formalizes Sections 2 and 3.1 (trajectory properties) of Anna Fiedler, Fabian J.
Theis, and Jan Hasenauer (`arXiv:1511.01658v1`, `SimualtionbasedOptiODE.tex`):

1. **Forward sensitivity differential equation and implicit steady-state manifold**
   (Equations 4–8): `hasDerivAt_forwardSensitivity_of_isOdeTrajectory`,
   `jacX_mul_sensitivity_add_jacTheta`, `exists_steadyState_manifold`, first-order Taylor
   expansions (`steadyState_taylor_isLittleO`, `steadyState_taylor_isBigO_sq`), and ODE evolution
   along the steady-state manifold `hasDerivAt_comp_steadyState_manifold`.
2. **Hurwitz invertibility and Formalization Note 1 counterexample**: `isUnit_of_isHurwitzStable`
   proves that every Hurwitz-stable real matrix is invertible, while
   `neg_nonPosDef_hurwitzStable_twoByTwo_witness` shows that a locally exponentially stable
   steady state need not have a negative definite state Jacobian (Section 2, line 118).
3. **Unretracted optimizer trajectory properties** (Equation 10): equality of `totalGrad` and
   reduced gradient `coordGrad_reducedObjective_eq_totalGrad`, exact manifold invariance
   `unretractedOptimizerField_isSteadyState_invariant`, instantaneous and monotone objective
   descent (`hasDerivAt_objective_unretractedOptimizerField`,
   `antitoneOn_objective_unretractedOptimizerField`), and lifted branch solutions
   `hasDerivAt_lifted_unretractedOptimizerField`.

## Main declarations

- `Papers.arxiv_1511_01658.hasDerivAt_forwardSensitivity_of_isOdeTrajectory`,
  `Papers.arxiv_1511_01658.jacX_mul_sensitivity_add_jacTheta`,
  `Papers.arxiv_1511_01658.exists_steadyState_manifold`,
  `Papers.arxiv_1511_01658.steadyState_taylor_isLittleO`,
  `Papers.arxiv_1511_01658.steadyState_taylor_isBigO_sq`,
  `Papers.arxiv_1511_01658.hasDerivAt_comp_steadyState_manifold`,
  `Papers.arxiv_1511_01658.isUnit_of_isHurwitzStable`,
  `Papers.arxiv_1511_01658.neg_nonPosDef_hurwitzStable_twoByTwo_witness`.
- `Papers.arxiv_1511_01658.coordGrad_reducedObjective_eq_totalGrad`,
  `Papers.arxiv_1511_01658.unretractedOptimizerField_isSteadyState_invariant`,
  `Papers.arxiv_1511_01658.hasDerivAt_objective_unretractedOptimizerField`,
  `Papers.arxiv_1511_01658.antitoneOn_objective_unretractedOptimizerField`,
  `Papers.arxiv_1511_01658.hasDerivAt_lifted_unretractedOptimizerField`.

## Source correspondence

Anchored to `SimualtionbasedOptiODE.tex` (`arXiv:1511.01658v1`):

- Section 2 (Equations 4–8): `hasDerivAt_forwardSensitivity_of_isOdeTrajectory`,
  `jacX_mul_sensitivity_add_jacTheta`, `exists_steadyState_manifold`,
  `steadyState_taylor_isLittleO`, `steadyState_taylor_isBigO_sq`,
  `hasDerivAt_comp_steadyState_manifold`, `isUnit_of_isHurwitzStable`,
  `neg_nonPosDef_hurwitzStable_twoByTwo_witness`.
- Section 3.1 (Equation 10): `coordGrad_reducedObjective_eq_totalGrad`,
  `unretractedOptimizerField_isSteadyState_invariant`,
  `hasDerivAt_objective_unretractedOptimizerField`,
  `antitoneOn_objective_unretractedOptimizerField`,
  `hasDerivAt_lifted_unretractedOptimizerField`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Item 1) for the statement in Section 2 (line 118)
asserting that the state Jacobian at a locally exponentially stable steady state is negative
definite (along with `neg_nonPosDef_hurwitzStable_twoByTwo_witness`).
-/

@[expose] public section

namespace Papers.arxiv_1511_01658

open Filter Matrix Metric Set Topology
open scoped ContDiff Matrix

private lemma differentiableAt_uncurry_swap {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : E → F → G} {a : E} {b : F}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (a, b)) :
    DifferentiableAt ℝ (Function.uncurry fun y x ↦ h x y) (b, a) := by
  have hswap : DifferentiableAt ℝ (fun p : F × E ↦ (p.2, p.1)) (b, a) :=
    differentiableAt_snd.prodMk differentiableAt_fst
  exact hh.comp (b, a) hswap

/-! ### 1. Forward Sensitivity Equation and Steady-State Manifold Geometry -/

section SteadyStateGeometry

variable {UIdx XIdx : Type*} [Fintype UIdx] [Fintype XIdx] [DecidableEq UIdx] [DecidableEq XIdx]

/-- **Forward sensitivity differential equation (Equation 4)**: for a $C^2$ family of
ODE solutions `xSol : (UIdx → ℝ) → ℝ → XIdx → ℝ` solving `dx/dt = f θ (x(θ, t))`, the parameter
sensitivity matrix `S(t) = ∇_θ xSol(·, t)` satisfies `dS/dt = ∇_x f · S + ∇_θ f`. -/
theorem hasDerivAt_forwardSensitivity_of_isOdeTrajectory
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {xSol : (UIdx → ℝ) → ℝ → XIdx → ℝ} {θ : UIdx → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 (Function.uncurry xSol) (θ, t))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (θ, xSol θ t))
    (hsol : ∀ θ' t', HasDerivAt (xSol θ') (f θ' (xSol θ' t')) t') (i : XIdx) (j : UIdx) :
    HasDerivAt
      (fun t' ↦ AdjointSensitivity.coordJacobian (fun θ' ↦ xSol θ' t') θ i j)
      ((jacX f θ (xSol θ t) * AdjointSensitivity.coordJacobian (fun θ' ↦ xSol θ' t) θ +
        jacTheta f θ (xSol θ t)) i j) t := by
  let F : (UIdx → ℝ) × ℝ → ℝ := fun q ↦ xSol q.1 q.2 i
  have hx_i : ContDiffAt ℝ 2 F (θ, t) := contDiffAt_pi.mp hx i
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ F) (θ, t) :=
    (hx_i.fderiv_right (by norm_num : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  have hF_ev : ∀ᶠ q in 𝓝 (θ, t), DifferentiableAt ℝ F q :=
    (hx_i.of_le one_le_two).eventually (by simp) |>.mono fun q hq ↦
      hq.differentiableAt one_ne_zero
  have htime_eq : (fun t' ↦ AdjointSensitivity.coordJacobian (fun θ' ↦ xSol θ' t') θ i j) =ᶠ[𝓝 t]
      fun t' ↦ fderiv ℝ F (θ, t') (Pi.single j 1, 0) := by
    have hcont : ContinuousAt (fun t' : ℝ ↦ (θ, t')) t := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.eventually hF_ev] with t' ht'
    have hslice : HasFDerivAt (fun θ' ↦ F (θ', t'))
        ((fderiv ℝ F (θ, t')).comp (.inl ℝ (UIdx → ℝ) ℝ)) θ :=
      ht'.hasFDerivAt.comp (g := F) (f := fun θ' : UIdx → ℝ ↦ (θ', t')) θ
        ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const t' θ))
    rw [AdjointSensitivity.coordJacobian_apply, hslice.fderiv]
    rfl
  let evθ : (((UIdx → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1, (0 : ℝ))
  have ht_deriv : HasDerivAt (fun t' ↦ fderiv ℝ F (θ, t') (Pi.single j 1, 0))
      (fderiv ℝ (fderiv ℝ F) (θ, t) (0, 1) (Pi.single j 1, 0)) t := by
    have hcomp := (evθ.hasFDerivAt.comp (θ, t) hfderiv_diff.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
    refine hcomp.congr_deriv ?_
    simp [evθ]
  have hS_deriv := ht_deriv.congr_of_eventuallyEq htime_eq
  have hθ_eq : (fun θ' ↦ f θ' (xSol θ' t) i) =ᶠ[𝓝 θ]
      fun θ' ↦ fderiv ℝ F (θ', t) (0, 1) := by
    have hcont : ContinuousAt (fun θ' : UIdx → ℝ ↦ (θ', t)) θ :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hF_ev] with θ' hθ'
    have hslice : HasDerivAt (fun s ↦ F (θ', s)) ((fderiv ℝ F (θ', t)) (0, 1)) t := by
      have h1 := hθ'.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t θ').prodMk (hasDerivAt_id t))
      refine h1.congr_deriv ?_
      simp
    have hsol_i : HasDerivAt (fun s ↦ F (θ', s)) (f θ' (xSol θ' t) i) t :=
      hasDerivAt_pi.mp (hsol θ' t) i
    exact hsol_i.unique hslice
  let evt : (((UIdx → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : UIdx → ℝ), (1 : ℝ))
  have hθ_fderiv1 : HasFDerivAt (fun θ' ↦ f θ' (xSol θ' t) i)
      ((evt.comp (fderiv ℝ (fderiv ℝ F) (θ, t))).comp (.inl ℝ (UIdx → ℝ) ℝ)) θ := by
    have h1 : HasFDerivAt (fun θ' ↦ fderiv ℝ F (θ', t) (0, 1))
        ((evt.comp (fderiv ℝ (fderiv ℝ F) (θ, t))).comp (.inl ℝ (UIdx → ℝ) ℝ)) θ :=
      (evt.hasFDerivAt.comp (g := ⇑evt) (f := fderiv ℝ F) (θ, t) hfderiv_diff.hasFDerivAt).comp
        (g := fun q : (UIdx → ℝ) × ℝ ↦ evt (fderiv ℝ F q))
        (f := fun θ' : UIdx → ℝ ↦ (θ', t)) θ
        ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ))
    exact h1.congr_of_eventuallyEq hθ_eq
  have hx_diffθ : DifferentiableAt ℝ (fun θ' ↦ xSol θ' t) θ := by
    have hx_at : DifferentiableAt ℝ (Function.uncurry xSol) (θ, t) :=
      (hx.of_le one_le_two).differentiableAt one_ne_zero
    exact hx_at.comp (f := fun θ' : UIdx → ℝ ↦ (θ', t)) θ
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have hf_swap : DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xSol θ t, θ) :=
    differentiableAt_uncurry_swap hf
  have hcomp_swap : HasFDerivAt (fun θ' ↦ f θ' (xSol θ' t))
      (fderiv ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xSol θ t, θ) ∘L
        ((fderiv ℝ (fun θ' ↦ xSol θ' t) θ).prod (ContinuousLinearMap.id ℝ (UIdx → ℝ)))) θ :=
    hf_swap.hasFDerivAt.comp (g := Function.uncurry fun x' θ' ↦ f θ' x')
      (f := fun θ' : UIdx → ℝ ↦ (xSol θ' t, θ')) θ
      (hx_diffθ.hasFDerivAt.prodMk (hasFDerivAt_id θ))
  have hcomp_i := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp θ hcomp_swap
  have hderiv_eq : ((evt.comp (fderiv ℝ (fderiv ℝ F) (θ, t))).comp (.inl ℝ (UIdx → ℝ) ℝ))
      (Pi.single j 1) =
      (jacX f θ (xSol θ t) * AdjointSensitivity.coordJacobian (fun θ' ↦ xSol θ' t) θ +
        jacTheta f θ (xSol θ t)) i j := by
    have hu := DFunLike.congr_fun (hθ_fderiv1.unique hcomp_i) (Pi.single j 1)
    rw [hu]
    have hdec := AdjointSensitivity.fderiv_uncurry_vec hf_swap
      (fderiv ℝ (fun θ' ↦ xSol θ' t) θ (Pi.single j 1)) (Pi.single j 1)
    have hmul : (jacTheta f θ (xSol θ t) *ᵥ Pi.single j 1) i =
        jacTheta f θ (xSol θ t) i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hx_mul : (jacX f θ (xSol θ t) *ᵥ fderiv ℝ (fun θ' ↦ xSol θ' t) θ (Pi.single j 1)) i =
        (jacX f θ (xSol θ t) * AdjointSensitivity.coordJacobian (fun θ' ↦ xSol θ' t) θ) i j := by
      rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv hx_diffθ]
    change (fderiv ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xSol θ t, θ)
      (fderiv ℝ (fun θ' ↦ xSol θ' t) θ (Pi.single j 1), Pi.single j 1)) i = _
    rw [hdec, Pi.add_apply, ← jacX_def, ← jacTheta_def, hx_mul, hmul, Matrix.add_apply]
  have hsymm : fderiv ℝ (fderiv ℝ F) (θ, t) (0, 1) (Pi.single j 1, 0) =
      ((evt.comp (fderiv ℝ (fderiv ℝ F) (θ, t))).comp (.inl ℝ (UIdx → ℝ) ℝ)) (Pi.single j 1) := by
    simpa [evt] using (hx_i.isSymmSndFDerivAt (by simp)).eq (0, 1) (Pi.single j 1, 0)
  rw [hsymm, hderiv_eq] at hS_deriv
  exact hS_deriv

omit [Fintype UIdx] in
/-- At any regular steady state, `∇_x f * S + ∇_θ f = 0`. -/
theorem jacX_mul_sensitivity_add_jacTheta
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)} {θ : UIdx → ℝ} {x : XIdx → ℝ}
    (hJ : IsUnit (jacX f θ x)) :
    jacX f θ x * sensitivity f θ x + jacTheta f θ x = 0 := by
  have h := AdjointSensitivity.partialJacX_mul_sensitivityMatrix
    (g := fun x' θ' ↦ f θ' x') (x := x) (u := θ) hJ
  rw [← jacX_def, ← sensitivity_eq_sensitivityMatrix, ← jacTheta_def] at h
  rw [h, neg_add_cancel]

/-- **Local steady-state manifold parametrization**: given `f θ₀ xs₀ = 0` with $C^n$ regularity
(`n ≠ 0`) and invertible state Jacobian `jacX f θ₀ xs₀`, there exist open neighborhoods `W` of
`θ₀` and `V` of `(θ₀, xs₀)` and a $C^n$ steady-state map `xMap : (UIdx → ℝ) → (XIdx → ℝ)`
satisfying `coordJacobian xMap θ = sensitivity f θ (xMap θ)` on `W`. -/
theorem exists_steadyState_manifold
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)} {Ω : Set ((UIdx → ℝ) × (XIdx → ℝ))} {n : ℕ∞ω}
    {θ₀ : UIdx → ℝ} {xs₀ : XIdx → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ n (Function.uncurry f) Ω) (hn : n ≠ 0)
    (hmem : (θ₀, xs₀) ∈ Ω) (hss : IsSteadyState f θ₀ xs₀) (hJ : IsUnit (jacX f θ₀ xs₀)) :
    ∃ (W : Set (UIdx → ℝ)) (V : Set ((UIdx → ℝ) × (XIdx → ℝ)))
      (xMap : (UIdx → ℝ) → (XIdx → ℝ)),
      IsOpen W ∧ IsOpen V ∧ (θ₀, xs₀) ∈ V ∧ V ⊆ Ω ∧ θ₀ ∈ W ∧ xMap θ₀ = xs₀ ∧
      ContDiffOn ℝ n xMap W ∧
      (∀ θ ∈ W, (θ, xMap θ) ∈ V ∧ IsSteadyState f θ (xMap θ) ∧
        IsUnit (jacX f θ (xMap θ)) ∧
        AdjointSensitivity.coordJacobian xMap θ = sensitivity f θ (xMap θ)) ∧
      (∀ θ xs, (θ, xs) ∈ V → (IsSteadyState f θ xs ↔ θ ∈ W ∧ xs = xMap θ)) := by
  let Ω' : Set ((XIdx → ℝ) × (UIdx → ℝ)) := Prod.swap ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage continuous_swap
  have hf' : ContDiffOn ℝ n (Function.uncurry fun x' θ' ↦ f θ' x') Ω' :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ h ↦ h
  obtain ⟨W, V', xMap, hW, hV', h0V', hV'Ω', h0W, hx0, hxMap_cd, hW_prop, huniq⟩ :=
    AdjointSensitivity.exists_implicitStateMap hΩ' hf' hn hmem hss hJ
  refine ⟨W, Prod.swap ⁻¹' V', xMap, hW, hV'.preimage continuous_swap, h0V',
    fun p hp ↦ hV'Ω' hp, h0W, hx0, hxMap_cd, fun θ hθ ↦ ?_,
    fun θ xs hθxs ↦ huniq xs θ hθxs⟩
  obtain ⟨hmemV', hzero, hunit⟩ := hW_prop θ hθ
  have hg_ev : ∀ᶠ θ' in 𝓝 θ, f θ' (xMap θ') = 0 :=
    Filter.Eventually.mono (hW.mem_nhds hθ) fun θ' hθ' ↦ (hW_prop θ' hθ').2.1
  have hg_diff : DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xMap θ, θ) :=
    (hf'.contDiffAt (hΩ'.mem_nhds (hV'Ω' hmemV'))).differentiableAt hn
  have hx_diff : DifferentiableAt ℝ xMap θ :=
    (hxMap_cd.contDiffAt (hW.mem_nhds hθ)).differentiableAt hn
  have hS := AdjointSensitivity.coordJacobian_eq_sensitivityMatrix hg_ev hg_diff hx_diff hunit
  exact ⟨hmemV', hzero, hunit, by simpa only [← sensitivity_eq_sensitivityMatrix] using hS⟩

/-- **First-order Taylor expansion along the steady-state manifold (Equation 7)**:
`xMap (θ + r • dθ) = xMap θ + r • (S(θ, xMap θ) *ᵥ dθ) + o(r)` as `r → 0`. -/
theorem steadyState_taylor_isLittleO
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)} {xMap : (UIdx → ℝ) → (XIdx → ℝ)}
    {θ dθ : UIdx → ℝ}
    (hf_ev : ∀ᶠ θ' in 𝓝 θ, IsSteadyState f θ' (xMap θ'))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (θ, xMap θ))
    (hx : DifferentiableAt ℝ xMap θ) (hJ : IsUnit (jacX f θ (xMap θ))) :
    (fun r : ℝ ↦ xMap (θ + r • dθ) - xMap θ - r • (sensitivity f θ (xMap θ) *ᵥ dθ)) =o[𝓝 0]
      fun r : ℝ ↦ r := by
  have hf_swap : DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xMap θ, θ) :=
    differentiableAt_uncurry_swap hf
  have hS : AdjointSensitivity.coordJacobian xMap θ = sensitivity f θ (xMap θ) := by
    rw [sensitivity_eq_sensitivityMatrix]
    exact AdjointSensitivity.coordJacobian_eq_sensitivityMatrix hf_ev hf_swap hx hJ
  have hdir : HasDerivAt (fun r : ℝ ↦ xMap (θ + r • dθ))
      (sensitivity f θ (xMap θ) *ᵥ dθ) 0 := by
    have hline : HasDerivAt (fun r : ℝ ↦ θ + r • dθ) dθ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dθ).const_add θ
    have hx0 : HasFDerivAt xMap (fderiv ℝ xMap (θ + (0 : ℝ) • dθ)) (θ + (0 : ℝ) • dθ) := by
      simpa using hx.hasFDerivAt
    have hcomp := hx0.comp_hasDerivAt 0 hline
    simpa only [Function.comp_def, zero_smul, add_zero,
      ← AdjointSensitivity.coordJacobian_mulVec hx dθ, hS] using hcomp
  simpa [sub_sub, smul_eq_mul] using hdir.hasFDerivAt.isLittleO

/-- **Second-order-remainder Taylor expansion (Equation 7)**: when the
steady-state manifold `xMap` is $C^2$ at `θ`, the Taylor remainder satisfies
`xMap (θ + r • dθ) - xMap θ - r • (S(θ, xMap θ) *ᵥ dθ) = O(r ^ 2)` as `r → 0`. -/
theorem steadyState_taylor_isBigO_sq
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)} {xMap : (UIdx → ℝ) → (XIdx → ℝ)}
    {θ dθ : UIdx → ℝ}
    (hf_ev : ∀ᶠ θ' in 𝓝 θ, IsSteadyState f θ' (xMap θ'))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (θ, xMap θ))
    (hx : ContDiffAt ℝ 2 xMap θ) (hJ : IsUnit (jacX f θ (xMap θ))) :
    (fun r : ℝ ↦ xMap (θ + r • dθ) - xMap θ - r • (sensitivity f θ (xMap θ) *ᵥ dθ)) =O[𝓝 0]
      fun r : ℝ ↦ r ^ 2 := by
  let φ : ℝ → XIdx → ℝ := fun r ↦ xMap (θ + r • dθ)
  let Sdir : XIdx → ℝ := sensitivity f θ (xMap θ) *ᵥ dθ
  have hx_diff : DifferentiableAt ℝ xMap θ := hx.differentiableAt two_ne_zero
  have hf_swap : DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xMap θ, θ) :=
    differentiableAt_uncurry_swap hf
  have hS : AdjointSensitivity.coordJacobian xMap θ = sensitivity f θ (xMap θ) := by
    rw [sensitivity_eq_sensitivityMatrix]
    exact AdjointSensitivity.coordJacobian_eq_sensitivityMatrix hf_ev hf_swap hx_diff hJ
  have hdir : HasDerivAt φ Sdir 0 := by
    have hline : HasDerivAt (fun r : ℝ ↦ θ + r • dθ) dθ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dθ).const_add θ
    have hx0 : HasFDerivAt xMap (fderiv ℝ xMap (θ + (0 : ℝ) • dθ)) (θ + (0 : ℝ) • dθ) := by
      simpa using hx_diff.hasFDerivAt
    have hcomp := hx0.comp_hasDerivAt 0 hline
    simpa only [φ, Sdir, Function.comp_def, zero_smul, add_zero,
      ← AdjointSensitivity.coordJacobian_mulVec hx_diff dθ, hS] using hcomp
  have hline_cd : ContDiff ℝ 2 (fun r : ℝ ↦ θ + r • dθ) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hx0_cd : ContDiffAt ℝ 2 xMap (θ + (0 : ℝ) • dθ) := by simpa using hx
  have hφ : ContDiffAt ℝ 2 φ 0 := hx0_cd.comp 0 hline_cd.contDiffAt
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    (hφ.fderiv_right (by norm_num : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  let ev1 : (ℝ →L[ℝ] (XIdx → ℝ)) →L[ℝ] (XIdx → ℝ) := ContinuousLinearMap.apply ℝ (XIdx → ℝ) 1
  have hderiv_diff : DifferentiableAt ℝ (deriv φ) 0 := by
    change DifferentiableAt ℝ (fun t ↦ ev1 (fderiv ℝ φ t)) 0
    exact ev1.differentiableAt.comp 0 hdf
  have hderiv_bigO : (fun t : ℝ ↦ deriv φ t - Sdir) =O[𝓝 0] (fun t : ℝ ↦ t) := by
    simpa [hdir.deriv, sub_zero] using hderiv_diff.isBigO_sub
  obtain ⟨C₀, hC_ev₀⟩ := hderiv_bigO.bound
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hC_ev : ∀ᶠ t : ℝ in 𝓝 0, ‖deriv φ t - Sdir‖ ≤ C * ‖t‖ :=
    hC_ev₀.mono fun t ht ↦ ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg t))
  have hφ_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (deriv φ t) t := by
    have h1 := (hφ.of_le one_le_two).eventually (by simp)
    exact h1.mono fun t ht ↦ (ht.differentiableAt one_ne_zero).hasDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hC_ev.and hφ_diff_ev)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun r hr ↦ ?_⟩⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hr
  let ψ : ℝ → XIdx → ℝ := fun t ↦ φ t - φ 0 - t • Sdir
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_deriv : ∀ t ∈ ball (0 : ℝ) δ, HasDerivWithinAt ψ (deriv φ t - Sdir) (ball 0 δ) t := by
    intro t ht
    have ht_d := (hball ht).2
    have hlin : HasDerivAt (fun s : ℝ ↦ φ 0 + s • Sdir) Sdir t := by
      simpa using ((hasDerivAt_id t).smul_const Sdir).const_add (φ 0)
    have hsub_fn : (fun s ↦ φ s - (φ 0 + s • Sdir)) = ψ :=
      funext fun s ↦ by simp only [ψ, sub_sub]
    exact hsub_fn ▸ (ht_d.sub hlin).hasDerivWithinAt
  rcases le_or_gt 0 r with hr0 | hr0
  · have hsub : Icc 0 r ⊆ ball (0 : ℝ) δ := fun t ht ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (by simpa [abs_of_nonneg hr0] using hr)
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht ↦ (hψ_deriv t (hsub ht)).mono hsub)
      (fun t ht ↦ by
        have hbd := (hball (hsub (Ico_subset_Icc_self ht))).1
        have hle : |t| ≤ r := by rw [abs_of_nonneg ht.1]; exact ht.2.le
        calc ‖deriv φ t - Sdir‖ ≤ C * ‖t‖ := hbd
          _ = C * |t| := by rw [Real.norm_eq_abs]
          _ ≤ C * r := mul_le_mul_of_nonneg_left hle hC_nonneg)
      r (right_mem_Icc.mpr hr0)
    rw [hψ0, sub_zero, sub_zero] at hmv
    dsimp only [ψ, φ, Sdir] at hmv ⊢
    simp only [zero_smul, add_zero] at hmv
    exact le_trans hmv (le_of_eq (show C * r * r = C * ‖r ^ 2‖ by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hr0, sq, mul_assoc]))
  · have hsub : Icc r 0 ⊆ ball (0 : ℝ) δ := fun t ht ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      have ht_le : |t| ≤ |r| := abs_le.mpr ⟨by linarith [ht.1, abs_of_neg hr0],
        by linarith [ht.2, abs_of_neg hr0]⟩
      exact ht_le.trans_lt hr
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht ↦ (hψ_deriv t (hsub ht)).mono hsub)
      (fun t ht ↦ by
        have hbd := (hball (hsub (Ico_subset_Icc_self ht))).1
        have hle : |t| ≤ -r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2.le]⟩
        calc ‖deriv φ t - Sdir‖ ≤ C * ‖t‖ := hbd
          _ = C * |t| := by rw [Real.norm_eq_abs]
          _ ≤ C * (-r) := mul_le_mul_of_nonneg_left hle hC_nonneg)
      0 (right_mem_Icc.mpr hr0.le)
    rw [hψ0, zero_sub, norm_neg, zero_sub] at hmv
    dsimp only [ψ, φ, Sdir] at hmv ⊢
    simp only [zero_smul, add_zero] at hmv
    exact le_trans hmv (le_of_eq (show C * -r * -r = C * ‖r ^ 2‖ by
      rw [Real.norm_eq_abs, abs_pow, abs_of_neg hr0, sq]; ring))

/-- **ODE evolution on the steady-state manifold (Equation 8)**: along any
curve `θCurve` with derivative `dθ` at `r` inside a regular steady-state branch `xMap`,
`r ↦ xMap (θCurve r)` satisfies `dx_s/dr = S(θ, x_s) *ᵥ dθ`. -/
theorem hasDerivAt_comp_steadyState_manifold
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)} {xMap : (UIdx → ℝ) → (XIdx → ℝ)}
    {θCurve : ℝ → UIdx → ℝ} {dθ : UIdx → ℝ} {r : ℝ}
    (hf_ev : ∀ᶠ θ' in 𝓝 (θCurve r), IsSteadyState f θ' (xMap θ'))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (θCurve r, xMap (θCurve r)))
    (hx : DifferentiableAt ℝ xMap (θCurve r))
    (hJ : IsUnit (jacX f (θCurve r) (xMap (θCurve r))))
    (hθ : HasDerivAt θCurve dθ r) :
    HasDerivAt (fun s ↦ xMap (θCurve s))
      (sensitivity f (θCurve r) (xMap (θCurve r)) *ᵥ dθ) r := by
  have hf_swap :
      DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xMap (θCurve r), θCurve r) :=
    differentiableAt_uncurry_swap hf
  have hS : AdjointSensitivity.coordJacobian xMap (θCurve r) =
      sensitivity f (θCurve r) (xMap (θCurve r)) := by
    rw [sensitivity_eq_sensitivityMatrix]
    exact AdjointSensitivity.coordJacobian_eq_sensitivityMatrix hf_ev hf_swap hx hJ
  have hcomp := hx.hasFDerivAt.comp_hasDerivAt r hθ
  rw [← AdjointSensitivity.coordJacobian_mulVec hx dθ, hS] at hcomp
  exact hcomp

/-- **Formalization Note 1 witness (Section 2, line 118)**: the linear ODE `dx/dt = M *ᵥ x` with
`M = [[ -1, 4 ], [ 0, -1 ]]` has a globally exponentially stable steady state `x* = 0` and
invertible Hurwitz-stable Jacobian `jacX (fun _ x ↦ M *ᵥ x) θ 0 = M`, yet `-M` is not positive
definite (`![1, 1] ⬝ᵥ ((-M) *ᵥ ![1, 1]) = -2 < 0`). -/
theorem neg_nonPosDef_hurwitzStable_twoByTwo_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -1
        | 0, 1 => 4
        | 1, 0 => 0
        | 1, 1 => -1
    let f : (Fin 1 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ x ↦ M *ᵥ x
    (∀ θ x₀, IsSteadyState f θ 0 ∧
      ∃ x : ℝ → Fin 2 → ℝ, IsOdeTrajectory f θ x₀ x ∧
        ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ 9 * Real.exp (-(1 / 2 : ℝ) * t) * ‖x₀‖) ∧
      (∀ θ, jacX f θ 0 = M ∧ IsUnit M ∧ M.IsHurwitzStable) ∧
      ¬ (-M).PosDef ∧ 0 < (![(1 : ℝ), 1] ⬝ᵥ (M *ᵥ ![1, 1])) := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -1
      | 0, 1 => 4
      | 1, 0 => 0
      | 1, 1 => -1
  set f : (Fin 1 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ x ↦ M *ᵥ x
  have hM00 : M 0 0 = -1 := rfl
  have hM01 : M 0 1 = 4 := rfl
  have hM10 : M 1 0 = 0 := rfl
  have hM11 : M 1 1 = -1 := rfl
  have hM_jac : ∀ θ : Fin 1 → ℝ, jacX f θ 0 = M := fun θ ↦ by
    have hd : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ M *ᵥ x')
        (LinearMap.toContinuousLinearMap M.mulVecLin) 0 :=
      (LinearMap.toContinuousLinearMap M.mulVecLin).hasFDerivAt
    ext i j
    rw [jacX_def, AdjointSensitivity.partialJacX_def,
      AdjointSensitivity.coordJacobian_apply_eq_fderiv hd.differentiableAt, hd.fderiv]
    simp [Matrix.mulVec_single]
  have hM_unit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : M.det = 1 := by simp [Matrix.det_fin_two, hM00, hM01, hM10, hM11]
    rw [hdet]
    exact isUnit_one
  have hM_hurwitz : M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv hmv
    have h0 := congrFun hmv 0
    have h1 := congrFun hmv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      hM00, hM01, hM10, hM11, Complex.coe_algebraMap,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero,
      zero_mul, zero_add, Pi.smul_apply, smul_eq_mul] at h0 h1
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hv1, mul_zero, add_zero] at h0
      have hz : z = -1 := mul_right_cancel₀ hv0 (by linear_combination -h0)
      simp [hz]
    · have hz : z = -1 := mul_right_cancel₀ hv1 (by linear_combination -h1)
      simp [hz]
  have hsol : ∀ (θ : Fin 1 → ℝ) (x₀ : Fin 2 → ℝ), IsSteadyState f θ 0 ∧
      ∃ x : ℝ → Fin 2 → ℝ, IsOdeTrajectory f θ x₀ x ∧
        ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ 9 * Real.exp (-(1 / 2 : ℝ) * t) * ‖x₀‖ := by
    intro θ x₀
    refine ⟨by simp [f], fun t ↦ ![Real.exp (-t) * (x₀ 0 + 4 * t * x₀ 1), Real.exp (-t) * x₀ 1],
      ⟨by ext i; fin_cases i <;> simp, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
    · rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · have hd1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        have hd2 : HasDerivAt (fun s ↦ x₀ 0 + 4 * s * x₀ 1) (4 * x₀ 1) t := by
          simpa using (((hasDerivAt_id t).const_mul 4).mul_const (x₀ 1)).const_add (x₀ 0)
        refine (hd1.mul hd2).congr_deriv ?_
        change -Real.exp (-t) * (x₀ 0 + 4 * t * x₀ 1) + Real.exp (-t) * (4 * x₀ 1) =
          (M *ᵥ ![Real.exp (-t) * (x₀ 0 + 4 * t * x₀ 1), Real.exp (-t) * x₀ 1]) 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM01,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · have hd1 : HasDerivAt (fun s ↦ Real.exp (-s) * x₀ 1) (-Real.exp (-t) * x₀ 1) t := by
          simpa using (hasDerivAt_id t).neg.exp.mul_const (x₀ 1)
        refine hd1.congr_deriv ?_
        change -Real.exp (-t) * x₀ 1 =
          (M *ᵥ ![Real.exp (-t) * (x₀ 0 + 4 * t * x₀ 1), Real.exp (-t) * x₀ 1]) 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM10, hM11,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    · have hexp_le : Real.exp (-t) ≤ Real.exp (-(1 / 2 : ℝ) * t) :=
        Real.exp_le_exp.mpr (by linarith)
      have ht_exp : t ≤ 2 * Real.exp (t / 2) := by
        linarith [Real.add_one_le_exp (t / 2)]
      have hhalf : 4 * t * Real.exp (-t) ≤ 8 * Real.exp (-(1 / 2 : ℝ) * t) := by
        have hexp_eq : Real.exp (-t) = Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(t / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_assoc 4, hexp_eq]
        calc 4 * (t * (Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(t / 2))))
            ≤ 4 * ((2 * Real.exp (t / 2)) *
              (Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(t / 2)))) := by gcongr
          _ = 8 * Real.exp (-(1 / 2 : ℝ) * t) * (Real.exp (t / 2) * Real.exp (-(t / 2))) := by
              ring
          _ = 8 * Real.exp (-(1 / 2 : ℝ) * t) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hx00 : |x₀ 0| ≤ ‖x₀‖ := norm_le_pi_norm x₀ 0
      have hx01 : |x₀ 1| ≤ ‖x₀‖ := norm_le_pi_norm x₀ 1
      fin_cases i
      · change |Real.exp (-t) * (x₀ 0 + 4 * t * x₀ 1)| ≤ 9 * Real.exp (-(1 / 2 : ℝ) * t) * ‖x₀‖
        calc |Real.exp (-t) * (x₀ 0 + 4 * t * x₀ 1)|
            = Real.exp (-t) * |x₀ 0 + 4 * t * x₀ 1| := by
              rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
          _ ≤ Real.exp (-t) * (|x₀ 0| + 4 * t * |x₀ 1|) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos (-t)).le
              calc |x₀ 0 + 4 * t * x₀ 1| ≤ |x₀ 0| + |4 * t * x₀ 1| := abs_add_le _ _
                _ = |x₀ 0| + (4 * t) * |x₀ 1| := by
                    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 4 * t)]
          _ = Real.exp (-t) * |x₀ 0| + (4 * t * Real.exp (-t)) * |x₀ 1| := by ring
          _ ≤ Real.exp (-(1 / 2 : ℝ) * t) * ‖x₀‖ +
              (8 * Real.exp (-(1 / 2 : ℝ) * t)) * ‖x₀‖ := by gcongr
          _ = 9 * Real.exp (-(1 / 2 : ℝ) * t) * ‖x₀‖ := by ring
      · change |Real.exp (-t) * x₀ 1| ≤ 9 * Real.exp (-(1 / 2 : ℝ) * t) * ‖x₀‖
        rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
        calc Real.exp (-t) * |x₀ 1|
            ≤ Real.exp (-(1 / 2 : ℝ) * t) * ‖x₀‖ := by gcongr
          _ ≤ 9 * Real.exp (-(1 / 2 : ℝ) * t) * ‖x₀‖ := by
              nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * t), norm_nonneg x₀]
  have hnot_pd : ¬ (-M).PosDef := by
    intro hpd
    have h01 := hpd.1.apply 0 1
    simp [M] at h01
  have hpos_quad : 0 < (![(1 : ℝ), 1] ⬝ᵥ (M *ᵥ ![1, 1])) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM01, hM10, hM11,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hsol, fun θ ↦ ⟨hM_jac θ, hM_unit, hM_hurwitz⟩, hnot_pd, hpos_quad⟩

/-- Every Hurwitz-stable real matrix has nonzero determinant and is therefore invertible. -/
theorem isUnit_of_isHurwitzStable {M : Matrix XIdx XIdx ℝ} (hM : M.IsHurwitzStable) :
    IsUnit M :=
  hM.isUnit

end SteadyStateGeometry

/-! ### 2. Unretracted Optimizer Properties: Manifold Invariance and Monotone Descent -/

section OptimizerFieldProperties

variable {UIdx XIdx : Type*} [Fintype XIdx] [DecidableEq UIdx] [DecidableEq XIdx]

/-- **Total gradient equals reduced gradient**: along a regular steady-state branch `xMap`,
`coordGrad (reducedObjective J xMap) θ = totalGrad J f θ (xMap θ)`. -/
theorem coordGrad_reducedObjective_eq_totalGrad [Finite UIdx]
    {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ} {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {θ : UIdx → ℝ}
    (hf_ev : ∀ᶠ θ' in 𝓝 θ, IsSteadyState f θ' (xMap θ'))
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (θ, xMap θ))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (θ, xMap θ))
    (hx : DifferentiableAt ℝ xMap θ) (hunit : IsUnit (jacX f θ (xMap θ))) :
    AdjointSensitivity.coordGrad (reducedObjective J xMap) θ = totalGrad J f θ (xMap θ) := by
  cases nonempty_fintype UIdx
  have hJ_swap : DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ J θ' x') (xMap θ, θ) :=
    differentiableAt_uncurry_swap hJ
  have hf_swap : DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xMap θ, θ) :=
    differentiableAt_uncurry_swap hf
  have hS : AdjointSensitivity.coordJacobian xMap θ = sensitivity f θ (xMap θ) := by
    rw [sensitivity_eq_sensitivityMatrix]
    exact AdjointSensitivity.coordJacobian_eq_sensitivityMatrix hf_ev hf_swap hx hunit
  have hcomp := AdjointSensitivity.coordGrad_comp_stateMap (φ := fun x' θ' ↦ J θ' x') hJ_swap hx
  have hred : reducedObjective J xMap = fun u' ↦ J u' (xMap u') := rfl
  rw [hred, totalGrad_def, gradTheta_def, gradX_def, ← hS]
  exact hcomp

variable [Fintype UIdx]

/-- **Steady-state manifold invariance of the unretracted optimizer ODE (Equation 10)**: along any
trajectory `(θ, x_s)` solving `unretractedOptimizerField J f` on `[0, T]` inside the regular locus
`IsUnit (jacX f)`, the steady-state residual `r ↦ f (θ r) (xs r)` vanishes identically whenever
`f (θ 0) (xs 0) = 0`. -/
theorem unretractedOptimizerField_isSteadyState_invariant
    {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ} {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {p : ℝ → (UIdx → ℝ) × (XIdx → ℝ)} {T : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_deriv : ∀ r ∈ Ioo 0 T, HasDerivAt p (unretractedOptimizerField J f (p r)) r)
    (hf_diff : ∀ r ∈ Icc 0 T, DifferentiableAt ℝ (Function.uncurry f) (p r))
    (hJ_unit : ∀ r ∈ Ioo 0 T, IsUnit (jacX f (p r).1 (p r).2))
    (hss0 : IsSteadyState f (p 0).1 (p 0).2) {r : ℝ} (hr : r ∈ Icc 0 T) :
    IsSteadyState f (p r).1 (p r).2 := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · exact hss0
  · let res : ℝ → XIdx → ℝ := fun s ↦ f (p s).1 (p s).2
    have hres_cont : ContinuousOn res (Icc 0 r) := fun s hs ↦
      (hf_diff s ⟨hs.1, hs.2.trans hr.2⟩).continuousAt.comp_continuousWithinAt
        ((hp_cont.mono (Icc_subset_Icc_right hr.2)) s hs)
    have hres_deriv : ∀ s ∈ Ioo 0 r, HasDerivAt res 0 s := fun s hs ↦ by
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le hr.2⟩
      have hf_swap :
          DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ f θ' x') ((p s).2, (p s).1) :=
        differentiableAt_uncurry_swap (hf_diff s (Ioo_subset_Icc_self hsT))
      have hp_s := hp_deriv s hsT
      have hcomp := hf_swap.hasFDerivAt.comp_hasDerivAt s (HasDerivAt.prodMk hp_s.snd hp_s.fst)
      refine hcomp.congr_deriv ?_
      change fderiv ℝ (Function.uncurry fun x' θ' ↦ f θ' x') ((p s).2, (p s).1)
          ((unretractedOptimizerField J f (p s)).2, (unretractedOptimizerField J f (p s)).1) = 0
      rw [AdjointSensitivity.fderiv_uncurry_vec hf_swap, unretractedOptimizerField_def]
      dsimp only
      rw [← jacX_def, ← jacTheta_def, Matrix.mulVec_neg, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, ← neg_add, ← Matrix.add_mulVec,
        jacX_mul_sensitivity_add_jacTheta (hJ_unit s hsT), Matrix.zero_mulVec, neg_zero]
    rw [isSteadyState_iff]
    ext i
    have hcont_i : ContinuousOn (fun s ↦ res s i) (Icc 0 r) :=
      (continuous_apply i).continuousOn.comp hres_cont (Set.mapsTo_univ _ _)
    have hderiv_i : ∀ s ∈ Ioo 0 r, HasDerivAt (fun s ↦ res s i) 0 s := fun s hs ↦
      hasDerivAt_pi.mp (hres_deriv s hs) i
    obtain ⟨c, _, hc⟩ :=
      exists_hasDerivAt_eq_slope (fun s ↦ res s i) (fun _ ↦ (0 : ℝ)) hr_pos hcont_i hderiv_i
    have hdiff0 : res r i - res 0 i = 0 := by
      have h0 := congrArg (· * (r - 0)) hc.symm
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hr_pos.ne'), zero_mul] at h0
      exact h0
    have h0i : res 0 i = 0 := congrFun ((isSteadyState_iff f _ _).mp hss0) i
    change res r i = 0
    linarith

/-- **Objective derivative along unretracted optimizer trajectories**: along any differentiable
trajectory solving `unretractedOptimizerField J f`, `d/dr J(θ(r), x_s(r)) = -‖totalGrad‖₂² ≤ 0`.
-/
theorem hasDerivAt_objective_unretractedOptimizerField
    {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ} {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {p : ℝ → (UIdx → ℝ) × (XIdx → ℝ)} {r : ℝ}
    (hp_deriv : HasDerivAt p (unretractedOptimizerField J f (p r)) r)
    (hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (p r)) :
    HasDerivAt (fun s ↦ J (p s).1 (p s).2)
      (-∑ i : UIdx, (totalGrad J f (p r).1 (p r).2 i) ^ 2) r := by
  have hJ_swap :
      DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ J θ' x') ((p r).2, (p r).1) :=
    differentiableAt_uncurry_swap hJ_diff
  have hcomp := hJ_swap.hasFDerivAt.comp_hasDerivAt r (HasDerivAt.prodMk hp_deriv.snd hp_deriv.fst)
  refine hcomp.congr_deriv ?_
  change fderiv ℝ (Function.uncurry fun x' θ' ↦ J θ' x') ((p r).2, (p r).1)
      ((unretractedOptimizerField J f (p r)).2, (unretractedOptimizerField J f (p r)).1) = _
  rw [AdjointSensitivity.fderiv_uncurry_scalar hJ_swap, unretractedOptimizerField_def]
  dsimp only
  rw [← gradX_def, ← gradTheta_def, dotProduct_neg, dotProduct_neg, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← neg_add, add_comm, ← add_dotProduct, ← totalGrad_def]
  simp only [dotProduct, sq]

/-- **Monotone descent of the objective along unretracted optimizer trajectories**: on `[0, T]`,
`r ↦ J (p r).1 (p r).2` is antitone. -/
theorem antitoneOn_objective_unretractedOptimizerField
    {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ} {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {p : ℝ → (UIdx → ℝ) × (XIdx → ℝ)} {T : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_deriv : ∀ r ∈ Ioo 0 T, HasDerivAt p (unretractedOptimizerField J f (p r)) r)
    (hJ_diff : ∀ r ∈ Icc 0 T, DifferentiableAt ℝ (Function.uncurry J) (p r)) :
    AntitoneOn (fun r ↦ J (p r).1 (p r).2) (Icc 0 T) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  · let obj : ℝ → ℝ := fun r ↦ J (p r).1 (p r).2
    have hcont_ab : ContinuousOn obj (Icc a b) := fun s hs ↦
      (hJ_diff s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩).continuousAt.comp_continuousWithinAt
        ((hp_cont.mono (Icc_subset_Icc ha.1 hb.2)) s hs)
    have hderiv_ab : ∀ s ∈ Ioo a b,
        HasDerivAt obj (-∑ i : UIdx, (totalGrad J f (p s).1 (p s).2 i) ^ 2) s := fun s hs ↦
      hasDerivAt_objective_unretractedOptimizerField
        (hp_deriv s ⟨ha.1.trans_lt hs.1, hs.2.trans_le hb.2⟩)
        (hJ_diff s ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope obj _ hab_lt hcont_ab hderiv_ab
    have hc_nonpos : (obj b - obj a) / (b - a) ≤ 0 := by
      rw [← hc]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsub_nonpos : obj b - obj a ≤ 0 := (div_nonpos_iff.mp hc_nonpos).elim
      (fun h ↦ by linarith) (fun h ↦ h.1)
    linarith

/-- **Lifted branch solution**: lifting a solution `θCurve` of the reduced gradient descent
`dθ/dr = -∇_θ (J(θ, xMap θ))` along a regular steady-state branch `xMap` yields an exact
solution `r ↦ (θCurve r, xMap (θCurve r))` of `unretractedOptimizerField J f`. -/
theorem hasDerivAt_lifted_unretractedOptimizerField
    {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ} {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {θCurve : ℝ → UIdx → ℝ} {r : ℝ}
    (hf_ev : ∀ᶠ θ' in 𝓝 (θCurve r), IsSteadyState f θ' (xMap θ'))
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (θCurve r, xMap (θCurve r)))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (θCurve r, xMap (θCurve r)))
    (hx : DifferentiableAt ℝ xMap (θCurve r))
    (hunit : IsUnit (jacX f (θCurve r) (xMap (θCurve r))))
    (hθ : HasDerivAt θCurve (-AdjointSensitivity.coordGrad (reducedObjective J xMap) (θCurve r))
      r) :
    HasDerivAt (fun s ↦ (θCurve s, xMap (θCurve s)))
      (unretractedOptimizerField J f (θCurve r, xMap (θCurve r))) r := by
  have hgrad := coordGrad_reducedObjective_eq_totalGrad hf_ev hJ hf hx hunit
  have hθ' : HasDerivAt θCurve (-totalGrad J f (θCurve r) (xMap (θCurve r))) r := by
    simpa only [hgrad] using hθ
  have hxs := hasDerivAt_comp_steadyState_manifold hf_ev hf hx hunit hθ'
  rw [Matrix.mulVec_neg] at hxs
  simpa only [unretractedOptimizerField_apply] using hθ'.prodMk hxs

end OptimizerFieldProperties

end Papers.arxiv_1511_01658
