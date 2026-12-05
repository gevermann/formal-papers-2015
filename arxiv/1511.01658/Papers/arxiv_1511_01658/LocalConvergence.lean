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

public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_1511_01658.SpectralStability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Local Exponential Convergence Theorem and Quartic Counterexample

This module completes the formalization of Section 3.2 of Anna Fiedler, Fabian J. Theis, and Jan
Hasenauer (`arXiv:1511.01658v1`, `SimualtionbasedOptiODE.tex`, lines 172–232):

1. **Theorem 3.1**: `local_exponential_convergence`, establishing local exponential stability of
   `(θ*, x_s*)` for `optimizerField J f lam` for all `lam > lamStar` under Assumptions 3.1–3.4 and
   positive-definite reduced Hessian.
2. **Formalization Note 2 witness (Section 3.2, lines 183 and 217)**:
   `quartic_strictlyConvex_not_expStable_witness` showing that `J(θ, x) = θ⁴ + x²`, `f(θ, x) = -x`
   has a strictly convex reduced objective on `ℝ` yet zero reduced Hessian and algebraic
   `O(t^{-1/2})` decay rather than exponential decay.

## Main declarations

- `Papers.arxiv_1511_01658.local_exponential_convergence`.
- `Papers.arxiv_1511_01658.quartic_strictlyConvex_not_expStable_witness`.

## Source correspondence

Anchored to `SimualtionbasedOptiODE.tex` (`arXiv:1511.01658v1`), Section 3.2 (Theorem 3.1 and
Assumption 3.3; lines 172–232).

## Formalization notes

- **Note 2 (Section 3.2, Assumption 3.3 and Theorem 3.1, lines 183 and 217)**: formalized in
  `quartic_strictlyConvex_not_expStable_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1511_01658

open Filter Matrix Metric Topology
open scoped Matrix

/-! ### 3. Theorem 3.1 and Formalization Note 2 Witness -/

section Theorem31AndErratum2

private lemma hasFDerivAt_clm_apply_of_zero {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : E → (F →L[ℝ] G)} {g : E → F} {Dg : E →L[ℝ] F} {x₀ : E}
    (hS : ContinuousAt S x₀) (hg0 : g x₀ = 0) (hg : HasFDerivAt g Dg x₀) :
    HasFDerivAt (fun x ↦ S x (g x)) ((S x₀).comp Dg) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let M_g : ℝ := ‖Dg‖ + 1
  have hMg : 0 < M_g := by positivity
  let M_S : ℝ := ‖S x₀‖ + 1
  have hMS : 0 < M_S := by positivity
  have hg_ev : ∀ᶠ h in 𝓝 (0 : E), ‖g (x₀ + h)‖ ≤ M_g * ‖h‖ := by
    have h1 :=
      (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg)) zero_lt_one
    refine h1.mono fun h hh ↦ ?_
    rw [hg0, sub_zero, one_mul] at hh
    calc ‖g (x₀ + h)‖
        ≤ ‖g (x₀ + h) - Dg h‖ + ‖Dg h‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖h‖ + ‖Dg‖ * ‖h‖ := add_le_add hh (Dg.le_opNorm h)
      _ = M_g * ‖h‖ := by dsimp [M_g]; ring
  have hS_ev : ∀ᶠ h in 𝓝 (0 : E), ‖S (x₀ + h) - S x₀‖ ≤ ε / (2 * M_g) := by
    have hcont : ContinuousAt (fun h : E ↦ S (x₀ + h)) 0 := by
      have hS0 : ContinuousAt S (x₀ + 0) := by simpa [add_zero] using hS
      exact hS0.comp (continuous_const.add continuous_id).continuousAt
    exact (Metric.tendsto_nhds.mp hcont (ε / (2 * M_g)) (by positivity)).mono fun h hh ↦ by
      simpa [dist_eq_norm] using hh.le
  have hg_rem : ∀ᶠ h in 𝓝 (0 : E), ‖g (x₀ + h) - Dg h‖ ≤ (ε / (2 * M_S)) * ‖h‖ := by
    simpa [hg0] using (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg))
      (show 0 < ε / (2 * M_S) by positivity)
  filter_upwards [hg_ev, hS_ev, hg_rem] with h h1 h2 h3
  have hdecomp : S (x₀ + h) (g (x₀ + h)) - ((S x₀).comp Dg) h =
      (S (x₀ + h) - S x₀) (g (x₀ + h)) + S x₀ (g (x₀ + h) - Dg h) := by
    simp [sub_apply]
  rw [hg0, map_zero, sub_zero, hdecomp]
  calc ‖(S (x₀ + h) - S x₀) (g (x₀ + h)) + S x₀ (g (x₀ + h) - Dg h)‖
      ≤ ‖(S (x₀ + h) - S x₀) (g (x₀ + h))‖ + ‖S x₀ (g (x₀ + h) - Dg h)‖ := norm_add_le _ _
    _ ≤ ‖S (x₀ + h) - S x₀‖ * ‖g (x₀ + h)‖ + ‖S x₀‖ * ‖g (x₀ + h) - Dg h‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (ε / (2 * M_g)) * (M_g * ‖h‖) + M_S * ((ε / (2 * M_S)) * ‖h‖) := by
        gcongr
        dsimp [M_S]; linarith
    _ = ε * ‖h‖ := by
        have hMg_ne : M_g ≠ 0 := hMg.ne'
        have hMS_ne : M_S ≠ 0 := hMS.ne'
        field_simp [hMg_ne, hMS_ne]
        ring

private lemma contDiffAt_partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) (v : E) :
    ContDiffAt ℝ 1 (fun x ↦ fderiv ℝ φ x v) x₀ := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ φ) x₀ :=
    hφ.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp x₀ hdf

private lemma contDiffAt_partialX_scalar {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {p₀ : E₁ × E₂}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) p₀) (v : E₂) :
    ContDiffAt ℝ 1 (fun p : E₁ × E₂ ↦ fderiv ℝ (fun x' ↦ φ p.1 x') p.2 v) p₀ := by
  have hpd := contDiffAt_partialDeriv hφ (0, v)
  have hev : ∀ᶠ p : E₁ × E₂ in 𝓝 p₀,
      fderiv ℝ (fun x' ↦ φ p.1 x') p.2 v = fderiv ℝ (Function.uncurry φ) p (0, v) := by
    have hdiff_ev : ∀ᶠ p : E₁ × E₂ in 𝓝 p₀, DifferentiableAt ℝ (Function.uncurry φ) p :=
      (hφ.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt two_ne_zero
    refine hdiff_ev.mono fun p hp ↦ ?_
    have hp' : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) p) (p.1, p.2) :=
      hp.hasFDerivAt
    have hcomp : HasFDerivAt (fun x' : E₂ ↦ φ p.1 x')
        ((fderiv ℝ (Function.uncurry φ) p).comp (.inr ℝ E₁ E₂)) p.2 :=
      hp'.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    exact congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L v) hcomp.fderiv
  exact hpd.congr_of_eventuallyEq hev

private lemma contDiffAt_partialU_scalar {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {p₀ : E₁ × E₂}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) p₀) (u : E₁) :
    ContDiffAt ℝ 1 (fun p : E₁ × E₂ ↦ fderiv ℝ (fun θ' ↦ φ θ' p.2) p.1 u) p₀ := by
  have hpd := contDiffAt_partialDeriv hφ (u, 0)
  have hev : ∀ᶠ p : E₁ × E₂ in 𝓝 p₀,
      fderiv ℝ (fun θ' ↦ φ θ' p.2) p.1 u = fderiv ℝ (Function.uncurry φ) p (u, 0) := by
    have hdiff_ev : ∀ᶠ p : E₁ × E₂ in 𝓝 p₀, DifferentiableAt ℝ (Function.uncurry φ) p :=
      (hφ.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt two_ne_zero
    refine hdiff_ev.mono fun p hp ↦ ?_
    have hp' : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) p) (p.1, p.2) :=
      hp.hasFDerivAt
    have hcomp : HasFDerivAt (fun θ' : E₁ ↦ Function.uncurry φ (θ', p.2))
        ((fderiv ℝ (Function.uncurry φ) p).comp (.inl ℝ E₁ E₂)) p.1 := by
      refine (HasFDerivAt.comp p.1 hp'
        ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))).congr_fderiv ?_
      ext v
      simp
    exact congrArg (fun L : E₁ →L[ℝ] ℝ ↦ L u) hcomp.fderiv
  exact hpd.congr_of_eventuallyEq hev

private lemma continuousAt_finset_sum {E G : Type*} [TopologicalSpace E] [AddCommMonoid G]
    [TopologicalSpace G] [ContinuousAdd G] {ι : Type*} (s : Finset ι) {f : ι → E → G} {x₀ : E}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x₀ : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 1 (f i) x₀) :
    ContDiffAt ℝ 1 (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x₀ : E}
    (hM : ∀ i j, ContDiffAt ℝ 1 (fun x ↦ M x i j) x₀) :
    ContDiffAt ℝ 1 (fun x ↦ (M x).det) x₀ := by
  simp only [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ ↦ ContDiffAt.const_smul (Equiv.Perm.sign σ) ?_
  have hprod : ContDiffAt ℝ 1 (fun x ↦ ∏ i : ι, M x (σ i) i) x₀ :=
    contDiffAt_finset_prod Finset.univ fun i _ ↦ hM (σ i) i
  exact hprod

private lemma contDiffAt_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x₀ : E}
    (hM : ∀ i j, ContDiffAt ℝ 1 (fun x ↦ M x i j) x₀) (hunit : IsUnit (M x₀))
    (i j : ι) :
    ContDiffAt ℝ 1 (fun x ↦ (M x)⁻¹ i j) x₀ := by
  have hdet_cd : ContDiffAt ℝ 1 (fun x ↦ (M x).det) x₀ := contDiffAt_matrix_det hM
  have hdet0 : (M x₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (M x₀)).mp hunit).ne_zero
  have hadj_cd : ContDiffAt ℝ 1 (fun x ↦ (M x).adjugate i j) x₀ := by
    simp only [Matrix.adjugate_apply]
    refine contDiffAt_matrix_det fun r s ↦ ?_
    by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hr]
      exact hM r s
  have hformula : ∀ x : E, (M x)⁻¹ i j = (Ring.inverse (M x).det) * (M x).adjugate i j := fun x ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  have hev : (fun x ↦ (M x)⁻¹ i j) =ᶠ[𝓝 x₀] (fun x ↦ ((M x).det)⁻¹ * (M x).adjugate i j) := by
    have hne_ev : ∀ᶠ x in 𝓝 x₀, (M x).det ≠ 0 :=
      (hdet_cd.continuousAt).eventually_ne hdet0
    exact hne_ev.mono fun x hx ↦ by dsimp only; rw [hformula, Ring.inverse_eq_inv]
  exact ((hdet_cd.inv hdet0).mul hadj_cd).congr_of_eventuallyEq hev

private noncomputable def prodSumEquiv (UIdx XIdx : Type*) :
    ((UIdx → ℝ) × (XIdx → ℝ)) ≃L[ℝ] (UIdx ⊕ XIdx → ℝ) :=
  { toFun := fun p ↦ Sum.elim p.1 p.2
    invFun := fun v ↦ (fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j))
    left_inv := fun ⟨u, x⟩ ↦ by ext i <;> rfl
    right_inv := fun v ↦ by ext k; rcases k with i | j <;> rfl
    map_add' := fun p q ↦ by ext k; rcases k with i | j <;> rfl
    map_smul' := fun r p ↦ by ext k; rcases k with i | j <;> rfl
    continuous_toFun := by
      refine continuous_pi fun k ↦ ?_
      rcases k with i | j
      · exact (continuous_apply i).comp continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    continuous_invFun := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_pi fun i ↦ continuous_apply (Sum.inl i)
      · exact continuous_pi fun j ↦ continuous_apply (Sum.inr j) }

/-- **Theorem 3.1**: let `(θStar, xsStar)` be a regular
local minimum satisfying Assumptions 3.1–3.4 (`HasLocalSteadyStateManifold`,
`IsUniformlyLocallyExpStable`, `HasPosDefReducedHessian`, `HasBoundedSecondDerivatives`). Then
there exists `lamStar ≥ 0` such that for all `lam > lamStar`, `(θStar, xsStar)` is a locally
exponentially stable steady state of `optimizerField J f lam`. -/
theorem local_exponential_convergence
    {UIdx XIdx : Type*} [Fintype UIdx] [Fintype XIdx] [DecidableEq UIdx] [DecidableEq XIdx]
    {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ}
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)}
    {θStar : UIdx → ℝ} {xsStar : XIdx → ℝ} {c ζ : ℝ}
    (hA1 : HasLocalSteadyStateManifold f θStar xsStar xMap c)
    (hA2 : IsUniformlyLocallyExpStable f θStar xMap c)
    (hA3_grad : AdjointSensitivity.coordGrad (reducedObjective J xMap) θStar = 0)
    (hA3_pos : HasPosDefReducedHessian J xMap θStar)
    (hA4 : HasBoundedSecondDerivatives J f xMap θStar c ζ) :
    ∃ lamStar ≥ (0 : ℝ), ∀ lam > lamStar, ∀ r > (0 : ℝ),
      ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ p : ℝ → (UIdx → ℝ) × (XIdx → ℝ),
          ContinuousOn p (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p (optimizerField J f lam (p t)) (Set.Ici 0) t) →
          ‖p 0 - (θStar, xsStar)‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖p t - (θStar, xsStar)‖ < r ∧
            ‖p t - (θStar, xsStar)‖ ≤ K * Real.exp (-α * t) * ‖p 0 - (θStar, xsStar)‖ := by
  obtain ⟨hc, hx0, hss_branch, _, _, _⟩ := hA1
  obtain ⟨_, hζ, hJ_cd, hf_cd, hxMap_cd⟩ := hA4
  have hmem_nhds : closedBall θStar c ×ˢ closedBall (xMap θStar) ζ ∈ 𝓝 (θStar, xsStar) := by
    rw [← hx0, nhds_prod_eq]
    exact Filter.prod_mem_prod (closedBall_mem_nhds θStar hc) (closedBall_mem_nhds (xMap θStar) hζ)
  have hf_c2 : ContDiffAt ℝ 2 (Function.uncurry f) (θStar, xsStar) := hf_cd.contDiffAt hmem_nhds
  have hJ_c2 : ContDiffAt ℝ 2 (Function.uncurry J) (θStar, xsStar) := hJ_cd.contDiffAt hmem_nhds
  have hxMap_c2 : ContDiffAt ℝ 2 xMap θStar := hxMap_cd.contDiffAt (closedBall_mem_nhds θStar hc)
  have hss : IsSteadyState f θStar xsStar := by
    rw [← hx0]; exact hss_branch θStar (by simp [hc.le])
  have hf_theta_diff : DifferentiableAt ℝ (f θStar) xsStar :=
    (hf_c2.differentiableAt two_ne_zero).comp xsStar
      ((differentiableAt_const θStar).prodMk differentiableAt_id)
  have hJx_hur : (jacX f θStar xsStar).IsHurwitzStable :=
    isHurwitzStable_jacX_of_isUniformlyLocallyExpStable hc hx0 hss hA2 hf_theta_diff
  have hJx_unit : IsUnit (jacX f θStar xsStar) := isUnit_of_isHurwitzStable hJx_hur
  have hf_ev : ∀ᶠ θ' in 𝓝 θStar, IsSteadyState f θ' (xMap θ') :=
    Filter.Eventually.mono (closedBall_mem_nhds θStar hc) fun θ' hθ' ↦
      hss_branch θ' (by simpa [dist_eq_norm] using hθ')
  have htotal_zero : totalGrad J f θStar xsStar = 0 := by
    have h1 := coordGrad_reducedObjective_eq_totalGrad
      (by simpa [hx0] using hf_ev)
      (by simpa [hx0] using hJ_c2.differentiableAt two_ne_zero)
      (by simpa [hx0] using hf_c2.differentiableAt two_ne_zero)
      (hxMap_c2.differentiableAt two_ne_zero)
      (by simpa [hx0] using hJx_unit)
    rw [hx0] at h1
    rw [← h1, hA3_grad]
  -- $C^1$ regularity of `jacX f`, `jacTheta f`, `gradX J`, `gradTheta J`,
  -- `sensitivity f`, and `totalGrad J f`
  have hf_i : ∀ i : XIdx, ContDiffAt ℝ 2 (Function.uncurry fun θ x ↦ f θ x i) (θStar, xsStar) := by
    intro i
    have hproj : ContDiffAt ℝ 2 (fun v : XIdx → ℝ ↦ v i) (Function.uncurry f (θStar, xsStar)) :=
      (contDiff_apply ℝ (fun _ : XIdx ↦ ℝ) i).contDiffAt
    exact hproj.comp (θStar, xsStar) hf_c2
  have hjacX_cd : ∀ i j, ContDiffAt ℝ 1 (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ jacX f p.1 p.2 i j)
      (θStar, xsStar) := fun i j ↦
    contDiffAt_partialX_scalar (hf_i i) (Pi.single j 1)
  have hjacTheta_cd : ∀ i j,
      ContDiffAt ℝ 1 (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ jacTheta f p.1 p.2 i j)
        (θStar, xsStar) := fun i j ↦
    contDiffAt_partialU_scalar (hf_i i) (Pi.single j 1)
  have hgradX_cd : ∀ i,
      ContDiffAt ℝ 1 (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ gradX J p.1 p.2 i) (θStar, xsStar) :=
    fun i ↦ contDiffAt_partialX_scalar hJ_c2 (Pi.single i 1)
  have hgradTheta_cd : ∀ j,
      ContDiffAt ℝ 1 (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ gradTheta J p.1 p.2 j) (θStar, xsStar) :=
    fun j ↦ contDiffAt_partialU_scalar hJ_c2 (Pi.single j 1)
  have hjacX_inv_cd : ∀ i j,
      ContDiffAt ℝ 1 (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ (jacX f p.1 p.2)⁻¹ i j)
        (θStar, xsStar) :=
    contDiffAt_matrix_inv hjacX_cd hJx_unit
  have hsens_cd : ∀ i j,
      ContDiffAt ℝ 1 (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ sensitivity f p.1 p.2 i j)
        (θStar, xsStar) := fun i j ↦ by
    simp only [sensitivity_def, Matrix.mul_apply, Matrix.neg_apply]
    refine ContDiffAt.sum fun k _ ↦ ?_
    exact (hjacX_inv_cd i k).neg.mul (hjacTheta_cd k j)
  have htotal_cd : ContDiffAt ℝ 1 (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
      (θStar, xsStar) := by
    rw [contDiffAt_pi]
    intro j
    simp only [totalGrad_def, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact (hgradTheta_cd j).add (ContDiffAt.sum fun i _ ↦ (hsens_cd i j).mul (hgradX_cd i))
  have htotal_diff : DifferentiableAt ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
      (θStar, xsStar) := htotal_cd.differentiableAt one_ne_zero
  let Aθθ : Matrix UIdx UIdx ℝ := jacTheta (fun θ x ↦ totalGrad J f θ x) θStar xsStar
  let Aθx : Matrix UIdx XIdx ℝ := jacX (fun θ x ↦ totalGrad J f θ x) θStar xsStar
  let SStar : Matrix XIdx UIdx ℝ := sensitivity f θStar xsStar
  let Jx : Matrix XIdx XIdx ℝ := jacX f θStar xsStar
  let Jθ : Matrix XIdx UIdx ℝ := jacTheta f θStar xsStar
  have hpair_diff : DifferentiableAt ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ (q.2, q.1))
      (xsStar, θStar) := differentiableAt_snd.prodMk differentiableAt_fst
  have htotal_fderiv : ∀ dθ dx,
      fderiv ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2) (θStar, xsStar) (dθ, dx) =
        Aθθ *ᵥ dθ + Aθx *ᵥ dx := by
    intro dθ dx
    have hswap : DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ totalGrad J f θ' x')
        (xsStar, θStar) :=
      DifferentiableAt.comp (xsStar, θStar)
        (g := fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
        (f := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ (q.2, q.1))
        htotal_diff hpair_diff
    have heq : fderiv ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
        (θStar, xsStar) (dθ, dx) =
        fderiv ℝ (Function.uncurry fun x' θ' ↦ totalGrad J f θ' x') (xsStar, θStar) (dx, dθ) := by
      have hcomp : HasFDerivAt (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
          ((fderiv ℝ (Function.uncurry fun x' θ' ↦ totalGrad J f θ' x') (xsStar, θStar)).comp
            ((ContinuousLinearMap.snd ℝ (UIdx → ℝ) (XIdx → ℝ)).prod
              (ContinuousLinearMap.fst ℝ (UIdx → ℝ) (XIdx → ℝ)))) (θStar, xsStar) :=
        HasFDerivAt.comp (θStar, xsStar)
          (g := Function.uncurry fun x' θ' ↦ totalGrad J f θ' x')
          (f := fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ (p.2, p.1))
          hswap.hasFDerivAt (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
      rw [hcomp.fderiv]
      rfl
    rw [heq, AdjointSensitivity.fderiv_uncurry_vec hswap, ← jacX_def, ← jacTheta_def, add_comm]
  -- Relate `Aθθ + Aθx * SStar` to `reducedHessian J xMap θStar`
  have hH_rel : Aθθ + Aθx * SStar = reducedHessian J xMap θStar := by
    have hS_xMap : AdjointSensitivity.coordJacobian xMap θStar = SStar := by
      rw [show SStar = sensitivity f θStar xsStar from rfl, ← hx0,
        sensitivity_eq_sensitivityMatrix]
      have hf_swap : DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ f θ' x')
          (xMap θStar, θStar) := by
        rw [hx0]
        exact DifferentiableAt.comp (xsStar, θStar)
          (g := Function.uncurry f)
          (f := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ (q.2, q.1))
          (hf_c2.differentiableAt two_ne_zero) hpair_diff
      have hunit_xMap :
          IsUnit (AdjointSensitivity.partialJacX (fun x' θ' ↦ f θ' x') (xMap θStar) θStar) := by
        simpa [hx0, jacX_def] using hJx_unit
      exact AdjointSensitivity.coordJacobian_eq_sensitivityMatrix hf_ev hf_swap
        (hxMap_c2.differentiableAt two_ne_zero) hunit_xMap
    have hcomp_diff : DifferentiableAt ℝ (fun θ ↦ totalGrad J f θ (xMap θ)) θStar := by
      have htot0 : DifferentiableAt ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
          (θStar, xMap θStar) := by simpa [hx0] using htotal_diff
      exact htot0.comp θStar (differentiableAt_id.prodMk (hxMap_c2.differentiableAt two_ne_zero))
    have hcomp_fderiv : ∀ j : UIdx,
        fderiv ℝ (fun θ ↦ totalGrad J f θ (xMap θ)) θStar (Pi.single j 1) =
          (Aθθ + Aθx * SStar) *ᵥ Pi.single j 1 := by
      intro j
      have htot0 : HasFDerivAt (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
          (fderiv ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2) (θStar, xsStar))
          (θStar, xMap θStar) := by simpa [hx0] using htotal_diff.hasFDerivAt
      have h1 : HasFDerivAt (fun θ ↦ totalGrad J f θ (xMap θ))
          ((fderiv ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
            (θStar, xsStar)).comp
            ((ContinuousLinearMap.id ℝ (UIdx → ℝ)).prod (fderiv ℝ xMap θStar))) θStar :=
        HasFDerivAt.comp θStar
          (g := fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
          (f := fun θ : UIdx → ℝ ↦ (θ, xMap θ))
          htot0
          ((hasFDerivAt_id (𝕜 := ℝ) θStar).prodMk
            (hxMap_c2.differentiableAt two_ne_zero).hasFDerivAt)
      rw [h1.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, htotal_fderiv,
        ← AdjointSensitivity.coordJacobian_mulVec (hxMap_c2.differentiableAt two_ne_zero),
        hS_xMap, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    have hev_grad : (fun θ ↦ totalGrad J f θ (xMap θ)) =ᶠ[𝓝 θStar]
        AdjointSensitivity.coordGrad (reducedObjective J xMap) := by
      have hpair_cont : ContinuousAt (fun θ' : UIdx → ℝ ↦ (θ', xMap θ')) θStar :=
        continuousAt_id.prodMk hxMap_c2.continuousAt
      have hJ_ev : ∀ᶠ θ' in 𝓝 θStar, DifferentiableAt ℝ (Function.uncurry J) (θ', xMap θ') := by
        have h1 := hpair_cont.eventually
          (by simpa [hx0] using ContDiffAt.eventually hJ_c2 (by simp))
        exact h1.mono fun θ' hθ' ↦ hθ'.differentiableAt two_ne_zero
      have hf_diff_ev : ∀ᶠ θ' in 𝓝 θStar,
          DifferentiableAt ℝ (Function.uncurry f) (θ', xMap θ') := by
        have h1 := hpair_cont.eventually
          (by simpa [hx0] using ContDiffAt.eventually hf_c2 (by simp))
        exact h1.mono fun θ' hθ' ↦ hθ'.differentiableAt two_ne_zero
      have hx_diff_ev : ∀ᶠ θ' in 𝓝 θStar, DifferentiableAt ℝ xMap θ' :=
        (ContDiffAt.eventually hxMap_c2 (by simp)).mono fun θ' hθ' ↦
          hθ'.differentiableAt two_ne_zero
      have hunit_ev : ∀ᶠ θ' in 𝓝 θStar, IsUnit (jacX f θ' (xMap θ')) := by
        have hdet_cd_p : ContinuousAt (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ (jacX f p.1 p.2).det)
            (θStar, xMap θStar) := by
          simpa [hx0] using (contDiffAt_matrix_det hjacX_cd).continuousAt
        have hcont : ContinuousAt (fun θ' ↦ (jacX f θ' (xMap θ')).det) θStar :=
          ContinuousAt.comp (g := fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ (jacX f p.1 p.2).det)
            (f := fun θ' : UIdx → ℝ ↦ (θ', xMap θ')) hdet_cd_p hpair_cont
        have hdet0 : (jacX f θStar (xMap θStar)).det ≠ 0 :=
          ((Matrix.isUnit_iff_isUnit_det _).mp (by simpa [hx0] using hJx_unit)).ne_zero
        exact (hcont.eventually_ne hdet0).mono fun θ' hθ' ↦
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hθ')
      filter_upwards [hf_ev.eventually_nhds, hJ_ev, hf_diff_ev, hx_diff_ev, hunit_ev] with
        θ' h1 h2 h3 h4 h5
      exact (coordGrad_reducedObjective_eq_totalGrad h1 h2 h3 h4 h5).symm
    ext i j
    have hred_diff : DifferentiableAt ℝ (AdjointSensitivity.coordGrad (reducedObjective J xMap))
        θStar := hcomp_diff.congr_of_eventuallyEq hev_grad.symm
    rw [reducedHessian_def, AdjointSensitivity.coordJacobian_apply_eq_fderiv hred_diff,
      ← Filter.EventuallyEq.fderiv_eq hev_grad, hcomp_fderiv j]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨0, le_rfl, fun lam hlam r hr ↦ ?_⟩
  have hM_hur := isHurwitzStable_linearizedOptimizerField
    (jacX_mul_sensitivity_add_jacTheta hJx_unit) hH_rel hA3_pos hJx_hur hlam
  -- Compute Fréchet derivative of `optimizerField J f lam` at `(θStar, xsStar)`
  let S_clm : ((UIdx → ℝ) × (XIdx → ℝ)) → ((UIdx → ℝ) →L[ℝ] (XIdx → ℝ)) := fun p ↦
    LinearMap.toContinuousLinearMap (sensitivity f p.1 p.2).mulVecLin
  have hS_eq : S_clm = fun p ↦
      ∑ i : XIdx, ∑ j : UIdx, (sensitivity f p.1 p.2 i j) •
        ((ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : UIdx ↦ ℝ) j)) := by
    ext p dθ i
    simp [S_clm, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]
  have hS_cont : ContinuousAt S_clm (θStar, xsStar) := by
    rw [hS_eq]
    refine continuousAt_finset_sum Finset.univ fun i _ ↦ ?_
    refine continuousAt_finset_sum Finset.univ fun j _ ↦ ?_
    exact (hsens_cd i j).continuousAt.smul continuousAt_const
  have hSg_fderiv : HasFDerivAt (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦
      sensitivity f p.1 p.2 *ᵥ totalGrad J f p.1 p.2)
      ((S_clm (θStar, xsStar)).comp
        (fderiv ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2) (θStar, xsStar)))
      (θStar, xsStar) :=
    hasFDerivAt_clm_apply_of_zero (S := S_clm)
      (g := fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
      (Dg := fderiv ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2) (θStar, xsStar))
      hS_cont htotal_zero htotal_diff.hasFDerivAt
  have hf_fderiv_prod : ∀ dθ dx,
      fderiv ℝ (Function.uncurry f) (θStar, xsStar) (dθ, dx) = Jθ *ᵥ dθ + Jx *ᵥ dx := by
    intro dθ dx
    have hswap : DifferentiableAt ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xsStar, θStar) :=
      DifferentiableAt.comp (xsStar, θStar)
        (g := Function.uncurry f)
        (f := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ (q.2, q.1))
        (hf_c2.differentiableAt two_ne_zero) hpair_diff
    have heq : fderiv ℝ (Function.uncurry f) (θStar, xsStar) (dθ, dx) =
        fderiv ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xsStar, θStar) (dx, dθ) := by
      have hcomp : HasFDerivAt (Function.uncurry f)
          ((fderiv ℝ (Function.uncurry fun x' θ' ↦ f θ' x') (xsStar, θStar)).comp
            ((ContinuousLinearMap.snd ℝ (UIdx → ℝ) (XIdx → ℝ)).prod
              (ContinuousLinearMap.fst ℝ (UIdx → ℝ) (XIdx → ℝ)))) (θStar, xsStar) :=
        HasFDerivAt.comp (θStar, xsStar)
          (g := Function.uncurry fun x' θ' ↦ f θ' x')
          (f := fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ (p.2, p.1))
          hswap.hasFDerivAt (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
      rw [hcomp.fderiv]
      rfl
    rw [heq, AdjointSensitivity.fderiv_uncurry_vec hswap, ← jacX_def, ← jacTheta_def, add_comm]
  let D_opt : ((UIdx → ℝ) × (XIdx → ℝ)) →L[ℝ] ((UIdx → ℝ) × (XIdx → ℝ)) :=
    (-(fderiv ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2) (θStar, xsStar))).prod
      (-((S_clm (θStar, xsStar)).comp
          (fderiv ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2) (θStar, xsStar))) +
        lam • fderiv ℝ (Function.uncurry f) (θStar, xsStar))
  have hopt_fderiv : HasFDerivAt (optimizerField J f lam) D_opt (θStar, xsStar) := by
    have hunit_ev : ∀ᶠ p : (UIdx → ℝ) × (XIdx → ℝ) in 𝓝 (θStar, xsStar),
        IsUnit (jacX f p.1 p.2) := by
      have hcont := (contDiffAt_matrix_det hjacX_cd).continuousAt
      have hdet0 : (jacX f θStar xsStar).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det (jacX f θStar xsStar)).mp hJx_unit).ne_zero
      exact (hcont.eventually_ne hdet0).mono fun p hp ↦
        (Matrix.isUnit_iff_isUnit_det (jacX f p.1 p.2)).mpr (isUnit_iff_ne_zero.mpr hp)
    have hev_opt : optimizerField J f lam =ᶠ[𝓝 (θStar, xsStar)]
        fun p ↦ (-totalGrad J f p.1 p.2,
          -(sensitivity f p.1 p.2 *ᵥ totalGrad J f p.1 p.2) + lam • f p.1 p.2) :=
      hunit_ev.mono fun p hp ↦ by
        rw [optimizerField_apply, pseudoSensitivity_eq_sensitivity_of_isUnit hp,
          pseudoTotalGrad_eq_totalGrad_of_isUnit hp]
    have hd_smooth : HasFDerivAt
        (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ (-totalGrad J f p.1 p.2,
          -(sensitivity f p.1 p.2 *ᵥ totalGrad J f p.1 p.2) + lam • f p.1 p.2))
        D_opt (θStar, xsStar) :=
      htotal_diff.hasFDerivAt.neg.prodMk
        (hSg_fderiv.neg.add ((hf_c2.differentiableAt two_ne_zero).hasFDerivAt.const_smul lam))
    exact hd_smooth.congr_of_eventuallyEq hev_opt
  let e := prodSumEquiv UIdx XIdx
  let M_lam : Matrix (UIdx ⊕ XIdx) (UIdx ⊕ XIdx) ℝ :=
    Matrix.fromBlocks (-Aθθ) (-Aθx) (-SStar * Aθθ + lam • Jθ) (-SStar * Aθx + lam • Jx)
  have he_symm : ∀ v : UIdx ⊕ XIdx → ℝ,
      (e.symm : (UIdx ⊕ XIdx → ℝ) →L[ℝ] (UIdx → ℝ) × (XIdx → ℝ)) v =
        (fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j)) := fun _ ↦ rfl
  have he_apply : ∀ (p : (UIdx → ℝ) × (XIdx → ℝ)) (k : UIdx ⊕ XIdx),
      (e : ((UIdx → ℝ) × (XIdx → ℝ)) →L[ℝ] (UIdx ⊕ XIdx → ℝ)) p k =
        Sum.elim p.1 p.2 k := fun _ _ ↦ rfl
  have hconj_op : (e : _ →L[ℝ] _).comp (D_opt.comp (e.symm : _ →L[ℝ] _)) =
      LinearMap.toContinuousLinearMap M_lam.mulVecLin := by
    ext v k
    let dθ : UIdx → ℝ := fun i ↦ v (Sum.inl i)
    let dx : XIdx → ℝ := fun j ↦ v (Sum.inr j)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, he_symm, he_apply]
    change Sum.elim (D_opt (dθ, dx)).1 (D_opt (dθ, dx)).2 k = (M_lam *ᵥ v) k
    have hD1 : (D_opt (dθ, dx)).1 = -(Aθθ *ᵥ dθ + Aθx *ᵥ dx) := by
      change -(fderiv ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
        (θStar, xsStar) (dθ, dx)) = _
      rw [htotal_fderiv]
    have hD2 : (D_opt (dθ, dx)).2 =
        -(SStar *ᵥ (Aθθ *ᵥ dθ + Aθx *ᵥ dx)) + lam • (Jθ *ᵥ dθ + Jx *ᵥ dx) := by
      change -(S_clm (θStar, xsStar)
        (fderiv ℝ (fun p : (UIdx → ℝ) × (XIdx → ℝ) ↦ totalGrad J f p.1 p.2)
          (θStar, xsStar) (dθ, dx))) +
        lam • fderiv ℝ (Function.uncurry f) (θStar, xsStar) (dθ, dx) = _
      rw [htotal_fderiv, hf_fderiv_prod]
      rfl
    rw [hD1, hD2]
    rcases k with i | j
    · simp only [Sum.elim_inl, M_lam, Matrix.fromBlocks_mulVec, Matrix.add_mulVec,
        Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Function.comp_def]
      dsimp only [dθ, dx]
      ring
    · simp only [Sum.elim_inr, M_lam, Matrix.fromBlocks_mulVec, Matrix.add_mulVec,
        Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.neg_mul,
        Matrix.mulVec_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_def]
      dsimp only [dθ, dx]
      ring
  have hD_hur : D_opt.IsHurwitzStable := by
    rw [← ContinuousLinearMap.isHurwitzStable_conj_iff e, hconj_op,
      Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff]
    exact hM_hur
  have hopt0 : optimizerField J f lam (θStar, xsStar) = 0 :=
    optimizerField_eq_zero_of_isSteadyState lam hss hJx_unit htotal_zero
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr hopt0 hopt_fderiv hD_hur

/-- **Formalization Note 2 witness (Section 3.2, lines 183 and 217)**: for `J(θ, x) = θ⁴ + x²` and
`f(θ, x) = -x` on `Fin 1`, the reduced objective `J(θ, 0) = θ⁴` is strictly convex on all of `ℝ`
and `(0, 0)` is a constrained global minimum, yet `reducedHessian J (fun _ ↦ 0) 0 = 0` (not
positive definite) and for every `lam : ℝ`, trajectories starting arbitrarily close to `(0, 0)`
decay only algebraically as `O(t^{-1/2})` rather than exponentially. -/
theorem quartic_strictlyConvex_not_expStable_witness :
    let J : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun θ x ↦ (θ 0) ^ 4 + (x 0) ^ 2
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x _ ↦ -x 0
    let xMap : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
    StrictConvexOn ℝ Set.univ (reducedObjective J xMap) ∧
      IsConstrainedGlobalMin J f 0 0 ∧
      ¬ HasPosDefReducedHessian J xMap 0 ∧
      ∀ (lam : ℝ) (δ : ℝ), 0 < δ → ∀ (K : ℝ), 1 ≤ K → ∀ (α : ℝ), 0 < α →
        ¬ (∀ p : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ),
            ContinuousOn p (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt p (optimizerField J f lam (p t)) (Set.Ici 0) t) →
            ‖p 0 - (0, 0)‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖p t - (0, 0)‖ ≤ K * Real.exp (-α * t) * ‖p 0 - (0, 0)‖) := by
  dsimp only
  set J : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun θ x ↦ (θ 0) ^ 4 + (x 0) ^ 2
  set f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x _ ↦ -x 0
  set xMap : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  have hred : reducedObjective J xMap = fun θ : Fin 1 → ℝ ↦ (θ 0) ^ 4 := by
    ext θ; simp [reducedObjective_apply, J, xMap]
  have hsc : StrictConvexOn ℝ Set.univ (reducedObjective J xMap) := by
    rw [hred]
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
    have h0_ne : θ₁ 0 ≠ θ₂ 0 :=
      fun h0 ↦ hne (by ext i; rcases Subsingleton.elim i 0 with rfl; exact h0)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq_pos : 0 < (θ₁ 0 - θ₂ 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h0_ne)
    have hquad : 0 < (θ₁ 0 + θ₂ 0) ^ 2 + (a * θ₁ 0 + b * θ₂ 0) ^ 2 +
        a * (θ₁ 0) ^ 2 + b * (θ₂ 0) ^ 2 := by
      by_cases h1 : θ₁ 0 = 0
      · have h2 : θ₂ 0 ≠ 0 := fun h0 ↦ h0_ne (h1.trans h0.symm)
        have h2sq : 0 < (θ₂ 0) ^ 2 := sq_pos_of_ne_zero h2
        nlinarith [sq_nonneg (θ₁ 0 + θ₂ 0), sq_nonneg (a * θ₁ 0 + b * θ₂ 0)]
      · have h1sq : 0 < (θ₁ 0) ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (θ₂ 0), sq_nonneg (θ₁ 0 + θ₂ 0), sq_nonneg (a * θ₁ 0 + b * θ₂ 0)]
    have hid : a * (θ₁ 0) ^ 4 + b * (θ₂ 0) ^ 4 - (a * θ₁ 0 + b * θ₂ 0) ^ 4 =
        a * b * (θ₁ 0 - θ₂ 0) ^ 2 *
          ((θ₁ 0 + θ₂ 0) ^ 2 + (a * θ₁ 0 + b * θ₂ 0) ^ 2 + a * (θ₁ 0) ^ 2 + b * (θ₂ 0) ^ 2) := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    have hprod_pos : 0 < a * b * (θ₁ 0 - θ₂ 0) ^ 2 *
        ((θ₁ 0 + θ₂ 0) ^ 2 + (a * θ₁ 0 + b * θ₂ 0) ^ 2 + a * (θ₁ 0) ^ 2 + b * (θ₂ 0) ^ 2) :=
      mul_pos (mul_pos (mul_pos ha hb) hsq_pos) hquad
    linarith
  have hmin : IsConstrainedGlobalMin J f 0 0 := by
    refine ⟨by rw [isSteadyState_iff]; ext i; simp [f], fun θ x _ ↦ ?_⟩
    simp only [J, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    positivity
  have hgrad_red : ∀ θ : Fin 1 → ℝ,
      AdjointSensitivity.coordGrad (reducedObjective J xMap) θ = fun _ ↦ 4 * (θ 0) ^ 3 := by
    intro θ
    rw [hred]
    ext j; rcases Subsingleton.elim j 0 with rfl
    rw [AdjointSensitivity.coordGrad_apply]
    have hp0 : HasFDerivAt (fun θ' : Fin 1 → ℝ ↦ θ' 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) θ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
    have hd := hp0.pow 4
    rw [hd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  have hnot_pos : ¬ HasPosDefReducedHessian J xMap 0 := by
    intro hpos
    have hhess0 : reducedHessian J xMap 0 = 0 := by
      ext i j; rcases Subsingleton.elim i 0 with rfl; rcases Subsingleton.elim j 0 with rfl
      rw [reducedHessian_def, AdjointSensitivity.coordJacobian_apply]
      have h0 : (fun θ' : Fin 1 → ℝ ↦ AdjointSensitivity.coordGrad (reducedObjective J xMap) θ' 0) =
          fun θ' ↦ 4 * (θ' 0) ^ 3 := funext fun θ' ↦ congrFun (hgrad_red θ') 0
      rw [h0]
      have hp0 : HasFDerivAt (fun θ' : Fin 1 → ℝ ↦ θ' 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))
          (0 : Fin 1 → ℝ) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
      have hd := (hp0.pow 3).const_mul 4
      rw [hd.fderiv]
      simp
    rw [hasPosDefReducedHessian_iff, hhess0] at hpos
    have hlt := hpos.2 (x := Finsupp.single 0 1) (by simp)
    simp at hlt
  refine ⟨hsc, hmin, hnot_pos, fun lam δ hδ K hK α hα hdec ↦ ?_⟩
  let c : ℝ := δ / 2
  have hc : 0 < c := half_pos hδ
  let q : ℝ → ℝ := fun t ↦ 1 + 8 * c ^ 2 * t
  let p : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun t ↦ (fun _ ↦ c / Real.sqrt (q t), 0)
  have hq_pos : ∀ t ≥ (0 : ℝ), 0 < q t := fun t ht ↦ by dsimp [q]; positivity
  have hopt_val : ∀ θ : Fin 1 → ℝ, optimizerField J f lam (θ, 0) = (fun _ ↦ -4 * (θ 0) ^ 3, 0) := by
    intro θ
    have hJx : jacX f θ 0 = -1 := by
      ext i j; rcases Subsingleton.elim i 0 with rfl; rcases Subsingleton.elim j 0 with rfl
      rw [jacX_apply]
      have hp0 : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ x' 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))
          (0 : Fin 1 → ℝ) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
      have hneg : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ -x' 0)
          (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)))
          (0 : Fin 1 → ℝ) := hp0.neg
      rw [hneg.fderiv]
      simp
    have hJ_unit : IsUnit (jacX f θ 0) := by
      rw [hJx]; exact isUnit_one.neg
    have hJθ : jacTheta f θ 0 = 0 := by
      ext i j; rcases Subsingleton.elim i 0 with rfl; rcases Subsingleton.elim j 0 with rfl
      rw [jacTheta_apply]
      simp [f]
    have hgrad0 : gradX J θ 0 = 0 := by
      ext i; rcases Subsingleton.elim i 0 with rfl
      rw [gradX_apply]
      have hp0 : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ x' 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))
          (0 : Fin 1 → ℝ) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
      have hd : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ (θ 0) ^ 4 + (x' 0) ^ 2)
          (0 + (2 • ((0 : Fin 1 → ℝ) 0) ^ (2 - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))
          (0 : Fin 1 → ℝ) :=
        (hasFDerivAt_const ((θ 0) ^ 4) (0 : Fin 1 → ℝ)).add (hp0.pow 2)
      rw [hd.fderiv]
      simp
    have hgrad_th : gradTheta J θ 0 = fun _ ↦ 4 * (θ 0) ^ 3 := by
      ext j; rcases Subsingleton.elim j 0 with rfl
      rw [gradTheta_apply]
      have hp0 : HasFDerivAt (fun θ' : Fin 1 → ℝ ↦ θ' 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) θ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
      have hd := (hp0.pow 4).add_const ((0 : Fin 1 → ℝ) 0 ^ 2)
      rw [hd.fderiv]
      simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul]
      ring
    have htotal : totalGrad J f θ 0 = fun _ ↦ 4 * (θ 0) ^ 3 := by
      simp only [totalGrad_def, hgrad0, Matrix.mulVec_zero, add_zero, hgrad_th]
    rw [optimizerField_apply, pseudoSensitivity_eq_sensitivity_of_isUnit hJ_unit,
      pseudoTotalGrad_eq_totalGrad_of_isUnit hJ_unit, htotal]
    ext i <;> rcases Subsingleton.elim i 0 with rfl <;> simp [f, sensitivity_def, hJθ]
  have hp_cont : ContinuousOn p (Set.Ici 0) := by
    refine ContinuousOn.prodMk (continuousOn_pi.mpr fun _ ↦ ?_) continuousOn_const
    exact continuousOn_const.div
      (continuous_const.add (continuous_const.mul continuous_id)).sqrt.continuousOn
      (fun t ht ↦ (Real.sqrt_pos.mpr (hq_pos t ht)).ne')
  have hp_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt p (optimizerField J f lam (p t)) (Set.Ici 0) t := by
    intro t ht
    have hqt : 0 < q t := hq_pos t ht
    have hsq_ne : Real.sqrt (q t) ≠ 0 := (Real.sqrt_pos.mpr hqt).ne'
    have hq_d : HasDerivAt q (8 * c ^ 2) t := by
      have hd_add : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + 8 * c ^ 2 * s) (0 + 8 * c ^ 2 * 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (8 * c ^ 2))
      exact hd_add.congr_deriv (by ring)
    have hdiv_d : HasDerivAt (fun s : ℝ ↦ c / Real.sqrt (q s))
        (-4 * (c / Real.sqrt (q t)) ^ 3) t := by
      refine ((hasDerivAt_const t c).div (hq_d.sqrt hqt.ne') hsq_ne).congr_deriv ?_
      have hsq2 : Real.sqrt (q t) ^ 2 = q t := Real.sq_sqrt hqt.le
      have hq_eq : q t = 1 + 8 * c ^ 2 * t := rfl
      have hsq3 : Real.sqrt (q t) ^ 3 = Real.sqrt (q t) * q t := by
        calc Real.sqrt (q t) ^ 3 = Real.sqrt (q t) * Real.sqrt (q t) ^ 2 := by ring
          _ = Real.sqrt (q t) * q t := by rw [hsq2]
      have hcube : -4 * (c / Real.sqrt (q t)) ^ 3 = -4 * c ^ 3 / Real.sqrt (q t) ^ 3 := by ring
      rw [hcube, hsq3]
      field_simp [hsq_ne, hqt.ne']
      rw [hsq2]
      ring
    have hfst : HasDerivAt (fun s ↦ (p s).1) (fun _ ↦ -4 * (c / Real.sqrt (q t)) ^ 3) t := by
      have hspan := ((ContinuousLinearMap.toSpanSingleton ℝ
        (fun _ : Fin 1 ↦ (1 : ℝ))).hasFDerivAt.comp t hdiv_d).hasDerivAt
      convert hspan using 1 <;> ext <;> simp [p]
    simpa [p, hopt_val] using ((hfst.hasFDerivAt.prodMk
      (hasDerivAt_const t (0 : Fin 1 → ℝ)).hasFDerivAt).hasDerivAt).hasDerivWithinAt
      (s := Set.Ici 0)
  have hp0_norm : ‖p 0 - (0, 0)‖ = c := by
    have h0 : p 0 - (0, 0) = (fun _ ↦ c, 0) := by
      ext <;> simp [p, q]
    rw [h0, Prod.norm_def]
    have hn1 : ‖(fun _ : Fin 1 ↦ c)‖ = c := by
      rw [pi_norm_const]
      simp [Real.norm_eq_abs, abs_of_pos hc]
    simp [hn1, hc.le]
  let t : ℝ := max 1 ((K ^ 2 * (1 + 8 * c ^ 2)) / α ^ 2)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 ≤ t := by linarith
  have hbound := hdec p hp_cont hp_deriv (by rw [hp0_norm]; dsimp [c]; linarith) t ht0
  rw [hp0_norm] at hbound
  have hpt_ge : c / Real.sqrt (q t) ≤ ‖p t - (0, 0)‖ := by
    have h1 : ‖(p t).1 0‖ ≤ ‖(p t).1‖ := norm_le_pi_norm (p t).1 0
    have h2 : ‖(p t).1‖ ≤ ‖p t - (0, 0)‖ := by
      simp [Prod.norm_def]
    have heq : ‖(p t).1 0‖ = c / Real.sqrt (q t) := by
      simp [p, Real.norm_eq_abs, abs_of_pos hc, abs_of_pos (Real.sqrt_pos.mpr (hq_pos t ht0))]
    linarith
  have hle_div : 1 / Real.sqrt (1 + 8 * c ^ 2 * t) ≤ K * Real.exp (-α * t) :=
    le_of_mul_le_mul_left
      (by
        have h1 : c * (1 / Real.sqrt (1 + 8 * c ^ 2 * t)) ≤ c * (K * Real.exp (-α * t)) := by
          calc c * (1 / Real.sqrt (1 + 8 * c ^ 2 * t)) = c / Real.sqrt (q t) := by
                dsimp [q]; ring
            _ ≤ ‖p t - (0, 0)‖ := hpt_ge
            _ ≤ K * Real.exp (-α * t) * c := hbound
            _ = c * (K * Real.exp (-α * t)) := by ring
        exact h1) hc
  have hsq_le : 1 / (1 + 8 * c ^ 2 * t) ≤ K ^ 2 * Real.exp (-(2 * α * t)) := by
    have hsq := pow_le_pow_left₀ (by positivity) hle_div 2
    rw [div_pow, one_pow, Real.sq_sqrt (hq_pos t ht0).le, mul_pow, ← Real.exp_nat_mul] at hsq
    simpa only [show (2 : ℕ) * (-α * t) = -(2 * α * t) by push_cast; ring] using hsq
  have hexp_le : Real.exp (2 * α * t) ≤ K ^ 2 * (1 + 8 * c ^ 2 * t) := by
    have h1 := mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos (2 * α * t)).le
    rw [mul_assoc (K ^ 2), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (hq_pos t ht0).le
    rwa [mul_comm (1 / (1 + 8 * c ^ 2 * t)), mul_assoc, one_div,
      inv_mul_cancel₀ (hq_pos t ht0).ne', mul_one] at h2
  have hquad : 1 + (2 * α * t) + (2 * α * t) ^ 2 / 2 ≤ Real.exp (2 * α * t) := by
    have h := Real.sum_le_exp_of_nonneg (x := 2 * α * t) (by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hK2 : K ^ 2 * (1 + 8 * c ^ 2) ≤ α ^ 2 * t := by
    have ht_ge : (K ^ 2 * (1 + 8 * c ^ 2)) / α ^ 2 ≤ t := le_max_right _ _
    rw [div_le_iff₀ (sq_pos_of_pos hα)] at ht_ge; linarith
  have hrhs_le : K ^ 2 * (1 + 8 * c ^ 2 * t) ≤ α ^ 2 * t ^ 2 := by
    calc K ^ 2 * (1 + 8 * c ^ 2 * t)
        ≤ K ^ 2 * ((1 + 8 * c ^ 2) * t) := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg K)
      _ = (K ^ 2 * (1 + 8 * c ^ 2)) * t := by ring
      _ ≤ (α ^ 2 * t) * t := mul_le_mul_of_nonneg_right hK2 ht0
      _ = α ^ 2 * t ^ 2 := by ring
  nlinarith [sq_pos_of_pos (mul_pos hα (lt_of_lt_of_le zero_lt_one ht1))]

end Theorem31AndErratum2

end Papers.arxiv_1511_01658
