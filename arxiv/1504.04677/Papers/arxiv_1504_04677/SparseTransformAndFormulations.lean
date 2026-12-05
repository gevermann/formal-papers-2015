/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_1504_04677.ForwardModel
public import Papers.arxiv_1504_04677.RegularizersAndProx
public import Papers.arxiv_1504_04677.RobustMisfits
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear Reparametrization Transforms, Total Variation, Robust Asymptotics, and FWI Formulations

Formalization of transform-domain proximal equivariance, sparsity and Total Variation regularizers,
robust heavy-tail and outlier asymptotics, and the six concrete FWI problem formulations from
Stephen Becker, Lior Horesh, Aleksandr Aravkin, and Sergiy Zhuk,
*General Optimization Framework for Robust and Regularized 3D Full Waveform Inversion*
(`arXiv:1504.04677v1`), building on `ForwardModel`, `RegularizersAndProx`, and `RobustMisfits`.
All public declarations live in `namespace Papers.arxiv_1504_04677`.

## Main declarations

1. **Linear reparametrization & isometric prox equivariance (*Generalized Formulations* & *Sparse
   Regularization and Constraints*)**:
   * `moreauYosida_comp_linearIsometryEquiv`, `moreauYosidaResolvent_comp_linearIsometryEquiv`,
     `moreauYosidaResolvent_comp_linearIsometryEquiv_symm`, `proximalMap_comp_linearIsometryEquiv`,
     `proximalMap_comp_linearIsometryEquiv_symm`.
   * `orthogonalLinearIsometryEquiv`, `proximalMap_lassoRegularizer_comp_orthogonal`,
     `haarTwoMatrix`, `haarTwoMatrix_mem_orthogonalGroup`, `haarTwoTransform`,
     `proximalMap_lassoRegularizer_comp_haarTwoTransform`,
     `proximalMap_lassoRegularizer_haarTwo_const_denoise`.
   * `hasFDerivAt_sum_misfit_helmholtz_comp`, `differentiableAt_sum_misfit_helmholtz_comp`,
     `hasFDerivAt_classicLSObj_helmholtz_comp`, `fderiv_classicLSObj_helmholtz_comp_apply`.
2. **Sparsity promotion & Total Variation regularizer (*Generalized Formulations*, *Algorithmic
   Framework*, & *Sparse Regularization and Constraints*)**:
   * `abs_signMaxSoftThreshold_antitone`, `lasso_deadzone_eq`, `lasso_deadzone_mono`,
     `lasso_support_antitone`.
   * `analysisL1Regularizer`, `finiteDiffCLM`, `tvRegularizer`, `isProper_tvRegularizer`,
     `convex_epigraph_tvRegularizer`, `lowerSemicontinuous_tvRegularizer`,
     `not_differentiableAt_tvRegularizer`, `existsUnique_mem_moreauYosidaResolvent_tvRegularizer`,
     `existsUnique_pqnSubproblem_minimizer_tvRegularizer`.
3. **Heavy tails, subquadratic growth, & outlier robustness (Figure 1 & *Robust Penalties*)**:
   * `tendsto_gaussianDensity_div_cauchyDensity`, `tendsto_laplaceDensity_div_cauchyDensity`.
   * `huberLoss_lt_lsScalarPenalty_of_le`, `eventually_huberLoss_lt_lsScalarPenalty`,
     `eventually_hybridPenalty_lt_lsScalarPenalty`, `eventually_studentPenalty_lt_lsScalarPenalty`.
   * `isMinOn_sum_lsScalarPenalty_iff_eq_mean`, `tendsto_lsOutlierMinimizer_atTop`,
     `exists_stationary_student_outlier`, `existsUnique_localMin_student_outlier`.
4. **Generalized FWI formulations, Figure 2(a)–(f) cases, & regularization bias (*Results*)**:
   * `euclideanToFunCLM`, `fwiHelmholtzSmoothTerm`, `fwiHelmholtzObj`, `fwiCaseAObj`,
     `fwiCaseBObj`, `fwiCaseEL1BallObj`, `fwiCaseCFObj`, `fwiCaseDObj`.
   * `assumption1_fwiHelmholtzSmoothTerm_all_misfits`, `caseE_pqn_spg_contrast`,
     `fwiHelmholtz_lasso_bias_zero_lt`, `fwiHelmholtz_l1Ball_infeasible_and_nonzero_discrepancy`.

## Source correspondence

* `OptimizationFormulations_ext.tex` (`arXiv:1504.04677v1`):
  * *Generalized Formulations* (lines 90–148, Eq. (3), Lasso, Assumptions 1–2, linear transform
    `C`): isometric prox equivariance, smooth Helmholtz chain rule, Assumption 1 for all misfits.
  * *Algorithmic Framework* (lines 150–166): Total Variation regularizer and PQN subproblem
    well-posedness.
  * Figure 1 (lines 173–258) & *Robust Penalties* (lines 263–273): heavy tails, subquadratic
    bounds, LS mean breakdown, and Student's $t$ outlier critical-point stability.
  * *Sparse Regularization and Constraints* (lines 275–279): orthogonal transform-domain Lasso
    shrinkage and Haar transform.
* `results_ext.tex` (`arXiv:1504.04677v1`, *Results*):
  * Lines 4–13, 59–107 (Figure 2(a)–(f)), and lines 146–209: Cases A–F formulations, Figure 2(c)
    PQN vs SPG contrast, and regularization bias / non-zero data discrepancy.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_1504_04677

/-! ### 1. Linear Reparametrization Transform and Isometric Prox Equivariance -/

section IsometricProx

/-- Pullback of `TauCeti.moreauYosida` along a `LinearIsometryEquiv` equals evaluating at `e y`.
-/
theorem moreauYosida_comp_linearIsometryEquiv {Y M : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] [SeminormedAddCommGroup M] [NormedSpace ℝ M] (e : Y ≃ₗᵢ[ℝ] M)
    (R : M → EReal) (τ : ℝ≥0) (y : Y) :
    TauCeti.moreauYosida (fun z ↦ R (e z)) τ y = TauCeti.moreauYosida R τ (e y) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.le_moreauYosida_iff]; intro w _
    have heq := TauCeti.moreauYosida_le (fun z ↦ R (e z)) τ (edist_ne_top y (e.symm w))
    rwa [← e.isometry.edist_eq y (e.symm w), e.apply_symm_apply] at heq
  · rw [TauCeti.le_moreauYosida_iff]; intro z _
    have heq := TauCeti.moreauYosida_le R τ (edist_ne_top (e y) (e z))
    rwa [e.isometry.edist_eq y z] at heq

/-- Equivariance of `TauCeti.moreauYosidaResolvent` under any linear isometry equivalence
`e : Y ≃ₗᵢ[ℝ] M` and any step parameter `τ : ℝ≥0`. -/
theorem moreauYosidaResolvent_comp_linearIsometryEquiv {Y M : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] [SeminormedAddCommGroup M] [NormedSpace ℝ M] (e : Y ≃ₗᵢ[ℝ] M)
    (R : M → EReal) (τ : ℝ≥0) (y p : Y) :
    p ∈ TauCeti.moreauYosidaResolvent (fun z ↦ R (e z)) τ y ↔
      e p ∈ TauCeti.moreauYosidaResolvent R τ (e y) := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff, TauCeti.mem_moreauYosidaResolvent_iff]
  simp only [edist_ne_top, ne_eq, not_false_eq_true, forall_const, true_and]
  refine ⟨fun h w ↦ ?_, fun h z ↦ ?_⟩
  · have hw := h (e.symm w)
    rwa [e.apply_symm_apply, ← e.isometry.edist_eq y p,
      ← e.isometry.edist_eq y (e.symm w), e.apply_symm_apply] at hw
  · have hz := h (e z)
    rwa [e.isometry.edist_eq y p, e.isometry.edist_eq y z] at hz

/-- Inverse-input form of `moreauYosidaResolvent_comp_linearIsometryEquiv`. -/
theorem moreauYosidaResolvent_comp_linearIsometryEquiv_symm {Y M : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    (e : Y ≃ₗᵢ[ℝ] M) (R : M → EReal) (τ : ℝ≥0) (y : M) (p : Y) :
    p ∈ TauCeti.moreauYosidaResolvent (fun z ↦ R (e z)) τ (e.symm y) ↔
      e p ∈ TauCeti.moreauYosidaResolvent R τ y := by
  simpa only [e.apply_symm_apply] using
    moreauYosidaResolvent_comp_linearIsometryEquiv e R τ (e.symm y) p

/-- **Isometric proximal equivariance (`e y` form)**: for proper, lower semicontinuous,
convex-epigraph `R` on a complete real inner product space `M` and `0 < τ`,
`e (prox_{τ (R ∘ e)} y) = prox_{τ R} (e y)`. -/
theorem proximalMap_comp_linearIsometryEquiv {Y M : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    (e : Y ≃ₗᵢ[ℝ] M) {R : M → EReal} (hR_proper : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : M × ℝ | R p.1 ≤ (p.2 : EReal)}) {τ : ℝ≥0} (hτ : 0 < τ) (y : Y) :
    e (TauCeti.proximalMap (fun z ↦ R (e z)) τ y) = TauCeti.proximalMap R τ (e y) := by
  have hres : TauCeti.moreauYosidaResolvent (fun z ↦ R (e z)) τ y =
      {e.symm (TauCeti.proximalMap R τ (e y))} := by
    ext p
    rw [moreauYosidaResolvent_comp_linearIsometryEquiv,
      TauCeti.moreauYosidaResolvent_eq_singleton_proximalMap hR_proper hR_conv hR_lsc hτ (e y),
      Set.mem_singleton_iff, Set.mem_singleton_iff, e.eq_symm_apply]
  have hmem := TauCeti.proximalMap_mem_of_nonempty (hres ▸ Set.singleton_nonempty _)
  rw [hres, Set.mem_singleton_iff] at hmem
  rw [hmem, e.apply_symm_apply]

/-- **Isometric proximal equivariance (`e.symm` target form)**:
`prox_{τ (R ∘ e)} y = e.symm (prox_{τ R} (e y))`. -/
theorem proximalMap_comp_linearIsometryEquiv_eq_symm {Y M : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    (e : Y ≃ₗᵢ[ℝ] M) {R : M → EReal} (hR_proper : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : M × ℝ | R p.1 ≤ (p.2 : EReal)}) {τ : ℝ≥0} (hτ : 0 < τ) (y : Y) :
    TauCeti.proximalMap (fun z ↦ R (e z)) τ y = e.symm (TauCeti.proximalMap R τ (e y)) := by
  rw [← proximalMap_comp_linearIsometryEquiv e hR_proper hR_lsc hR_conv hτ y, e.symm_apply_apply]

/-- **Isometric proximal equivariance (`e.symm y` input form)**:
`prox_{τ (R ∘ e)} (e.symm y) = e.symm (prox_{τ R} y)`. -/
theorem proximalMap_comp_linearIsometryEquiv_symm {Y M : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    (e : Y ≃ₗᵢ[ℝ] M) {R : M → EReal} (hR_proper : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : M × ℝ | R p.1 ≤ (p.2 : EReal)}) {τ : ℝ≥0} (hτ : 0 < τ) (y : M) :
    TauCeti.proximalMap (fun z ↦ R (e z)) τ (e.symm y) = e.symm (TauCeti.proximalMap R τ y) := by
  simpa only [e.apply_symm_apply] using
    proximalMap_comp_linearIsometryEquiv_eq_symm e hR_proper hR_lsc hR_conv hτ (e.symm y)

end IsometricProx

section OrthogonalTransform

/-- Linear isometry equivalence on `EuclideanSpace ℝ ι` induced by an orthogonal matrix
`U ∈ Matrix.orthogonalGroup ι ℝ`, acting via `y ↦ WithLp.toLp 2 (U *ᵥ y.ofLp)`. -/
@[expose]
def orthogonalLinearIsometryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U ∈ Matrix.orthogonalGroup ι ℝ) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩

/-- Definitional unfolding of `orthogonalLinearIsometryEquiv`. -/
theorem orthogonalLinearIsometryEquiv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U ∈ Matrix.orthogonalGroup ι ℝ) :
    (orthogonalLinearIsometryEquiv U hU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      fun y ↦ WithLp.toLp 2 (U *ᵥ y.ofLp) :=
  funext fun y ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨U, hU⟩ y

/-- Forward application formula for `orthogonalLinearIsometryEquiv`. -/
@[simp, grind =]
theorem orthogonalLinearIsometryEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U ∈ Matrix.orthogonalGroup ι ℝ) (y : EuclideanSpace ℝ ι) :
    orthogonalLinearIsometryEquiv U hU y = WithLp.toLp 2 (U *ᵥ y.ofLp) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨U, hU⟩ y

/-- Inverse application formula for `orthogonalLinearIsometryEquiv`:
`symm y = WithLp.toLp 2 (Uᵀ *ᵥ y.ofLp)`. -/
@[simp, grind =]
theorem orthogonalLinearIsometryEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U ∈ Matrix.orthogonalGroup ι ℝ) (y : EuclideanSpace ℝ ι) :
    (orthogonalLinearIsometryEquiv U hU).symm y = WithLp.toLp 2 (Uᵀ *ᵥ y.ofLp) := by
  rw [LinearIsometryEquiv.symm_apply_eq, orthogonalLinearIsometryEquiv_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff ι ℝ).1 hU, Matrix.one_mulVec,
    WithLp.toLp_ofLp]

/-- **Transform-domain Lasso proximal formula**: for `U ∈ Matrix.orthogonalGroup ι ℝ`, `0 ≤ lam`,
and `0 < τ`, the proximal operator of `z ↦ lassoRegularizer lam (U z)` equals
`Uᵀ (EuclideanSpace.softThreshold (τ * lam) (U y))`. -/
theorem proximalMap_lassoRegularizer_comp_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U ∈ Matrix.orthogonalGroup ι ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {τ : ℝ≥0} (hτ : 0 < τ) (y : EuclideanSpace ℝ ι) :
    TauCeti.proximalMap
        (fun z ↦ lassoRegularizer lam (orthogonalLinearIsometryEquiv U hU z)) τ y =
      (orthogonalLinearIsometryEquiv U hU).symm
        (EuclideanSpace.softThreshold ((τ : ℝ) * lam) (orthogonalLinearIsometryEquiv U hU y)) := by
  rw [proximalMap_comp_linearIsometryEquiv_eq_symm (orthogonalLinearIsometryEquiv U hU)
      (isProper_lassoRegularizer lam) (lowerSemicontinuous_lassoRegularizer lam)
      (convex_epigraph_lassoRegularizer hlam) hτ y,
    proximalMap_lassoRegularizer_eq_softThreshold hlam hτ]

end OrthogonalTransform

section HaarTransform

/-- Normalized `2 × 2` orthogonal Haar transform matrix `(1 / √2) • [[1, 1], [1, -1]]`. -/
@[expose]
def haarTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • Matrix.of fun i j : Fin 2 ↦ if i = 0 then (1 : ℝ) else if j = 0 then 1 else -1

/-- Definitional unfolding of `haarTwoMatrix`. -/
theorem haarTwoMatrix_def :
    haarTwoMatrix = (1 / Real.sqrt 2) •
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (1 : ℝ) else if j = 0 then 1 else -1 := rfl

/-- Entrywise evaluation of `haarTwoMatrix`. -/
@[simp, grind =]
theorem haarTwoMatrix_apply (i j : Fin 2) :
    haarTwoMatrix i j =
      (1 / Real.sqrt 2) * (if i = 0 then (1 : ℝ) else if j = 0 then 1 else -1) := rfl

/-- `haarTwoMatrix` is symmetric. -/
theorem isSymm_haarTwoMatrix : haarTwoMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [haarTwoMatrix_apply]

/-- `haarTwoMatrix` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem haarTwoMatrix_mem_orthogonalGroup :
    haarTwoMatrix ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, haarTwoMatrix_apply, Fin.sum_univ_two] <;>
    nlinarith [hsq]

/-- Concrete `2 × 2` orthogonal Haar transform on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def haarTwoTransform : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  orthogonalLinearIsometryEquiv haarTwoMatrix haarTwoMatrix_mem_orthogonalGroup

/-- Definitional unfolding of `haarTwoTransform`. -/
theorem haarTwoTransform_def :
    haarTwoTransform =
      orthogonalLinearIsometryEquiv haarTwoMatrix haarTwoMatrix_mem_orthogonalGroup := rfl

/-- Because `haarTwoMatrix` is symmetric, `haarTwoTransform.symm` equals `haarTwoTransform`. -/
@[simp, grind =]
theorem haarTwoTransform_symm_eq : haarTwoTransform.symm = haarTwoTransform := by
  ext y i
  rw [haarTwoTransform_def, orthogonalLinearIsometryEquiv_symm_apply,
    orthogonalLinearIsometryEquiv_apply, isSymm_haarTwoMatrix.eq]

/-- Closed-form Haar-domain Lasso proximal operator on `EuclideanSpace ℝ (Fin 2)`. -/
theorem proximalMap_lassoRegularizer_comp_haarTwoTransform {lam : ℝ} (hlam : 0 ≤ lam)
    {τ : ℝ≥0} (hτ : 0 < τ) (y : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.proximalMap (fun z ↦ lassoRegularizer lam (haarTwoTransform z)) τ y =
      haarTwoTransform (EuclideanSpace.softThreshold ((τ : ℝ) * lam) (haarTwoTransform y)) := by
  have h := proximalMap_lassoRegularizer_comp_orthogonal haarTwoMatrix
    haarTwoMatrix_mem_orthogonalGroup hlam hτ y
  change TauCeti.proximalMap (fun z ↦ lassoRegularizer lam (haarTwoTransform z)) τ y =
    haarTwoTransform.symm (EuclideanSpace.softThreshold ((τ : ℝ) * lam) (haarTwoTransform y)) at h
  rwa [haarTwoTransform_symm_eq] at h

/-- **Explicit Haar transform-domain shrinkage witness**: for `y = ![a + b, a - b]`, when the
detail coefficient satisfies `|√2 * b| ≤ τ * lam`, the Haar-Lasso proximal operator annihilates
the detail component and yields a constant denoised vector. -/
theorem proximalMap_lassoRegularizer_haarTwo_const_denoise {lam : ℝ} (hlam : 0 ≤ lam)
    {τ : ℝ≥0} (hτ : 0 < τ) (a b : ℝ) (hb : |Real.sqrt 2 * b| ≤ (τ : ℝ) * lam) :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a + b, a - b]
    let c := (1 / Real.sqrt 2) * Real.softThreshold ((τ : ℝ) * lam) (Real.sqrt 2 * a)
    TauCeti.proximalMap (fun z ↦ lassoRegularizer lam (haarTwoTransform z)) τ y =
      WithLp.toLp 2 ![c, c] := by
  intro y c
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hy0 : (haarTwoTransform y) 0 = Real.sqrt 2 * a := by
    simp only [haarTwoTransform_def, orthogonalLinearIsometryEquiv_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, haarTwoMatrix_apply, y]
    norm_num; field_simp [hsqrt_ne]; rw [Real.sq_sqrt (by norm_num)]; ring
  have hy1 : (haarTwoTransform y) 1 = Real.sqrt 2 * b := by
    simp only [haarTwoTransform_def, orthogonalLinearIsometryEquiv_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, haarTwoMatrix_apply, y]
    norm_num; field_simp [hsqrt_ne]; rw [Real.sq_sqrt (by norm_num)]; ring
  have hs : EuclideanSpace.softThreshold ((τ : ℝ) * lam) (haarTwoTransform y) =
      WithLp.toLp 2 ![Real.softThreshold ((τ : ℝ) * lam) (Real.sqrt 2 * a), 0] := by
    ext i; fin_cases i
    · simp [EuclideanSpace.softThreshold_apply, hy0]
    · simp [EuclideanSpace.softThreshold_apply, hy1, Real.softThreshold_of_abs_le hb]
  rw [proximalMap_lassoRegularizer_comp_haarTwoTransform hlam hτ y, hs]
  ext i; fin_cases i <;>
    simp [haarTwoTransform_def, orthogonalLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, haarTwoMatrix_apply, c]

end HaarTransform

section SmoothChainRule
open scoped Matrix.Norms.Frobenius

/-- Smooth forward chain rule under linear reparametrization `C : Y →L[ℝ] (nu → ℝ)`:
if each misfit slice `ρ ω` is Fréchet differentiable at `forwardDataMap (helmholtzMatrix L (ωs ω))`
and each `helmholtzMatrix L (ωs ω) (C y)` is invertible (`IsUnit`), then the summed composite
misfit is Fréchet differentiable at `y` with explicit chain-rule derivative. -/
theorem hasFDerivAt_sum_misfit_helmholtz_comp {ι Y nu nr ns : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (ρ : ι → Matrix nr ns ℝ → ℝ)
    (dρ : ι → Matrix nr ns ℝ →L[ℝ] ℝ) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (C : Y →L[ℝ] (nu → ℝ)) (y : Y)
    (hρ : ∀ ω ∈ freqs,
      HasFDerivAt (ρ ω) (dρ ω) (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y)))
    (hu : ∀ ω ∈ freqs, IsUnit (helmholtzMatrix L (ωs ω) (C y))) :
    HasFDerivAt
      (fun z : Y ↦ ∑ ω ∈ freqs,
        ρ ω (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C z)))
      (∑ ω ∈ freqs, (dρ ω).comp
        ((mulSandwichCLM (-(S ω * (helmholtzMatrix L (ωs ω) (C y))⁻¹))
          ((helmholtzMatrix L (ωs ω) (C y))⁻¹ * Q ω)).comp
          ((helmholtzDerivCLM (ωs ω)).comp C))) y := by
  refine HasFDerivAt.fun_sum fun ω hω ↦ ?_
  have hfwd := (hasFDerivAt_forwardDataMap (hasFDerivAt_helmholtzMatrix L (ωs ω) (C y))
    (hu ω hω) (S ω) (Q ω)).comp y C.hasFDerivAt
  convert (hρ ω hω).comp y hfwd
  · rfl
  · ext dm; rfl

/-- Differentiability of the composite multi-frequency Helmholtz misfit at `y`. -/
theorem differentiableAt_sum_misfit_helmholtz_comp {ι Y nu nr ns : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype nu] [DecidableEq nu] [Finite nr]
    [Finite ns] (freqs : Finset ι) (ρ : ι → Matrix nr ns ℝ → ℝ)
    (dρ : ι → Matrix nr ns ℝ →L[ℝ] ℝ) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (C : Y →L[ℝ] (nu → ℝ)) (y : Y)
    (hρ : ∀ ω ∈ freqs,
      HasFDerivAt (ρ ω) (dρ ω) (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y)))
    (hu : ∀ ω ∈ freqs, IsUnit (helmholtzMatrix L (ωs ω) (C y))) :
    DifferentiableAt ℝ
      (fun z : Y ↦ ∑ ω ∈ freqs,
        ρ ω (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C z))) y := by
  let _instNr : Fintype nr := Fintype.ofFinite nr
  let _instNs : Fintype ns := Fintype.ofFinite ns
  exact (hasFDerivAt_sum_misfit_helmholtz_comp freqs ρ dρ L ωs S Q C y hρ hu).differentiableAt

/-- Exact Fréchet derivative of
`z ↦ classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D (C z)`. -/
theorem hasFDerivAt_classicLSObj_helmholtz_comp {ι Y nu nr ns : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ)
    (C : Y →L[ℝ] (nu → ℝ)) (y : Y)
    (hu : ∀ ω ∈ freqs, IsUnit (helmholtzMatrix L (ωs ω) (C y))) :
    HasFDerivAt
      (fun z : Y ↦ classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D (C z))
      ((dotProductCLM
        (∑ ω ∈ freqs, adjointStateGrad L (ωs ω) (S ω) (Q ω) (D ω) (C y))).comp C) y :=
  (hasFDerivAt_classicLSObj_helmholtz freqs L ωs S Q D (C y) hu).comp y C.hasFDerivAt

/-- Directional derivative evaluation `(∑ ω ∈ freqs, adjointStateGrad ... (C y)) ⬝ᵥ (C dy)` for
classic least-squares FWI under linear reparametrization `C`. -/
theorem fderiv_classicLSObj_helmholtz_comp_apply {ι Y nu nr ns : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ)
    (C : Y →L[ℝ] (nu → ℝ)) (y dy : Y)
    (hu : ∀ ω ∈ freqs, IsUnit (helmholtzMatrix L (ωs ω) (C y))) :
    fderiv ℝ (fun z : Y ↦ classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D (C z)) y
        dy =
      (∑ ω ∈ freqs, adjointStateGrad L (ωs ω) (S ω) (Q ω) (D ω) (C y)) ⬝ᵥ (C dy) := by
  rw [(hasFDerivAt_classicLSObj_helmholtz_comp freqs L ωs S Q D C y hu).fderiv,
    ContinuousLinearMap.comp_apply, dotProductCLM_apply]

/-- Equivalence between `lsMisfit` and
`frobeniusNormSq`. -/
theorem lsMisfit_eq_frobeniusNormSq {nr ns : Type*} [Fintype nr] [Fintype ns]
    (Dhat D : Matrix nr ns ℝ) : lsMisfit Dhat D = frobeniusNormSq (Dhat - D) := by
  rw [lsMisfit_eq_frobenius_norm_sq, frobeniusNormSq_eq_norm_sq]

/-- Equivalence between summed `lsMisfit` forward residuals and `classicLSObj`. -/
theorem sum_lsMisfit_eq_classicLSObj {ι M nu nr ns : Type*} [Fintype nu] [DecidableEq nu]
    [Fintype nr] [Fintype ns] (freqs : Finset ι) (H : ι → M → Matrix nu nu ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (m : M) :
    (∑ ω ∈ freqs, lsMisfit (forwardDataMap (H ω) (S ω) (Q ω) m) (D ω)) =
      classicLSObj freqs H S Q D m := by
  rw [classicLSObj_def]; exact Finset.sum_congr rfl fun ω _ ↦ lsMisfit_eq_frobeniusNormSq _ _

end SmoothChainRule

/-! ### 2. Sparsity Promotion and Total Variation Regularizer -/

section SparsityAndTV

/-- Shrinkage magnitude antitonicity in `λ`: larger thresholds yield smaller soft-thresholded
magnitudes. -/
theorem abs_signMaxSoftThreshold_antitone {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (x : ℝ) :
    |signMaxSoftThreshold lam₂ x| ≤ |signMaxSoftThreshold lam₁ x| := by
  rw [signMaxSoftThreshold_apply, signMaxSoftThreshold_apply, abs_mul, abs_mul]
  rw [abs_of_nonneg (le_max_left (0 : ℝ) _), abs_of_nonneg (le_max_left (0 : ℝ) _)]
  exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_left hlam |x|)) (abs_nonneg _)

/-- Exact deadzone characterization of `signMaxSoftThreshold lam` for `0 ≤ lam`. -/
theorem lasso_deadzone_eq {ι : Type*} {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ ι) :
    {i : ι | signMaxSoftThreshold lam (y i) = 0} = {i : ι | |y i| ≤ lam} := by
  ext i
  simp only [Set.mem_ofPred_eq, signMaxSoftThreshold_eq_softThreshold hlam,
    Real.softThreshold_eq_zero_iff hlam]

/-- Monotonicity of the Lasso deadzone: larger `λ` drives more coordinates to `0`. -/
theorem lasso_deadzone_mono {ι : Type*} {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam : lam₁ ≤ lam₂) (y : EuclideanSpace ℝ ι) :
    {i : ι | signMaxSoftThreshold lam₁ (y i) = 0} ⊆
      {i : ι | signMaxSoftThreshold lam₂ (y i) = 0} := by
  rw [lasso_deadzone_eq hlam₁ y, lasso_deadzone_eq (hlam₁.trans hlam) y]
  exact fun _ hi ↦ hi.trans hlam

/-- Cardinality monotonicity of the Lasso deadzone on a finite index type. -/
theorem lasso_deadzone_card_mono {ι : Type*} [Fintype ι] {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam : lam₁ ≤ lam₂) (y : EuclideanSpace ℝ ι) :
    (Finset.univ.filter fun i : ι ↦ signMaxSoftThreshold lam₁ (y i) = 0).card ≤
      (Finset.univ.filter fun i : ι ↦ signMaxSoftThreshold lam₂ (y i) = 0).card := by
  classical
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lasso_deadzone_mono hlam₁ hlam y hi.2⟩

/-- Antitonicity of the active Lasso support as `λ` increases. -/
theorem lasso_support_antitone {ι : Type*} {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam : lam₁ ≤ lam₂) (y : EuclideanSpace ℝ ι) :
    {i : ι | signMaxSoftThreshold lam₂ (y i) ≠ 0} ⊆
      {i : ι | signMaxSoftThreshold lam₁ (y i) ≠ 0} :=
  fun _ hi h0 ↦ hi (lasso_deadzone_mono hlam₁ hlam y h0)

/-- General analysis $\ell_1$ regularizer $R_{D, \lambda}(y) = \lambda \sum_k |(D y)_k|$. -/
@[expose]
def analysisL1Regularizer {ι κ : Type*} [Fintype κ] (lam : ℝ)
    (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) : EReal :=
  ((lam * ∑ k, |(D y) k| : ℝ) : EReal)

theorem analysisL1Regularizer_def {ι κ : Type*} [Fintype κ] (lam : ℝ)
    (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    analysisL1Regularizer lam D = fun y ↦ ((lam * ∑ k, |(D y) k| : ℝ) : EReal) := rfl

@[simp, grind =]
theorem analysisL1Regularizer_apply {ι κ : Type*} [Fintype κ] (lam : ℝ)
    (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    analysisL1Regularizer lam D y = ((lam * ∑ k, |(D y) k| : ℝ) : EReal) := rfl

theorem analysisL1Regularizer_toReal {ι κ : Type*} [Fintype κ] (lam : ℝ)
    (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    (analysisL1Regularizer lam D y).toReal = lam * ∑ k, |(D y) k| := by
  rw [analysisL1Regularizer_apply, EReal.toReal_coe]

/-- Specializing `analysisL1Regularizer` to `D = id` recovers `lassoRegularizer`. -/
theorem analysisL1Regularizer_id_eq_lassoRegularizer {ι : Type*} [Fintype ι] (lam : ℝ) :
    analysisL1Regularizer lam (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) =
      lassoRegularizer lam := by
  ext y; rfl

/-- `analysisL1Regularizer` is proper for every `lam : ℝ`. -/
theorem isProper_analysisL1Regularizer {ι κ : Type*} [Fintype κ] (lam : ℝ)
    (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    TauCeti.IsProper (analysisL1Regularizer lam D) := TauCeti.isProper_coe _

/-- For `0 ≤ lam`, `analysisL1Regularizer` has convex real epigraph. -/
theorem convex_epigraph_analysisL1Regularizer {ι κ : Type*} [Fintype κ] {lam : ℝ}
    (hlam : 0 ≤ lam) (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    Convex ℝ
      {p : EuclideanSpace ℝ ι × ℝ | analysisL1Regularizer lam D p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    analysisL1Regularizer_apply, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  have htri : ∑ k : κ, |(D (a • x₁ + b • x₂)) k| ≤
      a * ∑ k, |(D x₁) k| + b * ∑ k, |(D x₂) k| := by
    calc ∑ k : κ, |(D (a • x₁ + b • x₂)) k|
        = ∑ k : κ, |a * (D x₁) k + b * (D x₂) k| := by
            simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      _ ≤ ∑ k : κ, (|a * (D x₁) k| + |b * (D x₂) k|) :=
            Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
      _ = a * ∑ k, |(D x₁) k| + b * ∑ k, |(D x₂) k| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by
              rw [abs_mul, abs_of_nonneg (by assumption)]
  linarith [mul_le_mul_of_nonneg_left htri hlam,
    mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]

/-- `analysisL1Regularizer` is lower semicontinuous for every `lam : ℝ`. -/
theorem lowerSemicontinuous_analysisL1Regularizer {ι κ : Type*} [Fintype κ] (lam : ℝ)
    (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    LowerSemicontinuous (analysisL1Regularizer lam D) := by
  have hcont : Continuous fun y : EuclideanSpace ℝ ι ↦ lam * ∑ k, |(D y) k| :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) k).comp D.continuous).abs)
  simpa only [analysisL1Regularizer_def] using
    (EReal.continuous_coe_iff.2 hcont).lowerSemicontinuous

/-- 1D forward finite-difference operator `(D y)_k = y_{k+1} - y_k` on
`EuclideanSpace ℝ (Fin (n + 1))`. -/
@[expose]
def finiteDiffCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun k : Fin n ↦ y k.succ - y k.castSucc
  map_add' x y := by ext k; simp [PiLp.add_apply]; ring
  map_smul' c x := by ext k; simp [PiLp.smul_apply, smul_eq_mul]; ring
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp <| continuous_pi fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) k.succ).sub
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) k.castSucc)

theorem finiteDiffCLM_def (n : ℕ) :
    (finiteDiffCLM n : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n)) =
      fun y ↦ WithLp.toLp 2 fun k : Fin n ↦ y k.succ - y k.castSucc := rfl

@[simp, grind =]
theorem finiteDiffCLM_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin n) :
    (finiteDiffCLM n y) k = y k.succ - y k.castSucc := rfl

/-- Constant vectors lie in the kernel of `finiteDiffCLM`. -/
theorem finiteDiffCLM_const_eq_zero (n : ℕ) (c : ℝ) :
    finiteDiffCLM n (WithLp.toLp 2 fun _ : Fin (n + 1) ↦ c) = 0 := by ext k; simp

/-- Discrete 1D Total Variation regularizer
`tvRegularizer n lam y = lam * ∑ k : Fin n, |y k.succ - y k.castSucc|`. -/
@[expose]
def tvRegularizer (n : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) : EReal :=
  analysisL1Regularizer lam (finiteDiffCLM n) y

theorem tvRegularizer_def (n : ℕ) (lam : ℝ) :
    tvRegularizer n lam = analysisL1Regularizer lam (finiteDiffCLM n) := rfl

@[simp, grind =]
theorem tvRegularizer_apply (n : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    tvRegularizer n lam y = ((lam * ∑ k : Fin n, |y k.succ - y k.castSucc| : ℝ) : EReal) := rfl

theorem tvRegularizer_toReal (n : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (tvRegularizer n lam y).toReal = lam * ∑ k : Fin n, |y k.succ - y k.castSucc| := by
  rw [tvRegularizer_apply, EReal.toReal_coe]

/-- `tvRegularizer n lam` is proper for every `n` and `lam`. -/
theorem isProper_tvRegularizer (n : ℕ) (lam : ℝ) : TauCeti.IsProper (tvRegularizer n lam) :=
  isProper_analysisL1Regularizer lam (finiteDiffCLM n)

/-- For `0 ≤ lam`, `tvRegularizer n lam` has convex real epigraph. -/
theorem convex_epigraph_tvRegularizer (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ
      {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ | tvRegularizer n lam p.1 ≤ (p.2 : EReal)} :=
  convex_epigraph_analysisL1Regularizer hlam (finiteDiffCLM n)

/-- `tvRegularizer n lam` is lower semicontinuous for all `n` and `lam`. -/
theorem lowerSemicontinuous_tvRegularizer (n : ℕ) (lam : ℝ) :
    LowerSemicontinuous (tvRegularizer n lam) :=
  lowerSemicontinuous_analysisL1Regularizer lam (finiteDiffCLM n)

private lemma not_differentiableAt_mul_abs_zero {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ lam * |t|) 0 := by
  intro hline
  have hslope_lim := hasDerivAt_iff_tendsto_slope.1 hline.hasDerivAt
  have hpos_lim : Tendsto (slope (fun t : ℝ ↦ lam * |t|) 0) (𝓝[>] 0) (𝓝 lam) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [slope_def_field, sub_zero, abs_zero, mul_zero, sub_zero, abs_of_pos ht,
      mul_div_cancel_right₀ lam ht.ne']
  have hneg_lim : Tendsto (slope (fun t : ℝ ↦ lam * |t|) 0) (𝓝[<] 0) (𝓝 (-lam)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [slope_def_field, sub_zero, abs_zero, mul_zero, sub_zero, abs_of_neg ht,
      mul_neg, neg_div, mul_div_cancel_right₀ lam ht.ne]
  have h1 := tendsto_nhds_unique
    (hslope_lim.mono_left (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ h ↦ h.ne')))
    hpos_lim
  have h2 := tendsto_nhds_unique
    (hslope_lim.mono_left (nhdsWithin_mono 0 (show Set.Iio (0 : ℝ) ⊆ {0}ᶜ from fun _ h ↦ h.ne)))
    hneg_lim
  exact hlam (by linarith)

/-- **Non-smoothness of Total Variation**: for `n ≥ 1` and `lam ≠ 0`,
`y ↦ (tvRegularizer n lam y).toReal` is not Fréchet differentiable at `0`. -/
theorem not_differentiableAt_tvRegularizer {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (tvRegularizer n lam y).toReal) 0 := by
  classical
  intro hdiff
  let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  let k₀ : Fin n := ⟨0, hn⟩
  have hγ : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const e
  have hval : ∀ t : ℝ, (tvRegularizer n lam (t • e)).toReal = lam * |t| := fun t ↦ by
    rw [tvRegularizer_toReal]
    have hterm : ∀ k : Fin n,
        |(t • e) k.succ - (t • e) k.castSucc| = if k = k₀ then |t| else 0 := fun k ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply, Fin.succ_ne_zero, ↓reduceIte,
        mul_zero, zero_sub, abs_neg]
      by_cases hk : k = k₀
      · subst hk; simp [k₀]
      · have hcast : k.castSucc ≠ 0 := fun h ↦ hk (Fin.ext (by simpa [k₀] using congrArg Fin.val h))
        simp [hk, hcast]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
      Finset.sum_ite_eq' Finset.univ k₀ (fun _ ↦ |t|)]
    simp
  have hcomp : DifferentiableAt ℝ
      ((fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (tvRegularizer n lam y).toReal) ∘
        fun t : ℝ ↦ t • e) 0 :=
    DifferentiableAt.comp (0 : ℝ) (by simpa using hdiff) hγ.differentiableAt
  exact not_differentiableAt_mul_abs_zero hlam
    (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hval t).symm))

/-- **Well-posedness of Total Variation Moreau–Yosida prox**: for `0 ≤ lam` and `0 < τ`,
`tvRegularizer n lam` admits a unique proximal resolvent element at every `y`. -/
theorem existsUnique_mem_moreauYosidaResolvent_tvRegularizer (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    {τ : ℝ≥0} (hτ : 0 < τ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃! p : EuclideanSpace ℝ (Fin (n + 1)),
      p ∈ TauCeti.moreauYosidaResolvent (tvRegularizer n lam) τ y :=
  TauCeti.existsUnique_mem_moreauYosidaResolvent (isProper_tvRegularizer n lam)
    (convex_epigraph_tvRegularizer n hlam) (lowerSemicontinuous_tvRegularizer n lam) hτ y

/-- **Unit-step TV prox well-posedness (Assumption 2)**: `tvRegularizer n lam` admits a unique
unit-step proximal point at every `y` for `0 ≤ lam`. -/
theorem existsUnique_mem_moreauYosidaResolvent_one_tvRegularizer (n : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃! p : EuclideanSpace ℝ (Fin (n + 1)),
      p ∈ TauCeti.moreauYosidaResolvent (tvRegularizer n lam) 1 y :=
  existsUnique_mem_moreauYosidaResolvent_tvRegularizer n hlam zero_lt_one y

/-- **Well-posedness of the TV-regularized PQN subproblem**: for symmetric strongly coercive `B`
and `0 ≤ lam`, the composite TV PQN subproblem admits a unique global minimizer. -/
theorem existsUnique_pqnSubproblem_minimizer_tvRegularizer (n : ℕ) (q₀ : ℝ)
    (g : EuclideanSpace ℝ (Fin (n + 1)))
    {B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hB_symm : ∀ u v, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ)
    (hB_coer : ∃ μ : ℝ, 0 < μ ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃! yStar : EuclideanSpace ℝ (Fin (n + 1)),
      IsMinOn (TauCeti.erealCompositeObj (convexQuadModel q₀ g B) (tvRegularizer n lam))
        Set.univ yStar :=
  existsUnique_pqnSubproblem_minimizer hB_symm hB_coer (isProper_tvRegularizer n lam)
    (lowerSemicontinuous_tvRegularizer n lam) (convex_epigraph_tvRegularizer n hlam)

end SparsityAndTV

/-! ### 3. Heavy Tails, Subquadratic Bounds, and Outlier Insensitivity -/

section HeavyTailsAndGrowth

private lemma tendsto_abs_cocompact :
    Tendsto (fun x : ℝ ↦ |x|) (Filter.cocompact ℝ) atTop :=
  tendsto_norm_cocompact_atTop (E := ℝ)

/-- **Heavy tails vs Gaussian**: `gaussianDensity x / cauchyDensity x → 0` as `|x| → ∞`. -/
theorem tendsto_gaussianDensity_div_cauchyDensity :
    Tendsto (fun x : ℝ ↦ gaussianDensity x / cauchyDensity x) (Filter.cocompact ℝ) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (Filter.cocompact ℝ) atTop := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) (Filter.cocompact ℝ) atTop := by
      simpa only [Function.comp_def, sq_abs] using
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_abs_cocompact
    exact hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hpoly : Tendsto (fun t : ℝ ↦ (1 + 2 * t) * Real.exp (-t)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h2 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa only [add_mul, one_mul, mul_assoc, add_zero, mul_zero] using h1.add (h2.const_mul 2)
  have hcomp : Tendsto
      (fun x : ℝ ↦ (Real.pi / Real.sqrt (2 * Real.pi)) *
        ((1 + 2 * ((1 / 2 : ℝ) * x ^ 2)) * Real.exp (-((1 / 2 : ℝ) * x ^ 2))))
      (Filter.cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (hpoly.comp ht).const_mul (Real.pi / Real.sqrt (2 * Real.pi))
  refine hcomp.congr fun x ↦ ?_
  rw [gaussianDensity_def, cauchyDensity_def, div_inv_eq_mul]; ring_nf

/-- **Heavy tails vs Laplace**: for `b > 0`, `laplaceDensity b x / cauchyDensity x → 0` as
`|x| → ∞`. -/
theorem tendsto_laplaceDensity_div_cauchyDensity {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ laplaceDensity b x / cauchyDensity x) (Filter.cocompact ℝ) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ ↦ b * |x|) (Filter.cocompact ℝ) atTop :=
    tendsto_abs_cocompact.const_mul_atTop hb
  have hpoly : Tendsto (fun t : ℝ ↦ (1 + (b ^ 2)⁻¹ * t ^ 2) * Real.exp (-t)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    simpa only [add_mul, one_mul, mul_assoc, add_zero, mul_zero] using
      h1.add (h2.const_mul (b ^ 2)⁻¹)
  have hcomp : Tendsto
      (fun x : ℝ ↦ (b * Real.pi / 2) *
        ((1 + (b ^ 2)⁻¹ * (b * |x|) ^ 2) * Real.exp (-(b * |x|))))
      (Filter.cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (hpoly.comp ht).const_mul (b * Real.pi / 2)
  refine hcomp.congr fun x ↦ ?_
  rw [laplaceDensity_def, cauchyDensity_def, div_inv_eq_mul, mul_pow, sq_abs, neg_mul]
  field_simp [hb.ne']

/-- Explicit threshold for Huber subquadratic growth: for `δ > 0` and `1 ≤ |t|`,
`huberLoss δ t < lsScalarPenalty t`. -/
theorem huberLoss_lt_lsScalarPenalty_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : 1 ≤ |t|) :
    VariationalAnalysis.huberLoss δ t < lsScalarPenalty t := by
  rw [lsScalarPenalty_def]
  by_cases hle : |t| ≤ δ
  · rw [huberLoss_quadratic_regime hle]
    exact div_lt_self (by rw [← sq_abs]; positivity) (by linarith)
  · rw [huberLoss_linear_regime (lt_of_not_ge hle)]
    have hsq : |t| ≤ t ^ 2 := by
      calc |t| = |t| * 1 := (mul_one _).symm
        _ ≤ |t| * |t| := mul_le_mul_of_nonneg_left ht (abs_nonneg t)
        _ = t ^ 2 := by rw [← sq, sq_abs]
    linarith

/-- Huber loss grows strictly slower than least squares for large residuals. -/
theorem eventually_huberLoss_lt_lsScalarPenalty {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in Filter.cocompact ℝ, VariationalAnalysis.huberLoss δ t < lsScalarPenalty t := by
  filter_upwards [tendsto_abs_cocompact.eventually_ge_atTop 1] with t ht
  exact huberLoss_lt_lsScalarPenalty_of_le hδ ht

/-- Explicit threshold for hybrid subquadratic growth: for `δ > 0` and `max δ 1 ≤ |t|`,
`hybridPenalty δ t < lsScalarPenalty t`. -/
theorem hybridPenalty_lt_lsScalarPenalty_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : max δ 1 ≤ |t|) :
    hybridPenalty δ t < lsScalarPenalty t := by
  have hδt : δ ≤ |t| := (le_max_left _ _).trans ht
  have h1t : 1 ≤ |t| := (le_max_right _ _).trans ht
  have hsqrt : Real.sqrt (1 + (t / δ) ^ 2) ≤ 1 + |t| / δ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hpos : 0 ≤ 2 * (|t| / δ) := by positivity
    rw [add_pow_two, one_pow, div_pow, div_pow, ← sq_abs t]
    linarith
  rw [hybridPenalty_def, lsScalarPenalty_def]
  rcases hδt.eq_or_lt with heq | hlt
  · have hlt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have h1_eq : 1 + (t / δ) ^ 2 = 2 := by
      have : (t / δ) ^ 2 = 1 := by
        rw [← sq_abs (t / δ), abs_div, abs_of_pos hδ, ← heq, div_self hδ.ne', one_pow]
      linarith
    rw [h1_eq, ← sq_abs t, ← heq]
    nlinarith [sq_pos_of_pos hδ]
  · have hle1 : δ ^ 2 * (Real.sqrt (1 + (t / δ) ^ 2) - 1) ≤ δ * |t| := by
      calc δ ^ 2 * (Real.sqrt (1 + (t / δ) ^ 2) - 1)
          ≤ δ ^ 2 * (|t| / δ) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
        _ = δ * |t| := by field_simp [hδ.ne']
    have hlt2 : δ * |t| < |t| * |t| := mul_lt_mul_of_pos_right hlt (lt_of_lt_of_le zero_lt_one h1t)
    rw [← sq_abs t, sq |t|]
    exact hle1.trans_lt hlt2

/-- Hybrid $\ell_1/\ell_2$ penalty grows strictly slower than least squares for large residuals. -/
theorem eventually_hybridPenalty_lt_lsScalarPenalty {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in Filter.cocompact ℝ, hybridPenalty δ t < lsScalarPenalty t := by
  filter_upwards [tendsto_abs_cocompact.eventually_ge_atTop (max δ 1)] with t ht
  exact hybridPenalty_lt_lsScalarPenalty_of_le hδ ht

/-- Student's $t$ penalty grows strictly slower than least squares for large residuals. -/
theorem eventually_studentPenalty_lt_lsScalarPenalty {nu : ℝ} (hnu : 0 < nu) :
    ∀ᶠ t : ℝ in Filter.cocompact ℝ, studentPenalty nu t < lsScalarPenalty t := by
  have h1 : ∀ᶠ t : ℝ in Filter.cocompact ℝ, 1 < |t| :=
    tendsto_abs_cocompact.eventually_gt_atTop 1
  have h2 : ∀ᶠ t : ℝ in Filter.cocompact ℝ, studentPenalty nu t / |t| < 1 :=
    (tendsto_studentPenalty_div_abs hnu).eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [h1, h2] with t ht1 ht2
  have ht_pos : 0 < |t| := zero_lt_one.trans ht1
  have hlt1 : studentPenalty nu t < |t| := (div_lt_one ht_pos).1 ht2
  have hlt2 : |t| < |t| * |t| := (lt_mul_iff_one_lt_right ht_pos).2 ht1
  rw [lsScalarPenalty_def, ← sq_abs t, sq]
  exact hlt1.trans hlt2

/-- Subquadratic ratio `studentPenalty nu t / lsScalarPenalty t → 0` as `|t| → ∞`. -/
theorem tendsto_studentPenalty_div_lsScalarPenalty {nu : ℝ} (hnu : 0 < nu) :
    Tendsto (fun t : ℝ ↦ studentPenalty nu t / lsScalarPenalty t)
      (Filter.cocompact ℝ) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ (studentPenalty nu t / |t|) / |t|)
      (Filter.cocompact ℝ) (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_studentPenalty_div_abs hnu).div_atTop tendsto_abs_cocompact
  refine hlim.congr' ?_
  filter_upwards [tendsto_abs_cocompact.eventually_gt_atTop 0] with t _
  rw [lsScalarPenalty_def, ← sq_abs t, div_div, sq]

end HeavyTailsAndGrowth

section OutlierRobustness

private lemma sum_lsScalarPenalty_eq_sq_add {n : ℕ} (f : Fin (n + 1) → ℝ) (m : ℝ) :
    let μ := (∑ i : Fin (n + 1), f i) / (n + 1 : ℝ)
    ∑ i : Fin (n + 1), lsScalarPenalty (m - f i) =
      (n + 1 : ℝ) * (m - μ) ^ 2 + ∑ i : Fin (n + 1), lsScalarPenalty (μ - f i) := by
  intro μ
  have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hsum_zero : ∑ i : Fin (n + 1), (μ - f i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    simp only [μ, mul_div_cancel₀ _ hn_ne, sub_self]
  calc ∑ i : Fin (n + 1), lsScalarPenalty (m - f i)
      = ∑ i : Fin (n + 1), ((m - μ) + (μ - f i)) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [lsScalarPenalty_def]; ring
    _ = ∑ i : Fin (n + 1), ((m - μ) ^ 2 + 2 * (m - μ) * (μ - f i) + (μ - f i) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ _ : Fin (n + 1), (m - μ) ^ 2) + 2 * (m - μ) * (∑ i : Fin (n + 1), (μ - f i)) +
          ∑ i : Fin (n + 1), lsScalarPenalty (μ - f i) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, lsScalarPenalty_def]
    _ = (n + 1 : ℝ) * (m - μ) ^ 2 + ∑ i : Fin (n + 1), lsScalarPenalty (μ - f i) := by
          rw [hsum_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- **Least-squares location minimizer is the exact sample mean**: `m₀` globally minimizes
`m ↦ ∑ i, (m - f i) ^ 2` iff `m₀ = (∑ i, f i) / (n + 1)`. -/
theorem isMinOn_sum_lsScalarPenalty_iff_eq_mean {n : ℕ} (f : Fin (n + 1) → ℝ) (m₀ : ℝ) :
    IsMinOn (fun m : ℝ ↦ ∑ i : Fin (n + 1), lsScalarPenalty (m - f i)) Set.univ m₀ ↔
      m₀ = (∑ i, f i) / (n + 1 : ℝ) := by
  set μ := (∑ i : Fin (n + 1), f i) / (n + 1 : ℝ)
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun hm m ↦ ?_⟩
  · have hle := hmin μ
    rw [sum_lsScalarPenalty_eq_sq_add f m₀, sum_lsScalarPenalty_eq_sq_add f μ, sub_self,
      zero_pow two_ne_zero, mul_zero, zero_add] at hle
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))
  · rw [hm, sum_lsScalarPenalty_eq_sq_add f μ, sum_lsScalarPenalty_eq_sq_add f m, sub_self,
      zero_pow two_ne_zero, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg hn_pos.le (sq_nonneg _))

/-- **Least-squares single-outlier breakdown**: replacing the last entry of a sample by `c`
drives the unique least-squares sample-mean minimizer to `+∞` as `c → +∞`. -/
theorem tendsto_lsOutlierMinimizer_atTop (n : ℕ) :
    Tendsto (fun c : ℝ ↦
      (∑ i : Fin (n + 1), Function.update (0 : Fin (n + 1) → ℝ) (Fin.last n) c i) /
        (n + 1 : ℝ)) atTop atTop := by
  have hsum : ∀ c : ℝ,
      (∑ i : Fin (n + 1), Function.update (0 : Fin (n + 1) → ℝ) (Fin.last n) c i) = c :=
    fun c ↦ by
      rw [Fintype.sum_eq_single (Fin.last n) fun i hi ↦ by simp [Function.update_of_ne hi],
        Function.update_self]
  simp_rw [hsum]
  exact tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < n + 1)

private lemma hasDerivAt_studentOutlier (n : ℕ) {nu : ℝ} (hnu : 0 < nu) (c m : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (n : ℝ) * studentPenalty nu x + studentPenalty nu (x - c))
      ((n : ℝ) * studentInfluence nu m + studentInfluence nu (m - c)) m := by
  have h1 := (hasDerivAt_studentPenalty hnu m).const_mul (n : ℝ)
  have h2 := (hasDerivAt_studentPenalty hnu (m - c)).comp m ((hasDerivAt_id m).sub_const c)
  have hsum := h1.fun_add h2
  simpa only [Function.comp_def, id_eq, mul_one] using hsum

private lemma continuous_studentInfluence {nu : ℝ} (hnu : 0 < nu) :
    Continuous (studentInfluence nu) := by
  rw [show studentInfluence nu = fun t : ℝ ↦ (2 * t) / (nu + t ^ 2) from
    funext (studentInfluence_def nu)]
  exact (continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2))
    fun t ↦ by positivity

/-- **Student's $t$ outlier critical-point stability**: with `n ≥ 1` clean points at `0` and
one corrupted outlier at `c`, for any `nu > 0` and radius `0 < eps`, once `|c|` is sufficiently
large the derivative changes sign across `[-eps, eps]` and admits a stationary point strictly inside
`(-eps, eps)`. -/
theorem exists_stationary_student_outlier {n : ℕ} (hn : 1 ≤ n) {nu eps : ℝ} (hnu : 0 < nu)
    (heps : 0 < eps) :
    ∃ M : ℝ, ∀ c : ℝ, M ≤ |c| →
      ∃ mStar ∈ Set.Ioo (-eps) eps,
        HasDerivAt (fun m : ℝ ↦ (n : ℝ) * studentPenalty nu m + studentPenalty nu (m - c)) 0
          mStar := by
  let η : ℝ := (n : ℝ) * ((2 * eps) / (nu + eps ^ 2))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hη : 0 < η := mul_pos hn_pos (div_pos (mul_pos two_pos heps) (by positivity))
  refine ⟨eps + 2 / η + 1, fun c hc ↦ ?_⟩
  let df : ℝ → ℝ := fun m ↦ (n : ℝ) * studentInfluence nu m + studentInfluence nu (m - c)
  have hdf_cont : Continuous df :=
    (continuous_const.mul (continuous_studentInfluence hnu)).add
      ((continuous_studentInfluence hnu).comp (continuous_id.sub continuous_const))
  have hbound : ∀ m ∈ Set.Icc (-eps) eps, |studentInfluence nu (m - c)| < η := fun m hm ↦ by
    have hm_abs : |m| ≤ eps := abs_le.2 hm
    have hmc_ge : 2 / η + 1 ≤ |m - c| := by
      have htri : |c| ≤ |c - m| + |m| := by
        simpa only [sub_add_cancel] using abs_add_le (c - m) m
      rw [abs_sub_comm] at htri; linarith
    have hmc_pos : 0 < |m - c| := lt_of_lt_of_le (by positivity) hmc_ge
    have hden_pos : 0 < nu + (m - c) ^ 2 := by positivity
    have hsq_pos : 0 < (m - c) ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hmc_pos
    calc |studentInfluence nu (m - c)|
        = (2 * |m - c|) / (nu + (m - c) ^ 2) := by
            rw [studentInfluence_def, abs_div, abs_of_pos hden_pos, abs_mul,
              abs_of_nonneg two_pos.le]
      _ < (2 * |m - c|) / (m - c) ^ 2 :=
            div_lt_div_of_pos_left (mul_pos two_pos hmc_pos) hsq_pos (by linarith)
      _ = 2 / |m - c| := by rw [← sq_abs (m - c), sq]; field_simp [hmc_pos.ne']
      _ < η := (div_lt_iff₀ hmc_pos).2 (by rw [mul_comm]; exact (div_lt_iff₀ hη).1 (by linarith))
  have hneg : df (-eps) < 0 := by
    have h1 : df (-eps) = -η + studentInfluence nu (-eps - c) := by
      simp only [df, studentInfluence_def, η]; ring
    have h2 := (abs_lt.1 (hbound (-eps) ⟨le_rfl, by linarith⟩)).2
    linarith
  have hpos : 0 < df eps := by
    have h1 : df eps = η + studentInfluence nu (eps - c) := by
      simp only [df, studentInfluence_def, η]
    have h2 := (abs_lt.1 (hbound eps ⟨by linarith, le_rfl⟩)).1
    linarith
  obtain ⟨mStar, hm_mem, hm_zero⟩ := intermediate_value_Ioo (by linarith : -eps ≤ eps)
    hdf_cont.continuousOn ⟨hneg, hpos⟩
  exact ⟨mStar, hm_mem, hm_zero ▸ hasDerivAt_studentOutlier n hnu c mStar⟩

private lemma abs_sub_ge_of_mem_Icc {a c eps R : ℝ} (ha : a ∈ Set.Icc (-eps) eps)
    (hc : eps + R ≤ |c|) : R ≤ |a - c| := by
  have ha_abs : |a| ≤ eps := abs_le.2 ha
  have htri : |c| ≤ |c - a| + |a| := by simpa only [sub_add_cancel] using abs_add_le (c - a) a
  rw [abs_sub_comm] at htri; linarith

/-- **Unique local minimizer stability for Student's $t$ inside the convex basin `(-√ν, √ν)`**:
for `n ≥ 1`, `nu > 0`, and `0 < eps < Real.sqrt nu`, once `|c|` is sufficiently large there exists a
unique stationary point `mStar ∈ [-eps, eps]`, which lies strictly in `(-eps, eps)` and is the
unique strict minimizer of the outlier-corrupted objective on `[-eps, eps]`. -/
theorem existsUnique_localMin_student_outlier {n : ℕ} (hn : 1 ≤ n) {nu eps : ℝ} (hnu : 0 < nu)
    (heps : 0 < eps) (heps_lt : eps < Real.sqrt nu) :
    ∃ M : ℝ, ∀ c : ℝ, M ≤ |c| →
      ∃ mStar ∈ Set.Ioo (-eps) eps,
        HasDerivAt (fun m : ℝ ↦ (n : ℝ) * studentPenalty nu m + studentPenalty nu (m - c)) 0
          mStar ∧
        (∀ m' ∈ Set.Icc (-eps) eps,
          HasDerivAt (fun m : ℝ ↦ (n : ℝ) * studentPenalty nu m + studentPenalty nu (m - c)) 0
            m' → m' = mStar) ∧
        (∀ m ∈ Set.Icc (-eps) eps, m ≠ mStar →
          (n : ℝ) * studentPenalty nu mStar + studentPenalty nu (mStar - c) <
            (n : ℝ) * studentPenalty nu m + studentPenalty nu (m - c)) := by
  have hsq_lt : eps ^ 2 < nu := by
    have h := pow_lt_pow_left₀ heps_lt heps.le two_ne_zero; rwa [Real.sq_sqrt hnu.le] at h
  let slopeMin : ℝ := 2 * (nu - eps ^ 2) / (nu + eps ^ 2) ^ 2
  have hslopeMin : 0 < slopeMin := div_pos (mul_pos two_pos (sub_pos.2 hsq_lt)) (by positivity)
  let R : ℝ := max (Real.sqrt nu) (Real.sqrt (4 / slopeMin + 1))
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.sqrt_pos.2 hnu) (le_max_left _ _)
  have hR_sq_ge_nu : nu ≤ R ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg nu)
      (le_max_left (Real.sqrt nu) (Real.sqrt (4 / slopeMin + 1))) 2
    rwa [Real.sq_sqrt hnu.le] at h1
  have hR_sq_gt : 4 / slopeMin < R ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_max_right (Real.sqrt nu) (Real.sqrt (4 / slopeMin + 1))) 2
    rw [Real.sq_sqrt (by positivity)] at h1; linarith
  obtain ⟨M₀, hM₀⟩ := exists_stationary_student_outlier hn hnu heps
  refine ⟨max M₀ (eps + R), fun c hc ↦ ?_⟩
  obtain ⟨mStar, hm_Ioo, hm_deriv⟩ := hM₀ c ((le_max_left _ _).trans hc)
  have hc_R : eps + R ≤ |c| := (le_max_right _ _).trans hc
  let f : ℝ → ℝ := fun m ↦ (n : ℝ) * studentPenalty nu m + studentPenalty nu (m - c)
  let df : ℝ → ℝ := fun m ↦ (n : ℝ) * studentInfluence nu m + studentInfluence nu (m - c)
  have hsub_id : ∀ a b : ℝ, studentInfluence nu b - studentInfluence nu a =
      2 * (b - a) * (nu - a * b) / ((nu + b ^ 2) * (nu + a ^ 2)) := fun a b ↦ by
    rw [studentInfluence_def, studentInfluence_def]
    field_simp [(by positivity : nu + a ^ 2 ≠ 0), (by positivity : nu + b ^ 2 ≠ 0)]; ring
  have hstrict : StrictMonoOn df (Set.Icc (-eps) eps) := by
    intro a ha b hb hab
    have ha_abs : |a| ≤ eps := abs_le.2 ha
    have hb_abs : |b| ≤ eps := abs_le.2 hb
    have hcore_ge : slopeMin * (b - a) ≤
        (n : ℝ) * (studentInfluence nu b - studentInfluence nu a) := by
      have hab_prod : a * b ≤ eps ^ 2 := by
        calc a * b ≤ |a * b| := le_abs_self _
          _ = |a| * |b| := abs_mul a b
          _ ≤ eps * eps := mul_le_mul ha_abs hb_abs (abs_nonneg b) heps.le
          _ = eps ^ 2 := (sq eps).symm
      have ha2 : a ^ 2 ≤ eps ^ 2 := by
        rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha_abs 2
      have hb2 : b ^ 2 ≤ eps ^ 2 := by
        rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
      have hden_le : (nu + b ^ 2) * (nu + a ^ 2) ≤ (nu + eps ^ 2) ^ 2 := by
        rw [sq (nu + eps ^ 2)]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have h1 : slopeMin * (b - a) ≤ studentInfluence nu b - studentInfluence nu a := by
        rw [hsub_id a b]
        calc slopeMin * (b - a)
            = 2 * (b - a) * (nu - eps ^ 2) / (nu + eps ^ 2) ^ 2 := by simp only [slopeMin]; ring
          _ ≤ 2 * (b - a) * (nu - a * b) / (nu + eps ^ 2) ^ 2 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg two_pos.le (sub_pos.2 hab).le))
              (by positivity)
          _ ≤ 2 * (b - a) * (nu - a * b) / ((nu + b ^ 2) * (nu + a ^ 2)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg two_pos.le (sub_pos.2 hab).le) (by linarith))
                (by positivity) hden_le
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      calc slopeMin * (b - a) = 1 * (slopeMin * (b - a)) := (one_mul _).symm
        _ ≤ (n : ℝ) * (slopeMin * (b - a)) :=
            mul_le_mul_of_nonneg_right hn1 (mul_nonneg hslopeMin.le (sub_pos.2 hab).le)
        _ ≤ (n : ℝ) * (studentInfluence nu b - studentInfluence nu a) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hout_le : |studentInfluence nu (b - c) - studentInfluence nu (a - c)| ≤
        (4 / R ^ 2) * (b - a) := by
      have hac : R ≤ |a - c| := abs_sub_ge_of_mem_Icc ha hc_R
      have hbc : R ≤ |b - c| := abs_sub_ge_of_mem_Icc hb hc_R
      have hprod_ge : R ^ 2 ≤ |b - c| * |a - c| := by
        rw [sq]; exact mul_le_mul hbc hac hR_pos.le (abs_nonneg _)
      have hnum : |nu - (a - c) * (b - c)| ≤ 2 * (|b - c| * |a - c|) := by
        calc |nu - (a - c) * (b - c)| ≤ |nu| + |(a - c) * (b - c)| := abs_sub _ _
          _ = nu + |b - c| * |a - c| := by
              rw [abs_of_pos hnu, abs_mul, mul_comm |a - c| |b - c|]
          _ ≤ 2 * (|b - c| * |a - c|) := by linarith [hR_sq_ge_nu.trans hprod_ge]
      have hden_ge : (|b - c| * |a - c|) ^ 2 ≤ (nu + (b - c) ^ 2) * (nu + (a - c) ^ 2) := by
        rw [mul_pow, sq_abs, sq_abs]
        exact mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by positivity)
      have hprod_pos : 0 < |b - c| * |a - c| :=
        mul_pos (lt_of_lt_of_le hR_pos hbc) (lt_of_lt_of_le hR_pos hac)
      rw [hsub_id (a - c) (b - c), show (b - c) - (a - c) = b - a by ring, abs_div,
        abs_of_pos (by positivity : 0 < (nu + (b - c) ^ 2) * (nu + (a - c) ^ 2)), abs_mul,
        abs_mul, abs_of_nonneg two_pos.le, abs_of_pos (sub_pos.2 hab)]
      calc 2 * (b - a) * |nu - (a - c) * (b - c)| / ((nu + (b - c) ^ 2) * (nu + (a - c) ^ 2))
          ≤ 2 * (b - a) * (2 * (|b - c| * |a - c|)) / ((|b - c| * |a - c|) ^ 2) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hnum (mul_nonneg two_pos.le (sub_pos.2 hab).le))
                (sq_pos_of_pos hprod_pos) hden_ge
        _ = (4 / (|b - c| * |a - c|)) * (b - a) := by field_simp [hprod_pos.ne']; ring
        _ ≤ (4 / R ^ 2) * (b - a) := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hR_pos) hprod_ge)
              (sub_pos.2 hab).le
    have h4_lt : 4 / R ^ 2 < slopeMin := (div_lt_comm₀ (sq_pos_of_pos hR_pos) hslopeMin).2 hR_sq_gt
    have hout_abs := (abs_le.1 hout_le).1
    have hdiff : df b - df a = (n : ℝ) * (studentInfluence nu b - studentInfluence nu a) +
        (studentInfluence nu (b - c) - studentInfluence nu (a - c)) := by simp only [df]; ring
    nlinarith [sub_pos.2 hab]
  have hdf_mStar : df mStar = 0 := (hasDerivAt_studentOutlier n hnu c mStar).unique hm_deriv
  have hm_Icc : mStar ∈ Set.Icc (-eps) eps := ⟨hm_Ioo.1.le, hm_Ioo.2.le⟩
  refine ⟨mStar, hm_Ioo, hm_deriv, fun m' hm' hm'_deriv ↦ ?_, fun m hm hne ↦ ?_⟩
  · have hdf_m' : df m' = 0 := (hasDerivAt_studentOutlier n hnu c m').unique hm'_deriv
    rcases lt_trichotomy m' mStar with hlt | rfl | hgt
    · exact absurd (hdf_m' ▸ hdf_mStar ▸ hstrict hm' hm_Icc hlt) (lt_irrefl 0)
    · rfl
    · exact absurd (hdf_m' ▸ hdf_mStar ▸ hstrict hm_Icc hm' hgt) (lt_irrefl 0)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f df hlt
        (fun x _ ↦ (hasDerivAt_studentOutlier n hnu c x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hasDerivAt_studentOutlier n hnu c x)
      have hξ_neg : df ξ < 0 := hdf_mStar ▸ hstrict ⟨hm.1.trans hξ.1.le, hξ.2.le.trans hm_Icc.2⟩
        hm_Icc hξ.2
      rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope; nlinarith [sub_pos.2 hlt]
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f df hgt
        (fun x _ ↦ (hasDerivAt_studentOutlier n hnu c x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hasDerivAt_studentOutlier n hnu c x)
      have hξ_pos : 0 < df ξ := hdf_mStar ▸ hstrict hm_Icc
        ⟨hm_Icc.1.trans hξ.1.le, hξ.2.le.trans hm.2⟩ hξ.1
      rw [eq_div_iff (sub_ne_zero.2 hgt.ne')] at hslope; nlinarith [sub_pos.2 hgt]

end OutlierRobustness

/-! ### 4. Generalized FWI Formulations, Cases A–F, and Regularization Bias -/

section FwiFormulations

/-- Canonical continuous linear map `EuclideanSpace ℝ nu →L[ℝ] (nu → ℝ)` forgetting the `L²` norm.
-/
@[expose]
def euclideanToFunCLM (nu : Type*) : EuclideanSpace ℝ nu →L[ℝ] (nu → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : nu ↦ ℝ)).toContinuousLinearMap

theorem euclideanToFunCLM_def (nu : Type*) :
    (euclideanToFunCLM nu : EuclideanSpace ℝ nu → (nu → ℝ)) = fun y ↦ y.ofLp := rfl

@[simp, grind =]
theorem euclideanToFunCLM_apply {nu : Type*} (y : EuclideanSpace ℝ nu) :
    euclideanToFunCLM nu y = y.ofLp := rfl

/-- Injectivity of `euclideanToFunCLM`. -/
theorem euclideanToFunCLM_injective (nu : Type*) :
    Function.Injective (euclideanToFunCLM nu) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : nu ↦ ℝ)).injective

/-- Smooth data-misfit sum
`∑ ω ∈ freqs, ρ ω (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y))`. -/
@[expose]
def fwiHelmholtzSmoothTerm {ι Y nu nr ns : Type*} [Fintype nu] [DecidableEq nu]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (freqs : Finset ι) (ρ : ι → Matrix nr ns ℝ → ℝ) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (C : Y →L[ℝ] (nu → ℝ)) (y : Y) : ℝ :=
  ∑ ω ∈ freqs, ρ ω (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y))

theorem fwiHelmholtzSmoothTerm_def {ι Y nu nr ns : Type*} [Fintype nu] [DecidableEq nu]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (freqs : Finset ι) (ρ : ι → Matrix nr ns ℝ → ℝ) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (C : Y →L[ℝ] (nu → ℝ)) :
    fwiHelmholtzSmoothTerm freqs ρ L ωs S Q C =
      fun y ↦ ∑ ω ∈ freqs, ρ ω (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y)) :=
  rfl

@[simp, grind =]
theorem fwiHelmholtzSmoothTerm_apply {ι Y nu nr ns : Type*} [Fintype nu] [DecidableEq nu]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (freqs : Finset ι) (ρ : ι → Matrix nr ns ℝ → ℝ) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (C : Y →L[ℝ] (nu → ℝ)) (y : Y) :
    fwiHelmholtzSmoothTerm freqs ρ L ωs S Q C y =
      ∑ ω ∈ freqs, ρ ω (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y)) := rfl

/-- Generalized Helmholtz FWI objective (Eq. (3)) specialized to Helmholtz forward maps
`forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω)` and continuous linear transform `C`. -/
@[expose]
def fwiHelmholtzObj {ι Y nu nr ns : Type*} [Fintype nu] [DecidableEq nu]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (freqs : Finset ι) (ρ : ι → Matrix nr ns ℝ → ℝ) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (C : Y →L[ℝ] (nu → ℝ))
    (R : Y → EReal) (y : Y) : EReal :=
  generalizedObj freqs ρ (fun ω m ↦ forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) m)
    C.toLinearMap R y

theorem fwiHelmholtzObj_def {ι Y nu nr ns : Type*} [Fintype nu] [DecidableEq nu]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (freqs : Finset ι) (ρ : ι → Matrix nr ns ℝ → ℝ) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (C : Y →L[ℝ] (nu → ℝ))
    (R : Y → EReal) :
    fwiHelmholtzObj freqs ρ L ωs S Q C R =
      generalizedObj freqs ρ
        (fun ω m ↦ forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) m)
        C.toLinearMap R := rfl

@[simp, grind =]
theorem fwiHelmholtzObj_apply {ι Y nu nr ns : Type*} [Fintype nu] [DecidableEq nu]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (freqs : Finset ι) (ρ : ι → Matrix nr ns ℝ → ℝ) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (C : Y →L[ℝ] (nu → ℝ))
    (R : Y → EReal) (y : Y) :
    fwiHelmholtzObj freqs ρ L ωs S Q C R y =
      ((fwiHelmholtzSmoothTerm freqs ρ L ωs S Q C y : ℝ) : EReal) + R y := rfl

/-- Case A (Figure 2(a)): $\rho = \rho_{\mathrm{LS}}$, $R = 0$, $C = I$. -/
@[expose]
def fwiCaseAObj {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr] [Fintype ns]
    (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (y : EuclideanSpace ℝ nu) : EReal :=
  fwiHelmholtzObj freqs (fun ω A ↦ lsMisfit A (D ω)) L ωs S Q (euclideanToFunCLM nu) 0 y

theorem fwiCaseAObj_def {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) :
    fwiCaseAObj freqs L ωs S Q D =
      fwiHelmholtzObj freqs (fun ω A ↦ lsMisfit A (D ω)) L ωs S Q (euclideanToFunCLM nu) 0 :=
  rfl

@[simp, grind =]
theorem fwiCaseAObj_apply {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (y : EuclideanSpace ℝ nu) :
    fwiCaseAObj freqs L ωs S Q D y =
      (classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D y.ofLp : EReal) := by
  rw [fwiCaseAObj_def, fwiHelmholtzObj_apply, fwiHelmholtzSmoothTerm_apply,
    euclideanToFunCLM_apply, Pi.zero_apply, add_zero, sum_lsMisfit_eq_classicLSObj]

/-- Case B (Figure 2(b) & Figure 2(c) blue): $\rho = \rho_{\mathrm{LS}}$, $R = R_{\mathrm{lasso}}$,
$C = I$. -/
@[expose]
def fwiCaseBObj {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr] [Fintype ns]
    (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ nu) : EReal :=
  fwiHelmholtzObj freqs (fun ω A ↦ lsMisfit A (D ω)) L ωs S Q
    (euclideanToFunCLM nu) (lassoRegularizer lam) y

theorem fwiCaseBObj_def {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (lam : ℝ) :
    fwiCaseBObj freqs L ωs S Q D lam =
      fwiHelmholtzObj freqs (fun ω A ↦ lsMisfit A (D ω)) L ωs S Q
        (euclideanToFunCLM nu) (lassoRegularizer lam) := rfl

@[simp, grind =]
theorem fwiCaseBObj_apply {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ nu) :
    fwiCaseBObj freqs L ωs S Q D lam y =
      (classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D y.ofLp : EReal) +
        lassoRegularizer lam y := by
  rw [fwiCaseBObj_def, fwiHelmholtzObj_apply, fwiHelmholtzSmoothTerm_apply,
    euclideanToFunCLM_apply, sum_lsMisfit_eq_classicLSObj]

/-- Case E $\ell_1$-ball (Figure 2(c) red): $\rho = \rho_{\mathrm{LS}}$,
$R = R_{\ell_1\text{-ball}}$, $C = I$. -/
@[expose]
def fwiCaseEL1BallObj {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr] [Fintype ns]
    (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (tau : ℝ)
    (y : EuclideanSpace ℝ nu) : EReal :=
  fwiHelmholtzObj freqs (fun ω A ↦ lsMisfit A (D ω)) L ωs S Q
    (euclideanToFunCLM nu) (VariationalAnalysis.charIndicator (l1BallSet tau)) y

theorem fwiCaseEL1BallObj_def {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (tau : ℝ) :
    fwiCaseEL1BallObj freqs L ωs S Q D tau =
      fwiHelmholtzObj freqs (fun ω A ↦ lsMisfit A (D ω)) L ωs S Q
        (euclideanToFunCLM nu) (VariationalAnalysis.charIndicator (l1BallSet tau)) := rfl

@[simp, grind =]
theorem fwiCaseEL1BallObj_apply {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (tau : ℝ)
    (y : EuclideanSpace ℝ nu) :
    fwiCaseEL1BallObj freqs L ωs S Q D tau y =
      (classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D y.ofLp : EReal) +
        VariationalAnalysis.charIndicator (l1BallSet tau) y := by
  rw [fwiCaseEL1BallObj_def, fwiHelmholtzObj_apply, fwiHelmholtzSmoothTerm_apply,
    euclideanToFunCLM_apply, sum_lsMisfit_eq_classicLSObj]

/-- Constraint equivalence for Case E $\ell_1$-ball (Figure 2(c)): minimizing
`fwiCaseEL1BallObj` globally on `EuclideanSpace ℝ nu` is equivalent to minimizing `classicLSObj`
over `l1BallSet tau` when `0 ≤ tau`. -/
theorem isMinOn_fwiCaseEL1BallObj_iff {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu]
    [Fintype nr] [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ)
    {tau : ℝ} (htau : 0 ≤ tau) (yStar : EuclideanSpace ℝ nu) :
    IsMinOn (fwiCaseEL1BallObj freqs L ωs S Q D tau) Set.univ yStar ↔
      yStar ∈ l1BallSet tau ∧
        IsMinOn (fun y : EuclideanSpace ℝ nu ↦
          classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D y.ofLp)
          (l1BallSet tau) yStar := by
  have hfun : fwiCaseEL1BallObj freqs L ωs S Q D tau =
      fun y ↦ (classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D y.ofLp : EReal) +
        VariationalAnalysis.charIndicator (l1BallSet tau) y :=
    funext (fwiCaseEL1BallObj_apply freqs L ωs S Q D tau)
  rw [hfun]
  exact isMinOn_add_charIndicator_iff _ ((l1BallSet_nonempty_iff tau).2 htau) yStar

/-- Cases C and F (Figure 2(d) and Figure 2(f)): $\rho = \rho_{\text{student-}t}$,
$R = 0$, $C = I$. -/
@[expose]
def fwiCaseCFObj {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr] [Fintype ns]
    (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (tNu : ℝ)
    (y : EuclideanSpace ℝ nu) : EReal :=
  fwiHelmholtzObj freqs (fun ω A ↦ studentMisfit tNu A (D ω)) L ωs S Q
    (euclideanToFunCLM nu) 0 y

theorem fwiCaseCFObj_def {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (tNu : ℝ) :
    fwiCaseCFObj freqs L ωs S Q D tNu =
      fwiHelmholtzObj freqs (fun ω A ↦ studentMisfit tNu A (D ω)) L ωs S Q
        (euclideanToFunCLM nu) 0 := rfl

@[simp, grind =]
theorem fwiCaseCFObj_apply {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (tNu : ℝ)
    (y : EuclideanSpace ℝ nu) :
    fwiCaseCFObj freqs L ωs S Q D tNu y =
      ((∑ ω ∈ freqs, studentMisfit tNu
        (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) y.ofLp) (D ω) : ℝ) : EReal) := by
  rw [fwiCaseCFObj_def, fwiHelmholtzObj_apply, fwiHelmholtzSmoothTerm_apply,
    euclideanToFunCLM_apply, Pi.zero_apply, add_zero]

/-- Case D (Figure 2(e)): $\rho = \rho_{\text{student-}t}$, $R = R_{\mathrm{lasso}}$,
with linear reparametrization transform `C : EuclideanSpace ℝ d →L[ℝ] (nu → ℝ)`. -/
@[expose]
def fwiCaseDObj {ι d nu nr ns : Type*} [Fintype d] [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (tNu : ℝ)
    (C : EuclideanSpace ℝ d →L[ℝ] (nu → ℝ)) (lam : ℝ) (y : EuclideanSpace ℝ d) : EReal :=
  fwiHelmholtzObj freqs (fun ω A ↦ studentMisfit tNu A (D ω)) L ωs S Q C
    (lassoRegularizer lam) y

theorem fwiCaseDObj_def {ι d nu nr ns : Type*} [Fintype d] [Fintype nu] [DecidableEq nu]
    [Fintype nr] [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ)
    (tNu : ℝ) (C : EuclideanSpace ℝ d →L[ℝ] (nu → ℝ)) (lam : ℝ) :
    fwiCaseDObj freqs L ωs S Q D tNu C lam =
      fwiHelmholtzObj freqs (fun ω A ↦ studentMisfit tNu A (D ω)) L ωs S Q C
        (lassoRegularizer lam) := rfl

@[simp, grind =]
theorem fwiCaseDObj_apply {ι d nu nr ns : Type*} [Fintype d] [Fintype nu] [DecidableEq nu]
    [Fintype nr] [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ)
    (tNu : ℝ) (C : EuclideanSpace ℝ d →L[ℝ] (nu → ℝ)) (lam : ℝ)
    (y : EuclideanSpace ℝ d) :
    fwiCaseDObj freqs L ωs S Q D tNu C lam y =
      ((∑ ω ∈ freqs, studentMisfit tNu
        (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y)) (D ω) : ℝ) : EReal) +
        lassoRegularizer lam y := by
  rw [fwiCaseDObj_def, fwiHelmholtzObj_apply, fwiHelmholtzSmoothTerm_apply]

/-- **Simultaneous Assumption 1 for all smooth FWI misfits**: whenever every Helmholtz operator
`helmholtzMatrix L (ωs ω) (C y)` is invertible, the composite smooth objective
`fwiHelmholtzSmoothTerm` is `DifferentiableAt ℝ` at `y` for `lsMisfit`, `huberMisfit δ`,
`hybridMisfit δ`, and `studentMisfit tNu`. -/
theorem assumption1_fwiHelmholtzSmoothTerm_all_misfits {ι Y nu nr ns : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype nu] [DecidableEq nu] [Fintype nr]
    [Fintype ns] (freqs : Finset ι) {δ tNu : ℝ} (hδ : 0 < δ) (htNu : 0 < tNu)
    (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ)
    (D : ι → Matrix nr ns ℝ) (C : Y →L[ℝ] (nu → ℝ)) (y : Y)
    (hu : ∀ ω ∈ freqs, IsUnit (helmholtzMatrix L (ωs ω) (C y))) :
    DifferentiableAt ℝ
        (fwiHelmholtzSmoothTerm freqs (fun ω A ↦ lsMisfit A (D ω)) L ωs S Q C) y ∧
      DifferentiableAt ℝ
        (fwiHelmholtzSmoothTerm freqs (fun ω A ↦ huberMisfit δ A (D ω)) L ωs S Q C) y ∧
      DifferentiableAt ℝ
        (fwiHelmholtzSmoothTerm freqs (fun ω A ↦ hybridMisfit δ A (D ω)) L ωs S Q C) y ∧
      DifferentiableAt ℝ
        (fwiHelmholtzSmoothTerm freqs (fun ω A ↦ studentMisfit tNu A (D ω)) L ωs S Q C) y :=
  ⟨differentiableAt_sum_misfit_helmholtz_comp freqs (fun ω A ↦ lsMisfit A (D ω))
      (fun ω ↦ frobeniusInnerCLM ((2 : ℝ) •
        (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y) - D ω)))
      L ωs S Q C y (fun ω _ ↦ hasFDerivAt_lsMisfit _ (D ω)) hu,
    differentiableAt_sum_misfit_helmholtz_comp freqs (fun ω A ↦ huberMisfit δ A (D ω))
      (fun ω ↦ frobeniusInnerCLM (Matrix.of fun i j ↦ huberInfluence δ
        ((forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y)) i j - D ω i j)))
      L ωs S Q C y (fun ω _ ↦ hasFDerivAt_huberMisfit hδ _ (D ω)) hu,
    differentiableAt_sum_misfit_helmholtz_comp freqs (fun ω A ↦ hybridMisfit δ A (D ω))
      (fun ω ↦ frobeniusInnerCLM (Matrix.of fun i j ↦ hybridInfluence δ
        ((forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y)) i j - D ω i j)))
      L ωs S Q C y (fun ω _ ↦ hasFDerivAt_hybridMisfit hδ _ (D ω)) hu,
    differentiableAt_sum_misfit_helmholtz_comp freqs (fun ω A ↦ studentMisfit tNu A (D ω))
      (fun ω ↦ frobeniusInnerCLM (Matrix.of fun i j ↦ studentInfluence tNu
        ((forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y)) i j - D ω i j)))
      L ωs S Q C y (fun ω _ ↦ hasFDerivAt_studentMisfit htNu _ (D ω)) hu⟩

/-- **Case E PQN vs SPG contrast (`results_ext.tex:189–192`)**:
1. `lassoRegularizer lam` is finite everywhere (`≠ ⊤` and `≠ ⊥`), whereas
   `charIndicator (l1BallSet tau)` is `⊤` strictly outside `l1BallSet tau`;
2. The $\ell_1$-ball PQN subproblem admits a unique minimizer characterized by `projL1Ball tau`;
3. The Lasso PQN subproblem admits a unique minimizer characterized by
   `EuclideanSpace.softThreshold`. -/
theorem caseE_pqn_spg_contrast {d : Type*} [Fintype d] [Nonempty d]
    (q₀ : ℝ) (g : EuclideanSpace ℝ d)
    {B : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d}
    (hB_symm : ∀ u v, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ)
    (hB_coer : ∃ μ : ℝ, 0 < μ ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ)
    {tau lam : ℝ} (htau : 0 ≤ tau) (hlam : 0 ≤ lam) {γ : ℝ≥0} (hγ : 0 < γ) :
    (∀ y : EuclideanSpace ℝ d, lassoRegularizer lam y ≠ ⊤ ∧ lassoRegularizer lam y ≠ ⊥) ∧
    (∀ y : EuclideanSpace ℝ d,
      VariationalAnalysis.charIndicator (l1BallSet tau) y = ⊤ ↔ y ∉ l1BallSet tau) ∧
    (∃! yStar : EuclideanSpace ℝ d,
      IsMinOn (TauCeti.erealCompositeObj (convexQuadModel q₀ g B)
        (VariationalAnalysis.charIndicator (l1BallSet tau))) Set.univ yStar ∧
      yStar = Optimization.projL1Ball tau (yStar - (γ : ℝ) • (g + B yStar))) ∧
    (∃! yStar : EuclideanSpace ℝ d,
      IsMinOn (TauCeti.erealCompositeObj (convexQuadModel q₀ g B) (lassoRegularizer lam))
        Set.univ yStar ∧
      yStar = EuclideanSpace.softThreshold ((γ : ℝ) * lam)
        (yStar - (γ : ℝ) • (g + B yStar))) := by
  have hB_psd : ∀ v : EuclideanSpace ℝ d, 0 ≤ ⟪v, B v⟫_ℝ :=
    let ⟨μ, hμ, hco⟩ := hB_coer
    fun v ↦ le_trans (mul_nonneg hμ.le (sq_nonneg _)) (hco v)
  refine ⟨fun y ↦ ⟨?_, ?_⟩, fun y ↦ VariationalAnalysis.charIndicator_eq_top_iff, ?_, ?_⟩
  · rw [lassoRegularizer_apply]; exact EReal.coe_ne_top _
  · rw [lassoRegularizer_apply]; exact EReal.coe_ne_bot _
  · have hne := (l1BallSet_nonempty_iff (ι := d) tau).2 htau
    have hcl := isClosed_l1BallSet (ι := d) tau
    have hconv := convex_l1BallSet (ι := d) tau
    obtain ⟨yStar, hy_min, hy_uniq⟩ := existsUnique_pqnSubproblem_minimizer hB_symm hB_coer
      (isProper_charIndicator_iff.2 hne)
      (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hcl)
      (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv)
    have hfp_hilb : GameTheory.hilbertProjection (l1BallSet tau) hne hcl.isComplete hconv
        (yStar - (γ : ℝ) • (g + B yStar)) = yStar :=
      ((pqnSubproblem_charIndicator_optimality_tfae hB_symm hB_psd hne hcl hconv hγ yStar).out 1
        3).1 hy_min
    have hfp_proj : yStar = Optimization.projL1Ball tau (yStar - (γ : ℝ) • (g + B yStar)) := by
      rw [← proximalMap_charIndicator_l1Ball_eq_projL1Ball htau hγ,
        proximalMap_charIndicator_eq_hilbertProjection hne hcl hconv hγ, hfp_hilb]
    exact ⟨yStar, ⟨hy_min, hfp_proj⟩, fun z ⟨hz_min, _⟩ ↦ hy_uniq z hz_min⟩
  · obtain ⟨yStar, hy_min, hy_uniq⟩ := existsUnique_pqnSubproblem_minimizer hB_symm hB_coer
      (isProper_lassoRegularizer lam) (lowerSemicontinuous_lassoRegularizer lam)
      (convex_epigraph_lassoRegularizer hlam)
    have hfp : yStar = EuclideanSpace.softThreshold ((γ : ℝ) * lam)
        (yStar - (γ : ℝ) • (g + B yStar)) :=
      ((pqnSubproblem_lasso_optimality_tfae hB_symm hB_psd hlam hγ yStar).out 1 2).1 hy_min
    exact ⟨yStar, ⟨hy_min, hfp⟩, fun z ⟨hz_min, _⟩ ↦ hy_uniq z hz_min⟩

/-- **Lasso regularization bias (`results_ext.tex:4–5`)**: if `y_true` matches exact data
(`forwardDataMap ... (C y_true) = D ω` on `freqs`) and `classicLSObj ... 0 < lam * ∑ i, |y_true i|`,
then `0` has strictly lower Lasso objective than `y_true`, so `y_true` is not optimal. -/
theorem fwiHelmholtz_lasso_bias_zero_lt {ι d nu nr ns : Type*} [Fintype d] [Fintype nu]
    [DecidableEq nu] [Fintype nr] [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ)
    (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ)
    (C : EuclideanSpace ℝ d →L[ℝ] (nu → ℝ)) (lam : ℝ) (y_true : EuclideanSpace ℝ d)
    (htrue : ∀ ω ∈ freqs,
      forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y_true) = D ω)
    (hbnd : classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D 0 <
      lam * ∑ i : d, |y_true i|) :
    let obj := fwiHelmholtzObj freqs (fun ω A ↦ lsMisfit A (D ω)) L ωs S Q C
      (lassoRegularizer lam)
    obj 0 < obj y_true ∧ ¬ IsMinOn obj Set.univ y_true := by
  intro obj
  have h0 : obj 0 =
      (classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D 0 : EReal) := by
    simp only [obj, fwiHelmholtzObj_apply, fwiHelmholtzSmoothTerm_apply, map_zero,
      sum_lsMisfit_eq_classicLSObj, lassoRegularizer_apply, PiLp.zero_apply, abs_zero,
      Finset.sum_const_zero, mul_zero, EReal.coe_zero, add_zero]
  have htrue_ls : classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D (C y_true) = 0 :=
    (classicLSObj_eq_zero_iff freqs _ S Q D (C y_true)).2 htrue
  have hy : obj y_true = ((lam * ∑ i : d, |y_true i| : ℝ) : EReal) := by
    simp only [obj, fwiHelmholtzObj_apply, fwiHelmholtzSmoothTerm_apply,
      sum_lsMisfit_eq_classicLSObj, htrue_ls, EReal.coe_zero, zero_add, lassoRegularizer_apply]
  have hlt : obj 0 < obj y_true := by rw [h0, hy, EReal.coe_lt_coe_iff]; exact hbnd
  exact ⟨hlt, fun hmin ↦ not_lt_of_ge (isMinOn_univ_iff.1 hmin 0) hlt⟩

/-- **Existential Lasso bias witness**: whenever `y_true ≠ 0` matches exact data and `0` gives
strictly positive classic LS misfit, there exists `0 < lam` for which `0` strictly beats `y_true`
in the Lasso-regularized FWI objective. -/
theorem exists_lasso_bias_of_ne_zero {ι d nu nr ns : Type*} [Fintype d] [Fintype nu]
    [DecidableEq nu] [Fintype nr] [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ)
    (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ)
    (C : EuclideanSpace ℝ d →L[ℝ] (nu → ℝ)) (y_true : EuclideanSpace ℝ d) (hy_ne : y_true ≠ 0)
    (h0_pos : 0 < classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D 0)
    (htrue : ∀ ω ∈ freqs,
      forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) (C y_true) = D ω) :
    ∃ lam : ℝ, 0 < lam ∧
      let obj := fwiHelmholtzObj freqs (fun ω A ↦ lsMisfit A (D ω)) L ωs S Q C
        (lassoRegularizer lam)
      obj 0 < obj y_true ∧ ¬ IsMinOn obj Set.univ y_true := by
  have hsum_pos : 0 < ∑ i : d, |y_true i| := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun h0 ↦ hy_ne ?_
    ext i
    exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).1
      h0.symm i (Finset.mem_univ i))
  let lam : ℝ := (classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D 0 + 1) /
    (∑ i : d, |y_true i|)
  have hbnd : classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D 0 <
      lam * ∑ i : d, |y_true i| := by
    simp only [lam, div_mul_cancel₀ _ hsum_pos.ne']; linarith
  exact ⟨lam, div_pos (by linarith) hsum_pos,
    fwiHelmholtz_lasso_bias_zero_lt freqs L ωs S Q D C lam y_true htrue hbnd⟩

/-- **$\ell_1$-ball infeasibility and strictly positive data discrepancy (`results_ext.tex:4–5`)**:
if `y_true ∉ l1BallSet tau` (`0 ≤ tau`) is the unique noiseless fit to `D` (under injective `C`),
then `y_true` gives `⊤` while `0` is finite, and every feasible minimizer `yStar` has strictly
positive data discrepancy `0 < classicLSObj ... (C yStar)`. -/
theorem fwiHelmholtz_l1Ball_infeasible_and_nonzero_discrepancy {ι d nu nr ns : Type*}
    [Fintype d] [Fintype nu] [DecidableEq nu] [Fintype nr] [Fintype ns]
    (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ)
    (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ) (C : EuclideanSpace ℝ d →L[ℝ] (nu → ℝ))
    {tau : ℝ} (htau : 0 ≤ tau) (y_true : EuclideanSpace ℝ d) (hout : y_true ∉ l1BallSet tau)
    (hC_inj : Function.Injective C)
    (hfwd_inj : ∀ m : nu → ℝ,
      (∀ ω ∈ freqs, forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) m = D ω) →
      m = C y_true) :
    let obj := fwiHelmholtzObj freqs (fun ω A ↦ lsMisfit A (D ω)) L ωs S Q C
      (VariationalAnalysis.charIndicator (l1BallSet tau))
    (obj y_true = ⊤ ∧ obj 0 < ⊤ ∧ ¬ IsMinOn obj Set.univ y_true) ∧
      (∀ yStar : EuclideanSpace ℝ d, IsMinOn obj Set.univ yStar →
        yStar ∈ l1BallSet tau ∧
        0 < classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D (C yStar)) := by
  intro obj
  have h0_mem : (0 : EuclideanSpace ℝ d) ∈ l1BallSet tau := by
    rw [mem_l1BallSet_iff]; simpa using htau
  have hobj_0 : obj 0 =
      (classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D 0 : EReal) := by
    simp only [obj, fwiHelmholtzObj_apply, fwiHelmholtzSmoothTerm_apply, map_zero,
      sum_lsMisfit_eq_classicLSObj, VariationalAnalysis.charIndicator_of_mem h0_mem, add_zero]
  have hobj_0_lt : obj 0 < ⊤ := by rw [hobj_0]; exact EReal.coe_lt_top _
  have hobj_true : obj y_true = ⊤ := by
    simp only [obj, fwiHelmholtzObj_apply, VariationalAnalysis.charIndicator_of_notMem hout,
      EReal.coe_add_top]
  refine ⟨⟨hobj_true, hobj_0_lt, fun hmin ↦ ?_⟩, fun yStar hyStar ↦ ?_⟩
  · have hle := (isMinOn_univ_iff.1 hmin 0).trans_lt hobj_0_lt
    rw [hobj_true] at hle; exact lt_irrefl ⊤ hle
  · have hy_mem : yStar ∈ l1BallSet tau := by
      by_contra hnot
      have htop : obj yStar = ⊤ := by
        simp only [obj, fwiHelmholtzObj_apply, VariationalAnalysis.charIndicator_of_notMem hnot,
          EReal.coe_add_top]
      have hle := (isMinOn_univ_iff.1 hyStar 0).trans_lt hobj_0_lt
      rw [htop] at hle; exact lt_irrefl ⊤ hle
    refine ⟨hy_mem, lt_of_le_of_ne
      (classicLSObj_nonneg freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D (C yStar)) fun h0 ↦ ?_⟩
    have hCeq : C yStar = C y_true := hfwd_inj (C yStar)
      ((classicLSObj_eq_zero_iff freqs _ S Q D (C yStar)).1 h0.symm)
    exact hout (hC_inj hCeq ▸ hy_mem)

/-- Direct Case E specialization (`C = euclideanToFunCLM nu`) of
`fwiHelmholtz_l1Ball_infeasible_and_nonzero_discrepancy`. -/
theorem fwiCaseEL1BallObj_nonzero_discrepancy {ι nu nr ns : Type*} [Fintype nu] [DecidableEq nu]
    [Fintype nr] [Fintype ns] (freqs : Finset ι) (L : Matrix nu nu ℝ) (ωs : ι → ℝ)
    (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ) (D : ι → Matrix nr ns ℝ)
    {tau : ℝ} (htau : 0 ≤ tau) (y_true : EuclideanSpace ℝ nu) (hout : y_true ∉ l1BallSet tau)
    (hfwd_inj : ∀ m : nu → ℝ,
      (∀ ω ∈ freqs, forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) m = D ω) →
      m = y_true.ofLp) :
    fwiCaseEL1BallObj freqs L ωs S Q D tau y_true = ⊤ ∧
      (∀ yStar : EuclideanSpace ℝ nu, IsMinOn (fwiCaseEL1BallObj freqs L ωs S Q D tau)
        Set.univ yStar →
        yStar ∈ l1BallSet tau ∧
        0 < classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D yStar.ofLp) := by
  have hmain := fwiHelmholtz_l1Ball_infeasible_and_nonzero_discrepancy freqs L ωs S Q D
    (euclideanToFunCLM nu) htau y_true hout (euclideanToFunCLM_injective nu) hfwd_inj
  exact ⟨hmain.1.1, fun yStar hyStar ↦ hmain.2 yStar hyStar⟩

end FwiFormulations

end Papers.arxiv_1504_04677
