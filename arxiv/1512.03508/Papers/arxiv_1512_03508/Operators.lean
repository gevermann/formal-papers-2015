module

public import PaperLib.Statistics.Estimation.EstimatorDuality.Basic
public import PaperLib.Statistics.Estimation.EstimatorDuality.Density

import Papers.arxiv_1512_03508.CountableCounterexample
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Density

/-!
# Unbiasedness and Bayes Operators, Adjointness, and Orthogonal Decompositions

Hilbert-space formulation of mean unbiasedness and squared-error Bayes estimation following
Sections 2 and 3 (lines 85–248) of `main.tex` (`arXiv:1512.03508v1` by Siamak Noorbaloochi and
Glen Meeden, distributed under CC0 1.0).

## Main declarations

In namespace `Papers.arxiv_1512_03508`:
- **Spaces, marginals, and moments**: `jointSpace`, `paramSpace`, `dataSpace`,
  `isClosed_range_paramLiftL2`, `isClosed_range_dataLiftL2`,
  `jointModelMeasure_densityPrior_densityKernel_eq`, `memLp_jointSpace_density_iff`,
  `inner_jointSpace_density_eq_integral`, `ae_memLp_two_of_memLp_marginal`,
  `integral_unbiasedOp_eq_marginal`, `memLp_two_of_ae_eq_integral_kernel`,
  `ae_integrable_mul_likelihood_of_memLp_sq`, `ae_integrable_sq_likelihood_of_memLp_joint`,
  `ae_integrable_mul_likelihood`, `bayesRisk_eq_integral_joint`, `bayesRisk_density_eq_integral`.
- **Variational characterizations, adjointness, and prior independence**:
  `unbiasedOp_eq_iff_isMin_bayesRisk`, `unbiasedOp_eq_iff_forall_bayesRisk_le`,
  `bayesOp_eq_iff_isMin_bayesRisk`, `bayesOp_eq_iff_forall_bayesRisk_le`,
  `unbiasedOp_eq_iff_ae_eq_integral`, `unbiasedOp_density_eq_iff`,
  `bayesOp_eq_iff_ae_eq_integral_posterior`, `bayesOp_density_eq_iff`, `adjoint_relation`,
  `adjoint_relation_density_integral`, `unbiasedOp_prior_independent`,
  `unbiasedOp_ae_eq_of_absolutelyContinuous`, `unbiasedOp_density_ae_eq_of_ae_pos`.
- **Orthogonal decompositions and range–kernel duality**:
  `isCompl_topologicalClosure_range_unbiasedOp_ker`,
  `isCompl_topologicalClosure_range_bayesOp_ker`, `param_orthogonal_decomp`,
  `data_orthogonal_decomp`, `bayesOp_eq_bayesOp_proj`,
  `topologicalClosure_range_unbiasedOp_eq_top_iff_ker_eq_bot`,
  `topologicalClosure_range_bayesOp_eq_top_iff_ker_eq_bot`, `param_orthogonal_decomp_of_isClosed`,
  `data_orthogonal_decomp_of_isClosed`, `range_unbiasedOp_eq_top_iff_of_isClosed`,
  `range_bayesOp_eq_top_iff_of_isClosed`, `param_orthogonal_decomp_of_finiteDimensional`,
  `data_orthogonal_decomp_of_finiteDimensional`, `range_unbiasedOp_eq_top_iff_of_finiteDimensional`,
  `range_bayesOp_eq_top_iff_of_finiteDimensional`, `exists_counterexample_unclosed_range`.

## Source correspondence

From `main.tex` (`arXiv:1512.03508v1`):
- Section 2 (lines 85–138): model spaces $\mathcal{H}_\pi$, $\Gamma_\pi$, $\Delta_m$, moment
  finiteness for $\delta \in \Delta_m$, likelihood integrability, and Bayes risk as $L^2(P_\pi)$
  distance.
- Section 2–3 (lines 141–192): variational and integral characterizations of $\mathcal{U}$ and
  $\mathcal{B}_\pi$, adjoint identity (Equation `(1)`), density-integral proof, and prior
  independence of $\mathcal{U}$.
- Section 3 (lines 193–248): orthogonal decompositions (Equations `(2)`–`(5)`), Bayes-rule
  projection invariance, density–injectivity equivalences, closed-range / finite-dimensional
  versions, and non-closed dense-range counterexample (`exists_counterexample_unclosed_range`).
  In general infinite-dimensional Hilbert spaces, Equations `(2)`–`(3)` require topological
  closures on $\mathcal{R}(\mathcal{U})$ and $\mathcal{R}(\mathcal{B}_\pi)$, or explicit
  closed-range / finite-dimensional hypotheses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1512_03508

/-! ### Paper Hilbert spaces, marginals, and moment finiteness -/

section Spaces

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Joint Hilbert space $L^2(P_\pi)$ of square-integrable functions of $(x, \theta)$. -/
abbrev jointSpace (π : Measure Θ) (P : Kernel Θ X) : Type _ := Lp ℝ 2 (jointModelMeasure π P)

/-- Parameter Hilbert space $L^2(\pi)$ of square-integrable estimands. -/
abbrev paramSpace (π : Measure Θ) : Type _ := Lp ℝ 2 π

/-- Data Hilbert space $L^2(m)$ of square-integrable estimators under $m = P \circ \pi$. -/
abbrev dataSpace (π : Measure Θ) (P : Kernel Θ X) : Type _ := Lp ℝ 2 (marginalModelMeasure π P)

/-- Definitional unfolding of `jointSpace`. -/
theorem jointSpace_def (π : Measure Θ) (P : Kernel Θ X) :
    jointSpace π P = Lp ℝ 2 (jointModelMeasure π P) := rfl

/-- Definitional unfolding of `paramSpace`. -/
theorem paramSpace_def (π : Measure Θ) : paramSpace π = Lp ℝ 2 π := rfl

/-- Definitional unfolding of `dataSpace`. -/
theorem dataSpace_def (π : Measure Θ) (P : Kernel Θ X) :
    dataSpace π P = Lp ℝ 2 (marginalModelMeasure π P) := rfl

/-- The parameter subspace embedded via `paramLiftL2 π P` is closed in `jointSpace π P`. -/
theorem isClosed_range_paramLiftL2 (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] : IsClosed ((paramLiftL2 π P).toLinearMap.range : Set (jointSpace π P)) :=
  (paramLiftL2 π P).isometry.isClosedEmbedding.isClosed_range

/-- The data subspace embedded via `dataLiftL2 π P` is closed in `jointSpace π P`. -/
theorem isClosed_range_dataLiftL2 (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] : IsClosed ((dataLiftL2 π P).toLinearMap.range : Set (jointSpace π P)) :=
  (dataLiftL2 π P).isometry.isClosedEmbedding.isClosed_range

end Spaces

section DensityJoint

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [SFinite μ] {ν : Measure Θ} [SFinite ν]
  {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
  {π_d : Θ → ℝ} (hπ : Measurable π_d) (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (hπ_int : Integrable π_d ν)

private lemma isFiniteMeasure_densityPrior' {ν : Measure Θ} {π_d : Θ → ℝ}
    (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (hπ_int : Integrable π_d ν) :
    IsFiniteMeasure (densityPrior ν π_d) :=
  ⟨by
    rw [densityPrior_def, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hπ_int (ae_of_all _ hπ_nonneg)]
    exact ENNReal.ofReal_lt_top⟩

include hp hp_nonneg hπ hπ_nonneg hπ_int

omit hp_nonneg in
/-- In a dominated model, `jointModelMeasure (densityPrior ν π_d) (densityKernel μ p)` has
joint density `(x, θ) ↦ p θ x * π_d θ` relative to `μ.prod ν`. -/
theorem jointModelMeasure_densityPrior_densityKernel_eq :
    jointModelMeasure (densityPrior ν π_d) (densityKernel μ p) =
      (μ.prod ν).withDensity fun z : X × Θ ↦ ENNReal.ofReal (p z.2 z.1 * π_d z.2) := by
  have hfin := isFiniteMeasure_densityPrior' hπ_nonneg hπ_int
  ext E hE
  rw [jointModelMeasure_def, Measure.map_apply measurable_swap hE,
    Measure.compProd_apply (measurable_swap hE), withDensity_apply _ hE]
  have hkern : ∀ θ, densityKernel μ p θ (Prod.mk θ ⁻¹' (Prod.swap ⁻¹' E)) =
      ∫⁻ x, E.indicator (fun z : X × Θ ↦ ENNReal.ofReal (p z.2 z.1)) (x, θ) ∂μ := fun θ ↦ by
    have hEθ : MeasurableSet (Prod.mk θ ⁻¹' (Prod.swap ⁻¹' E)) :=
      measurable_prodMk_left (measurable_swap hE)
    rw [densityKernel_apply hp θ, withDensity_apply _ hEθ, ← lintegral_indicator hEθ]
    exact lintegral_congr fun x ↦ by by_cases hx : (x, θ) ∈ E <;> simp [hx]
  have hind : Measurable fun z : X × Θ ↦ E.indicator (fun w ↦ ENNReal.ofReal (p w.2 w.1)) z :=
    (hp.comp measurable_swap).ennreal_ofReal.indicator hE
  have hind2 : Measurable fun z : X × Θ ↦
      E.indicator (fun w : X × Θ ↦ ENNReal.ofReal (p w.2 w.1 * π_d w.2)) z :=
    ((hp.comp measurable_swap).mul (hπ.comp measurable_snd)).ennreal_ofReal.indicator hE
  simp_rw [hkern]
  rw [densityPrior_def, lintegral_withDensity_eq_lintegral_mul _ hπ.ennreal_ofReal
    hind.lintegral_prod_left']
  simp only [Pi.mul_apply]
  have hswap : ∫⁻ θ, ENNReal.ofReal (π_d θ) *
      ∫⁻ x, E.indicator (fun w : X × Θ ↦ ENNReal.ofReal (p w.2 w.1)) (x, θ) ∂μ ∂ν =
      ∫⁻ θ, ∫⁻ x, E.indicator (fun w : X × Θ ↦ ENNReal.ofReal (p w.2 w.1 * π_d w.2)) (x, θ)
        ∂μ ∂ν := lintegral_congr fun θ ↦ by
    have hind_θ : Measurable fun x ↦
        E.indicator (fun w : X × Θ ↦ ENNReal.ofReal (p w.2 w.1)) (x, θ) :=
      hind.comp measurable_prodMk_right
    rw [← lintegral_const_mul _ hind_θ]
    exact lintegral_congr fun x ↦ by
      by_cases hx : (x, θ) ∈ E <;> simp [hx, mul_comm (p θ x), ENNReal.ofReal_mul (hπ_nonneg θ)]
  rw [hswap, ← lintegral_prod_symm' _ hind2, lintegral_indicator hE]

omit [SFinite ν] hp_nonneg hπ_nonneg hπ_int in
private lemma measurable_jointDensity : Measurable fun z : X × Θ ↦ p z.2 z.1 * π_d z.2 :=
  (hp.comp measurable_swap).mul (hπ.comp measurable_snd)

omit [SFinite μ] [SFinite ν] hp hπ hπ_int in
private lemma ae_nonneg_jointDensity : 0 ≤ᵐ[μ.prod ν] fun z : X × Θ ↦ p z.2 z.1 * π_d z.2 :=
  ae_of_all _ fun z ↦ mul_nonneg (hp_nonneg z.2 z.1) (hπ_nonneg z.2)

private lemma integrable_jointModelMeasure_iff {f : X × Θ → ℝ} :
    Integrable f (jointModelMeasure (densityPrior ν π_d) (densityKernel μ p)) ↔
      Integrable (fun z : X × Θ ↦ f z * (p z.2 z.1 * π_d z.2)) (μ.prod ν) := by
  rw [jointModelMeasure_densityPrior_densityKernel_eq (μ := μ) (ν := ν) hp hπ hπ_nonneg hπ_int,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_jointDensity hp hπ).aemeasurable (ae_nonneg_jointDensity hp_nonneg hπ_nonneg)]
  simp_rw [smul_eq_mul, mul_comm (p _ _ * π_d _)]

private lemma integral_jointModelMeasure_density (f : X × Θ → ℝ) :
    ∫ z, f z ∂(jointModelMeasure (densityPrior ν π_d) (densityKernel μ p)) =
      ∫ z : X × Θ, f z * (p z.2 z.1 * π_d z.2) ∂(μ.prod ν) := by
  rw [jointModelMeasure_densityPrior_densityKernel_eq (μ := μ) (ν := ν) hp hπ hπ_nonneg hπ_int,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_jointDensity hp hπ).aemeasurable (ae_nonneg_jointDensity hp_nonneg hπ_nonneg)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [smul_eq_mul]; ring)

private lemma ae_eq_mul_density_of_ae_joint {f g : X × Θ → ℝ}
    (h : f =ᵐ[jointModelMeasure (densityPrior ν π_d) (densityKernel μ p)] g) :
    (fun z : X × Θ ↦ f z * (p z.2 z.1 * π_d z.2)) =ᵐ[μ.prod ν]
      fun z ↦ g z * (p z.2 z.1 * π_d z.2) := by
  rw [jointModelMeasure_densityPrior_densityKernel_eq (μ := μ) (ν := ν) hp hπ hπ_nonneg hπ_int,
    EventuallyEq, ae_withDensity_iff (measurable_jointDensity hp hπ).ennreal_ofReal] at h
  filter_upwards [h] with z hz
  by_cases h0 : p z.2 z.1 * π_d z.2 = 0
  · simp [h0]
  · rw [hz (ENNReal.ofReal_pos.mpr
      ((mul_nonneg (hp_nonneg z.2 z.1) (hπ_nonneg z.2)).lt_of_ne' h0)).ne']

/-- Membership of `h : X × Θ → ℝ` in `jointSpace (densityPrior ν π_d) (densityKernel μ p)`
characterized by integrability of `h(x, θ)^2 * p θ x * π_d θ` against `μ.prod ν`. -/
theorem memLp_jointSpace_density_iff {h : X × Θ → ℝ} :
    MemLp h 2 (jointModelMeasure (densityPrior ν π_d) (densityKernel μ p)) ↔
      AEStronglyMeasurable h (jointModelMeasure (densityPrior ν π_d) (densityKernel μ p)) ∧
        Integrable (fun z : X × Θ ↦ h z ^ 2 * (p z.2 z.1 * π_d z.2)) (μ.prod ν) :=
  ⟨fun hh ↦ ⟨hh.aestronglyMeasurable,
    (integrable_jointModelMeasure_iff hp hp_nonneg hπ hπ_nonneg hπ_int).mp hh.integrable_sq⟩,
    fun ⟨hm, hint⟩ ↦ (memLp_two_iff_integrable_sq hm).mpr
      ((integrable_jointModelMeasure_iff hp hp_nonneg hπ hπ_nonneg hπ_int).mpr hint)⟩

/-- Inner product on `jointSpace (densityPrior ν π_d) (densityKernel μ p)` as a double integral
against `p θ x * π_d θ`. -/
theorem inner_jointSpace_density_eq_integral
    (hp_int : ∀ θ, Integrable (p θ) μ) (hp_eq : ∀ θ, ∫ x, p θ x ∂μ = 1)
    (hπ_eq : ∫ θ, π_d θ ∂ν = 1)
    (h₁ h₂ : jointSpace (densityPrior ν π_d) (densityKernel μ p)) :
    ⟪h₁, h₂⟫_ℝ = ∫ z : X × Θ, h₁ z * h₂ z * (p z.2 z.1 * π_d z.2) ∂(μ.prod ν) ∧
      ⟪h₁, h₂⟫_ℝ = ∫ θ, ∫ x, h₁ (x, θ) * h₂ (x, θ) * p θ x * π_d θ ∂μ ∂ν := by
  have hprob := isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq
  have hmark := isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq
  have hint_prod : Integrable (fun z : X × Θ ↦ h₁ z * h₂ z * (p z.2 z.1 * π_d z.2))
      (μ.prod ν) :=
    (integrable_jointModelMeasure_iff hp hp_nonneg hπ hπ_nonneg hπ_int).mp
      ((Lp.memLp h₁).integrable_mul (Lp.memLp h₂))
  have h1 : ⟪h₁, h₂⟫_ℝ = ∫ z : X × Θ, h₁ z * h₂ z * (p z.2 z.1 * π_d z.2) ∂(μ.prod ν) := by
    rw [L2.inner_def, integral_jointModelMeasure_density hp hp_nonneg hπ hπ_nonneg hπ_int]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring)
  refine ⟨h1, h1.trans ?_⟩
  rw [integral_prod_symm _ hint_prod]; simp_rw [mul_assoc]

end DensityJoint

section MomentsAndRisk

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Every `δ ∈ dataSpace π P` is square-integrable and integrable under `P θ` for `π`-a.e. `θ`.
-/
theorem ae_memLp_two_of_memLp_marginal (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (δ : dataSpace π P) :
    (∀ᵐ θ ∂π, MemLp (δ : X → ℝ) 2 (P θ)) ∧ (∀ᵐ θ ∂π, Integrable (δ : X → ℝ) (P θ)) := by
  have hsq : Integrable (fun x ↦ (δ : X → ℝ) x ^ 2) (P ∘ₘ π) := by
    rw [← marginalModelMeasure_def]; exact (Lp.memLp δ).integrable_sq
  exact ⟨(Measure.ae_integrable_of_integrable_comp hsq).mono fun _ hθ ↦
    (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable δ).aestronglyMeasurable).mpr hθ,
    ae_integrable_of_memLp_marginal (Lp.memLp δ)⟩

/-- Integrating `unbiasedOp π P δ` against `π` equals the marginal expectation of `δ`. -/
theorem integral_unbiasedOp_eq_marginal (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (δ : dataSpace π P) :
    ∫ θ, (unbiasedOp π P δ : Θ → ℝ) θ ∂π = ∫ x, (δ : X → ℝ) x ∂(marginalModelMeasure π P) := by
  have hint : Integrable (δ : X → ℝ) (P ∘ₘ π) := by
    rw [← marginalModelMeasure_def]; exact (Lp.memLp δ).integrable one_le_two
  have hint_cp := (Measure.integrable_compProd_snd_iff hint.aestronglyMeasurable).mpr hint
  have hsnd : marginalModelMeasure π P = (π ⊗ₘ P).map Prod.snd :=
    (marginalModelMeasure_def π P).trans (Measure.snd_compProd (μ := π) (κ := P)).symm
  exact (integral_congr_ae (coeFn_unbiasedOp_ae_eq_integral π P δ)).trans
    ((Measure.integral_compProd hint_cp).symm.trans
      ((integral_map measurable_snd.aemeasurable (hsnd ▸ hint.aestronglyMeasurable)).symm.trans
        (congrArg (fun m ↦ ∫ x, (δ : X → ℝ) x ∂m) hsnd).symm))

/-- Any function agreeing `π`-a.e. with `θ ↦ ∫ x, δ x ∂(P θ)` for `δ ∈ dataSpace π P` lies in
`L²(π)`. -/
theorem memLp_two_of_ae_eq_integral_kernel {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] (δ : dataSpace π P) {γ : Θ → ℝ}
    (hγ : γ =ᵐ[π] fun θ ↦ ∫ x, (δ : X → ℝ) x ∂(P θ)) : MemLp γ 2 π :=
  (memLp_integral_kernel_of_memLp_marginal (Lp.memLp δ)).ae_eq hγ.symm

/-- If the likelihood slice `θ ↦ p θ x` lies in `L²(π_d ν)` for `μ`-a.e. `x`, then by
Cauchy–Schwarz/Hölder `θ ↦ γ θ * p θ x * π_d θ` is `ν`-integrable for `μ`-a.e. `x` for every
`γ ∈ L²(π_d ν)`. -/
theorem ae_integrable_mul_likelihood_of_memLp_sq {μ : Measure X} {ν : Measure Θ}
    {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p))
    {π_d : Θ → ℝ} (hπ : Measurable π_d) (hπ_nonneg : ∀ θ, 0 ≤ π_d θ)
    (hp_sq : ∀ᵐ x ∂μ, Integrable (fun θ ↦ p θ x ^ 2 * π_d θ) ν)
    {γ : Θ → ℝ} (hγ : MemLp γ 2 (densityPrior ν π_d)) :
    ∀ᵐ x ∂μ, Integrable (fun θ ↦ γ θ * p θ x * π_d θ) ν := by
  filter_upwards [hp_sq] with x hx
  have hp_meas : Measurable fun θ ↦ p θ x := hp.comp measurable_prodMk_right
  have hp_mem : MemLp (fun θ ↦ p θ x) 2 (densityPrior ν π_d) := by
    rw [memLp_two_iff_integrable_sq hp_meas.aestronglyMeasurable,
      integrable_densityPrior_iff hπ hπ_nonneg]
    exact hx
  exact (integrable_densityPrior_iff hπ hπ_nonneg).mp (hγ.integrable_mul hp_mem)

/-- If `p` lies in `jointSpace (densityPrior ν π_d) (densityKernel μ p)`, then the slices
`θ ↦ p θ x ^ 2 * π_d θ` are `ν`-integrable for `μ`-almost every `x`. -/
theorem ae_integrable_sq_likelihood_of_memLp_joint {μ : Measure X} [SFinite μ] {ν : Measure Θ}
    [SFinite ν] {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ x, 0 ≤ p θ x) {π_d : Θ → ℝ} (hπ : Measurable π_d)
    (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (hπ_int : Integrable π_d ν)
    (hp_joint : MemLp (fun z : X × Θ ↦ p z.2 z.1) 2
      (jointModelMeasure (densityPrior ν π_d) (densityKernel μ p))) :
    ∀ᵐ x ∂μ, Integrable (fun θ ↦ p θ x ^ 2 * π_d θ) ν := by
  have h3 := ((memLp_jointSpace_density_iff hp hp_nonneg hπ hπ_nonneg hπ_int).mp hp_joint).2
  filter_upwards [h3.prod_right_ae] with x hx
  refine (hπ_int.add hx).mono'
    (((hp.comp measurable_prodMk_right).pow_const 2).mul hπ).aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  have hsq : p θ x ^ 2 ≤ 1 + p θ x ^ 3 := by
    rcases le_or_gt (p θ x) 1 with h1 | h1 <;> nlinarith [hp_nonneg θ x, sq_nonneg (p θ x)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hπ_nonneg θ))]
  calc p θ x ^ 2 * π_d θ ≤ (1 + p θ x ^ 3) * π_d θ := mul_le_mul_of_nonneg_right hsq (hπ_nonneg θ)
    _ = π_d θ + p θ x ^ 2 * (p θ x * π_d θ) := by ring

/-- Unconditionally (without square-integrability of `p`), for any `γ ∈ L²(densityPrior ν π_d)`,
`θ ↦ γ θ * p θ x * π_d θ` is `ν`-integrable for `μ`-almost every `x`. -/
theorem ae_integrable_mul_likelihood {μ : Measure X} [SFinite μ] {ν : Measure Θ} [SFinite ν]
    {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    (hp_int : ∀ θ, Integrable (p θ) μ) (hp_eq : ∀ θ, ∫ x, p θ x ∂μ = 1)
    {π_d : Θ → ℝ} (hπ : Measurable π_d) (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (hπ_int : Integrable π_d ν)
    {γ : Θ → ℝ} (hγ : MemLp γ 2 (densityPrior ν π_d)) :
    ∀ᵐ x ∂μ, Integrable (fun θ ↦ γ θ * p θ x * π_d θ) ν := by
  have hfin := isFiniteMeasure_densityPrior' hπ_nonneg hπ_int
  have hγ_int : Integrable γ (densityPrior ν π_d) := hγ.integrable one_le_two
  let γ' := hγ_int.aestronglyMeasurable.mk γ
  have hγ_ae : γ =ᵐ[densityPrior ν π_d] γ' := hγ_int.aestronglyMeasurable.ae_eq_mk
  have hmul_ae : (fun θ ↦ γ θ * π_d θ) =ᵐ[ν] fun θ ↦ γ' θ * π_d θ := by
    rw [densityPrior_def, EventuallyEq, ae_withDensity_iff hπ.ennreal_ofReal] at hγ_ae
    filter_upwards [hγ_ae] with θ hθ
    by_cases h0 : π_d θ = 0
    · simp [h0]
    · exact congrArg (· * π_d θ) (hθ (ENNReal.ofReal_pos.mpr ((hπ_nonneg θ).lt_of_ne' h0)).ne')
  have hnorm_int : Integrable (fun θ ↦ ‖γ' θ‖ * π_d θ) ν :=
    (integrable_densityPrior_iff hπ hπ_nonneg).mp (hγ_int.congr hγ_ae).norm
  have hprod : Integrable (fun z : X × Θ ↦ γ' z.2 * (p z.2 z.1 * π_d z.2)) (μ.prod ν) := by
    rw [integrable_prod_iff']
    · refine ⟨ae_of_all _ fun θ ↦ ((hp_int θ).const_mul (γ' θ * π_d θ)).congr
        (ae_of_all _ fun x ↦ by ring), ?_⟩
      have heq : (fun θ ↦ ∫ x, ‖γ' θ * (p θ x * π_d θ)‖ ∂μ) = fun θ ↦ ‖γ' θ‖ * π_d θ := by
        ext θ
        have hnorm : (fun x ↦ ‖γ' θ * (p θ x * π_d θ)‖) = fun x ↦ (‖γ' θ‖ * π_d θ) * p θ x := by
          ext x; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nonneg θ x),
            abs_of_nonneg (hπ_nonneg θ), Real.norm_eq_abs]; ring
        rw [hnorm, integral_const_mul, hp_eq θ, mul_one]
      rwa [heq]
    · exact ((hγ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).mul
        ((hp.comp measurable_swap).mul (hπ.comp measurable_snd))).aestronglyMeasurable
  exact hprod.prod_right_ae.mono fun x hx ↦
    hx.congr (hmul_ae.mono fun θ hθ ↦ by dsimp only; linear_combination -p θ x * hθ)

private lemma integrable_bayesRisk_integrand (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (δ : dataSpace π P) (γ : paramSpace π) :
    Integrable (fun p : X × Θ ↦ (δ p.1 - γ p.2) ^ 2) (jointModelMeasure π P) := by
  have hdiff : ((dataLiftL2 π P δ - paramLiftL2 π P γ : jointSpace π P) : X × Θ → ℝ) =ᵐ[
      jointModelMeasure π P] fun p ↦ δ p.1 - γ p.2 := by
    filter_upwards [Lp.coeFn_sub (dataLiftL2 π P δ) (paramLiftL2 π P γ),
      coeFn_dataLiftL2 π P δ, coeFn_paramLiftL2 π P γ] with p hp h1 h2
    rw [hp, Pi.sub_apply, h1, h2]
  exact (Lp.memLp (dataLiftL2 π P δ - paramLiftL2 π P γ)).integrable_sq.congr
    (hdiff.mono fun p hp ↦ by dsimp only; rw [hp])

/-- Joint and iterated-integral representations of squared-error Bayes risk. -/
theorem bayesRisk_eq_integral_joint (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (δ : dataSpace π P) (γ : paramSpace π) :
    bayesRiskL2 π P δ γ = ∫ p : X × Θ, (δ p.1 - γ p.2) ^ 2 ∂(jointModelMeasure π P) ∧
      bayesRiskL2 π P δ γ = ∫ θ, ∫ x, (δ x - γ θ) ^ 2 ∂(P θ) ∂π := by
  have h1 := bayesRiskL2_eq_integral π P δ γ
  have hint := integrable_bayesRisk_integrand π P δ γ
  have hint_cp : Integrable (fun q : Θ × X ↦ (δ q.2 - γ q.1) ^ 2) (π ⊗ₘ P) := by
    rw [jointModelMeasure_def] at hint
    simpa [Function.comp_def] using (integrable_map_measure hint.aestronglyMeasurable
      measurable_swap.aemeasurable).mp hint
  refine ⟨h1, h1.trans ?_⟩
  rw [jointModelMeasure_def, integral_map measurable_swap.aemeasurable hint.aestronglyMeasurable]
  exact Measure.integral_compProd hint_cp

/-- Dominated density-integral representations of squared-error Bayes risk. -/
theorem bayesRisk_density_eq_integral {μ : Measure X} [SFinite μ] {ν : Measure Θ} [SFinite ν]
    {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    (hp_int : ∀ θ, Integrable (p θ) μ) (hp_eq : ∀ θ, ∫ x, p θ x ∂μ = 1)
    {π_d : Θ → ℝ} (hπ : Measurable π_d) (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (hπ_int : Integrable π_d ν)
    (hπ_eq : ∫ θ, π_d θ ∂ν = 1)
    (δ : dataSpace (densityPrior ν π_d) (densityKernel μ p))
    (γ : paramSpace (densityPrior ν π_d)) :
    @bayesRiskL2 _ _ _ _ (densityPrior ν π_d)
        (isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq)
        (densityKernel μ p) (isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq)
        δ γ =
      ∫ z : X × Θ, (δ z.1 - γ z.2) ^ 2 * (p z.2 z.1 * π_d z.2) ∂(μ.prod ν) ∧
    @bayesRiskL2 _ _ _ _ (densityPrior ν π_d)
        (isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq)
        (densityKernel μ p) (isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq)
        δ γ =
      ∫ θ, ∫ x, (δ x - γ θ) ^ 2 * p θ x * π_d θ ∂μ ∂ν := by
  have hprob := isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq
  have hmark := isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq
  let π := densityPrior ν π_d; let P := densityKernel μ p
  have hint_prod : Integrable (fun z : X × Θ ↦ (δ z.1 - γ z.2) ^ 2 * (p z.2 z.1 * π_d z.2))
      (μ.prod ν) :=
    (integrable_jointModelMeasure_iff hp hp_nonneg hπ hπ_nonneg hπ_int).mp
      (integrable_bayesRisk_integrand π P δ γ)
  have h1 : bayesRiskL2 π P δ γ =
      ∫ z : X × Θ, (δ z.1 - γ z.2) ^ 2 * (p z.2 z.1 * π_d z.2) ∂(μ.prod ν) := by
    rw [bayesRiskL2_eq_integral,
      integral_jointModelMeasure_density hp hp_nonneg hπ hπ_nonneg hπ_int]
  refine ⟨h1, h1.trans ?_⟩
  rw [integral_prod_symm _ hint_prod]; simp_rw [mul_assoc]

end MomentsAndRisk

/-! ### Operators, adjointness, and prior independence -/

section OperatorsAndAdjoint

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]

/-- Variational infimum characterization of the unbiasedness operator `unbiasedOp π P`. -/
theorem unbiasedOp_eq_iff_isMin_bayesRisk (δ : dataSpace π P) (γ : paramSpace π) :
    unbiasedOp π P δ = γ ↔
      bayesRiskL2 π P δ γ = ⨅ γ' : paramSpace π, bayesRiskL2 π P δ γ' :=
  (bayesRiskL2_eq_iInf_param_iff π P δ γ).symm

/-- Global minimizer characterization of `unbiasedOp π P`. -/
theorem unbiasedOp_eq_iff_forall_bayesRisk_le (δ : dataSpace π P) (γ : paramSpace π) :
    unbiasedOp π P δ = γ ↔ ∀ γ' : paramSpace π, bayesRiskL2 π P δ γ ≤ bayesRiskL2 π P δ γ' :=
  (forall_bayesRiskL2_le_iff_eq_unbiasedOp π P δ γ).symm

/-- Variational infimum characterization of the Bayes operator `bayesOp π P`. -/
theorem bayesOp_eq_iff_isMin_bayesRisk (γ : paramSpace π) (δ : dataSpace π P) :
    bayesOp π P γ = δ ↔
      bayesRiskL2 π P δ γ = ⨅ δ' : dataSpace π P, bayesRiskL2 π P δ' γ :=
  (bayesRiskL2_eq_iInf_data_iff π P δ γ).symm

/-- Global minimizer characterization of `bayesOp π P`. -/
theorem bayesOp_eq_iff_forall_bayesRisk_le (γ : paramSpace π) (δ : dataSpace π P) :
    bayesOp π P γ = δ ↔ ∀ δ' : dataSpace π P, bayesRiskL2 π P δ γ ≤ bayesRiskL2 π P δ' γ :=
  (forall_bayesRiskL2_le_iff_eq_bayesOp π P δ γ).symm

/-- Integral characterization of `unbiasedOp π P δ = γ` via `π`-a.e. equality. -/
theorem unbiasedOp_eq_iff_ae_eq_integral (δ : dataSpace π P) (γ : paramSpace π) :
    unbiasedOp π P δ = γ ↔ (γ : Θ → ℝ) =ᵐ[π] fun θ ↦ ∫ x, (δ : X → ℝ) x ∂(P θ) := by
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ h.symm.trans (coeFn_unbiasedOp_ae_eq_integral π P δ),
    fun h ↦ (coeFn_unbiasedOp_ae_eq_integral π P δ).trans h.symm⟩

/-- Posterior-kernel integral characterization of `bayesOp π P γ = δ` on standard Borel spaces. -/
theorem bayesOp_eq_iff_ae_eq_integral_posterior [StandardBorelSpace Θ] [Nonempty Θ]
    (γ : paramSpace π) (δ : dataSpace π P) :
    bayesOp π P γ = δ ↔
      (δ : X → ℝ) =ᵐ[marginalModelMeasure π P] fun x ↦ ∫ θ, (γ : Θ → ℝ) θ ∂((P†π) x) := by
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ h.symm.trans (coeFn_bayesOp_ae_eq_integral_posterior π P γ),
    fun h ↦ (coeFn_bayesOp_ae_eq_integral_posterior π P γ).trans h.symm⟩

/-- Adjoint duality equation `(γ, U δ)_π = (B_π γ, δ)_m`. -/
theorem adjoint_relation (γ : paramSpace π) (δ : dataSpace π P) :
    ⟪γ, unbiasedOp π P δ⟫_ℝ = ⟪bayesOp π P γ, δ⟫_ℝ :=
  inner_unbiasedOp_eq_inner_bayesOp π P γ δ

end OperatorsAndAdjoint

section DensityOperators

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [SFinite μ] {ν : Measure Θ}
  {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
  (hp_int : ∀ θ, Integrable (p θ) μ) (hp_eq : ∀ θ, ∫ x, p θ x ∂μ = 1)
  {π_d : Θ → ℝ} (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (hπ_int : Integrable π_d ν)
  (hπ_eq : ∫ θ, π_d θ ∂ν = 1)

/-- Density-integral characterization of `unbiasedOp` in a dominated model. -/
theorem unbiasedOp_density_eq_iff
    (δ : dataSpace (densityPrior ν π_d) (densityKernel μ p))
    (γ : paramSpace (densityPrior ν π_d)) :
    (@unbiasedOp _ _ _ _ (densityPrior ν π_d)
        (isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq)
        (densityKernel μ p) (isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq)
        δ = γ) ↔
      (γ : Θ → ℝ) =ᵐ[densityPrior ν π_d] fun θ ↦ ∫ x, (δ : X → ℝ) x * p θ x ∂μ := by
  have hae := coeFn_unbiasedOp_density_ae_eq_integral hp hp_nonneg hp_int hp_eq
    hπ_nonneg hπ_int hπ_eq δ
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ h.symm.trans hae, fun h ↦ hae.trans h.symm⟩

section Dominated

variable [SFinite ν]

/-- Posterior-density integral characterization of `bayesOp` in a dominated model. -/
theorem bayesOp_density_eq_iff (hπ : Measurable π_d)
    (γ : paramSpace (densityPrior ν π_d))
    (δ : dataSpace (densityPrior ν π_d) (densityKernel μ p)) :
    (@bayesOp _ _ _ _ (densityPrior ν π_d)
        (isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq)
        (densityKernel μ p) (isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq)
        γ = δ) ↔
      (δ : X → ℝ) =ᵐ[marginalModelMeasure (densityPrior ν π_d) (densityKernel μ p)]
        fun x ↦ ∫ θ, (γ : Θ → ℝ) θ * posteriorDensity ν p π_d x θ ∂ν := by
  have hae := coeFn_bayesOp_density_ae_eq_integral hp hp_nonneg hp_int hp_eq
    hπ hπ_nonneg hπ_int hπ_eq γ
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ h.symm.trans hae, fun h ↦ hae.trans h.symm⟩

/-- Explicit density-integral verification of `(γ, U δ)_π = (B_π γ, δ)_m` via Fubini's theorem
and Bayes' posterior density formula. -/
theorem adjoint_relation_density_integral (hπ : Measurable π_d)
    (γ : paramSpace (densityPrior ν π_d))
    (δ : dataSpace (densityPrior ν π_d) (densityKernel μ p)) :
    let π := densityPrior ν π_d; let P := densityKernel μ p
    let I₁ := ∫ θ, γ θ * (∫ x, δ x * p θ x ∂μ) * π_d θ ∂ν
    let I₂ := ∫ x, δ x * (∫ θ, γ θ * p θ x * π_d θ ∂ν) ∂μ
    let I₃ := ∫ x, δ x * (∫ θ, γ θ * posteriorDensity ν p π_d x θ ∂ν) *
      marginalDensity ν p π_d x ∂μ
    ⟪γ, @unbiasedOp _ _ _ _ π
      (isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq)
      P (isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq) δ⟫_ℝ = I₁ ∧
    I₁ = I₂ ∧ I₂ = I₃ ∧
    I₃ = ⟪@bayesOp _ _ _ _ π
      (isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq)
      P (isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq) γ, δ⟫_ℝ := by
  have hprob := isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq
  have hmark := isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq
  let π := densityPrior ν π_d; let P := densityKernel μ p
  let F : X × Θ → ℝ := fun z ↦ δ z.1 * γ z.2 * (p z.2 z.1 * π_d z.2)
  have hF_prod : Integrable F (μ.prod ν) := by
    have hmul := (integrable_jointModelMeasure_iff hp hp_nonneg hπ hπ_nonneg hπ_int).mp
      ((Lp.memLp (dataLiftL2 π P δ)).integrable_mul (Lp.memLp (paramLiftL2 π P γ)))
    have hae : (⇑(dataLiftL2 π P δ) * ⇑(paramLiftL2 π P γ) : X × Θ → ℝ) =ᵐ[
        jointModelMeasure π P] fun z ↦ δ z.1 * γ z.2 := by
      filter_upwards [coeFn_dataLiftL2 π P δ, coeFn_paramLiftL2 π P γ] with z h1 h2
      rw [Pi.mul_apply, h1, h2]
    exact hmul.congr ((ae_eq_mul_density_of_ae_joint hp hp_nonneg hπ hπ_nonneg hπ_int hae).mono
      fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
  have hI1_lhs : ⟪γ, unbiasedOp π P δ⟫_ℝ = ∫ θ, γ θ * (∫ x, δ x * p θ x ∂μ) * π_d θ ∂ν := by
    rw [L2.inner_def]
    have hae : (fun θ ↦ inner ℝ (γ θ) ((unbiasedOp π P δ : Θ → ℝ) θ)) =ᵐ[π]
        fun θ ↦ (∫ x, δ x * p θ x ∂μ) * γ θ :=
      (coeFn_unbiasedOp_density_ae_eq_integral hp hp_nonneg hp_int hp_eq
        hπ_nonneg hπ_int hπ_eq δ).mono fun θ hθ ↦ by
          dsimp only; rw [hθ, RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae hae, integral_densityPrior hπ hπ_nonneg]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by ring)
  have hI1_I2 : ∫ θ, γ θ * (∫ x, δ x * p θ x ∂μ) * π_d θ ∂ν =
      ∫ x, δ x * (∫ θ, γ θ * p θ x * π_d θ ∂ν) ∂μ := by
    have h1 : ∫ θ, γ θ * (∫ x, δ x * p θ x ∂μ) * π_d θ ∂ν = ∫ θ, ∫ x, F (x, θ) ∂μ ∂ν :=
      integral_congr_ae (ae_of_all _ fun θ ↦ by
        dsimp only; rw [mul_assoc (γ θ), ← integral_mul_const, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [F]; ring))
    have h2 : ∫ x, δ x * (∫ θ, γ θ * p θ x * π_d θ ∂ν) ∂μ = ∫ x, ∫ θ, F (x, θ) ∂ν ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun θ ↦ by simp only [F]; ring))
    rw [h1, ← integral_prod_symm _ hF_prod, integral_prod _ hF_prod, ← h2]
  have hI2_I3 : ∫ x, δ x * (∫ θ, γ θ * p θ x * π_d θ ∂ν) ∂μ =
      ∫ x, δ x * (∫ θ, γ θ * posteriorDensity ν p π_d x θ ∂ν) *
        marginalDensity ν p π_d x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_integrable_likelihood_mul_prior hp hp_nonneg hp_int hp_eq hπ hπ_nonneg
      hπ_int] with x hxm
    rcases (marginalDensity_nonneg ν hp_nonneg hπ_nonneg x).eq_or_lt with hm0 | hmpos
    · have hzero : (fun θ ↦ p θ x * π_d θ) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun θ ↦ mul_nonneg (hp_nonneg θ x) (hπ_nonneg θ)) hxm).mp hm0.symm
      have hnum0 : (fun θ ↦ γ θ * p θ x * π_d θ) =ᵐ[ν] fun _ ↦ 0 :=
        hzero.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [mul_assoc, hθ, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae hnum0, integral_zero, mul_zero, ← hm0, mul_zero]
    · have hpost : (fun θ ↦ γ θ * p θ x * π_d θ) =
          fun θ ↦ marginalDensity ν p π_d x * (γ θ * posteriorDensity ν p π_d x θ) := by
        ext θ; rw [posteriorDensity_def]
        have hdiv : p θ x * π_d θ / marginalDensity ν p π_d x * marginalDensity ν p π_d x =
            p θ x * π_d θ := div_mul_cancel₀ _ hmpos.ne'
        calc γ θ * p θ x * π_d θ = γ θ * (p θ x * π_d θ / marginalDensity ν p π_d x *
              marginalDensity ν p π_d x) := by rw [mul_assoc, hdiv]
          _ = _ := by ring
      rw [hpost, integral_const_mul]; ring
  have hI3_rhs : ∫ x, δ x * (∫ θ, γ θ * posteriorDensity ν p π_d x θ ∂ν) *
        marginalDensity ν p π_d x ∂μ = ⟪bayesOp π P γ, δ⟫_ℝ := by
    rw [L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((bayesOp π P γ : X → ℝ) x) (δ x)) =ᵐ[marginalModelMeasure π P]
        fun x ↦ (∫ θ, γ θ * posteriorDensity ν p π_d x θ ∂ν) * δ x :=
      (coeFn_bayesOp_density_ae_eq_integral hp hp_nonneg hp_int hp_eq
        hπ hπ_nonneg hπ_int hπ_eq γ).mono fun x hx ↦ by
          dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hcongr := congrArg (fun m ↦ ∫ x, (∫ θ, γ θ * posteriorDensity ν p π_d x θ ∂ν) * δ x ∂m)
      (marginalModelMeasure_densityPrior_densityKernel_eq hp hp_nonneg hp_int hp_eq hπ hπ_nonneg
        hπ_int)
    rw [integral_congr_ae hae, hcongr, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_marginalDensity hp hπ).aemeasurable
      (ae_of_all _ (marginalDensity_nonneg ν hp_nonneg hπ_nonneg))]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)
  exact ⟨hI1_lhs, hI1_I2, hI2_I3, hI3_rhs⟩

end Dominated

end DensityOperators

section PriorIndependence

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

private lemma ae_eq_integral_of_ae_eq_marginal {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] {δ₁ : dataSpace π P} {δ : X → ℝ}
    (hδ : (δ₁ : X → ℝ) =ᵐ[marginalModelMeasure π P] δ) :
    (unbiasedOp π P δ₁ : Θ → ℝ) =ᵐ[π] fun θ ↦ ∫ x, δ x ∂(P θ) := by
  have hδ' : (δ₁ : X → ℝ) =ᵐ[P ∘ₘ π] δ := (marginalModelMeasure_def π P) ▸ hδ
  filter_upwards [coeFn_unbiasedOp_ae_eq_integral π P δ₁, Measure.ae_ae_of_ae_comp hδ']
    with θ hθ1 hθ2
  rw [hθ1, integral_congr_ae hθ2]

/-- On bounded measurable statistics `δ : X → ℝ`, `unbiasedOp` acts by `θ ↦ ∫ x, δ x ∂(P θ)`
independently of the prior `π`, and is simultaneously the adjoint of `bayesOp π P` for every
prior `π`. -/
theorem unbiasedOp_prior_independent (π₁ π₂ : Measure Θ) [IsProbabilityMeasure π₁]
    [IsProbabilityMeasure π₂] (P : Kernel Θ X) [IsMarkovKernel P] {δ : X → ℝ}
    (hδ_meas : Measurable δ) (hδ_bd : ∃ C, ∀ x, |δ x| ≤ C) :
    ∃ (δ₁ : dataSpace π₁ P) (δ₂ : dataSpace π₂ P),
      (δ₁ : X → ℝ) =ᵐ[marginalModelMeasure π₁ P] δ ∧
      (δ₂ : X → ℝ) =ᵐ[marginalModelMeasure π₂ P] δ ∧
      (unbiasedOp π₁ P δ₁ : Θ → ℝ) =ᵐ[π₁] (fun θ ↦ ∫ x, δ x ∂(P θ)) ∧
      (unbiasedOp π₂ P δ₂ : Θ → ℝ) =ᵐ[π₂] (fun θ ↦ ∫ x, δ x ∂(P θ)) ∧
      (unbiasedOp π₁ P).adjoint = bayesOp π₁ P ∧
      (unbiasedOp π₂ P).adjoint = bayesOp π₂ P := by
  rcases hδ_bd with ⟨C, hC⟩
  have hm₁ : MemLp δ 2 (marginalModelMeasure π₁ P) := MemLp.of_bound hδ_meas.aestronglyMeasurable
    C (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  have hm₂ : MemLp δ 2 (marginalModelMeasure π₂ P) := MemLp.of_bound hδ_meas.aestronglyMeasurable
    C (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  exact ⟨hm₁.toLp δ, hm₂.toLp δ, hm₁.coeFn_toLp, hm₂.coeFn_toLp,
    ae_eq_integral_of_ae_eq_marginal hm₁.coeFn_toLp,
    ae_eq_integral_of_ae_eq_marginal hm₂.coeFn_toLp,
    adjoint_unbiasedOp_eq_bayesOp π₁ P, adjoint_unbiasedOp_eq_bayesOp π₂ P⟩

/-- When `π₁ ≪ π₂`, `unbiasedOp π₁ P` and `unbiasedOp π₂ P` agree `π₁`-a.e. on shared `δ`. -/
theorem unbiasedOp_ae_eq_of_absolutelyContinuous {π₁ π₂ : Measure Θ} [IsProbabilityMeasure π₁]
    [IsProbabilityMeasure π₂] (hπ : π₁ ≪ π₂) (P : Kernel Θ X) [IsMarkovKernel P]
    {δ : X → ℝ} {δ₁ : dataSpace π₁ P} {δ₂ : dataSpace π₂ P}
    (hδ₁ : (δ₁ : X → ℝ) =ᵐ[marginalModelMeasure π₁ P] δ)
    (hδ₂ : (δ₂ : X → ℝ) =ᵐ[marginalModelMeasure π₂ P] δ) :
    (unbiasedOp π₁ P δ₁ : Θ → ℝ) =ᵐ[π₁] (unbiasedOp π₂ P δ₂ : Θ → ℝ) :=
  (ae_eq_integral_of_ae_eq_marginal hδ₁).trans
    (hπ.ae_eq (ae_eq_integral_of_ae_eq_marginal hδ₂).symm)

private lemma absolutelyContinuous_of_densityPrior_ae_pos {ν : Measure Θ} {π_d : Θ → ℝ}
    (hπ : Measurable π_d) (hπ_pos : ∀ᵐ θ ∂ν, 0 < π_d θ) : ν ≪ densityPrior ν π_d := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [densityPrior_def, withDensity_apply _ hs,
    lintegral_eq_zero_iff' hπ.ennreal_ofReal.aemeasurable] at hs0
  have hle : ∀ᵐ θ ∂(ν.restrict s), π_d θ ≤ 0 :=
    hs0.mono fun _ hθ ↦ ENNReal.ofReal_eq_zero.mp hθ
  have hfalse : ∀ᵐ θ ∂(ν.restrict s), False := by
    filter_upwards [hle, ae_restrict_of_ae hπ_pos] with θ h1 h2; exact absurd h2 (not_lt.mpr h1)
  simpa [ae_iff] using hfalse

/-- When two dominated priors on `ν` have `ν`-a.e. strictly positive densities, the images under
`unbiasedOp` of a shared statistic `δ` agree `ν`-almost everywhere. -/
theorem unbiasedOp_density_ae_eq_of_ae_pos {ν : Measure Θ} {π₁_d π₂_d : Θ → ℝ}
    (hπ₁ : Measurable π₁_d) (hπ₁_nonneg : ∀ θ, 0 ≤ π₁_d θ) (hπ₁_int : Integrable π₁_d ν)
    (hπ₁_eq : ∫ θ, π₁_d θ ∂ν = 1) (hπ₁_pos : ∀ᵐ θ ∂ν, 0 < π₁_d θ)
    (hπ₂ : Measurable π₂_d) (hπ₂_nonneg : ∀ θ, 0 ≤ π₂_d θ) (hπ₂_int : Integrable π₂_d ν)
    (hπ₂_eq : ∫ θ, π₂_d θ ∂ν = 1) (hπ₂_pos : ∀ᵐ θ ∂ν, 0 < π₂_d θ)
    (P : Kernel Θ X) [IsMarkovKernel P] {δ : X → ℝ}
    (δ₁ : dataSpace (densityPrior ν π₁_d) P) (δ₂ : dataSpace (densityPrior ν π₂_d) P)
    (hδ₁ : (δ₁ : X → ℝ) =ᵐ[marginalModelMeasure (densityPrior ν π₁_d) P] δ)
    (hδ₂ : (δ₂ : X → ℝ) =ᵐ[marginalModelMeasure (densityPrior ν π₂_d) P] δ) :
    (@unbiasedOp _ _ _ _ (densityPrior ν π₁_d)
        (isProbabilityMeasure_densityPrior_of_integral hπ₁_nonneg hπ₁_int hπ₁_eq) P _ δ₁ :
          Θ → ℝ) =ᵐ[ν]
      (@unbiasedOp _ _ _ _ (densityPrior ν π₂_d)
        (isProbabilityMeasure_densityPrior_of_integral hπ₂_nonneg hπ₂_int hπ₂_eq) P _ δ₂ :
          Θ → ℝ) := by
  have hprob₁ := isProbabilityMeasure_densityPrior_of_integral hπ₁_nonneg hπ₁_int hπ₁_eq
  have hprob₂ := isProbabilityMeasure_densityPrior_of_integral hπ₂_nonneg hπ₂_int hπ₂_eq
  exact ((absolutelyContinuous_of_densityPrior_ae_pos hπ₁ hπ₁_pos).ae_eq
    (ae_eq_integral_of_ae_eq_marginal hδ₁)).trans
      ((absolutelyContinuous_of_densityPrior_ae_pos hπ₂ hπ₂_pos).ae_eq
        (ae_eq_integral_of_ae_eq_marginal hδ₂).symm)

end PriorIndependence

/-! ### Orthogonal decompositions, projections, and range–kernel duality -/

section OrthogonalDecomp

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

section General

variable (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]

/-- Complementary decomposition
`Γ_π = (unbiasedOp π P).range.topologicalClosure ⊕ (bayesOp π P).ker`. -/
theorem isCompl_topologicalClosure_range_unbiasedOp_ker :
    IsCompl (unbiasedOp π P).range.topologicalClosure (bayesOp π P).ker := by
  have : CompleteSpace ((unbiasedOp π P).range.topologicalClosure) :=
    (unbiasedOp π P).range.isClosed_topologicalClosure.completeSpace_coe
  rw [← topologicalClosure_range_unbiasedOp_orthogonal π P]; exact Submodule.isCompl_orthogonal _

/-- Complementary decomposition
`Δ_m = (bayesOp π P).range.topologicalClosure ⊕ (unbiasedOp π P).ker`. -/
theorem isCompl_topologicalClosure_range_bayesOp_ker :
    IsCompl (bayesOp π P).range.topologicalClosure (unbiasedOp π P).ker := by
  have : CompleteSpace ((bayesOp π P).range.topologicalClosure) :=
    (bayesOp π P).range.isClosed_topologicalClosure.completeSpace_coe
  rw [← topologicalClosure_range_bayesOp_orthogonal π P]; exact Submodule.isCompl_orthogonal _

/-- Unique orthogonal decomposition of `γ : paramSpace π` along
`(unbiasedOp π P).range.topologicalClosure` and `(bayesOp π P).ker`. -/
theorem param_orthogonal_decomp (γ : paramSpace π) :
    ∃! p : paramSpace π × paramSpace π,
      p.1 ∈ (unbiasedOp π P).range.topologicalClosure ∧ p.2 ∈ (bayesOp π P).ker ∧
      γ = p.1 + p.2 ∧ ⟪p.1, p.2⟫_ℝ = 0 ∧ ‖γ‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
  existsUnique_decomp_param π P γ

/-- Unique orthogonal decomposition of `δ : dataSpace π P` along
`(bayesOp π P).range.topologicalClosure` and `(unbiasedOp π P).ker`. -/
theorem data_orthogonal_decomp (δ : dataSpace π P) :
    ∃! p : dataSpace π P × dataSpace π P,
      p.1 ∈ (bayesOp π P).range.topologicalClosure ∧ p.2 ∈ (unbiasedOp π P).ker ∧
      δ = p.1 + p.2 ∧ ⟪p.1, p.2⟫_ℝ = 0 ∧ ‖δ‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
  existsUnique_decomp_data π P δ

/-- `(unbiasedOp π P).range` is dense in `paramSpace π` iff `(bayesOp π P).ker = ⊥`. -/
theorem topologicalClosure_range_unbiasedOp_eq_top_iff_ker_eq_bot :
    (unbiasedOp π P).range.topologicalClosure = ⊤ ↔ (bayesOp π P).ker = ⊥ :=
  topologicalClosure_range_unbiasedOp_eq_top_iff π P

/-- `(bayesOp π P).range` is dense in `dataSpace π P` iff `(unbiasedOp π P).ker = ⊥`. -/
theorem topologicalClosure_range_bayesOp_eq_top_iff_ker_eq_bot :
    (bayesOp π P).range.topologicalClosure = ⊤ ↔ (unbiasedOp π P).ker = ⊥ :=
  topologicalClosure_range_bayesOp_eq_top_iff π P

end General

/-- For `γ = γ_e + α` with `α ∈ (bayesOp π P).ker`, `bayesOp π P γ = bayesOp π P γ_e`. -/
theorem bayesOp_eq_bayesOp_proj {π : Measure Θ} {P : Kernel Θ X} [IsProbabilityMeasure π]
    [IsMarkovKernel P] {γ γ_e α : paramSpace π} (hdecomp : γ = γ_e + α)
    (hα : α ∈ (bayesOp π P).ker) : bayesOp π P γ = bayesOp π P γ_e :=
  bayesOp_eq_of_decomp hdecomp hα

/-- Closed-range orthogonal decomposition on `paramSpace π` without taking closures. -/
theorem param_orthogonal_decomp_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((unbiasedOp π P).range : Set (paramSpace π))) (γ : paramSpace π) :
    ∃! p : paramSpace π × paramSpace π,
      p.1 ∈ (unbiasedOp π P).range ∧ p.2 ∈ (bayesOp π P).ker ∧
      γ = p.1 + p.2 ∧ ⟪p.1, p.2⟫_ℝ = 0 ∧ ‖γ‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
  existsUnique_decomp_param_of_isClosed hclosed γ

/-- Closed-range orthogonal decomposition on `dataSpace π P` without taking closures. -/
theorem data_orthogonal_decomp_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((bayesOp π P).range : Set (dataSpace π P))) (δ : dataSpace π P) :
    ∃! p : dataSpace π P × dataSpace π P,
      p.1 ∈ (bayesOp π P).range ∧ p.2 ∈ (unbiasedOp π P).ker ∧
      δ = p.1 + p.2 ∧ ⟪p.1, p.2⟫_ℝ = 0 ∧ ‖δ‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
  existsUnique_decomp_data_of_isClosed hclosed δ

/-- Closed-range surjectivity equivalence: `(unbiasedOp π P).range = ⊤ ↔ (bayesOp π P).ker = ⊥`.
-/
theorem range_unbiasedOp_eq_top_iff_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((unbiasedOp π P).range : Set (paramSpace π))) :
    (unbiasedOp π P).range = ⊤ ↔ (bayesOp π P).ker = ⊥ := by
  rw [← hclosed.submodule_topologicalClosure_eq,
    topologicalClosure_range_unbiasedOp_eq_top_iff_ker_eq_bot]

/-- Closed-range surjectivity equivalence: `(bayesOp π P).range = ⊤ ↔ (unbiasedOp π P).ker = ⊥`.
-/
theorem range_bayesOp_eq_top_iff_of_isClosed {π : Measure Θ} {P : Kernel Θ X}
    [IsProbabilityMeasure π] [IsMarkovKernel P]
    (hclosed : IsClosed ((bayesOp π P).range : Set (dataSpace π P))) :
    (bayesOp π P).range = ⊤ ↔ (unbiasedOp π P).ker = ⊥ := by
  rw [← hclosed.submodule_topologicalClosure_eq,
    topologicalClosure_range_bayesOp_eq_top_iff_ker_eq_bot]

/-- Finite-dimensional orthogonal decomposition on `paramSpace π` without taking closures. -/
theorem param_orthogonal_decomp_of_finiteDimensional (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] [FiniteDimensional ℝ (paramSpace π)] (γ : paramSpace π) :
    ∃! p : paramSpace π × paramSpace π,
      p.1 ∈ (unbiasedOp π P).range ∧ p.2 ∈ (bayesOp π P).ker ∧
      γ = p.1 + p.2 ∧ ⟪p.1, p.2⟫_ℝ = 0 ∧ ‖γ‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
  param_orthogonal_decomp_of_isClosed (isClosed_range_unbiasedOp_of_finiteDimensional π P) γ

/-- Finite-dimensional orthogonal decomposition on `dataSpace π P` without taking closures. -/
theorem data_orthogonal_decomp_of_finiteDimensional (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] [FiniteDimensional ℝ (dataSpace π P)] (δ : dataSpace π P) :
    ∃! p : dataSpace π P × dataSpace π P,
      p.1 ∈ (bayesOp π P).range ∧ p.2 ∈ (unbiasedOp π P).ker ∧
      δ = p.1 + p.2 ∧ ⟪p.1, p.2⟫_ℝ = 0 ∧ ‖δ‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
  data_orthogonal_decomp_of_isClosed (isClosed_range_bayesOp_of_finiteDimensional π P) δ

/-- Finite-dimensional surjectivity equivalence for `unbiasedOp π P`. -/
theorem range_unbiasedOp_eq_top_iff_of_finiteDimensional (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] [FiniteDimensional ℝ (paramSpace π)] :
    (unbiasedOp π P).range = ⊤ ↔ (bayesOp π P).ker = ⊥ :=
  range_unbiasedOp_eq_top_iff_of_isClosed (isClosed_range_unbiasedOp_of_finiteDimensional π P)

/-- Finite-dimensional surjectivity equivalence for `bayesOp π P`. -/
theorem range_bayesOp_eq_top_iff_of_finiteDimensional (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] [FiniteDimensional ℝ (dataSpace π P)] :
    (bayesOp π P).range = ⊤ ↔ (unbiasedOp π P).ker = ⊥ :=
  range_bayesOp_eq_top_iff_of_isClosed (isClosed_range_bayesOp_of_finiteDimensional π P)

/-- Counterexample showing that topological closures cannot be omitted in infinite dimensions: there
exist `π` and `P` on `ℕ` with `(bayesOp π P).ker = ⊥` and `(unbiasedOp π P).ker = ⊥`, yet both
ranges are proper (`≠ ⊤`) and admit elements with no unclosed decomposition into `range + ker`. -/
theorem exists_counterexample_unclosed_range :
    ∃ (π : Measure ℕ) (_ : IsProbabilityMeasure π) (P : Kernel ℕ ℕ) (_ : IsMarkovKernel P),
      (bayesOp π P).ker = ⊥ ∧ (unbiasedOp π P).ker = ⊥ ∧
      (unbiasedOp π P).range ≠ ⊤ ∧ (bayesOp π P).range ≠ ⊤ ∧
      (∃ γ : paramSpace π,
        ¬ ∃ γ_e ∈ (unbiasedOp π P).range, ∃ α ∈ (bayesOp π P).ker, γ = γ_e + α) ∧
      (∃ δ : dataSpace π P,
        ¬ ∃ δ_π ∈ (bayesOp π P).range, ∃ δ_0 ∈ (unbiasedOp π P).ker, δ = δ_π + δ_0) := by
  rcases exists_nonclosed_dense_range_witness with
    ⟨π, hπ, P, hP, hkb, hku, _, _, ⟨γ, hγ⟩, ⟨δ, hδ⟩, _, _⟩
  refine ⟨π, hπ, P, hP, hkb, hku, fun htop ↦ hγ (htop ▸ Submodule.mem_top),
    fun htop ↦ hδ (htop ▸ Submodule.mem_top), ⟨γ, ?_⟩, ⟨δ, ?_⟩⟩
  · rintro ⟨γ_e, hγe, α, hα, rfl⟩
    rw [hkb, Submodule.mem_bot] at hα; exact hγ (by simpa [hα] using hγe)
  · rintro ⟨δ_π, hδπ, δ_0, hδ0, rfl⟩
    rw [hku, Submodule.mem_bot] at hδ0; exact hδ (by simpa [hδ0] using hδπ)

end OrthogonalDecomp

end Papers.arxiv_1512_03508
