module

public import PaperLib.Statistics.Estimation.EstimatorDuality.Basic
public import PaperLib.Statistics.Estimation.EstimatorDuality.Density
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Example 1 of Noorbaloochi and Meeden (`arXiv:1512.03508v1`)

Formalization of Example 1 (Section 5, lines 407–441) from Siamak Noorbaloochi and Glen Meeden,
*Unbiasedness and Bayes Estimation*, `arXiv:1512.03508v1` (CC0 1.0), built on
`PaperLib.Statistics.Estimation.EstimatorDuality.{Basic,Density}`.

## Main declarations

- `Papers.arxiv_1512_03508.Ex1Sample`, `ex1One`, `ex1Two`, `ex1Three`, `ex1Prior`,
  `ex1Likelihood`, `ex1Kernel`, `isProbabilityMeasure_ex1Prior`, `isMarkovKernel_ex1Kernel`:
  three-point sample space `{1, 2, 3}`, uniform prior on `(0, 1]`, likelihood, and Markov kernel.
- `Papers.arxiv_1512_03508.ex1_marginalDensity_eval`, `ex1_marginalModelMeasure`,
  `ex1_posteriorDensity_eval`, `ex1_memLp_prior_iff`, `ex1_memLp_marginal`: marginal masses
  `(1/2, 1/8, 3/8)`, posterior densities on `(0, 1]`, and $L^2$ spaces `Γ_π` and `Δ_m = ℝ³`.
- `Papers.arxiv_1512_03508.ex1_coeFn_unbiasedOp`, `ex1_mem_range_unbiasedOp_iff`,
  `ex1_mem_ker_unbiasedOp_iff`, `ex1_bayesOp_apply`, `ex1_mem_range_bayesOp_iff`,
  `ex1_mem_ker_bayesOp_iff`: explicit formulas, ranges, and null spaces of `unbiasedOp` and
  `bayesOp`.
- `Papers.arxiv_1512_03508.ex1_inner_marginal_eq`,
  `ex1_inner_bayesRule_zeroEstimator_eval`, `ex1_inner_bayesRule_zeroEstimator`,
  `ex1_inner_kerBayes_linear_eval`, `ex1_inner_kerBayes_linear`: direct orthogonality
  confirmations for `range(B_π) ⊥ ker(U)` and `ker(B_π) ⊥ range(U)`.

## Source correspondence

From `main.tex` (`arXiv:1512.03508v1`, Section 5, Example 1, lines 407–441):
- Lines 407–416: `Ex1Sample`, `ex1Prior`, `ex1Likelihood`, `ex1Kernel`,
  `isProbabilityMeasure_ex1Prior`, `isMarkovKernel_ex1Kernel`, `ex1_marginalDensity_eval`,
  `ex1_marginalModelMeasure`, `ex1_posteriorDensity_eval`.
- Lines 417–428: `ex1_memLp_prior_iff`, `ex1_memLp_marginal`, `ex1_coeFn_unbiasedOp`,
  `ex1_mem_range_unbiasedOp_iff`, `ex1_mem_ker_unbiasedOp_iff`, `ex1_bayesOp_apply`,
  `ex1_mem_range_bayesOp_iff`, `ex1_mem_ker_bayesOp_iff`.
- Lines 429–441: `ex1_inner_marginal_eq`, `ex1_inner_bayesRule_zeroEstimator_eval`,
  `ex1_inner_bayesRule_zeroEstimator`, `ex1_inner_kerBayes_linear_eval`,
  `ex1_inner_kerBayes_linear` (with the factor `a` on `d` restored in the line 430 expansion).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1512_03508

/-! ### Sample space, uniform prior on `(0, 1]`, likelihood, and Markov kernel -/

/-- Three-point sample space `{1, 2, 3}` for Example 1 of Noorbaloochi and Meeden. -/
abbrev Ex1Sample : Type := {x : ℕ // x ∈ ({1, 2, 3} : Finset ℕ)}

/-- Canonical sample element `1 : Ex1Sample`. -/
abbrev ex1One : Ex1Sample := ⟨1, by decide⟩

/-- Canonical sample element `2 : Ex1Sample`. -/
abbrev ex1Two : Ex1Sample := ⟨2, by decide⟩

/-- Canonical sample element `3 : Ex1Sample`. -/
abbrev ex1Three : Ex1Sample := ⟨3, by decide⟩

/-- Distinctness of `ex1One`, `ex1Two`, and `ex1Three`. -/
theorem ex1Sample_ne : ex1One ≠ ex1Two ∧ ex1One ≠ ex1Three ∧ ex1Two ≠ ex1Three := by decide

/-- Exhaustive case split on `Ex1Sample`. -/
theorem ex1Sample_eq_or (x : Ex1Sample) : x = ex1One ∨ x = ex1Two ∨ x = ex1Three := by
  rcases x with ⟨n, hn⟩; fin_cases hn <;> simp

private lemma sum_univ_ex1Sample (f : Ex1Sample → ℝ) :
    ∑ x : Ex1Sample, f x = f ex1One + f ex1Two + f ex1Three := by
  have huniv : (Finset.univ : Finset Ex1Sample) = {ex1One, ex1Two, ex1Three} := by decide
  have h12 : ex1One ∉ ({ex1Two, ex1Three} : Finset Ex1Sample) := by decide
  have h23 : ex1Two ∉ ({ex1Three} : Finset Ex1Sample) := by decide
  rw [huniv, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]; ring

private lemma integral_count_ex1Sample (f : Ex1Sample → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure Ex1Sample) = f ex1One + f ex1Two + f ex1Three := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact sum_univ_ex1Sample f

/-- Uniform prior measure on `(0, 1]` as a dominated density prior on `ℝ`. -/
noncomputable def ex1Prior : Measure ℝ := densityPrior volume (Set.indicator (Ioc (0 : ℝ) 1) 1)

/-- Definitional unfolding of `Papers.arxiv_1512_03508.ex1Prior`. -/
@[grind =] theorem ex1Prior_def :
    ex1Prior = densityPrior volume (Set.indicator (Ioc (0 : ℝ) 1) 1) := rfl

private lemma ex1Prior_eq_restrict : ex1Prior = volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [ex1Prior_def, densityPrior_def, ← withDensity_indicator_one measurableSet_Ioc]
  congr 1; ext θ; by_cases h : θ ∈ Ioc (0 : ℝ) 1 <;> simp [h]

private lemma indicator_Ioc_nonneg (θ : ℝ) : 0 ≤ Set.indicator (Ioc (0 : ℝ) 1) (1 : ℝ → ℝ) θ := by
  by_cases h : θ ∈ Ioc (0 : ℝ) 1 <;> simp [h]

private lemma integrable_indicator_Ioc_one :
    Integrable (Set.indicator (Ioc (0 : ℝ) 1) (1 : ℝ → ℝ)) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr <|
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private lemma integral_indicator_Ioc_one :
    ∫ θ, Set.indicator (Ioc (0 : ℝ) 1) (1 : ℝ → ℝ) θ ∂volume = 1 := by
  rw [integral_indicator measurableSet_Ioc]; simp

/-- `Papers.arxiv_1512_03508.ex1Prior` is a probability measure. -/
theorem isProbabilityMeasure_ex1Prior : IsProbabilityMeasure ex1Prior :=
  isProbabilityMeasure_densityPrior_of_integral indicator_Ioc_nonneg integrable_indicator_Ioc_one
    integral_indicator_Ioc_one

/-- Typeclass instance witnessing that `ex1Prior` is a probability measure. -/
instance instIsProbabilityMeasureEx1Prior : IsProbabilityMeasure ex1Prior :=
  isProbabilityMeasure_ex1Prior

/-- Sampling probability mass function for Example 1: `(1/2, (1 - θ)/4, (1 + θ)/4)` on `(0, 1]`,
and `(1/2, 1/4, 1/4)` outside `(0, 1]`. -/
noncomputable def ex1Likelihood (θ : ℝ) (x : Ex1Sample) : ℝ :=
  if x = ex1One then 1 / 2
  else if x = ex1Two then 1 / 4 - Set.indicator (Ioc (0 : ℝ) 1) (fun t ↦ t / 4) θ
  else 1 / 4 + Set.indicator (Ioc (0 : ℝ) 1) (fun t ↦ t / 4) θ

/-- Definitional unfolding of `Papers.arxiv_1512_03508.ex1Likelihood`. -/
@[grind =] theorem ex1Likelihood_def (θ : ℝ) (x : Ex1Sample) :
    ex1Likelihood θ x = if x = ex1One then 1 / 2
      else if x = ex1Two then 1 / 4 - Set.indicator (Ioc (0 : ℝ) 1) (fun t ↦ t / 4) θ
      else 1 / 4 + Set.indicator (Ioc (0 : ℝ) 1) (fun t ↦ t / 4) θ := rfl

/-- Evaluation of `ex1Likelihood` at `ex1One`. -/
@[simp, grind =] theorem ex1Likelihood_one (θ : ℝ) : ex1Likelihood θ ex1One = 1 / 2 := by
  simp [ex1Likelihood_def]

/-- Evaluation of `ex1Likelihood` at `ex1Two` for `θ ∈ (0, 1]`. -/
theorem ex1Likelihood_two_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    ex1Likelihood θ ex1Two = (1 - θ) / 4 := by
  simp only [ex1Likelihood_def, ex1Sample_ne.1.symm, ↓reduceIte, Set.indicator_of_mem hθ]; ring

/-- Evaluation of `ex1Likelihood` at `ex1Three` for `θ ∈ (0, 1]`. -/
theorem ex1Likelihood_three_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    ex1Likelihood θ ex1Three = (1 + θ) / 4 := by
  simp only [ex1Likelihood_def, ex1Sample_ne.2.1.symm, ex1Sample_ne.2.2.symm, ↓reduceIte,
    Set.indicator_of_mem hθ]; ring

/-- Evaluation of `ex1Likelihood` at `ex1Two` and `ex1Three` outside `(0, 1]`. -/
theorem ex1Likelihood_of_notMem_Ioc {θ : ℝ} (hθ : θ ∉ Ioc (0 : ℝ) 1) :
    ex1Likelihood θ ex1Two = 1 / 4 ∧ ex1Likelihood θ ex1Three = 1 / 4 := by
  simp [ex1Likelihood_def, ex1Sample_ne.1.symm, ex1Sample_ne.2.1.symm, ex1Sample_ne.2.2.symm,
    Set.indicator_of_notMem hθ]

/-- Nonnegativity of `ex1Likelihood`. -/
theorem ex1Likelihood_nonneg (θ : ℝ) (x : Ex1Sample) : 0 ≤ ex1Likelihood θ x := by
  by_cases hθ : θ ∈ Ioc (0 : ℝ) 1 <;> rcases ex1Sample_eq_or x with rfl | rfl | rfl
  · rw [ex1Likelihood_one]; norm_num
  · rw [ex1Likelihood_two_of_mem_Ioc hθ]; linarith [hθ.1, hθ.2]
  · rw [ex1Likelihood_three_of_mem_Ioc hθ]; linarith [hθ.1, hθ.2]
  · rw [ex1Likelihood_one]; norm_num
  · rw [(ex1Likelihood_of_notMem_Ioc hθ).1]; norm_num
  · rw [(ex1Likelihood_of_notMem_Ioc hθ).2]; norm_num

private lemma measurable_ex1Likelihood : Measurable (Function.uncurry ex1Likelihood) := by
  have hind : Measurable fun z : ℝ × Ex1Sample ↦
      Set.indicator (Ioc (0 : ℝ) 1) (fun t ↦ t / 4) z.1 :=
    ((measurable_id.div_const 4).indicator measurableSet_Ioc).comp measurable_fst
  exact Measurable.ite (measurable_snd (measurableSet_singleton ex1One)) measurable_const
    (Measurable.ite (measurable_snd (measurableSet_singleton ex1Two))
      (measurable_const.sub hind) (measurable_const.add hind))

private lemma integral_ex1Likelihood_count (θ : ℝ) :
    ∫ x, ex1Likelihood θ x ∂(Measure.count : Measure Ex1Sample) = 1 := by
  rw [integral_count_ex1Sample]
  simp only [ex1Likelihood_def, ex1Sample_ne.1.symm, ex1Sample_ne.2.1.symm, ex1Sample_ne.2.2.symm,
    ↓reduceIte]; ring

/-- Markov sampling kernel for Example 1 of Noorbaloochi and Meeden. -/
noncomputable def ex1Kernel : Kernel ℝ Ex1Sample := densityKernel Measure.count ex1Likelihood

/-- Definitional unfolding of `Papers.arxiv_1512_03508.ex1Kernel`. -/
@[grind =] theorem ex1Kernel_def : ex1Kernel = densityKernel Measure.count ex1Likelihood := rfl

/-- `Papers.arxiv_1512_03508.ex1Kernel` is a Markov kernel. -/
theorem isMarkovKernel_ex1Kernel : IsMarkovKernel ex1Kernel :=
  isMarkovKernel_densityKernel_of_integral measurable_ex1Likelihood ex1Likelihood_nonneg
    (fun _ ↦ Integrable.of_finite) integral_ex1Likelihood_count

/-- Typeclass instance witnessing that `ex1Kernel` is a Markov kernel. -/
instance instIsMarkovKernelEx1Kernel : IsMarkovKernel ex1Kernel :=
  isMarkovKernel_ex1Kernel

/-! ### Marginal density, marginal measure, posterior densities, and $L^2$ spaces -/

private lemma integral_Ioc_poly2 (c₀ c₁ c₂ : ℝ) :
    ∫ θ in Ioc (0 : ℝ) 1, (c₀ + c₁ * θ + c₂ * θ ^ 2) ∂volume = c₀ + c₁ / 2 + c₂ / 3 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hc := (by fun_prop : Continuous fun _ : ℝ ↦ c₀).intervalIntegrable (μ := volume) 0 1
  have h1 := (by fun_prop : Continuous fun θ : ℝ ↦ c₁ * θ).intervalIntegrable (μ := volume) 0 1
  have h2 := (by fun_prop : Continuous fun θ : ℝ ↦ θ ^ 2).intervalIntegrable (μ := volume) 0 1
  rw [intervalIntegral.integral_add (hc.add h1) (h2.const_mul c₂),
    intervalIntegral.integral_add hc h1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [integral_id, integral_pow]; ring

private lemma integral_ex1Prior_ae_poly2 {u : ℝ → ℝ} (c₀ c₁ c₂ : ℝ)
    (hu : u =ᵐ[ex1Prior] fun θ ↦ c₀ + c₁ * θ + c₂ * θ ^ 2) :
    ∫ θ, u θ ∂ex1Prior = c₀ + c₁ / 2 + c₂ / 3 := by
  rw [ex1Prior_eq_restrict] at hu ⊢; rw [integral_congr_ae hu, integral_Ioc_poly2]

private lemma ex1_marginalDensity_eq_poly (x : Ex1Sample) (c₀ c₁ : ℝ)
    (hc : EqOn (fun θ ↦ ex1Likelihood θ x) (fun θ ↦ c₀ + c₁ * θ + 0 * θ ^ 2) (Ioc (0 : ℝ) 1)) :
    marginalDensity volume ex1Likelihood (Set.indicator (Ioc (0 : ℝ) 1) 1) x = c₀ + c₁ / 2 := by
  rw [marginalDensity_def]
  have hmul : (fun θ ↦ ex1Likelihood θ x * Set.indicator (Ioc (0 : ℝ) 1) 1 θ) =
      (Ioc (0 : ℝ) 1).indicator fun θ ↦ ex1Likelihood θ x := by
    ext θ; by_cases h : θ ∈ Ioc (0 : ℝ) 1 <;> simp [h]
  rw [hmul, integral_indicator measurableSet_Ioc, setIntegral_congr_fun measurableSet_Ioc hc,
    integral_Ioc_poly2]; ring

/-- Marginal densities `(1/2, 1/8, 3/8)` for Example 1. -/
theorem ex1_marginalDensity_eval :
    marginalDensity volume ex1Likelihood (Set.indicator (Ioc (0 : ℝ) 1) 1) ex1One = 1 / 2 ∧
    marginalDensity volume ex1Likelihood (Set.indicator (Ioc (0 : ℝ) 1) 1) ex1Two = 1 / 8 ∧
    marginalDensity volume ex1Likelihood (Set.indicator (Ioc (0 : ℝ) 1) 1) ex1Three = 3 / 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ex1_marginalDensity_eq_poly ex1One (1 / 2) 0 fun _ _ ↦ by simp]; norm_num
  · rw [ex1_marginalDensity_eq_poly ex1Two (1 / 4) (-1 / 4) fun θ hθ ↦ by
      dsimp only; rw [ex1Likelihood_two_of_mem_Ioc hθ]; ring]; norm_num
  · rw [ex1_marginalDensity_eq_poly ex1Three (1 / 4) (1 / 4) fun θ hθ ↦ by
      dsimp only; rw [ex1Likelihood_three_of_mem_Ioc hθ]; ring]; norm_num

private lemma ex1_marginalModelMeasure_eq :
    marginalModelMeasure ex1Prior ex1Kernel =
      Measure.count.withDensity fun x ↦ ENNReal.ofReal
        (marginalDensity volume ex1Likelihood (Set.indicator (Ioc (0 : ℝ) 1) 1) x) :=
  marginalModelMeasure_densityPrior_densityKernel_eq measurable_ex1Likelihood ex1Likelihood_nonneg
    (fun _ ↦ Integrable.of_finite) integral_ex1Likelihood_count
    (measurable_one.indicator measurableSet_Ioc) indicator_Ioc_nonneg integrable_indicator_Ioc_one

/-- Marginal measure masses (`m {x}` and `m.real {x}`) equal `(1/2, 1/8, 3/8)` for Example 1. -/
theorem ex1_marginalModelMeasure :
    ((marginalModelMeasure ex1Prior ex1Kernel) {ex1One} = 1 / 2 ∧
     (marginalModelMeasure ex1Prior ex1Kernel) {ex1Two} = 1 / 8 ∧
     (marginalModelMeasure ex1Prior ex1Kernel) {ex1Three} = 3 / 8) ∧
    ((marginalModelMeasure ex1Prior ex1Kernel).real {ex1One} = 1 / 2 ∧
     (marginalModelMeasure ex1Prior ex1Kernel).real {ex1Two} = 1 / 8 ∧
     (marginalModelMeasure ex1Prior ex1Kernel).real {ex1Three} = 3 / 8) := by
  have hsing (x : Ex1Sample) (q : ℝ≥0)
      (hq : marginalDensity volume ex1Likelihood (Set.indicator (Ioc (0 : ℝ) 1) 1) x = q) :
      (marginalModelMeasure ex1Prior ex1Kernel) {x} = q := by
    rw [ex1_marginalModelMeasure_eq, withDensity_apply _ (measurableSet_singleton x),
      lintegral_singleton]; simp [hq]
  rcases ex1_marginalDensity_eval with ⟨hm1, hm2, hm3⟩
  have h1 : (marginalModelMeasure ex1Prior ex1Kernel) {ex1One} = 1 / 2 := by
    simpa using hsing ex1One (1 / 2) (by push_cast; exact hm1)
  have h2 : (marginalModelMeasure ex1Prior ex1Kernel) {ex1Two} = 1 / 8 := by
    simpa using hsing ex1Two (1 / 8) (by push_cast; exact hm2)
  have h3 : (marginalModelMeasure ex1Prior ex1Kernel) {ex1Three} = 3 / 8 := by
    simpa using hsing ex1Three (3 / 8) (by push_cast; exact hm3)
  refine ⟨⟨h1, h2, h3⟩, ?_⟩
  simp only [Measure.real, h1, h2, h3]; refine ⟨?_, ?_, ?_⟩ <;> norm_num

private lemma eq_of_ae_eq_ex1Marginal {f g : Ex1Sample → ℝ}
    (h : f =ᵐ[marginalModelMeasure ex1Prior ex1Kernel] g) (x : Ex1Sample) : f x = g x := by
  by_contra hne
  have hs := measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)
  rcases ex1_marginalModelMeasure.1 with ⟨h1, h2, h3⟩
  rcases ex1Sample_eq_or x with rfl | rfl | rfl <;>
    [rw [h1] at hs; rw [h2] at hs; rw [h3] at hs] <;> simp at hs

/-- Parameter-space $L^2$ characterization (`Γ_π`): square-integrability on `(0, 1]`. -/
theorem ex1_memLp_prior_iff {γ : ℝ → ℝ}
    (hγ : AEStronglyMeasurable γ (volume.restrict (Ioc (0 : ℝ) 1))) :
    MemLp γ 2 ex1Prior ↔ IntegrableOn (fun θ ↦ γ θ ^ 2) (Ioc (0 : ℝ) 1) volume := by
  rw [ex1Prior_eq_restrict]; exact memLp_two_iff_integrable_sq hγ

/-- Every `f : Ex1Sample → ℝ` lies in `L²(marginalModelMeasure ex1Prior ex1Kernel)` (`Δ_m = ℝ³`). -/
theorem ex1_memLp_marginal (f : Ex1Sample → ℝ) :
    MemLp f 2 (marginalModelMeasure ex1Prior ex1Kernel) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr Integrable.of_finite

/-- Posterior densities `π(θ | 1) = 1`, `π(θ | 2) = 2 * (1 - θ)`, and
`π(θ | 3) = 2 * (1 + θ) / 3` for `θ ∈ (0, 1]`. -/
theorem ex1_posteriorDensity_eval {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    posteriorDensity volume ex1Likelihood (Set.indicator (Ioc (0 : ℝ) 1) 1) ex1One θ = 1 ∧
    posteriorDensity volume ex1Likelihood (Set.indicator (Ioc (0 : ℝ) 1) 1) ex1Two θ =
      2 * (1 - θ) ∧
    posteriorDensity volume ex1Likelihood (Set.indicator (Ioc (0 : ℝ) 1) 1) ex1Three θ =
      2 * (1 + θ) / 3 := by
  rcases ex1_marginalDensity_eval with ⟨hm1, hm2, hm3⟩
  simp only [posteriorDensity_def, Set.indicator_of_mem hθ, Pi.one_apply, mul_one, hm1, hm2, hm3,
    ex1Likelihood_one, ex1Likelihood_two_of_mem_Ioc hθ, ex1Likelihood_three_of_mem_Ioc hθ]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ### Unbiasedness operator formula, range, and null space -/

/-- Explicit evaluation of `unbiasedOp ex1Prior ex1Kernel δ` as
`θ ↦ (1/2) * δ ex1One + ((1 - θ)/4) * δ ex1Two + ((1 + θ)/4) * δ ex1Three`. -/
theorem ex1_coeFn_unbiasedOp (δ : Lp ℝ 2 (marginalModelMeasure ex1Prior ex1Kernel)) :
    (unbiasedOp ex1Prior ex1Kernel δ : ℝ → ℝ) =ᵐ[ex1Prior] fun θ ↦
      (1 / 2) * δ ex1One + ((1 - θ) / 4) * δ ex1Two + ((1 + θ) / 4) * δ ex1Three := by
  have hae : (unbiasedOp ex1Prior ex1Kernel δ : ℝ → ℝ) =ᵐ[ex1Prior]
      fun θ ↦ ∫ x, δ x * ex1Likelihood θ x ∂Measure.count :=
    coeFn_unbiasedOp_density_ae_eq_integral measurable_ex1Likelihood ex1Likelihood_nonneg
      (fun _ ↦ Integrable.of_finite) integral_ex1Likelihood_count indicator_Ioc_nonneg
      integrable_indicator_Ioc_one integral_indicator_Ioc_one δ
  have hmem : ∀ᵐ θ ∂ex1Prior, θ ∈ Ioc (0 : ℝ) 1 := by
    rw [ex1Prior_eq_restrict]; exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [hae, hmem] with θ hθ hIoc
  rw [hθ, integral_count_ex1Sample, ex1Likelihood_one, ex1Likelihood_two_of_mem_Ioc hIoc,
    ex1Likelihood_three_of_mem_Ioc hIoc]; ring

/-- Range characterization of `unbiasedOp ex1Prior ex1Kernel`: linear functions `a + b * θ`. -/
theorem ex1_mem_range_unbiasedOp_iff (γ : Lp ℝ 2 ex1Prior) :
    γ ∈ (unbiasedOp ex1Prior ex1Kernel).range ↔
      ∃ a b : ℝ, (γ : ℝ → ℝ) =ᵐ[ex1Prior] fun θ ↦ a + b * θ := by
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨δ ex1One / 2 + (δ ex1Two + δ ex1Three) / 4, (δ ex1Three - δ ex1Two) / 4, ?_⟩
    have hγ : (γ : ℝ → ℝ) =ᵐ[ex1Prior] (unbiasedOp ex1Prior ex1Kernel δ : ℝ → ℝ) := by
      rw [← hδ]; rfl
    filter_upwards [hγ, ex1_coeFn_unbiasedOp δ] with θ h1 h2; rw [h1, h2]; ring
  · rintro ⟨a, b, hγ⟩
    let fδ : Ex1Sample → ℝ := fun x ↦
      if x = ex1One then 2 * a else if x = ex1Two then -2 * b else 2 * b
    have hfδ := ex1_memLp_marginal fδ
    refine ⟨hfδ.toLp fδ, ?_⟩
    change unbiasedOp ex1Prior ex1Kernel (hfδ.toLp fδ) = γ; rw [Lp.ext_iff]
    have hpt (x : Ex1Sample) : (hfδ.toLp fδ : Ex1Sample → ℝ) x = fδ x :=
      eq_of_ae_eq_ex1Marginal hfδ.coeFn_toLp x
    filter_upwards [ex1_coeFn_unbiasedOp (hfδ.toLp fδ), hγ] with θ hu hθ
    rw [hu, hpt ex1One, hpt ex1Two, hpt ex1Three, hθ]
    simp only [fδ, ↓reduceIte, ex1Sample_ne.1.symm, ex1Sample_ne.2.1.symm, ex1Sample_ne.2.2.symm]
    ring

/-- Null space of `unbiasedOp ex1Prior ex1Kernel`: `{(a, -a, -a) : a ∈ ℝ}`. -/
theorem ex1_mem_ker_unbiasedOp_iff (δ : Lp ℝ 2 (marginalModelMeasure ex1Prior ex1Kernel)) :
    δ ∈ (unbiasedOp ex1Prior ex1Kernel).ker ↔
      ∃ a : ℝ, (δ : Ex1Sample → ℝ) ex1One = a ∧ (δ : Ex1Sample → ℝ) ex1Two = -a ∧
        (δ : Ex1Sample → ℝ) ex1Three = -a := by
  constructor
  · intro hδ
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hδ
    let A : ℝ := δ ex1One / 2 + (δ ex1Two + δ ex1Three) / 4
    let B : ℝ := (δ ex1Three - δ ex1Two) / 4
    have h0 : (unbiasedOp ex1Prior ex1Kernel δ : ℝ → ℝ) =ᵐ[ex1Prior] fun _ ↦ (0 : ℝ) := by
      rw [hδ]; exact Lp.coeFn_zero ℝ 2 ex1Prior
    have hsq : ∫ θ, (A + B * θ) ^ 2 ∂ex1Prior = 0 := by
      have hsq_ae : (fun θ : ℝ ↦ (A + B * θ) ^ 2) =ᵐ[ex1Prior] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ex1_coeFn_unbiasedOp δ, h0] with θ hu hz
        have hlin : A + B * θ = 0 := by rw [← hz, hu]; dsimp only [A, B]; ring
        rw [hlin]; norm_num
      rw [integral_congr_ae hsq_ae, integral_zero]
    rw [integral_ex1Prior_ae_poly2 (A ^ 2) (2 * A * B) (B ^ 2)
      (ae_of_all _ fun θ ↦ by ring)] at hsq
    have hcomb : (A + B / 2) ^ 2 + B ^ 2 / 12 = 0 := by linarith
    have hB : B = 0 := by nlinarith [sq_nonneg (A + B / 2)]
    have hA : A = 0 := by nlinarith [sq_nonneg B]
    have h23 : (δ : Ex1Sample → ℝ) ex1Three = (δ : Ex1Sample → ℝ) ex1Two := by
      dsimp only [B] at hB; linarith
    exact ⟨δ ex1One, rfl, by dsimp only [A] at hA; linarith, by dsimp only [A] at hA; linarith⟩
  · rintro ⟨a, h1, h2, h3⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.ext_iff]
    filter_upwards [ex1_coeFn_unbiasedOp δ, Lp.coeFn_zero ℝ 2 ex1Prior] with θ hu hz
    rw [hu, h1, h2, h3, hz, Pi.zero_apply]; ring

/-! ### Bayes operator formula, range, and null space -/

private lemma intervalIntegrable_ex1 (γ : Lp ℝ 2 ex1Prior) :
    IntervalIntegrable (γ : ℝ → ℝ) volume 0 1 ∧
      IntervalIntegrable (fun θ ↦ θ * (γ : ℝ → ℝ) θ) volume 0 1 := by
  have h1 : Integrable (γ : ℝ → ℝ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← ex1Prior_eq_restrict]; exact (Lp.memLp γ).integrable one_le_two
  have hid_cont : Continuous (fun θ : ℝ ↦ θ) := continuous_id
  have hid_mem : MemLp (fun θ : ℝ ↦ θ) 2 ex1Prior := by
    rw [ex1Prior_eq_restrict, memLp_two_iff_integrable_sq hid_cont.aestronglyMeasurable]
    exact ((hid_cont.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h2 : Integrable (fun θ ↦ θ * (γ : ℝ → ℝ) θ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← ex1Prior_eq_restrict]; exact hid_mem.integrable_mul (Lp.memLp γ)
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h1,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h2⟩

/-- Explicit evaluation of `bayesOp ex1Prior ex1Kernel γ` at `(ex1One, ex1Two, ex1Three)` in terms
of the first two moments `c = ∫ θ in 0..1, γ θ` and `d = ∫ θ in 0..1, θ * γ θ`. -/
theorem ex1_bayesOp_apply (γ : Lp ℝ 2 ex1Prior) :
    let c := ∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ
    let d := ∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ
    (bayesOp ex1Prior ex1Kernel γ : Ex1Sample → ℝ) ex1One = c ∧
      (bayesOp ex1Prior ex1Kernel γ : Ex1Sample → ℝ) ex1Two = 2 * (c - d) ∧
      (bayesOp ex1Prior ex1Kernel γ : Ex1Sample → ℝ) ex1Three = 2 * (c + d) / 3 := by
  have hae : (bayesOp ex1Prior ex1Kernel γ : Ex1Sample → ℝ) =ᵐ[
      marginalModelMeasure ex1Prior ex1Kernel] fun x ↦ ∫ θ, (γ : ℝ → ℝ) θ *
        posteriorDensity volume ex1Likelihood (Set.indicator (Ioc (0 : ℝ) 1) 1) x θ ∂volume :=
    coeFn_bayesOp_density_ae_eq_integral measurable_ex1Likelihood ex1Likelihood_nonneg
      (fun _ ↦ Integrable.of_finite) integral_ex1Likelihood_count
      (measurable_one.indicator measurableSet_Ioc) indicator_Ioc_nonneg integrable_indicator_Ioc_one
      integral_indicator_Ioc_one γ
  have hpost (x : Ex1Sample) (g : ℝ → ℝ) (hg : ∀ θ ∈ Ioc (0 : ℝ) 1,
      (γ : ℝ → ℝ) θ * posteriorDensity volume ex1Likelihood
        (Set.indicator (Ioc (0 : ℝ) 1) 1) x θ = g θ) :
      (bayesOp ex1Prior ex1Kernel γ : Ex1Sample → ℝ) x = ∫ θ in (0 : ℝ)..1, g θ := by
    rw [eq_of_ae_eq_ex1Marginal hae x, intervalIntegral.integral_of_le zero_le_one,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    by_cases hθ : θ ∈ Ioc (0 : ℝ) 1
    · simpa [hθ] using hg θ hθ
    · simp [hθ, posteriorDensity_def]
  rcases intervalIntegrable_ex1 γ with ⟨hi1, hi2⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hpost ex1One (fun θ ↦ (γ : ℝ → ℝ) θ) fun θ hθ ↦ by
      rw [(ex1_posteriorDensity_eval hθ).1, mul_one]
  · rw [hpost ex1Two (fun θ ↦ 2 * ((γ : ℝ → ℝ) θ - θ * (γ : ℝ → ℝ) θ)) fun θ hθ ↦ by
        rw [(ex1_posteriorDensity_eval hθ).2.1]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2]
  · rw [hpost ex1Three (fun θ ↦ (2 / 3) * ((γ : ℝ → ℝ) θ + θ * (γ : ℝ → ℝ) θ)) fun θ hθ ↦ by
        rw [(ex1_posteriorDensity_eval hθ).2.2]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2]; ring

private lemma exists_linear_lp_moments (c d : ℝ) :
    ∃ γ : Lp ℝ 2 ex1Prior,
      (∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ = c) ∧ (∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ = d) := by
  let g : ℝ → ℝ := fun θ ↦ (4 * c - 6 * d) + (12 * d - 6 * c) * θ
  have hg_cont : Continuous g := by fun_prop
  have hg : MemLp g 2 ex1Prior := by
    rw [ex1Prior_eq_restrict, memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable]
    exact ((hg_cont.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hg.toLp g, ?_, ?_⟩
  · rw [intervalIntegral.integral_of_le zero_le_one, ← ex1Prior_eq_restrict,
      integral_ex1Prior_ae_poly2 (4 * c - 6 * d) (12 * d - 6 * c) 0
        (hg.coeFn_toLp.mono fun θ hθ ↦ by dsimp only; rw [hθ]; dsimp only [g]; ring)]; ring
  · rw [intervalIntegral.integral_of_le zero_le_one, ← ex1Prior_eq_restrict,
      integral_ex1Prior_ae_poly2 0 (4 * c - 6 * d) (12 * d - 6 * c)
        (hg.coeFn_toLp.mono fun θ hθ ↦ by dsimp only; rw [hθ]; dsimp only [g]; ring)]; ring

/-- Range characterization of `bayesOp ex1Prior ex1Kernel`:
`{(c, 2 * (c - d), 2 * (c + d) / 3) : c, d ∈ ℝ}`. -/
theorem ex1_mem_range_bayesOp_iff (δ : Lp ℝ 2 (marginalModelMeasure ex1Prior ex1Kernel)) :
    δ ∈ (bayesOp ex1Prior ex1Kernel).range ↔
      ∃ c d : ℝ, (δ : Ex1Sample → ℝ) ex1One = c ∧ (δ : Ex1Sample → ℝ) ex1Two = 2 * (c - d) ∧
        (δ : Ex1Sample → ℝ) ex1Three = 2 * (c + d) / 3 := by
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ, ∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ,
      ex1_bayesOp_apply γ⟩
  · rintro ⟨c, d, h1, h2, h3⟩
    rcases exists_linear_lp_moments c d with ⟨γ, hc, hd⟩
    refine ⟨γ, ?_⟩; change bayesOp ex1Prior ex1Kernel γ = δ
    rcases ex1_bayesOp_apply γ with ⟨hb1, hb2, hb3⟩
    rw [hc] at hb1 hb2 hb3; rw [hd] at hb2 hb3; rw [Lp.ext_iff]
    refine ae_of_all _ fun x ↦ ?_
    rcases ex1Sample_eq_or x with rfl | rfl | rfl <;>
      [exact hb1.trans h1.symm; exact hb2.trans h2.symm; exact hb3.trans h3.symm]

/-- Null space characterization of `bayesOp ex1Prior ex1Kernel`: vanishing of the first two
moments on `[0, 1]`. -/
theorem ex1_mem_ker_bayesOp_iff (γ : Lp ℝ 2 ex1Prior) :
    γ ∈ (bayesOp ex1Prior ex1Kernel).ker ↔
      (∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ = 0) ∧
        (∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ = 0) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.ext_iff]
  rcases ex1_bayesOp_apply γ with ⟨h1, h2, h3⟩
  constructor
  · intro h0
    have hae : (bayesOp ex1Prior ex1Kernel γ : Ex1Sample → ℝ) =ᵐ[
        marginalModelMeasure ex1Prior ex1Kernel] fun _ ↦ (0 : ℝ) :=
      h0.trans (Lp.coeFn_zero ℝ 2 (marginalModelMeasure ex1Prior ex1Kernel))
    have h10 := eq_of_ae_eq_ex1Marginal hae ex1One
    have h20 := eq_of_ae_eq_ex1Marginal hae ex1Two
    rw [h1] at h10; rw [h2, h10] at h20; exact ⟨h10, by linarith⟩
  · rintro ⟨hc, hd⟩
    rw [hc] at h1 h2 h3; rw [hd] at h2 h3
    filter_upwards [Lp.coeFn_zero ℝ 2 (marginalModelMeasure ex1Prior ex1Kernel)] with x hx
    rw [hx, Pi.zero_apply]; rcases ex1Sample_eq_or x with rfl | rfl | rfl <;> simp_all

/-! ### Direct orthogonality confirmations -/

/-- Explicit marginal $L^2$ inner-product formula in Example 1:
`⟪δ₁, δ₂⟫_ℝ = (1/2) * δ₁ 1 * δ₂ 1 + (1/8) * δ₁ 2 * δ₂ 2 + (3/8) * δ₁ 3 * δ₂ 3`. -/
theorem ex1_inner_marginal_eq (δ₁ δ₂ : Lp ℝ 2 (marginalModelMeasure ex1Prior ex1Kernel)) :
    ⟪δ₁, δ₂⟫_ℝ =
      (1 / 2) * δ₁ ex1One * δ₂ ex1One + (1 / 8) * δ₁ ex1Two * δ₂ ex1Two +
        (3 / 8) * δ₁ ex1Three * δ₂ ex1Three := by
  rw [L2.inner_def, integral_fintype Integrable.of_finite, sum_univ_ex1Sample]
  rcases ex1_marginalModelMeasure.2 with ⟨hr1, hr2, hr3⟩
  simp only [smul_eq_mul, hr1, hr2, hr3, RCLike.inner_apply, conj_trivial]; ring

/-- Explicit arithmetic confirmation of `(δ_π, z)_m = 0` for
`δ_π = (c, 2(c - d), 2(c + d)/3)` and `z = (a, -a, -a)`. -/
theorem ex1_inner_bayesRule_zeroEstimator_eval
    {δ_π z : Lp ℝ 2 (marginalModelMeasure ex1Prior ex1Kernel)} {a c d : ℝ}
    (hδ1 : (δ_π : Ex1Sample → ℝ) ex1One = c) (hδ2 : (δ_π : Ex1Sample → ℝ) ex1Two = 2 * (c - d))
    (hδ3 : (δ_π : Ex1Sample → ℝ) ex1Three = 2 * (c + d) / 3)
    (hz1 : (z : Ex1Sample → ℝ) ex1One = a) (hz2 : (z : Ex1Sample → ℝ) ex1Two = -a)
    (hz3 : (z : Ex1Sample → ℝ) ex1Three = -a) :
    ⟪δ_π, z⟫_ℝ = (1 / 2) * a * c - (2 * a * (c - d)) / 8 - (3 / 8) * (2 * a * (c + d) / 3) ∧
      ⟪δ_π, z⟫_ℝ = 0 := by
  have hexp : ⟪δ_π, z⟫_ℝ =
      (1 / 2) * a * c - (2 * a * (c - d)) / 8 - (3 / 8) * (2 * a * (c + d) / 3) := by
    rw [ex1_inner_marginal_eq, hδ1, hδ2, hδ3, hz1, hz2, hz3]; ring
  exact ⟨hexp, by rw [hexp]; ring⟩

/-- Direct orthogonality `⟪δ_π, z⟫_ℝ = 0` for `δ_π ∈ (bayesOp ex1Prior ex1Kernel).range` and
`z ∈ (unbiasedOp ex1Prior ex1Kernel).ker`. -/
theorem ex1_inner_bayesRule_zeroEstimator
    {δ_π z : Lp ℝ 2 (marginalModelMeasure ex1Prior ex1Kernel)}
    (hδ : δ_π ∈ (bayesOp ex1Prior ex1Kernel).range)
    (hz : z ∈ (unbiasedOp ex1Prior ex1Kernel).ker) : ⟪δ_π, z⟫_ℝ = 0 := by
  rcases (ex1_mem_range_bayesOp_iff δ_π).mp hδ with ⟨c, d, hδ1, hδ2, hδ3⟩
  rcases (ex1_mem_ker_unbiasedOp_iff z).mp hz with ⟨a, hz1, hz2, hz3⟩
  exact (ex1_inner_bayesRule_zeroEstimator_eval hδ1 hδ2 hδ3 hz1 hz2 hz3).2

/-- Explicit moment expansion of `⟪γ, l⟫_ℝ` when `l(θ) = a + b * θ` almost everywhere under
`ex1Prior`. -/
theorem ex1_inner_kerBayes_linear_eval {γ l : Lp ℝ 2 ex1Prior} {a b : ℝ}
    (hl : (l : ℝ → ℝ) =ᵐ[ex1Prior] fun θ ↦ a + b * θ) :
    ⟪γ, l⟫_ℝ =
      a * (∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ) + b * (∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ) := by
  rw [L2.inner_def]; let g : ℝ → ℝ := γ
  have hae : (fun θ ↦ inner ℝ (g θ) ((l : ℝ → ℝ) θ)) =ᵐ[ex1Prior]
      fun θ ↦ a * g θ + b * (θ * g θ) := by
    filter_upwards [hl] with θ hθ
    rw [hθ, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
  change ∫ θ, inner ℝ (g θ) ((l : ℝ → ℝ) θ) ∂ex1Prior =
    a * (∫ θ in (0 : ℝ)..1, g θ) + b * (∫ θ in (0 : ℝ)..1, θ * g θ)
  rw [integral_congr_ae hae, ex1Prior_eq_restrict, ← intervalIntegral.integral_of_le zero_le_one]
  rcases intervalIntegrable_ex1 γ with ⟨hi1, hi2⟩
  rw [intervalIntegral.integral_add (hi1.const_mul a) (hi2.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Direct orthogonality `⟪γ, l⟫_ℝ = 0` for `γ ∈ (bayesOp ex1Prior ex1Kernel).ker` and
`l ∈ (unbiasedOp ex1Prior ex1Kernel).range`. -/
theorem ex1_inner_kerBayes_linear {γ l : Lp ℝ 2 ex1Prior}
    (hγ : γ ∈ (bayesOp ex1Prior ex1Kernel).ker)
    (hl : l ∈ (unbiasedOp ex1Prior ex1Kernel).range) : ⟪γ, l⟫_ℝ = 0 := by
  rcases (ex1_mem_ker_bayesOp_iff γ).mp hγ with ⟨hc, hd⟩
  rcases (ex1_mem_range_unbiasedOp_iff l).mp hl with ⟨a, b, hlin⟩
  rw [ex1_inner_kerBayes_linear_eval hlin, hc, hd, mul_zero, mul_zero, add_zero]

end Papers.arxiv_1512_03508
