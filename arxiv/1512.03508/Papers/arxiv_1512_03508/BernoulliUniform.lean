module

public import PaperLib.Statistics.Estimation.EstimatorDuality.Basic
public import PaperLib.Statistics.Estimation.EstimatorDuality.Density
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bernoulli–Uniform Dominated Statistical Model (`arXiv:1512.03508v1`)

Concrete Bernoulli(`θ`)–Uniform(`0, 1`) statistical model supporting the infinite-dimensional
orthogonal-decomposition witnesses and Example 2 calculations of Siamak Noorbaloochi and
Glen Meeden, *Unbiasedness and Bayes Estimation* (`arXiv:1512.03508v1`, CC0 1.0).

## Main declarations

* `Papers.arxiv_1512_03508.bernoulliLikelihood`,
  `Papers.arxiv_1512_03508.isProbabilityMeasure_bernoulliUniformPrior`,
  `Papers.arxiv_1512_03508.isMarkovKernel_bernoulliLikelihood`:
  clamped Bernoulli likelihood and Uniform(`0, 1`) prior.
* `Papers.arxiv_1512_03508.marginalDensity_bernoulliUniform`,
  `Papers.arxiv_1512_03508.marginalModelMeasure_bernoulliUniform`,
  `Papers.arxiv_1512_03508.posteriorDensity_bernoulliUniform`:
  marginal masses and posterior densities.
* `Papers.arxiv_1512_03508.coeFn_unbiasedOp_bernoulliUniform_ae_eq`,
  `Papers.arxiv_1512_03508.coeFn_bayesOp_bernoulliUniform`,
  `Papers.arxiv_1512_03508.ker_unbiasedOp_bernoulliUniform_eq_bot`,
  `Papers.arxiv_1512_03508.mem_range_unbiasedOp_bernoulliUniform_iff`,
  `Papers.arxiv_1512_03508.finrank_range_unbiasedOp_bernoulliUniform`,
  `Papers.arxiv_1512_03508.isClosed_range_unbiasedOp_bernoulliUniform`,
  `Papers.arxiv_1512_03508.range_unbiasedOp_bernoulliUniform_ne_top`,
  `Papers.arxiv_1512_03508.range_bayesOp_bernoulliUniform_eq_top`,
  `Papers.arxiv_1512_03508.mem_ker_bayesOp_bernoulliUniform_iff`,
  `Papers.arxiv_1512_03508.bernoulliUniformProj_spec`,
  `Papers.arxiv_1512_03508.exists_bernoulliUniform_density_witness`:
  operator formulas, range/kernel/projection characterizations, and positive risk-reduction witness.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1512_03508

/-! ### Concrete Bernoulli–Uniform positive witness -/

section BernoulliUniform

/-- Clamped Bernoulli likelihood density `p(θ, true) = clamp_{[0,1]}(θ)` and
`p(θ, false) = 1 - clamp_{[0,1]}(θ)`. -/
def bernoulliLikelihood (θ : ℝ) (x : Bool) : ℝ :=
  if x then max 0 (min 1 θ) else 1 - max 0 (min 1 θ)

/-- Definitional unfolding of `Papers.arxiv_1512_03508.bernoulliLikelihood`. -/
@[grind =] theorem bernoulliLikelihood_def (θ : ℝ) (x : Bool) :
    bernoulliLikelihood θ x = if x then max 0 (min 1 θ) else 1 - max 0 (min 1 θ) := rfl

/-- Evaluation of `Papers.arxiv_1512_03508.bernoulliLikelihood` at `false`. -/
@[simp, grind =] theorem bernoulliLikelihood_false (θ : ℝ) :
    bernoulliLikelihood θ false = 1 - max 0 (min 1 θ) := rfl

/-- Evaluation of `Papers.arxiv_1512_03508.bernoulliLikelihood` at `true`. -/
@[simp, grind =] theorem bernoulliLikelihood_true (θ : ℝ) :
    bernoulliLikelihood θ true = max 0 (min 1 θ) := rfl

/-- Evaluation of `Papers.arxiv_1512_03508.bernoulliLikelihood` at `false` for `θ ∈ [0, 1]`. -/
theorem bernoulliLikelihood_false_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    bernoulliLikelihood θ false = 1 - θ := by
  rw [bernoulliLikelihood_false, min_eq_right hθ.2, max_eq_right hθ.1]

/-- Evaluation of `Papers.arxiv_1512_03508.bernoulliLikelihood` at `true` for `θ ∈ [0, 1]`. -/
theorem bernoulliLikelihood_true_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    bernoulliLikelihood θ true = θ := by
  rw [bernoulliLikelihood_true, min_eq_right hθ.2, max_eq_right hθ.1]

/-- Nonnegativity of `Papers.arxiv_1512_03508.bernoulliLikelihood`. -/
theorem bernoulliLikelihood_nonneg (θ : ℝ) (x : Bool) : 0 ≤ bernoulliLikelihood θ x := by
  have h0 : 0 ≤ max 0 (min 1 θ) := le_max_left _ _
  have h1 : max 0 (min 1 θ) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  cases x <;> simp only [bernoulliLikelihood_false, bernoulliLikelihood_true] <;> linarith

/-- Joint measurability of `Function.uncurry Papers.arxiv_1512_03508.bernoulliLikelihood`. -/
theorem measurable_bernoulliLikelihood : Measurable (Function.uncurry bernoulliLikelihood) := by
  have hclamp : Measurable fun z : ℝ × Bool ↦ max 0 (min 1 z.1) :=
    (continuous_const.max (continuous_const.min continuous_fst)).measurable
  exact Measurable.ite (measurable_snd (measurableSet_singleton true))
    hclamp (measurable_const.sub hclamp)

private lemma integral_count_bool (f : Bool → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure Bool) = f false + f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]; ring

/-- Every parameter fiber of `Papers.arxiv_1512_03508.bernoulliLikelihood` integrates to `1` under
`Measure.count`. -/
theorem integral_bernoulliLikelihood_count (θ : ℝ) :
    ∫ x, bernoulliLikelihood θ x ∂(Measure.count : Measure Bool) = 1 := by
  rw [integral_count_bool, bernoulliLikelihood_false, bernoulliLikelihood_true]; ring

private lemma densityPrior_indicator_Ioo_eq :
    densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1) = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [densityPrior_def, ← withDensity_indicator_one measurableSet_Ioo]
  congr 1; ext θ; by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]

private lemma integrable_indicator_Ioo_one :
    Integrable (Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ)) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr <|
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma integral_Ioo_poly4 (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ θ in Ioo (0 : ℝ) 1, (c₀ + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3 + c₄ * θ ^ 4) ∂volume =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hi (k : ℕ) : IntervalIntegrable (fun θ : ℝ ↦ θ ^ k) volume 0 1 :=
    (continuous_pow k).intervalIntegrable 0 1
  have hc : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ c₁ * θ) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add
      (((hc.add h1).add ((hi 2).const_mul c₂)).add ((hi 3).const_mul c₃)) ((hi 4).const_mul c₄),
    intervalIntegral.integral_add ((hc.add h1).add ((hi 2).const_mul c₂)) ((hi 3).const_mul c₃),
    intervalIntegral.integral_add (hc.add h1) ((hi 2).const_mul c₂),
    intervalIntegral.integral_add hc h1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [integral_id, integral_pow]; ring

private lemma integral_Ioo_ae_poly4 {u : ℝ → ℝ} (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hu : u =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
      fun θ ↦ c₀ + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3 + c₄ * θ ^ 4) :
    ∫ θ, u θ ∂densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
  rw [densityPrior_indicator_Ioo_eq] at hu ⊢; rw [integral_congr_ae hu, integral_Ioo_poly4]

private lemma intervalIntegral_Ioo_ae_poly4 {u : ℝ → ℝ} (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hu : u =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
      fun θ ↦ c₀ + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3 + c₄ * θ ^ 4) :
    ∫ θ in (0 : ℝ)..1, u θ = c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← densityPrior_indicator_Ioo_eq]
  exact integral_Ioo_ae_poly4 c₀ c₁ c₂ c₃ c₄ hu

private lemma indicator_Ioo_nonneg (θ : ℝ) :
    0 ≤ Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ) θ := by
  by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]

private lemma integral_indicator_Ioo_one :
    ∫ θ, Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ) θ ∂volume = 1 := by
  rw [integral_indicator measurableSet_Ioo]; simp

/-- The uniform density `Set.indicator (Ioo 0 1) 1` induces a probability prior on `ℝ`. -/
theorem isProbabilityMeasure_bernoulliUniformPrior :
    IsProbabilityMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)) :=
  isProbabilityMeasure_densityPrior_of_integral indicator_Ioo_nonneg integrable_indicator_Ioo_one
    integral_indicator_Ioo_one

/-- `PaperLib.Statistics.densityKernel Measure.count bernoulliLikelihood` is a Markov kernel. -/
theorem isMarkovKernel_bernoulliLikelihood :
    IsMarkovKernel (densityKernel Measure.count bernoulliLikelihood) :=
  isMarkovKernel_densityKernel_of_integral measurable_bernoulliLikelihood bernoulliLikelihood_nonneg
    (fun _ ↦ Integrable.of_finite) integral_bernoulliLikelihood_count

/-- Marginal density of the Bernoulli–Uniform model equals `1 / 2` on both `false` and `true`. -/
theorem marginalDensity_bernoulliUniform (x : Bool) :
    marginalDensity volume bernoulliLikelihood (Set.indicator (Ioo (0 : ℝ) 1) 1) x = 1 / 2 := by
  rw [marginalDensity_def]
  have hmul : (fun θ ↦ bernoulliLikelihood θ x * Set.indicator (Ioo (0 : ℝ) 1) 1 θ) =
      (Ioo (0 : ℝ) 1).indicator fun θ ↦ bernoulliLikelihood θ x := by
    ext θ; by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]
  rw [hmul, integral_indicator measurableSet_Ioo]
  cases x
  · have hc : EqOn (fun θ ↦ bernoulliLikelihood θ false)
        (fun θ ↦ 1 + (-1) * θ + 0 * θ ^ 2 + 0 * θ ^ 3 + 0 * θ ^ 4) (Ioo (0 : ℝ) 1) :=
      fun θ hθ ↦ by
        dsimp only; rw [bernoulliLikelihood_false_of_mem_Icc (Ioo_subset_Icc_self hθ)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hc, integral_Ioo_poly4]; norm_num
  · have hc : EqOn (fun θ ↦ bernoulliLikelihood θ true)
        (fun θ ↦ 0 + 1 * θ + 0 * θ ^ 2 + 0 * θ ^ 3 + 0 * θ ^ 4) (Ioo (0 : ℝ) 1) :=
      fun θ hθ ↦ by
        dsimp only; rw [bernoulliLikelihood_true_of_mem_Icc (Ioo_subset_Icc_self hθ)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hc, integral_Ioo_poly4]; norm_num

/-- The marginal data measure of the Bernoulli–Uniform model assigns mass `1 / 2` to both
`false` and `true`. -/
theorem marginalModelMeasure_bernoulliUniform :
    (marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        (densityKernel Measure.count bernoulliLikelihood)) {false} = 1 / 2 ∧
      (marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        (densityKernel Measure.count bernoulliLikelihood)) {true} = 1 / 2 := by
  rw [marginalModelMeasure_densityPrior_densityKernel_eq measurable_bernoulliLikelihood
    bernoulliLikelihood_nonneg (fun _ ↦ Integrable.of_finite) integral_bernoulliLikelihood_count
    (measurable_one.indicator measurableSet_Ioo) indicator_Ioo_nonneg integrable_indicator_Ioo_one]
  simp_rw [marginalDensity_bernoulliUniform]
  constructor <;>
  · rw [withDensity_apply _ (measurableSet_singleton _), lintegral_const,
      Measure.restrict_apply .univ, univ_inter, Measure.count_singleton, mul_one,
      one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← one_div]

/-- Posterior densities `π(θ | false) = 2 * (1 - θ)` and `π(θ | true) = 2 * θ` for
`θ ∈ Ioo (0 : ℝ) 1` in the Bernoulli–Uniform model. -/
theorem posteriorDensity_bernoulliUniform {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    posteriorDensity volume bernoulliLikelihood (Set.indicator (Ioo (0 : ℝ) 1) 1) false θ =
      2 * (1 - θ) ∧
    posteriorDensity volume bernoulliLikelihood (Set.indicator (Ioo (0 : ℝ) 1) 1) true θ =
      2 * θ := by
  simp only [posteriorDensity_def, marginalDensity_bernoulliUniform,
    Set.indicator_of_mem hθ, Pi.one_apply, mul_one,
    bernoulliLikelihood_false_of_mem_Icc (Ioo_subset_Icc_self hθ),
    bernoulliLikelihood_true_of_mem_Icc (Ioo_subset_Icc_self hθ)]
  constructor <;> ring

private lemma eq_of_ae_eq_marginal_bernoulliUniform {f g : Bool → ℝ}
    (h : f =ᵐ[marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood)] g) (x : Bool) : f x = g x := by
  by_contra hne
  have hs := measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)
  rcases marginalModelMeasure_bernoulliUniform with ⟨h0, h1⟩
  cases x
  · rw [h0] at hs; simp at hs
  · rw [h1] at hs; simp at hs

/-- Unbiasedness operator formula `(1 - θ) * δ false + θ * δ true` for the Bernoulli–Uniform
model. -/
theorem coeFn_unbiasedOp_bernoulliUniform_ae_eq
    (δ : Lp ℝ 2 (marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood))) :
    (@unbiasedOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood) isMarkovKernel_bernoulliLikelihood
        δ : ℝ → ℝ) =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
      fun θ ↦ (1 - θ) * δ false + θ * δ true := by
  have hae := coeFn_unbiasedOp_density_ae_eq_integral measurable_bernoulliLikelihood
    bernoulliLikelihood_nonneg (fun _ ↦ Integrable.of_finite) integral_bernoulliLikelihood_count
    indicator_Ioo_nonneg integrable_indicator_Ioo_one integral_indicator_Ioo_one δ
  have hmem : ∀ᵐ θ ∂densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1), θ ∈ Ioo (0 : ℝ) 1 := by
    rw [densityPrior_indicator_Ioo_eq]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae, hmem] with θ hθ hIoo
  rw [hθ, integral_count_bool, bernoulliLikelihood_false_of_mem_Icc (Ioo_subset_Icc_self hIoo),
    bernoulliLikelihood_true_of_mem_Icc (Ioo_subset_Icc_self hIoo)]
  ring

/-- Bayes operator integral formulas for the Bernoulli–Uniform model on `false` and `true`. -/
theorem coeFn_bayesOp_bernoulliUniform
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    (@bayesOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood) isMarkovKernel_bernoulliLikelihood
        γ : Bool → ℝ) false = 2 * ∫ θ in (0 : ℝ)..1, (1 - θ) * γ θ ∧
      (@bayesOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood) isMarkovKernel_bernoulliLikelihood
        γ : Bool → ℝ) true = 2 * ∫ θ in (0 : ℝ)..1, θ * γ θ := by
  have hae := coeFn_bayesOp_density_ae_eq_integral measurable_bernoulliLikelihood
    bernoulliLikelihood_nonneg (fun _ ↦ Integrable.of_finite) integral_bernoulliLikelihood_count
    (measurable_one.indicator measurableSet_Ioo) indicator_Ioo_nonneg integrable_indicator_Ioo_one
    integral_indicator_Ioo_one γ
  have hval (x : Bool) :
      (@bayesOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
          isProbabilityMeasure_bernoulliUniformPrior
          (densityKernel Measure.count bernoulliLikelihood) isMarkovKernel_bernoulliLikelihood
          γ : Bool → ℝ) x =
        ∫ θ in (0 : ℝ)..1, (if x then 2 * θ else 2 * (1 - θ)) * γ θ := by
    rw [eq_of_ae_eq_marginal_bernoulliUniform hae x, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only; rw [posteriorDensity_def, marginalDensity_bernoulliUniform]
    by_cases hθ : θ ∈ Ioo (0 : ℝ) 1
    · cases x
      · simp only [indicator_of_mem hθ, Pi.one_apply, Bool.false_eq_true, ↓reduceIte]
        rw [bernoulliLikelihood_false_of_mem_Icc (Ioo_subset_Icc_self hθ)]; ring
      · simp only [indicator_of_mem hθ, Pi.one_apply, ↓reduceIte]
        rw [bernoulliLikelihood_true_of_mem_Icc (Ioo_subset_Icc_self hθ)]; ring
    · simp [indicator_of_notMem hθ]
  refine ⟨?_, ?_⟩
  · rw [hval false, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · rw [hval true, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [↓reduceIte]; ring

/-- The unbiasedness operator of the Bernoulli–Uniform model is injective. -/
theorem ker_unbiasedOp_bernoulliUniform_eq_bot :
    (@unbiasedOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      isProbabilityMeasure_bernoulliUniformPrior
      (densityKernel Measure.count bernoulliLikelihood) isMarkovKernel_bernoulliLikelihood).ker =
      ⊥ := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  rw [Submodule.eq_bot_iff]; intro δ hδ
  change unbiasedOp _ _ δ = 0 at hδ
  have hsq : ∫ θ, ((unbiasedOp (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood) δ : ℝ → ℝ) θ) ^ 2
      ∂densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1) = 0 := by
    rw [hδ]
    have hzero : (fun θ ↦ ((0 : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
        ℝ → ℝ) θ ^ 2) =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)] fun _ ↦ 0 :=
      (Lp.coeFn_zero ℝ 2 _).mono fun θ hθ ↦ by dsimp only; rw [hθ, Pi.zero_apply]; norm_num
    rw [integral_congr_ae hzero, integral_zero]
  rw [integral_Ioo_ae_poly4 (δ false ^ 2) (2 * δ false * (δ true - δ false))
      ((δ true - δ false) ^ 2) 0 0 ((coeFn_unbiasedOp_bernoulliUniform_ae_eq δ).mono
    fun θ hθ ↦ by dsimp only; rw [hθ]; ring)] at hsq
  have hcomb : (δ false + (δ true - δ false) / 2) ^ 2 + (δ true - δ false) ^ 2 / 12 = 0 := by
    linarith [hsq]
  have hdiff : δ true - δ false = 0 := by nlinarith [sq_nonneg (δ false + (δ true - δ false) / 2)]
  have h0 : δ false = 0 := by nlinarith [sq_nonneg (δ true - δ false)]
  have h1 : δ true = 0 := by linarith
  rw [Lp.ext_iff]
  exact (Lp.coeFn_zero ℝ 2 (marginalModelMeasure _ _)).mono fun b hb ↦ by
    rw [hb, Pi.zero_apply]; cases b <;> assumption

private lemma memLp_bernoulliUniformPrior_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)) := by
  rw [densityPrior_indicator_Ioo_eq, memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact ((hf.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

private lemma memLp_bernoulliUniformMarginal (f : Bool → ℝ) :
    MemLp f 2 (marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood)) := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  exact (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    Integrable.of_finite

/-- Range characterization of `unbiasedOp` in the Bernoulli–Uniform model: `γ` lies in the range
iff `γ` equals `fun θ ↦ a + b * θ` almost everywhere under the uniform `(0, 1)` prior for some
`a b : ℝ`. -/
theorem mem_range_unbiasedOp_bernoulliUniform_iff
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    γ ∈ (@unbiasedOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).range ↔
      ∃ a b : ℝ, (γ : ℝ → ℝ) =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
        fun θ ↦ a + b * θ := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨δ false, δ true - δ false, ?_⟩
    have hγ : (γ : ℝ → ℝ) =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
        (unbiasedOp _ _ δ : ℝ → ℝ) := by rw [← hδ]; rfl
    filter_upwards [hγ, coeFn_unbiasedOp_bernoulliUniform_ae_eq δ] with θ h1 h2; rw [h1, h2]; ring
  · rintro ⟨a, b, hγ⟩
    let fδ : Bool → ℝ := fun x ↦ if x then a + b else a
    have hfδ := memLp_bernoulliUniformMarginal fδ
    refine ⟨hfδ.toLp fδ, ?_⟩; change unbiasedOp _ _ (hfδ.toLp fδ) = γ; rw [Lp.ext_iff]
    have hpt (x : Bool) : (hfδ.toLp fδ : Bool → ℝ) x = fδ x :=
      eq_of_ae_eq_marginal_bernoulliUniform hfδ.coeFn_toLp x
    filter_upwards [coeFn_unbiasedOp_bernoulliUniform_ae_eq (hfδ.toLp fδ), hγ] with θ hu hθ
    rw [hu, hpt false, hpt true, hθ]; simp only [fδ, Bool.false_eq_true, ↓reduceIte]; ring

private noncomputable def bernoulliUniformMarginalEquiv :
    Lp ℝ 2 (marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood)) ≃ₗ[ℝ] (Bool → ℝ) where
  toFun δ := δ
  map_add' δ₁ δ₂ := funext fun b ↦ eq_of_ae_eq_marginal_bernoulliUniform (Lp.coeFn_add δ₁ δ₂) b
  map_smul' c δ := funext fun b ↦ by
    simpa only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] using
      eq_of_ae_eq_marginal_bernoulliUniform (Lp.coeFn_smul c δ) b
  invFun f := (memLp_bernoulliUniformMarginal f).toLp f
  left_inv δ := Lp.ext_iff.mpr (memLp_bernoulliUniformMarginal (δ : Bool → ℝ)).coeFn_toLp
  right_inv f := funext fun b ↦
    eq_of_ae_eq_marginal_bernoulliUniform (memLp_bernoulliUniformMarginal f).coeFn_toLp b

/-- The range of `unbiasedOp` in the Bernoulli–Uniform model has dimension `2`. -/
theorem finrank_range_unbiasedOp_bernoulliUniform :
    Module.finrank ℝ (@unbiasedOp _ _ _ _
        (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).range = 2 := by
  have hinj := LinearMap.ker_eq_bot.mp ker_unbiasedOp_bernoulliUniform_eq_bot
  rw [LinearMap.finrank_range_of_inj hinj, bernoulliUniformMarginalEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_bool]

/-- The range of `unbiasedOp` in the Bernoulli–Uniform model is closed in `Lp ℝ 2 π`. -/
theorem isClosed_range_unbiasedOp_bernoulliUniform :
    IsClosed ((@unbiasedOp _ _ _ _
        (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).range :
      Set (Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)))) := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  have _ : FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure _ _)) :=
    bernoulliUniformMarginalEquiv.symm.finiteDimensional
  exact isClosed_range_unbiasedOp_of_finiteDimensional_data _ _

/-- The Bayes operator of the Bernoulli–Uniform model is surjective onto `Lp ℝ 2 m`. -/
theorem range_bayesOp_bernoulliUniform_eq_top :
    (@bayesOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).range = ⊤ := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  have _ : FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure _ _)) :=
    bernoulliUniformMarginalEquiv.symm.finiteDimensional
  have hclosed := isClosed_range_bayesOp_of_finiteDimensional
    (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
    (densityKernel Measure.count bernoulliLikelihood)
  rw [← hclosed.submodule_topologicalClosure_eq, topologicalClosure_range_bayesOp_eq_top_iff]
  exact ker_unbiasedOp_bernoulliUniform_eq_bot

private lemma intervalIntegrable_bernoulliUniform
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    IntervalIntegrable (γ : ℝ → ℝ) volume 0 1 ∧
      IntervalIntegrable (fun θ ↦ θ * (γ : ℝ → ℝ) θ) volume 0 1 := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hIoo : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have h1 : Integrable (γ : ℝ → ℝ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← hIoo, ← densityPrior_indicator_Ioo_eq]; exact (Lp.memLp γ).integrable one_le_two
  have h2 : Integrable (fun θ ↦ θ * (γ : ℝ → ℝ) θ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← hIoo, ← densityPrior_indicator_Ioo_eq]
    exact (memLp_bernoulliUniformPrior_of_continuous continuous_id).integrable_mul (Lp.memLp γ)
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h1,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h2⟩

private lemma intervalIntegral_one_sub_mul_bernoulliUniform
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    ∫ θ in (0 : ℝ)..1, (1 - θ) * (γ : ℝ → ℝ) θ =
      (∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ) - ∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ := by
  rcases intervalIntegrable_bernoulliUniform γ with ⟨hi0, hi1⟩
  rw [show (fun θ ↦ (1 - θ) * (γ : ℝ → ℝ) θ) = fun θ ↦ (γ : ℝ → ℝ) θ - θ * (γ : ℝ → ℝ) θ by
      ext θ; ring,
    intervalIntegral.integral_sub hi0 hi1]

/-- Null-space characterization of `bayesOp` in the Bernoulli–Uniform model: `γ` lies in the
kernel iff its zeroth and first moments on `[0, 1]` vanish. -/
theorem mem_ker_bayesOp_bernoulliUniform_iff
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    γ ∈ (@bayesOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).ker ↔
      (∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ = 0) ∧
        (∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ = 0) := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.ext_iff]
  rcases coeFn_bayesOp_bernoulliUniform γ with ⟨h0, h1⟩
  rw [intervalIntegral_one_sub_mul_bernoulliUniform] at h0
  constructor
  · intro hker
    have hae : (bayesOp _ _ γ : Bool → ℝ) =ᵐ[marginalModelMeasure _ _] fun _ ↦ (0 : ℝ) :=
      hker.trans (Lp.coeFn_zero ℝ 2 _)
    have hf := eq_of_ae_eq_marginal_bernoulliUniform hae false
    have ht := eq_of_ae_eq_marginal_bernoulliUniform hae true
    rw [h0] at hf; rw [h1] at ht; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hc0, hc1⟩
    rw [hc0, hc1, sub_zero, mul_zero] at h0; rw [hc1, mul_zero] at h1
    filter_upwards [Lp.coeFn_zero ℝ 2 (marginalModelMeasure _ _)] with b hb
    rw [hb, Pi.zero_apply]; cases b <;> assumption

/-- Explicit orthogonal projection onto `range(unbiasedOp)` in the Bernoulli–Uniform model:
for every `γ : Lp ℝ 2 π`, there exists a unique `γ_e ∈ range(unbiasedOp)` with
`γ - γ_e ∈ ker(bayesOp)`, given both by `(4 * c₀ - 6 * c₁) + (-6 * c₀ + 12 * c₁) * θ` and
by `(2 * δ_π false - δ_π true) + 3 * (δ_π true - δ_π false) * θ`. -/
theorem bernoulliUniformProj_spec
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    let π := densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)
    let P := densityKernel Measure.count bernoulliLikelihood
    let c₀ := ∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ
    let c₁ := ∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ
    let δ_π := @bayesOp _ _ _ _ π isProbabilityMeasure_bernoulliUniformPrior P
      isMarkovKernel_bernoulliLikelihood γ
    (∃! γ_e : Lp ℝ 2 π,
      γ_e ∈ (@unbiasedOp _ _ _ _ π isProbabilityMeasure_bernoulliUniformPrior P
        isMarkovKernel_bernoulliLikelihood).range ∧
      γ - γ_e ∈ (@bayesOp _ _ _ _ π isProbabilityMeasure_bernoulliUniformPrior P
        isMarkovKernel_bernoulliLikelihood).ker) ∧
      ∀ γ_e : Lp ℝ 2 π,
        γ_e ∈ (@unbiasedOp _ _ _ _ π isProbabilityMeasure_bernoulliUniformPrior P
          isMarkovKernel_bernoulliLikelihood).range →
        γ - γ_e ∈ (@bayesOp _ _ _ _ π isProbabilityMeasure_bernoulliUniformPrior P
          isMarkovKernel_bernoulliLikelihood).ker →
        (γ_e : ℝ → ℝ) =ᵐ[π] (fun θ ↦ (4 * c₀ - 6 * c₁) + (-6 * c₀ + 12 * c₁) * θ) ∧
        (γ_e : ℝ → ℝ) =ᵐ[π]
          fun θ ↦ (2 * (δ_π : Bool → ℝ) false - (δ_π : Bool → ℝ) true) +
            3 * ((δ_π : Bool → ℝ) true - (δ_π : Bool → ℝ) false) * θ := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  intro π P c₀ c₁ δ_π
  let a₀ : ℝ := 4 * c₀ - 6 * c₁
  let a₁ : ℝ := -6 * c₀ + 12 * c₁
  let f_e : ℝ → ℝ := fun θ ↦ a₀ + a₁ * θ
  have hf_e : MemLp f_e 2 π := memLp_bernoulliUniformPrior_of_continuous (by fun_prop)
  let γ_e : Lp ℝ 2 π := hf_e.toLp f_e
  have hγe_ae : (γ_e : ℝ → ℝ) =ᵐ[π] f_e := hf_e.coeFn_toLp
  have hγe_range : γ_e ∈ (unbiasedOp π P).range :=
    (mem_range_unbiasedOp_bernoulliUniform_iff γ_e).mpr ⟨a₀, a₁, hγe_ae⟩
  rcases intervalIntegrable_bernoulliUniform γ with ⟨hi0, hi1⟩
  have hdiff_ae : ((γ - γ_e : Lp ℝ 2 π) : ℝ → ℝ) =ᵐ[π] fun θ ↦ (γ : ℝ → ℝ) θ - f_e θ :=
    (Lp.coeFn_sub γ γ_e).trans <| hγe_ae.mono fun θ hge ↦ by simp [Pi.sub_apply, hge]
  have hθdiff_ae : (fun θ ↦ θ * ((γ - γ_e : Lp ℝ 2 π) : ℝ → ℝ) θ) =ᵐ[π]
      fun θ ↦ θ * (γ : ℝ → ℝ) θ - θ * f_e θ :=
    hdiff_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring
  have hIoo_ae {u v : ℝ → ℝ} (h : u =ᵐ[π] v) : ∫ θ in (0 : ℝ)..1, u θ = ∫ θ in (0 : ℝ)..1, v θ := by
    dsimp only [π] at h; rw [densityPrior_indicator_Ioo_eq] at h
    simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae h
  have hγe_ker : γ - γ_e ∈ (bayesOp π P).ker := by
    rw [mem_ker_bayesOp_bernoulliUniform_iff]
    refine ⟨?_, ?_⟩
    · rw [hIoo_ae hdiff_ae, intervalIntegral.integral_sub hi0
          ((by fun_prop : Continuous f_e).intervalIntegrable 0 1),
        intervalIntegral_Ioo_ae_poly4 (u := f_e) a₀ a₁ 0 0 0
          (ae_of_all _ fun θ ↦ by dsimp [f_e]; ring)]
      dsimp only [a₀, a₁, c₀, c₁]; ring
    · rw [hIoo_ae hθdiff_ae, intervalIntegral.integral_sub hi1
          ((by fun_prop : Continuous fun θ ↦ θ * f_e θ).intervalIntegrable 0 1),
        intervalIntegral_Ioo_ae_poly4 (u := fun θ ↦ θ * f_e θ) 0 a₀ a₁ 0 0
          (ae_of_all _ fun θ ↦ by dsimp [f_e]; ring)]
      dsimp only [a₀, a₁, c₀, c₁]; ring
  have huniq : ∀ γ' : Lp ℝ 2 π,
      γ' ∈ (unbiasedOp π P).range → γ - γ' ∈ (bayesOp π P).ker → γ' = γ_e := by
    intro γ' hγ'_range hγ'_ker
    have hdiff_ker : γ' - γ_e ∈ (bayesOp π P).ker := by
      rw [show γ' - γ_e = (γ - γ_e) - (γ - γ') by abel]
      exact (bayesOp π P).ker.sub_mem hγe_ker hγ'_ker
    exact sub_eq_zero.mp <| Submodule.disjoint_def.mp (unbiasedOp π P).range.orthogonal_disjoint _
      ((unbiasedOp π P).range.sub_mem hγ'_range hγe_range)
      (orthogonal_range_unbiasedOp π P ▸ hdiff_ker)
  have hγe_ae2 : (γ_e : ℝ → ℝ) =ᵐ[π]
      fun θ ↦ (2 * (δ_π : Bool → ℝ) false - (δ_π : Bool → ℝ) true) +
        3 * ((δ_π : Bool → ℝ) true - (δ_π : Bool → ℝ) false) * θ := by
    rcases coeFn_bayesOp_bernoulliUniform γ with ⟨hδ0, hδ1⟩
    rw [intervalIntegral_one_sub_mul_bernoulliUniform] at hδ0
    refine hγe_ae.mono fun θ hθ ↦ ?_
    dsimp only at hθ ⊢; dsimp only [δ_π]; rw [hθ, hδ0, hδ1]; dsimp only [f_e, a₀, a₁, c₀, c₁]; ring
  refine ⟨⟨γ_e, ⟨hγe_range, hγe_ker⟩, fun γ' ⟨hr, hk⟩ ↦ huniq γ' hr hk⟩, ?_⟩
  intro γ' hr hk; rw [huniq γ' hr hk]; exact ⟨hγe_ae, hγe_ae2⟩

/-- Concrete Bernoulli–Uniform positive witness: for `γ(θ) = 1 - θ^2`, the orthogonal
decomposition `γ = γ_e + α` with `γ_e(θ) = 7/6 - θ ∈ range(unbiasedOp)` and
`α(θ) = -1/6 + θ - θ^2 ∈ ker(bayesOp)` satisfies `δ_π(false) = 5/6`, `δ_π(true) = 1/2`,
`‖α‖^2 = 1/180`, and `bayesRiskL2 π P δ_π γ_e = 1/18 < 11/180 = bayesRiskL2 π P δ_π γ`. -/
theorem exists_bernoulliUniform_density_witness :
    ∃ (_ : IsProbabilityMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)))
      (_ : IsMarkovKernel (densityKernel Measure.count bernoulliLikelihood))
      (γ γ_e α : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))),
      let π := densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)
      let P := densityKernel Measure.count bernoulliLikelihood
      let δ_π := bayesOp π P γ
      γ =ᵐ[π] (fun θ ↦ 1 - θ ^ 2) ∧
      γ_e =ᵐ[π] (fun θ ↦ 7 / 6 - θ) ∧
      α =ᵐ[π] (fun θ ↦ -1 / 6 + θ - θ ^ 2) ∧
      γ = γ_e + α ∧
      γ_e ∈ (unbiasedOp π P).range ∧
      γ_e ∈ (bayesOp π P).kerᗮ ∧
      α ∈ (bayesOp π P).ker ∧
      α ≠ 0 ∧
      (δ_π : Bool → ℝ) false = 5 / 6 ∧
      (δ_π : Bool → ℝ) true = 1 / 2 ∧
      ‖α‖ ^ 2 = 1 / 180 ∧
      bayesRiskL2 π P δ_π γ_e = 1 / 18 ∧
      bayesRiskL2 π P δ_π γ = 11 / 180 ∧
      bayesRiskL2 π P δ_π γ_e < bayesRiskL2 π P δ_π γ := by
  have hπ_prob := isProbabilityMeasure_bernoulliUniformPrior
  have hP_mark := isMarkovKernel_bernoulliLikelihood
  let π := densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)
  let P := densityKernel Measure.count bernoulliLikelihood
  let fγ : ℝ → ℝ := fun θ ↦ 1 - θ ^ 2
  let fγe : ℝ → ℝ := fun θ ↦ 7 / 6 - θ
  let fα : ℝ → ℝ := fun θ ↦ -1 / 6 + θ - θ ^ 2
  let fδe : Bool → ℝ := fun b ↦ if b then 1 / 6 else 7 / 6
  have hfγ_lp : MemLp fγ 2 π := memLp_bernoulliUniformPrior_of_continuous (by fun_prop)
  have hfγe_lp : MemLp fγe 2 π := memLp_bernoulliUniformPrior_of_continuous (by fun_prop)
  have hfα_lp : MemLp fα 2 π := memLp_bernoulliUniformPrior_of_continuous (by fun_prop)
  have hfδe_lp : MemLp fδe 2 (marginalModelMeasure π P) := memLp_bernoulliUniformMarginal fδe
  let γ : Lp ℝ 2 π := hfγ_lp.toLp fγ
  let γ_e : Lp ℝ 2 π := hfγe_lp.toLp fγe
  let α : Lp ℝ 2 π := hfα_lp.toLp fα
  let δ_e : Lp ℝ 2 (marginalModelMeasure π P) := hfδe_lp.toLp fδe
  let δ_π := bayesOp π P γ
  have hγ_ae : (γ : ℝ → ℝ) =ᵐ[π] fγ := hfγ_lp.coeFn_toLp
  have hγe_ae : (γ_e : ℝ → ℝ) =ᵐ[π] fγe := hfγe_lp.coeFn_toLp
  have hα_ae : (α : ℝ → ℝ) =ᵐ[π] fα := hfα_lp.coeFn_toLp
  have hdecomp : γ = γ_e + α := by
    rw [Lp.ext_iff]
    filter_upwards [hγ_ae, Lp.coeFn_add γ_e α, hγe_ae, hα_ae] with θ h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; simp only [fγ, fγe, fα]; ring
  have hγe_range : γ_e ∈ (unbiasedOp π P).range := by
    refine ⟨δ_e, ?_⟩; change unbiasedOp π P δ_e = γ_e; rw [Lp.ext_iff]
    filter_upwards [coeFn_unbiasedOp_bernoulliUniform_ae_eq δ_e, hγe_ae] with θ h1 h2
    rw [h1, eq_of_ae_eq_marginal_bernoulliUniform hfδe_lp.coeFn_toLp false,
      eq_of_ae_eq_marginal_bernoulliUniform hfδe_lp.coeFn_toLp true, h2]
    simp only [fδe, fγe, Bool.false_eq_true, ↓reduceIte]; ring
  have hγe_orth : γ_e ∈ (bayesOp π P).kerᗮ := by
    rw [← topologicalClosure_range_unbiasedOp_eq_orthogonal_ker]
    exact Submodule.le_topologicalClosure _ hγe_range
  have hα_ker : α ∈ (bayesOp π P).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.ext_iff]
    rcases coeFn_bayesOp_bernoulliUniform α with ⟨h0, h1⟩
    rw [intervalIntegral_Ioo_ae_poly4 (-1 / 6) (7 / 6) (-2) 1 0
      (hα_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; simp only [fα]; ring)] at h0
    rw [intervalIntegral_Ioo_ae_poly4 0 (-1 / 6) 1 (-1) 0
      (hα_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; simp only [fα]; ring)] at h1
    norm_num at h0 h1
    change (bayesOp π P α : Bool → ℝ) false = 0 at h0
    change (bayesOp π P α : Bool → ℝ) true = 0 at h1
    exact ae_of_all _ fun b ↦ by cases b <;> simp [h0, h1]
  have hα_norm : ‖α‖ ^ 2 = 1 / 180 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_Ioo_ae_poly4 (1 / 36) (-1 / 3)
      (4 / 3) (-2) 1 (hα_ae.mono fun θ hθ ↦ by
        dsimp only; rw [hθ, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
          RCLike.re_to_real]; simp only [fα]; ring)]
    norm_num
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hα_norm; norm_num at hα_norm
  have hδπ0 : (δ_π : Bool → ℝ) false = 5 / 6 := by
    rcases coeFn_bayesOp_bernoulliUniform γ with ⟨h0, -⟩
    change (bayesOp π P γ : Bool → ℝ) false = 5 / 6
    rw [h0, intervalIntegral_Ioo_ae_poly4 1 (-1) (-1) 1 0
      (hγ_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; simp only [fγ]; ring)]
    norm_num
  have hδπ1 : (δ_π : Bool → ℝ) true = 1 / 2 := by
    rcases coeFn_bayesOp_bernoulliUniform γ with ⟨-, h1⟩
    change (bayesOp π P γ : Bool → ℝ) true = 1 / 2
    rw [h1, intervalIntegral_Ioo_ae_poly4 0 1 0 (-1) 0
      (hγ_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; simp only [fγ]; ring)]
    norm_num
  have hrisk_e : bayesRiskL2 π P δ_π γ_e = 1 / 18 := by
    have hδπ_eq : δ_π = bayesOp π P γ_e := bayesOp_eq_of_decomp hdecomp hα_ker
    rw [hδπ_eq, bayesRiskL2_bayesOp_eq_inner_bias, L2.inner_def]
    have hae : (fun θ ↦ inner ℝ ((γ_e - unbiasedOp π P (bayesOp π P γ_e) : Lp ℝ 2 π) θ)
        ((γ_e : ℝ → ℝ) θ)) =ᵐ[π]
        fun θ ↦ 7 / 18 + (-10 / 9) * θ + (2 / 3) * θ ^ 2 + 0 * θ ^ 3 + 0 * θ ^ 4 := by
      filter_upwards [Lp.coeFn_sub γ_e (unbiasedOp π P (bayesOp π P γ_e)), hγe_ae,
        coeFn_unbiasedOp_bernoulliUniform_ae_eq (bayesOp π P γ_e)] with θ hsub hge hu
      rw [hsub, Pi.sub_apply, hge, hu, show (bayesOp π P γ_e : Bool → ℝ) false = 5 / 6 from
          hδπ_eq ▸ hδπ0, show (bayesOp π P γ_e : Bool → ℝ) true = 1 / 2 from hδπ_eq ▸ hδπ1,
        real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      simp only [fγe]; ring
    rw [integral_Ioo_ae_poly4 _ _ _ _ _ hae]; norm_num
  have hrisk_full : bayesRiskL2 π P δ_π γ = 11 / 180 := by
    change bayesRiskL2 π P (bayesOp π P γ) γ = 11 / 180
    rw [bayesRiskL2_bayesOp_add_norm_sq_of_decomp hdecomp hγe_orth hα_ker]
    change bayesRiskL2 π P δ_π γ_e + ‖α‖ ^ 2 = 11 / 180
    rw [hrisk_e, hα_norm]; norm_num
  exact ⟨hπ_prob, hP_mark, γ, γ_e, α, hγ_ae, hγe_ae, hα_ae, hdecomp, hγe_range, hγe_orth,
    hα_ker, hα_ne, hδπ0, hδπ1, hα_norm, hrisk_e, hrisk_full, by linarith⟩

/-- The range of `unbiasedOp` in the Bernoulli–Uniform model is a proper subspace of
`Lp ℝ 2 π`. -/
theorem range_unbiasedOp_bernoulliUniform_ne_top :
    (@unbiasedOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).range ≠ ⊤ := by
  rcases exists_bernoulliUniform_density_witness with
    ⟨hprob, hmark, _, _, α, _, _, _, _, _, _, hα_ker, hα_ne, -⟩
  intro htop
  have hbot : (@bayesOp _ _ _ _ _ hprob _ hmark).ker = ⊥ := by
    rw [← orthogonal_range_unbiasedOp, htop, Submodule.top_orthogonal_eq_bot]
  exact hα_ne (by rw [hbot] at hα_ker; exact hα_ker)

end BernoulliUniform


end Papers.arxiv_1512_03508
