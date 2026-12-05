module

public import PaperLib.Analysis.OrthogonalPolynomials.LegendreChristoffel
public import PaperLib.Statistics.Estimation.EstimatorDuality.Basic
public import PaperLib.Statistics.Estimation.EstimatorDuality.Density
public import Papers.arxiv_1512_03508.BernoulliUniform
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Polynomial.Bernstein
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Example 2 of Noorbaloochi and Meeden (`arXiv:1512.03508v1`)

Formalization of Example 2 (Section 5, lines 443–495) from Siamak Noorbaloochi and Glen Meeden,
*Unbiasedness and Bayes Estimation*, `arXiv:1512.03508v1` (CC0 1.0), built on
`PaperLib.Statistics.Estimation.EstimatorDuality.{Basic,Density}`,
`Papers.arxiv_1512_03508.BernoulliUniform`, and
`PaperLib.Analysis.OrthogonalPolynomials.LegendreChristoffel`.

## Main declarations

- `Papers.arxiv_1512_03508.instIsProbabilityMeasureUniformIoo`,
  `Papers.arxiv_1512_03508.instIsMarkovKernelBernoulliLikelihood`,
  `Papers.arxiv_1512_03508.ex2_memLp_uniformIoo`,
  `Papers.arxiv_1512_03508.ex2UniformLp`,
  `Papers.arxiv_1512_03508.ex2PolyToLp`,
  `Papers.arxiv_1512_03508.ex2Exp`, `Papers.arxiv_1512_03508.ex2ExpProj`,
  `Papers.arxiv_1512_03508.ex2PrintedExpError`,
  `Papers.arxiv_1512_03508.ex2RepairedExpError`,
  `Papers.arxiv_1512_03508.ex2OneSubSq`,
  `Papers.arxiv_1512_03508.ex2OneSubSqProj`,
  `Papers.arxiv_1512_03508.ex2OneSubSqErr`:
  Uniform(0, 1) prior, Bernoulli likelihood kernel, $L^2(\pi)$ embeddings, and concrete estimands.
- `Papers.arxiv_1512_03508.ex2_bernoulli_range_unbiasedOp_iff`,
  `Papers.arxiv_1512_03508.ex2_exp_not_mem_range_unbiasedOp`,
  `Papers.arxiv_1512_03508.ex2_bayesOp_exp`,
  `Papers.arxiv_1512_03508.ex2_exp_normal_equations`,
  `Papers.arxiv_1512_03508.ex2_exp_proj_decomp`,
  `Papers.arxiv_1512_03508.ex2_bayesRisk_exp`,
  `Papers.arxiv_1512_03508.ex2_bayesRisk_exp_proj`,
  `Papers.arxiv_1512_03508.ex2_bayesRisk_exp_proj_lt`,
  `Papers.arxiv_1512_03508.ex2_printed_error_series_bayesOp_ne_zero`,
  `Papers.arxiv_1512_03508.ex2_printed_exp_risk_neg`:
  Bernoulli–Uniform linear range, non-estimability of `Real.exp`, Bayes estimator, normal
  equations, exact Bayes risks, strict risk reduction, and counterexamples to the printed line 460
  error series and line 462 risk sign.
- `Papers.arxiv_1512_03508.ex2_bayesOp_one_sub_sq`,
  `Papers.arxiv_1512_03508.ex2_deg_two_mem_ker_bayesOp_iff`,
  `Papers.arxiv_1512_03508.ex2_one_sub_sq_decomp`:
  quadratic estimand `1 - θ^2`, degree-two nullspace characterization `a/6 - aθ + aθ^2`, and
  orthogonal decomposition `(7/6 - θ) + (-1/6 + θ - θ^2)`.
- `Papers.arxiv_1512_03508.binomLikelihood`,
  `Papers.arxiv_1512_03508.binomKernel`,
  `Papers.arxiv_1512_03508.isMarkovKernel_binomKernel`,
  `Papers.arxiv_1512_03508.ex2_binom_range_unbiasedOp_eq_poly`,
  `Papers.arxiv_1512_03508.ex2_binom_mem_range_unbiasedOp_iff`,
  `Papers.arxiv_1512_03508.ex2OrthonormalLegendrePoly`,
  `Papers.arxiv_1512_03508.ex2OrthonormalLegendrePoly_zero`,
  `Papers.arxiv_1512_03508.orthonormal_ex2OrthonormalLegendrePoly`,
  `Papers.arxiv_1512_03508.orthonormal_ex2OrthonormalLegendrePoly_fin`,
  `Papers.arxiv_1512_03508.span_ex2OrthonormalLegendrePoly`,
  `Papers.arxiv_1512_03508.ex2_binom_bayesOp_eq_sum_orthonormal`,
  `Papers.arxiv_1512_03508.ex2_binom_bayesOp_eq_sum_legendre`:
  Binomial(`n, θ`)–Uniform(`0, 1`) kernel, degree-`≤ n` polynomial range characterization via
  Bernstein polynomials, orthonormal shifted Legendre basis, and orthonormal series expansion of
  the Bayes operator.

## Source correspondence

From `main.tex` (`arXiv:1512.03508v1`, Section 5, Example 2, lines 443–495):
- Lines 443–464: `ex2_bernoulli_range_unbiasedOp_iff`, `ex2_exp_not_mem_range_unbiasedOp`,
  `ex2_bayesOp_exp`, `ex2_exp_normal_equations`, `ex2_exp_proj_decomp`, `ex2_bayesRisk_exp`,
  `ex2_bayesRisk_exp_proj`, `ex2_bayesRisk_exp_proj_lt`,
  `ex2_printed_error_series_bayesOp_ne_zero`, `ex2_printed_exp_risk_neg`.
- Lines 465–476: `ex2_bayesOp_one_sub_sq`, `ex2_deg_two_mem_ker_bayesOp_iff`,
  `ex2_one_sub_sq_decomp`.
- Lines 479–495: `binomLikelihood`, `binomKernel`, `isMarkovKernel_binomKernel`,
  `ex2_binom_range_unbiasedOp_eq_poly`, `ex2OrthonormalLegendrePoly`,
  `ex2OrthonormalLegendrePoly_zero`, `ex2_binom_bayesOp_eq_sum_orthonormal`,
  `ex2_binom_bayesOp_eq_sum_legendre`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Filter
open PaperLib.OrthogonalPolynomials
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat Polynomial

namespace Papers.arxiv_1512_03508

/-! ### Uniform`(0, 1)` prior, Bernoulli model, and $L^2(\pi)$ carriers -/

local notation "πU" => densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)
local notation "PB" => densityKernel Measure.count bernoulliLikelihood

section Setup

/-- Typeclass instance witnessing that the uniform prior on `(0, 1)` is a probability measure. -/
scoped instance instIsProbabilityMeasureUniformIoo : IsProbabilityMeasure πU :=
  isProbabilityMeasure_bernoulliUniformPrior

/-- Typeclass instance witnessing that the Bernoulli likelihood kernel is a Markov kernel. -/
scoped instance instIsMarkovKernelBernoulliLikelihood : IsMarkovKernel PB :=
  isMarkovKernel_bernoulliLikelihood

private lemma densityPrior_Ioo_eq : πU = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [densityPrior_def, ← withDensity_indicator_one measurableSet_Ioo]
  congr 1; ext θ; by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]

private lemma ae_mem_Ioo_uniformIoo : ∀ᵐ θ ∂πU, θ ∈ Ioo (0 : ℝ) 1 := by
  rw [densityPrior_Ioo_eq]; exact ae_restrict_mem measurableSet_Ioo

/-- Every continuous function `f : ℝ → ℝ` lies in `L²` under the uniform `(0, 1)` prior. -/
theorem ex2_memLp_uniformIoo {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 πU := by
  rw [densityPrior_Ioo_eq, memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact ((hf.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- Canonical embedding of a continuous function `f : ℝ → ℝ` into `Lp ℝ 2` under the uniform
`(0, 1)` prior. -/
noncomputable def ex2UniformLp (f : ℝ → ℝ) (hf : Continuous f) : Lp ℝ 2 πU :=
  (ex2_memLp_uniformIoo hf).toLp f

@[grind =] theorem ex2UniformLp_def (f : ℝ → ℝ) (hf : Continuous f) :
    ex2UniformLp f hf = (ex2_memLp_uniformIoo hf).toLp f := rfl

theorem coeFn_ex2UniformLp (f : ℝ → ℝ) (hf : Continuous f) :
    (ex2UniformLp f hf : ℝ → ℝ) =ᵐ[πU] f := MemLp.coeFn_toLp _

private lemma integral_uniformIoo_eq_interval {f : ℝ → ℝ} :
    ∫ θ, f θ ∂πU = ∫ θ in (0 : ℝ)..1, f θ := by
  rw [densityPrior_Ioo_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_Ioo_ae_eq {u v : ℝ → ℝ} (h : u =ᵐ[πU] v) :
    ∫ θ in (0 : ℝ)..1, u θ = ∫ θ in (0 : ℝ)..1, v θ := by
  rw [← integral_uniformIoo_eq_interval, integral_congr_ae h, integral_uniformIoo_eq_interval]

private lemma indicator_Ioo_measurable :
    Measurable (Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ)) :=
  measurable_const.indicator measurableSet_Ioo

private lemma indicator_Ioo_nonneg (θ : ℝ) :
    0 ≤ Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ) θ := by
  by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]

private lemma integrable_indicator_Ioo_one :
    Integrable (Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ)) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr <|
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma integral_indicator_Ioo_one :
    ∫ θ, Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ) θ ∂volume = 1 := by
  rw [integral_indicator measurableSet_Ioo]; simp

private lemma integral_Ioo_poly4 (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ θ in (0 : ℝ)..1, (c₀ + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3 + c₄ * θ ^ 4) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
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
    intervalIntegral.integral_add hc h1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [integral_id, integral_pow]; ring

private lemma integral_Ioo_ae_poly4 {u : ℝ → ℝ} (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hu : u =ᵐ[πU] fun θ ↦ c₀ + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3 + c₄ * θ ^ 4) :
    ∫ θ in (0 : ℝ)..1, u θ = c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
  rw [intervalIntegral_Ioo_ae_eq hu, integral_Ioo_poly4]

private lemma memLp_bernoulliMarginal (f : Bool → ℝ) : MemLp f 2 (marginalModelMeasure πU PB) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    Integrable.of_finite

private lemma eq_of_ae_eq_bernoulliMarginal {f g : Bool → ℝ}
    (h : f =ᵐ[marginalModelMeasure πU PB] g) (x : Bool) : f x = g x := by
  by_contra hne
  have hs := measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)
  rcases marginalModelMeasure_bernoulliUniform with ⟨h0, h1⟩
  cases x <;> [rw [h0] at hs; rw [h1] at hs] <;> simp at hs

/-- Linear embedding of real polynomials `ℝ[X]` into `Lp ℝ 2` under the uniform `(0, 1)` prior. -/
noncomputable def ex2PolyToLp : ℝ[X] →ₗ[ℝ] Lp ℝ 2 πU where
  toFun p := ex2UniformLp (fun θ ↦ p.eval θ) p.continuous
  map_add' p q := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_ex2UniformLp _ (p + q).continuous,
      Lp.coeFn_add (ex2UniformLp _ p.continuous) (ex2UniformLp _ q.continuous),
      coeFn_ex2UniformLp _ p.continuous, coeFn_ex2UniformLp _ q.continuous] with θ h0 h1 h2 h3
    rw [h0, h1, Pi.add_apply, h2, h3, Polynomial.eval_add]
  map_smul' c p := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_ex2UniformLp _ (c • p).continuous,
      Lp.coeFn_smul c (ex2UniformLp _ p.continuous),
      coeFn_ex2UniformLp _ p.continuous] with θ h0 h1 h2
    rw [RingHom.id_apply, h0, h1, Pi.smul_apply, smul_eq_mul, h2, Polynomial.eval_smul, smul_eq_mul]

@[grind =] theorem ex2PolyToLp_def (p : ℝ[X]) :
    ex2PolyToLp p = ex2UniformLp (fun θ ↦ p.eval θ) p.continuous := rfl

theorem coeFn_ex2PolyToLp (p : ℝ[X]) : (ex2PolyToLp p : ℝ → ℝ) =ᵐ[πU] fun θ ↦ p.eval θ :=
  coeFn_ex2UniformLp (fun θ ↦ p.eval θ) p.continuous

@[simp, grind =] theorem ex2PolyToLp_one : ex2PolyToLp 1 = Lp.const 2 πU (1 : ℝ) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_ex2PolyToLp 1, Lp.coeFn_const 2 πU (1 : ℝ)] with θ h1 h2
  rw [h1, h2, Polynomial.eval_one]; rfl

end Setup

/-! ### Bernoulli(`θ`) + Uniform(`0, 1`): exponential and quadratic estimands -/

section BernoulliExample

/-- Range characterization of `unbiasedOp` in the Bernoulli–Uniform model: linear functions
`θ ↦ a₀ + a₁ * θ`. -/
theorem ex2_bernoulli_range_unbiasedOp_iff (γ : Lp ℝ 2 πU) :
    γ ∈ (unbiasedOp πU PB).range ↔ ∃ a₀ a₁ : ℝ, (γ : ℝ → ℝ) =ᵐ[πU] fun θ ↦ a₀ + a₁ * θ := by
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨δ false, δ true - δ false, ?_⟩
    have hγ : (γ : ℝ → ℝ) =ᵐ[πU] (unbiasedOp πU PB δ : ℝ → ℝ) := by rw [← hδ]; rfl
    filter_upwards [hγ, coeFn_unbiasedOp_bernoulliUniform_ae_eq δ] with θ h1 h2
    rw [h1, h2]; ring
  · rintro ⟨a₀, a₁, hγ⟩
    let fδ : Bool → ℝ := fun b ↦ if b then a₀ + a₁ else a₀
    have hfδ := memLp_bernoulliMarginal fδ
    refine ⟨hfδ.toLp fδ, ?_⟩
    change unbiasedOp πU PB (hfδ.toLp fδ) = γ; rw [Lp.ext_iff]
    have hpt (b : Bool) : (hfδ.toLp fδ : Bool → ℝ) b = fδ b :=
      eq_of_ae_eq_bernoulliMarginal hfδ.coeFn_toLp b
    filter_upwards [coeFn_unbiasedOp_bernoulliUniform_ae_eq (hfδ.toLp fδ), hγ] with θ hu hθ
    rw [hu, hpt false, hpt true, hθ]; simp only [fδ, Bool.false_eq_true, ↓reduceIte]; ring

/-- Exponential estimand `θ ↦ Real.exp θ` in `Lp ℝ 2` under the uniform `(0, 1)` prior. -/
noncomputable def ex2Exp : Lp ℝ 2 πU := ex2UniformLp Real.exp Real.continuous_exp

@[grind =] theorem ex2Exp_def : ex2Exp = ex2UniformLp Real.exp Real.continuous_exp := rfl

theorem coeFn_ex2Exp : (ex2Exp : ℝ → ℝ) =ᵐ[πU] Real.exp :=
  coeFn_ex2UniformLp Real.exp Real.continuous_exp

/-- Least-squares projection `γ_e(θ) = (4 * Real.exp 1 - 10) + (18 - 6 * Real.exp 1) * θ` of
`ex2Exp` onto the linear estimable subspace. -/
noncomputable def ex2ExpProj : Lp ℝ 2 πU :=
  ex2PolyToLp (Polynomial.C (4 * Real.exp 1 - 10) +
    Polynomial.C (18 - 6 * Real.exp 1) * Polynomial.X)

@[grind =] theorem ex2ExpProj_def :
    ex2ExpProj = ex2PolyToLp (Polynomial.C (4 * Real.exp 1 - 10) +
      Polynomial.C (18 - 6 * Real.exp 1) * Polynomial.X) := rfl

theorem coeFn_ex2ExpProj :
    (ex2ExpProj : ℝ → ℝ) =ᵐ[πU] fun θ ↦ (4 * Real.exp 1 - 10) + (18 - 6 * Real.exp 1) * θ := by
  rw [ex2ExpProj_def]
  filter_upwards [coeFn_ex2PolyToLp (Polynomial.C (4 * Real.exp 1 - 10) +
    Polynomial.C (18 - 6 * Real.exp 1) * Polynomial.X)] with θ hθ; simpa using hθ

private lemma intervalIntegral_exp_zero_one : ∫ θ in (0 : ℝ)..1, Real.exp θ = Real.exp 1 - 1 := by
  rw [integral_exp, Real.exp_zero]

private lemma intervalIntegral_mul_exp_zero_one : ∫ θ in (0 : ℝ)..1, θ * Real.exp θ = 1 := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.exp t) (θ * Real.exp θ) θ := fun θ _ ↦
    (((hasDerivAt_id θ).sub_const 1).mul (Real.hasDerivAt_exp θ)).congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

private lemma intervalIntegral_lin_mul_exp (a b : ℝ) :
    ∫ θ in (0 : ℝ)..1, (a + b * θ) * Real.exp θ = a * (Real.exp 1 - 1) + b := by
  have hfn : (fun θ : ℝ ↦ (a + b * θ) * Real.exp θ) =
      fun θ ↦ a * Real.exp θ + b * (θ * Real.exp θ) := by ext θ; ring
  rw [hfn, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_zero_one, intervalIntegral_mul_exp_zero_one, mul_one]

private lemma intervalIntegral_exp_sq_zero_one :
    ∫ θ in (0 : ℝ)..1, Real.exp θ ^ 2 = (Real.exp 1 ^ 2 - 1) / 2 := by
  have hfn : (fun θ : ℝ ↦ Real.exp θ ^ 2) = fun θ ↦ Real.exp (2 * θ) := by
    ext θ; rw [sq, ← Real.exp_add, two_mul]
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t) / 2) (Real.exp (2 * θ)) θ := fun θ _ ↦
    (((Real.hasDerivAt_exp (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).div_const
      2).congr_deriv (by simp)
  rw [hfn, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1), mul_one, mul_zero, Real.exp_zero,
    show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]; ring

private lemma exp_sub_proj_norm_sq :
    ‖ex2Exp - ex2ExpProj‖ ^ 2 = (-7 * Real.exp 1 ^ 2 + 40 * Real.exp 1 - 57) / 2 := by
  have hlin : ∫ θ in (0 : ℝ)..1,
      ((4 * Real.exp 1 - 10) + (18 - 6 * Real.exp 1) * θ) * Real.exp θ =
      4 * Real.exp 1 ^ 2 - 20 * Real.exp 1 + 28 := by rw [intervalIntegral_lin_mul_exp]; ring
  have hsq : ∫ θ in (0 : ℝ)..1, ((4 * Real.exp 1 - 10) + (18 - 6 * Real.exp 1) * θ) ^ 2 =
      4 * Real.exp 1 ^ 2 - 20 * Real.exp 1 + 28 := by
    rw [show (fun θ ↦ ((4 * Real.exp 1 - 10) + (18 - 6 * Real.exp 1) * θ) ^ 2) =
        fun θ ↦ (4 * Real.exp 1 - 10) ^ 2 + 2 * (4 * Real.exp 1 - 10) * (18 - 6 * Real.exp 1) * θ +
          (18 - 6 * Real.exp 1) ^ 2 * θ ^ 2 + 0 * θ ^ 3 + 0 * θ ^ 4 by ext θ; ring,
      integral_Ioo_poly4]; ring
  have hae : (fun θ ↦ inner ℝ ((ex2Exp - ex2ExpProj : Lp ℝ 2 πU) θ)
      ((ex2Exp - ex2ExpProj : Lp ℝ 2 πU) θ)) =ᵐ[πU]
      fun θ ↦ Real.exp θ ^ 2 -
        2 * (((4 * Real.exp 1 - 10) + (18 - 6 * Real.exp 1) * θ) * Real.exp θ) +
        ((4 * Real.exp 1 - 10) + (18 - 6 * Real.exp 1) * θ) ^ 2 := by
    filter_upwards [Lp.coeFn_sub ex2Exp ex2ExpProj, coeFn_ex2Exp, coeFn_ex2ExpProj] with
      θ hs he hp
    simp only [hs, Pi.sub_apply, he, hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; ring
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_uniformIoo_eq_interval,
    intervalIntegral_Ioo_ae_eq hae,
    intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) 0 1).sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1))
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral_exp_sq_zero_one, hlin, hsq]; ring

private lemma exp_sub_proj_norm_sq_pos : 0 < (-7 * Real.exp 1 ^ 2 + 40 * Real.exp 1 - 57) / 2 := by
  rw [show (-7 * Real.exp 1 ^ 2 + 40 * Real.exp 1 - 57) / 2 =
    -((7 * Real.exp 1 - 19) * (Real.exp 1 - 3)) / 2 by ring]
  nlinarith [Real.exp_one_gt_d9, Real.exp_one_lt_three]

/-- Bayes estimator of `Real.exp` under the Bernoulli–Uniform model: `2 * (exp 1 - 2)` at `false`
and `2` at `true`. -/
theorem ex2_bayesOp_exp :
    (bayesOp πU PB ex2Exp : Bool → ℝ) false = 2 * (Real.exp 1 - 2) ∧
    (bayesOp πU PB ex2Exp : Bool → ℝ) true = 2 := by
  rcases coeFn_bayesOp_bernoulliUniform ex2Exp with ⟨h0, h1⟩
  have hi0 : ∫ θ in (0 : ℝ)..1, (1 - θ) * (ex2Exp : ℝ → ℝ) θ = Real.exp 1 - 2 := by
    rw [intervalIntegral_Ioo_ae_eq (v := fun θ ↦ (1 + (-1) * θ) * Real.exp θ)
      (coeFn_ex2Exp.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring),
      intervalIntegral_lin_mul_exp]; ring
  have hi1 : ∫ θ in (0 : ℝ)..1, θ * (ex2Exp : ℝ → ℝ) θ = 1 := by
    rw [intervalIntegral_Ioo_ae_eq (v := fun θ ↦ θ * Real.exp θ)
      (coeFn_ex2Exp.mono fun θ hθ ↦ by dsimp only; rw [hθ]), intervalIntegral_mul_exp_zero_one]
  exact ⟨by rw [h0, hi0], by rw [h1, hi1, mul_one]⟩

/-- Normal equations for the $L^2(\pi)$-projection of `Real.exp θ` onto linear functions
`a₀ + a₁ * θ`: the unique solution is `(a₀, a₁) = (4 * exp 1 - 10, 18 - 6 * exp 1)`. -/
theorem ex2_exp_normal_equations (a₀ a₁ : ℝ) :
    (a₀ + a₁ * ∫ θ, θ ∂πU = ∫ θ, Real.exp θ ∂πU ∧
      a₀ * ∫ θ, θ ∂πU + a₁ * ∫ θ, θ ^ 2 ∂πU = ∫ θ, θ * Real.exp θ ∂πU) ↔
      a₀ = 4 * Real.exp 1 - 10 ∧ a₁ = 18 - 6 * Real.exp 1 := by
  simp only [integral_uniformIoo_eq_interval]
  have hθ1 : ∫ θ in (0 : ℝ)..1, θ = 1 / 2 := by simp
  have hθ2 : ∫ θ in (0 : ℝ)..1, θ ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
  rw [hθ1, hθ2, intervalIntegral_exp_zero_one, intervalIntegral_mul_exp_zero_one]
  constructor
  · rintro ⟨e1, e2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨by ring, by ring⟩

/-- Orthogonal decomposition of `ex2Exp`: `ex2ExpProj` lies in `range(unbiasedOp)`,
`ex2Exp - ex2ExpProj` lies in `ker(bayesOp)`, and `bayesOp` agrees on `ex2ExpProj` and `ex2Exp`.
-/
theorem ex2_exp_proj_decomp :
    ex2ExpProj ∈ (unbiasedOp πU PB).range ∧
    ex2Exp - ex2ExpProj ∈ (bayesOp πU PB).ker ∧
    bayesOp πU PB ex2ExpProj = bayesOp πU PB ex2Exp := by
  have hrange : ex2ExpProj ∈ (unbiasedOp πU PB).range :=
    (ex2_bernoulli_range_unbiasedOp_iff ex2ExpProj).mpr
      ⟨4 * Real.exp 1 - 10, 18 - 6 * Real.exp 1, coeFn_ex2ExpProj⟩
  have hker : ex2Exp - ex2ExpProj ∈ (bayesOp πU PB).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.ext_iff]
    rcases coeFn_bayesOp_bernoulliUniform (ex2Exp - ex2ExpProj) with ⟨h0, h1⟩
    have hdiff_ae : ⇑(ex2Exp - ex2ExpProj) =ᵐ[πU]
        fun θ ↦ Real.exp θ - ((4 * Real.exp 1 - 10) + (18 - 6 * Real.exp 1) * θ) := by
      filter_upwards [Lp.coeFn_sub ex2Exp ex2ExpProj, coeFn_ex2Exp, coeFn_ex2ExpProj] with
        θ hs he hp
      simp only [hs, Pi.sub_apply, he, hp]
    have hi0 : ∫ θ in (0 : ℝ)..1, (1 - θ) * ⇑(ex2Exp - ex2ExpProj) θ = 0 := by
      rw [intervalIntegral_Ioo_ae_eq (v := fun θ ↦ (1 + (-1) * θ) * Real.exp θ -
          ((4 * Real.exp 1 - 10) + (28 - 10 * Real.exp 1) * θ +
            (6 * Real.exp 1 - 18) * θ ^ 2 + 0 * θ ^ 3 + 0 * θ ^ 4))
          (hdiff_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral_lin_mul_exp, integral_Ioo_poly4]; ring
    have hi1 : ∫ θ in (0 : ℝ)..1, θ * ⇑(ex2Exp - ex2ExpProj) θ = 0 := by
      rw [intervalIntegral_Ioo_ae_eq (v := fun θ ↦ θ * Real.exp θ -
          (0 + (4 * Real.exp 1 - 10) * θ + (18 - 6 * Real.exp 1) * θ ^ 2 + 0 * θ ^ 3 +
            0 * θ ^ 4))
          (hdiff_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral_mul_exp_zero_one, integral_Ioo_poly4]; ring
    rw [hi0, mul_zero] at h0; rw [hi1, mul_zero] at h1
    filter_upwards [Lp.coeFn_zero ℝ 2 (marginalModelMeasure πU PB)] with b hb
    rw [hb, Pi.zero_apply]; cases b <;> assumption
  exact ⟨hrange, hker, (bayesOp_eq_of_decomp (by abel) hker).symm⟩

/-- The exponential estimand `ex2Exp` has no unbiased estimator in `Δ_m`. -/
theorem ex2_exp_not_mem_range_unbiasedOp : ex2Exp ∉ (unbiasedOp πU PB).range := by
  intro hexp
  rcases ex2_exp_proj_decomp with ⟨hproj, hker, -⟩
  have hdiff_orth : ex2Exp - ex2ExpProj ∈ (bayesOp πU PB).kerᗮ := by
    rw [← orthogonal_range_unbiasedOp]
    exact Submodule.le_orthogonal_orthogonal _ (Submodule.sub_mem _ hexp hproj)
  have hzero : ex2Exp - ex2ExpProj = 0 :=
    (Submodule.disjoint_def.mp (bayesOp πU PB).ker.orthogonal_disjoint) _ hker hdiff_orth
  have hsq : ‖ex2Exp - ex2ExpProj‖ ^ 2 = 0 := by rw [hzero, norm_zero, zero_pow two_ne_zero]
  linarith [exp_sub_proj_norm_sq, exp_sub_proj_norm_sq_pos]

private lemma norm_sq_bayesOp_exp :
    ‖bayesOp πU PB ex2Exp‖ ^ 2 = 2 * Real.exp 1 ^ 2 - 8 * Real.exp 1 + 10 := by
  rcases ex2_bayesOp_exp with ⟨hf, ht⟩
  rcases marginalModelMeasure_bernoulliUniform with ⟨m0, m1⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_fintype Integrable.of_finite,
    Fintype.sum_bool]
  simp only [Measure.real, m0, m1, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    smul_eq_mul, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hf, ht]; ring

/-- Exact Bayes risk `(-3e^2 + 16e - 21) / 2` of the Bayes estimator of `Real.exp`. -/
theorem ex2_bayesRisk_exp :
    bayesRiskL2 πU PB (bayesOp πU PB ex2Exp) ex2Exp =
      (-3 * Real.exp 1 ^ 2 + 16 * Real.exp 1 - 21) / 2 := by
  have hnorm : ‖ex2Exp‖ ^ 2 = (Real.exp 1 ^ 2 - 1) / 2 := by
    have hae : (fun θ ↦ inner ℝ (ex2Exp θ) (ex2Exp θ)) =ᵐ[πU] fun θ ↦ Real.exp θ ^ 2 :=
      coeFn_ex2Exp.mono fun θ hθ ↦ by
        dsimp only; rw [hθ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_uniformIoo_eq_interval,
      intervalIntegral_Ioo_ae_eq hae, intervalIntegral_exp_sq_zero_one]
  rw [bayesRiskL2_bayesOp_eq_sub_norm_sq _ _ ex2Exp, hnorm, norm_sq_bayesOp_exp]; ring

/-- Exact Bayes risk `2e^2 - 12e + 18` of the Bayes estimator of `ex2ExpProj`. -/
theorem ex2_bayesRisk_exp_proj :
    bayesRiskL2 πU PB (bayesOp πU PB ex2Exp) ex2ExpProj =
      2 * Real.exp 1 ^ 2 - 12 * Real.exp 1 + 18 := by
  have hnorm : ‖ex2ExpProj‖ ^ 2 = 4 * Real.exp 1 ^ 2 - 20 * Real.exp 1 + 28 := by
    have hae : (fun θ ↦ inner ℝ (ex2ExpProj θ) (ex2ExpProj θ)) =ᵐ[πU]
        fun θ ↦ (4 * Real.exp 1 - 10) ^ 2 +
          2 * (4 * Real.exp 1 - 10) * (18 - 6 * Real.exp 1) * θ +
          (18 - 6 * Real.exp 1) ^ 2 * θ ^ 2 + 0 * θ ^ 3 + 0 * θ ^ 4 :=
      coeFn_ex2ExpProj.mono fun θ hθ ↦ by
        dsimp only; rw [hθ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; ring
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_uniformIoo_eq_interval,
      integral_Ioo_ae_poly4 _ _ _ _ _ hae]; ring
  rw [← ex2_exp_proj_decomp.2.2, bayesRiskL2_bayesOp_eq_sub_norm_sq _ _ ex2ExpProj, hnorm,
    ex2_exp_proj_decomp.2.2, norm_sq_bayesOp_exp]; ring

/-- Strict Bayes-risk improvement: projecting `ex2Exp` onto `ex2ExpProj` strictly lowers the
Bayes risk under `bayesOp πU PB ex2Exp`. -/
theorem ex2_bayesRisk_exp_proj_lt :
    bayesRiskL2 πU PB (bayesOp πU PB ex2Exp) ex2ExpProj <
      bayesRiskL2 πU PB (bayesOp πU PB ex2Exp) ex2Exp := by
  rw [ex2_bayesRisk_exp, ex2_bayesRisk_exp_proj]; linarith [exp_sub_proj_norm_sq_pos]

/-- Printed approximation error `(4e - 9) + (17 - 6e)θ + (e^θ - 1 - θ)` from line 460 of
`main.tex` (`arXiv:1512.03508v1`) in `Lp ℝ 2`. -/
noncomputable def ex2PrintedExpError : Lp ℝ 2 πU :=
  ex2UniformLp (fun θ ↦ (4 * Real.exp 1 - 9) + (17 - 6 * Real.exp 1) * θ + (Real.exp θ - 1 - θ))
    (by fun_prop)

@[grind =] theorem ex2PrintedExpError_def :
    ex2PrintedExpError = ex2UniformLp
      (fun θ ↦ (4 * Real.exp 1 - 9) + (17 - 6 * Real.exp 1) * θ + (Real.exp θ - 1 - θ))
      (by fun_prop) := rfl

theorem coeFn_ex2PrintedExpError :
    (ex2PrintedExpError : ℝ → ℝ) =ᵐ[πU]
      fun θ ↦ (4 * Real.exp 1 - 9) + (17 - 6 * Real.exp 1) * θ + (Real.exp θ - 1 - θ) :=
  coeFn_ex2UniformLp _ _

/-- Repaired approximation error `(11 - 4e) + (6e - 17)θ + (e^θ - 1 - θ)` in `Lp ℝ 2`. -/
noncomputable def ex2RepairedExpError : Lp ℝ 2 πU :=
  ex2UniformLp (fun θ ↦ (11 - 4 * Real.exp 1) + (6 * Real.exp 1 - 17) * θ + (Real.exp θ - 1 - θ))
    (by fun_prop)

@[grind =] theorem ex2RepairedExpError_def :
    ex2RepairedExpError = ex2UniformLp
      (fun θ ↦ (11 - 4 * Real.exp 1) + (6 * Real.exp 1 - 17) * θ + (Real.exp θ - 1 - θ))
      (by fun_prop) := rfl

theorem coeFn_ex2RepairedExpError :
    (ex2RepairedExpError : ℝ → ℝ) =ᵐ[πU]
      fun θ ↦ (11 - 4 * Real.exp 1) + (6 * Real.exp 1 - 17) * θ + (Real.exp θ - 1 - θ) :=
  coeFn_ex2UniformLp _ _

private lemma tsum_exp_tail (θ : ℝ) :
    ∑' k : ℕ, θ ^ (k + 2) / ((k + 2)! : ℝ) = Real.exp θ - 1 - θ := by
  have hs : Summable fun k : ℕ ↦ θ ^ k / (k ! : ℝ) := Real.summable_pow_div_factorial θ
  have hs1 : Summable fun k : ℕ ↦ θ ^ (k + 1) / ((k + 1)! : ℝ) :=
    hs.comp_injective Nat.succ_injective
  have hexp : Real.exp θ = ∑' k : ℕ, θ ^ k / (k ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
    Nat.factorial_one]; ring

/-- Counterexample for line 460 of `main.tex` (`arXiv:1512.03508v1`):
the printed error series `ex2PrintedExpError` has `Real.exp θ - 1 - θ = ∑' k, θ^(k+2)/(k+2)!`,
attains Bayes estimate `8 / 3 ≠ 0` at `true`, and does not agree `π`-a.e. with
`ex2Exp - ex2ExpProj`, whereas `ex2RepairedExpError` equals `ex2Exp - ex2ExpProj` and has zero
Bayes estimate. -/
theorem ex2_printed_error_series_bayesOp_ne_zero :
    (∀ θ : ℝ, ∑' k : ℕ, θ ^ (k + 2) / ((k + 2)! : ℝ) = Real.exp θ - 1 - θ) ∧
    (bayesOp πU PB ex2PrintedExpError : Bool → ℝ) true = 8 / 3 ∧
    (bayesOp πU PB ex2PrintedExpError : Bool → ℝ) true ≠ 0 ∧
    ¬ ((ex2PrintedExpError : ℝ → ℝ) =ᵐ[πU] ⇑(ex2Exp - ex2ExpProj)) ∧
    ex2RepairedExpError = ex2Exp - ex2ExpProj ∧
    bayesOp πU PB ex2RepairedExpError = 0 := by
  have hrep_eq : ex2RepairedExpError = ex2Exp - ex2ExpProj := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_ex2RepairedExpError, Lp.coeFn_sub ex2Exp ex2ExpProj, coeFn_ex2Exp,
      coeFn_ex2ExpProj] with θ hr hs he hp
    simp only [hr, hs, Pi.sub_apply, he, hp]; ring
  have hrep_bay : bayesOp πU PB ex2RepairedExpError = 0 := by
    rw [hrep_eq]; exact ex2_exp_proj_decomp.2.1
  have hval_true : (bayesOp πU PB ex2PrintedExpError : Bool → ℝ) true = 8 / 3 := by
    rcases coeFn_bayesOp_bernoulliUniform ex2PrintedExpError with ⟨-, h1⟩
    have hae : (fun θ ↦ θ * (ex2PrintedExpError : ℝ → ℝ) θ) =ᵐ[πU]
        fun θ ↦ θ * Real.exp θ +
          (0 + (4 * Real.exp 1 - 10) * θ + (16 - 6 * Real.exp 1) * θ ^ 2 + 0 * θ ^ 3 +
            0 * θ ^ 4) :=
      coeFn_ex2PrintedExpError.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring
    rw [h1, intervalIntegral_Ioo_ae_eq hae,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral_mul_exp_zero_one, integral_Ioo_poly4]; ring
  have hne_ae : ¬ ((ex2PrintedExpError : ℝ → ℝ) =ᵐ[πU] ⇑(ex2Exp - ex2ExpProj)) := by
    intro hae
    have h0 : (bayesOp πU PB ex2PrintedExpError : Bool → ℝ) true = 0 := by
      rw [Lp.ext_iff.mpr hae, ← hrep_eq, hrep_bay]; simp
    rw [hval_true] at h0; norm_num at h0
  exact ⟨tsum_exp_tail, hval_true, by rw [hval_true]; norm_num, hne_ae, hrep_eq, hrep_bay⟩

/-- Counterexample for line 462 of `main.tex` (`arXiv:1512.03508v1`):
the printed Bayes-risk expression `(3e^2 - 16e + 21) / 2` is strictly negative. -/
theorem ex2_printed_exp_risk_neg : (3 * Real.exp 1 ^ 2 - 16 * Real.exp 1 + 21) / 2 < 0 := by
  rw [show (3 * Real.exp 1 ^ 2 - 16 * Real.exp 1 + 21) / 2 =
    ((3 * Real.exp 1 - 7) * (Real.exp 1 - 3)) / 2 by ring]
  nlinarith [Real.exp_one_gt_d9, Real.exp_one_lt_three]

/-- Quadratic estimand `θ ↦ 1 - θ^2` in `Lp ℝ 2` under the uniform `(0, 1)` prior. -/
noncomputable def ex2OneSubSq : Lp ℝ 2 πU := ex2PolyToLp (1 - Polynomial.X ^ 2)

@[grind =] theorem ex2OneSubSq_def : ex2OneSubSq = ex2PolyToLp (1 - Polynomial.X ^ 2) := rfl

theorem coeFn_ex2OneSubSq : (ex2OneSubSq : ℝ → ℝ) =ᵐ[πU] fun θ ↦ 1 - θ ^ 2 := by
  rw [ex2OneSubSq_def]
  filter_upwards [coeFn_ex2PolyToLp (1 - Polynomial.X ^ 2)] with θ hθ; simpa using hθ

/-- Unbiasedly estimable linear component `θ ↦ 7 / 6 - θ` of `1 - θ^2`. -/
noncomputable def ex2OneSubSqProj : Lp ℝ 2 πU :=
  ex2PolyToLp (Polynomial.C (7 / 6 : ℝ) - Polynomial.X)

@[grind =] theorem ex2OneSubSqProj_def :
    ex2OneSubSqProj = ex2PolyToLp (Polynomial.C (7 / 6 : ℝ) - Polynomial.X) := rfl

theorem coeFn_ex2OneSubSqProj : (ex2OneSubSqProj : ℝ → ℝ) =ᵐ[πU] fun θ ↦ 7 / 6 - θ := by
  rw [ex2OneSubSqProj_def]
  filter_upwards [coeFn_ex2PolyToLp (Polynomial.C (7 / 6 : ℝ) - Polynomial.X)] with θ hθ
  simpa using hθ

/-- Nullspace quadratic remainder `θ ↦ -1 / 6 + θ - θ^2` of `1 - θ^2`. -/
noncomputable def ex2OneSubSqErr : Lp ℝ 2 πU :=
  ex2PolyToLp (Polynomial.C (-1 / 6 : ℝ) + Polynomial.X - Polynomial.X ^ 2)

@[grind =] theorem ex2OneSubSqErr_def :
    ex2OneSubSqErr = ex2PolyToLp (Polynomial.C (-1 / 6 : ℝ) + Polynomial.X - Polynomial.X ^ 2) :=
  rfl

theorem coeFn_ex2OneSubSqErr : (ex2OneSubSqErr : ℝ → ℝ) =ᵐ[πU] fun θ ↦ -1 / 6 + θ - θ ^ 2 := by
  rw [ex2OneSubSqErr_def]
  filter_upwards [coeFn_ex2PolyToLp (Polynomial.C (-1 / 6 : ℝ) + Polynomial.X - Polynomial.X ^ 2)]
    with θ hθ; simpa using hθ

/-- Bayes estimator of `1 - θ^2` under the Bernoulli–Uniform model: `5 / 6` at `false` and `1 / 2`
at `true`. -/
theorem ex2_bayesOp_one_sub_sq :
    (bayesOp πU PB ex2OneSubSq : Bool → ℝ) false = 5 / 6 ∧
    (bayesOp πU PB ex2OneSubSq : Bool → ℝ) true = 1 / 2 := by
  rcases coeFn_bayesOp_bernoulliUniform ex2OneSubSq with ⟨h0, h1⟩
  have hi0 : ∫ θ in (0 : ℝ)..1, (1 - θ) * (ex2OneSubSq : ℝ → ℝ) θ = 5 / 12 := by
    rw [integral_Ioo_ae_poly4 1 (-1) (-1) 1 0
      (coeFn_ex2OneSubSq.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring)]; norm_num
  have hi1 : ∫ θ in (0 : ℝ)..1, θ * (ex2OneSubSq : ℝ → ℝ) θ = 1 / 4 := by
    rw [integral_Ioo_ae_poly4 0 1 0 (-1) 0
      (coeFn_ex2OneSubSq.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring)]; norm_num
  exact ⟨by rw [h0, hi0]; norm_num, by rw [h1, hi1]; norm_num⟩

/-- Characterization of quadratic parameter functions in `ker(bayesOp)` under the
Bernoulli–Uniform model: `c₀ + c₁ * θ + c₂ * θ ^ 2 ∈ ker(bayesOp)` iff `c₀ = c₂ / 6` and
`c₁ = -c₂`. -/
theorem ex2_deg_two_mem_ker_bayesOp_iff {γ : Lp ℝ 2 πU} {c₀ c₁ c₂ : ℝ}
    (hγ : (γ : ℝ → ℝ) =ᵐ[πU] fun θ ↦ c₀ + c₁ * θ + c₂ * θ ^ 2) :
    γ ∈ (bayesOp πU PB).ker ↔ c₀ = c₂ / 6 ∧ c₁ = -c₂ := by
  rcases coeFn_bayesOp_bernoulliUniform γ with ⟨h0, h1⟩
  have hi0 : ∫ θ in (0 : ℝ)..1, (1 - θ) * (γ : ℝ → ℝ) θ =
      c₀ + (c₁ - c₀) / 2 + (c₂ - c₁) / 3 - c₂ / 4 := by
    rw [integral_Ioo_ae_poly4 c₀ (c₁ - c₀) (c₂ - c₁) (-c₂) 0
      (hγ.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring)]; ring
  have hi1 : ∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ = c₀ / 2 + c₁ / 3 + c₂ / 4 := by
    rw [integral_Ioo_ae_poly4 0 c₀ c₁ c₂ 0
      (hγ.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring)]; ring
  rw [hi0] at h0; rw [hi1] at h1
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.ext_iff]
  constructor
  · intro hker
    have hae : (bayesOp πU PB γ : Bool → ℝ) =ᵐ[marginalModelMeasure πU PB] fun _ ↦ (0 : ℝ) :=
      hker.trans (Lp.coeFn_zero ℝ 2 _)
    have hf0 := eq_of_ae_eq_bernoulliMarginal hae false
    have ht0 := eq_of_ae_eq_bernoulliMarginal hae true
    rw [h0] at hf0; rw [h1] at ht0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    have hf0 : (bayesOp πU PB γ : Bool → ℝ) false = 0 := by rw [h0]; ring
    have ht0 : (bayesOp πU PB γ : Bool → ℝ) true = 0 := by rw [h1]; ring
    filter_upwards [Lp.coeFn_zero ℝ 2 (marginalModelMeasure πU PB)] with b hb
    rw [hb, Pi.zero_apply]; cases b <;> assumption

/-- Orthogonal decomposition `1 - θ^2 = (7/6 - θ) + (-1/6 + θ - θ^2)` into `range(unbiasedOp)` and
`ker(bayesOp)`, preserving the Bayes estimator. -/
theorem ex2_one_sub_sq_decomp :
    ex2OneSubSq = ex2OneSubSqProj + ex2OneSubSqErr ∧
    ex2OneSubSqProj ∈ (unbiasedOp πU PB).range ∧
    ex2OneSubSqErr ∈ (bayesOp πU PB).ker ∧
    bayesOp πU PB ex2OneSubSqProj = bayesOp πU PB ex2OneSubSq := by
  have hsum : ex2OneSubSq = ex2OneSubSqProj + ex2OneSubSqErr := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_ex2OneSubSq, Lp.coeFn_add ex2OneSubSqProj ex2OneSubSqErr,
      coeFn_ex2OneSubSqProj, coeFn_ex2OneSubSqErr] with θ h0 h1 h2 h3
    simp only [h0, h1, Pi.add_apply, h2, h3]; ring
  have hrange : ex2OneSubSqProj ∈ (unbiasedOp πU PB).range :=
    (ex2_bernoulli_range_unbiasedOp_iff ex2OneSubSqProj).mpr
      ⟨7 / 6, -1, coeFn_ex2OneSubSqProj.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring⟩
  have hker : ex2OneSubSqErr ∈ (bayesOp πU PB).ker :=
    (ex2_deg_two_mem_ker_bayesOp_iff (c₀ := -1 / 6) (c₁ := 1) (c₂ := -1)
      (coeFn_ex2OneSubSqErr.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring)).mpr
      ⟨by norm_num, by norm_num⟩
  exact ⟨hsum, hrange, hker, (bayesOp_eq_of_decomp hsum hker).symm⟩

end BernoulliExample

/-! ### Binomial(`n, θ`) + Uniform(`0, 1`): polynomial range and shifted Legendre basis -/

section BinomialExample

/-- Binomial(`n, θ`) likelihood on `Fin (n + 1)` clamped outside `(0, 1)` to the point mass at
`0`. -/
noncomputable def binomLikelihood (n : ℕ) (θ : ℝ) (x : Fin (n + 1)) : ℝ :=
  if θ ∈ Ioo 0 1 then (n.choose x : ℝ) * θ ^ (x : ℕ) * (1 - θ) ^ (n - x)
  else if x = 0 then 1 else 0

@[grind =] theorem binomLikelihood_def (n : ℕ) (θ : ℝ) (x : Fin (n + 1)) :
    binomLikelihood n θ x =
      if θ ∈ Ioo 0 1 then (n.choose x : ℝ) * θ ^ (x : ℕ) * (1 - θ) ^ (n - x)
      else if x = 0 then 1 else 0 := rfl

theorem binomLikelihood_of_mem_Ioo {n : ℕ} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (x : Fin (n + 1)) :
    binomLikelihood n θ x = (n.choose x : ℝ) * θ ^ (x : ℕ) * (1 - θ) ^ (n - x) := by
  simp [binomLikelihood_def, hθ]

theorem binomLikelihood_of_notMem_Ioo {n : ℕ} {θ : ℝ} (hθ : θ ∉ Ioo (0 : ℝ) 1) (x : Fin (n + 1)) :
    binomLikelihood n θ x = if x = 0 then 1 else 0 := by
  simp [binomLikelihood_def, hθ]

theorem binomLikelihood_nonneg (n : ℕ) (θ : ℝ) (x : Fin (n + 1)) :
    0 ≤ binomLikelihood n θ x := by
  by_cases hθ : θ ∈ Ioo (0 : ℝ) 1
  · rw [binomLikelihood_of_mem_Ioo hθ]
    have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
    positivity [hθ.1.le, h1]
  · rw [binomLikelihood_of_notMem_Ioo hθ]; split_ifs <;> norm_num

private lemma measurable_binomLikelihood (n : ℕ) :
    Measurable (Function.uncurry (binomLikelihood n)) := by
  have hsum : Function.uncurry (binomLikelihood n) = fun z : ℝ × Fin (n + 1) ↦
      ∑ k : Fin (n + 1), if z.2 = k then binomLikelihood n z.1 k else 0 := by ext ⟨θ, x⟩; simp
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
    (measurable_snd (measurableSet_singleton k)) ?_ measurable_const
  refine Measurable.ite (measurable_fst measurableSet_Ioo) ?_ measurable_const
  exact (((continuous_const.mul (continuous_pow (k : ℕ))).mul
    ((continuous_const.sub continuous_id).pow (n - k))).measurable).comp measurable_fst

private lemma integral_count_fin {m : ℕ} (f : Fin m → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure (Fin m)) = ∑ x : Fin m, f x := by
  rw [integral_fintype Integrable.of_finite]; simp [Measure.real]

private lemma integral_binomLikelihood_count (n : ℕ) (θ : ℝ) :
    ∫ x, binomLikelihood n θ x ∂(Measure.count : Measure (Fin (n + 1))) = 1 := by
  rw [integral_count_fin]
  by_cases hθ : θ ∈ Ioo (0 : ℝ) 1
  · simp_rw [binomLikelihood_of_mem_Ioo hθ]
    rw [Fin.sum_univ_eq_sum_range fun k ↦ (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - k)]
    simpa [bernsteinPolynomial, Polynomial.eval_finsetSum] using
      congrArg (Polynomial.eval θ) (bernsteinPolynomial.sum ℝ n)
  · simp_rw [binomLikelihood_of_notMem_Ioo hθ]; simp

/-- Binomial(`n, θ`) sampling Markov kernel `densityKernel Measure.count (binomLikelihood n)`. -/
noncomputable def binomKernel (n : ℕ) : Kernel ℝ (Fin (n + 1)) :=
  densityKernel Measure.count (binomLikelihood n)

@[grind =] theorem binomKernel_def (n : ℕ) :
    binomKernel n = densityKernel Measure.count (binomLikelihood n) := rfl

/-- `Papers.arxiv_1512_03508.binomKernel n` is a Markov kernel. -/
theorem isMarkovKernel_binomKernel (n : ℕ) : IsMarkovKernel (binomKernel n) :=
  isMarkovKernel_densityKernel_of_integral (measurable_binomLikelihood n)
    (binomLikelihood_nonneg n) (fun _ ↦ Integrable.of_finite) (integral_binomLikelihood_count n)

/-- Typeclass instance witnessing that `binomKernel n` is a Markov kernel. -/
instance instIsMarkovKernelBinomKernel (n : ℕ) : IsMarkovKernel (binomKernel n) :=
  isMarkovKernel_binomKernel n

private lemma marginalDensity_binomUniform (n : ℕ) (x : Fin (n + 1)) :
    marginalDensity volume (binomLikelihood n) (Set.indicator (Ioo (0 : ℝ) 1) 1) x =
      1 / (n + 1 : ℝ) := by
  rw [marginalDensity_def]
  have hmul : (fun θ ↦ binomLikelihood n θ x * Set.indicator (Ioo (0 : ℝ) 1) 1 θ) =
      (Ioo (0 : ℝ) 1).indicator fun θ ↦ (n.choose x : ℝ) * θ ^ (x : ℕ) * (1 - θ) ^ (n - x) := by
    ext θ; by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h, binomLikelihood_of_mem_Ioo]
  rw [hmul, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hpow : (fun θ : ℝ ↦ (n.choose x : ℝ) * θ ^ (x : ℕ) * (1 - θ) ^ (n - x)) =
      fun θ ↦ (n.choose x : ℝ) * (θ ^ (((x : ℕ) + 1 : ℝ) - 1) *
        (1 - θ) ^ (((n - x : ℕ) + 1 : ℝ) - 1)) := by
    ext θ; rw [add_sub_cancel_right, add_sub_cancel_right, Real.rpow_natCast, Real.rpow_natCast]
    ring
  rw [hpow, intervalIntegral.integral_const_mul,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity), ProbabilityTheory.beta]
  have hx_le : (x : ℕ) ≤ n := Nat.lt_succ_iff.mp x.isLt
  have hgam_sum : Real.Gamma (((x : ℕ) + 1 : ℝ) + ((n - x : ℕ) + 1 : ℝ)) = ((n + 1)! : ℝ) := by
    rw [show ((x : ℕ) + 1 : ℝ) + ((n - x : ℕ) + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by
      exact_mod_cast (by omega : (x : ℕ) + 1 + ((n - x : ℕ) + 1) = n + 1 + 1),
      Real.Gamma_nat_eq_factorial]
  have hch : (n.choose x : ℝ) * ((x : ℕ)! : ℝ) * ((n - x : ℕ)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hx_le
  rw [hgam_sum, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
  push_cast
  have hden : (n + 1 : ℝ) * (n ! : ℝ) ≠ 0 := mul_ne_zero (by positivity) (by positivity)
  field_simp [hden]; exact hch

private lemma eq_of_ae_eq_binomMarginal {n : ℕ} {f g : Fin (n + 1) → ℝ}
    (h : f =ᵐ[marginalModelMeasure πU (binomKernel n)] g) (x : Fin (n + 1)) : f x = g x := by
  by_contra hne
  have hm_eq := marginalModelMeasure_densityPrior_densityKernel_eq (measurable_binomLikelihood n)
    (binomLikelihood_nonneg n) (fun _ ↦ Integrable.of_finite) (integral_binomLikelihood_count n)
    indicator_Ioo_measurable indicator_Ioo_nonneg integrable_indicator_Ioo_one
  have hs := measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)
  rw [binomKernel_def, hm_eq, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one, marginalDensity_binomUniform] at hs
  simp only [ENNReal.ofReal_eq_zero, one_div, inv_nonpos] at hs
  linarith [show (0 : ℝ) < n + 1 by positivity]

private lemma memLp_binomMarginal {n : ℕ} (f : Fin (n + 1) → ℝ) :
    MemLp f 2 (marginalModelMeasure πU (binomKernel n)) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    Integrable.of_finite

private lemma coeFn_unbiasedOp_binomUniform_ae_eq (n : ℕ)
    (δ : Lp ℝ 2 (marginalModelMeasure πU (binomKernel n))) :
    (unbiasedOp πU (binomKernel n) δ : ℝ → ℝ) =ᵐ[πU]
      fun θ ↦ (∑ x : Fin (n + 1), δ x • bernsteinPolynomial ℝ n x).eval θ := by
  have hae := coeFn_unbiasedOp_density_ae_eq_integral (measurable_binomLikelihood n)
    (binomLikelihood_nonneg n) (fun _ ↦ Integrable.of_finite) (integral_binomLikelihood_count n)
    indicator_Ioo_nonneg integrable_indicator_Ioo_one integral_indicator_Ioo_one δ
  change (unbiasedOp πU (binomKernel n) δ : ℝ → ℝ) =ᵐ[πU] _ at hae
  filter_upwards [hae, ae_mem_Ioo_uniformIoo] with θ hθ hIoo
  rw [hθ, integral_count_fin, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [binomLikelihood_of_mem_Ioo hIoo, bernsteinPolynomial]
  simp only [Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    smul_eq_mul]; rfl

private lemma bernsteinPolynomial_mem_degreeLE (n ν : ℕ) (hν : ν ≤ n) :
    bernsteinPolynomial ℝ n ν ∈ Polynomial.degreeLE ℝ n := by
  rw [Polynomial.mem_degreeLE, bernsteinPolynomial]
  calc (↑(n.choose ν) * Polynomial.X ^ ν * (1 - Polynomial.X) ^ (n - ν) : ℝ[X]).degree
      ≤ (↑(n.choose ν) * Polynomial.X ^ ν : ℝ[X]).degree +
          ((1 - Polynomial.X : ℝ[X]) ^ (n - ν)).degree := Polynomial.degree_mul_le _ _
    _ ≤ ((↑(n.choose ν) : ℝ[X]).degree + (Polynomial.X ^ ν : ℝ[X]).degree) +
          (n - ν) • (1 - Polynomial.X : ℝ[X]).degree :=
        add_le_add (Polynomial.degree_mul_le _ _) (Polynomial.degree_pow_le _ _)
    _ ≤ (0 + (ν : WithBot ℕ)) + (n - ν) • (1 : WithBot ℕ) := by
        gcongr
        · exact Polynomial.degree_natCast_le _
        · exact Polynomial.degree_X_pow_le _
        · exact (Polynomial.degree_sub_le _ _).trans (by simp)
    _ = (n : WithBot ℕ) := by
        rw [zero_add, nsmul_eq_mul, mul_one, ← Nat.cast_add, Nat.add_sub_cancel' hν]

private lemma linearIndependent_bernsteinPolynomial (n : ℕ) :
    LinearIndependent ℝ fun ν : Fin (n + 1) ↦ bernsteinPolynomial ℝ n ν := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hne
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hs_ne : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
  let k := s.min' hs_ne
  have hk_mem : c k ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs_ne)).2
  have hk_min : ∀ j : Fin (n + 1), j < k → c j = 0 := fun j hj ↦ by
    by_contra hj0
    exact (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)).not_gt hj
  have hderiv := congrArg (fun p : ℝ[X] ↦ (Polynomial.derivative^[k.val] p).eval 0) hc
  simp only [Polynomial.iterate_derivative_sum, Polynomial.iterate_derivative_smul,
    Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.iterate_derivative_zero, Polynomial.eval_zero] at hderiv
  have hterm : ∑ j : Fin (n + 1), c j * (Polynomial.derivative^[k.val]
      (bernsteinPolynomial ℝ n j.val)).eval 0 =
      c k * (Polynomial.derivative^[k.val] (bernsteinPolynomial ℝ n k.val)).eval 0 := by
    refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [hk_min j hlt, zero_mul]
    · rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt ℝ n hgt, mul_zero]
  rw [hterm, mul_eq_zero] at hderiv
  exact hderiv.elim hk_mem (bernsteinPolynomial.iterate_derivative_at_0_ne_zero ℝ n k.val
    (Nat.lt_succ_iff.mp k.isLt))

private lemma span_bernsteinPolynomial_eq_degreeLE (n : ℕ) :
    Submodule.span ℝ (Set.range fun ν : Fin (n + 1) ↦ bernsteinPolynomial ℝ n ν) =
      Polynomial.degreeLE ℝ n := by
  let b : Fin (n + 1) → Polynomial.degreeLE ℝ n :=
    fun ν ↦ ⟨bernsteinPolynomial ℝ n ν, bernsteinPolynomial_mem_degreeLE n ν
      (Nat.lt_succ_iff.mp ν.isLt)⟩
  have hli : LinearIndependent ℝ b :=
    LinearIndependent.of_comp (Polynomial.degreeLE ℝ n).subtype
      (linearIndependent_bernsteinPolynomial n)
  have heq : Polynomial.degreeLE ℝ n = Polynomial.degreeLT ℝ (n + 1) :=
    Polynomial.degreeLT_succ_eq_degreeLE.symm
  have hfd : FiniteDimensional ℝ (Polynomial.degreeLE ℝ n) := by
    rw [heq]; exact (Polynomial.degreeLTEquiv ℝ (n + 1)).symm.finiteDimensional
  have hfin : Fintype.card (Fin (n + 1)) = Module.finrank ℝ (Polynomial.degreeLE ℝ n) := by
    rw [Fintype.card_fin, heq, (Polynomial.degreeLTEquiv ℝ (n + 1)).finrank_eq,
      Module.finrank_fin_fun ℝ]
  have hmap := congrArg (Submodule.map (Polynomial.degreeLE ℝ n).subtype)
    (hli.span_eq_top_of_card_eq_finrank' hfin)
  rwa [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp] at hmap

/-- In the Binomial(`n, θ`)–Uniform(`0, 1`) model, the range of `unbiasedOp` equals the image under
`ex2PolyToLp` of polynomials of degree `≤ n`. -/
theorem ex2_binom_range_unbiasedOp_eq_poly (n : ℕ) :
    (unbiasedOp πU (binomKernel n)).range = (Polynomial.degreeLE ℝ n).map ex2PolyToLp := by
  ext γ
  constructor
  · rintro ⟨δ, hδ⟩
    change unbiasedOp πU (binomKernel n) δ = γ at hδ
    let p : ℝ[X] := ∑ x : Fin (n + 1), δ x • bernsteinPolynomial ℝ n x
    have hp_mem : p ∈ Polynomial.degreeLE ℝ n :=
      Submodule.sum_mem _ fun x _ ↦
        Submodule.smul_mem _ _ (bernsteinPolynomial_mem_degreeLE n x (Nat.lt_succ_iff.mp x.isLt))
    refine ⟨p, hp_mem, ?_⟩; rw [← hδ, Lp.ext_iff]
    filter_upwards [coeFn_ex2PolyToLp p, coeFn_unbiasedOp_binomUniform_ae_eq n δ] with θ h1 h2
    rw [h1, h2]
  · rintro ⟨p, hp_mem, rfl⟩
    rw [← span_bernsteinPolynomial_eq_degreeLE n, SetLike.mem_coe,
      Submodule.mem_span_range_iff_exists_fun] at hp_mem
    rcases hp_mem with ⟨c, rfl⟩
    have hc_mem := memLp_binomMarginal (n := n) c
    refine ⟨hc_mem.toLp c, ?_⟩
    change unbiasedOp πU (binomKernel n) (hc_mem.toLp c) = _; rw [Lp.ext_iff]
    have hpt (x : Fin (n + 1)) : (hc_mem.toLp c : Fin (n + 1) → ℝ) x = c x :=
      eq_of_ae_eq_binomMarginal hc_mem.coeFn_toLp x
    filter_upwards [coeFn_unbiasedOp_binomUniform_ae_eq n (hc_mem.toLp c),
      coeFn_ex2PolyToLp (∑ x : Fin (n + 1), c x • bernsteinPolynomial ℝ n x)] with θ hu hp
    rw [hu, hp]; simp_rw [hpt]

/-- Elementwise characterization of `range(unbiasedOp)` in the Binomial(`n, θ`)–Uniform(`0, 1`)
model: `π`-a.e. agreement with a polynomial of `natDegree ≤ n`. -/
theorem ex2_binom_mem_range_unbiasedOp_iff (n : ℕ) (γ : Lp ℝ 2 πU) :
    γ ∈ (unbiasedOp πU (binomKernel n)).range ↔
      ∃ p : ℝ[X], p.natDegree ≤ n ∧ (γ : ℝ → ℝ) =ᵐ[πU] fun θ ↦ p.eval θ := by
  rw [ex2_binom_range_unbiasedOp_eq_poly n, Submodule.mem_map]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp),
      h ▸ coeFn_ex2PolyToLp p⟩,
    fun ⟨p, hp, hae⟩ ↦ ⟨p, Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hp),
      Lp.ext_iff.mpr ((coeFn_ex2PolyToLp p).trans hae.symm)⟩⟩

/-- Canonical `k`-th orthonormal shifted Legendre polynomial on `(0, 1)` in `Lp ℝ 2 π`, built from
`PaperLib.OrthogonalPolynomials.legendrePoly k` via the affine shift `θ ↦ 2 * θ - 1`. -/
noncomputable def ex2OrthonormalLegendrePoly (k : ℕ) : Lp ℝ 2 πU :=
  ex2PolyToLp (Polynomial.C (Real.sqrt (2 * (k : ℝ) + 1)) *
    (legendrePoly k).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1))

@[grind =] theorem ex2OrthonormalLegendrePoly_def (k : ℕ) :
    ex2OrthonormalLegendrePoly k =
      ex2PolyToLp (Polynomial.C (Real.sqrt (2 * (k : ℝ) + 1)) *
        (legendrePoly k).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)) := rfl

theorem coeFn_ex2OrthonormalLegendrePoly (k : ℕ) :
    (ex2OrthonormalLegendrePoly k : ℝ → ℝ) =ᵐ[πU]
      fun θ ↦ Real.sqrt (2 * (k : ℝ) + 1) * (legendrePoly k).eval (2 * θ - 1) := by
  rw [ex2OrthonormalLegendrePoly_def]
  filter_upwards [coeFn_ex2PolyToLp _] with θ hθ
  rw [hθ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]

/-- The degree-zero orthonormal shifted Legendre polynomial `ex2OrthonormalLegendrePoly 0` equals
the constant `1` function `Lp.const 2 π (1 : ℝ)`. -/
@[simp, grind =] theorem ex2OrthonormalLegendrePoly_zero :
    ex2OrthonormalLegendrePoly 0 = Lp.const 2 πU (1 : ℝ) := by
  rw [ex2OrthonormalLegendrePoly_def, legendrePoly_zero, Polynomial.one_comp]
  simp [ex2PolyToLp_one]

/-- The shifted Legendre polynomial family `ex2OrthonormalLegendrePoly` is orthonormal in
`Lp ℝ 2` under the uniform `(0, 1)` prior. -/
theorem orthonormal_ex2OrthonormalLegendrePoly : Orthonormal ℝ ex2OrthonormalLegendrePoly := by
  rw [orthonormal_iff_ite]
  intro m n
  have hae : (fun θ ↦ inner ℝ (ex2OrthonormalLegendrePoly m θ) (ex2OrthonormalLegendrePoly n θ))
      =ᵐ[πU] fun θ ↦ (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1)) *
        ((legendrePoly m).eval (2 * θ - 1) * (legendrePoly n).eval (2 * θ - 1)) := by
    filter_upwards [coeFn_ex2OrthonormalLegendrePoly m,
      coeFn_ex2OrthonormalLegendrePoly n] with θ hmθ hnθ
    rw [hmθ, hnθ, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  rw [L2.inner_def, integral_congr_ae hae, densityPrior_Ioo_eq,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  have hsub :
      ∫ θ in (0 : ℝ)..1, (legendrePoly m).eval (2 * θ - 1) * (legendrePoly n).eval (2 * θ - 1) =
        (1 / 2 : ℝ) *
          ∫ x in (-1 : ℝ)..1, (legendrePoly m).eval x * (legendrePoly n).eval x := by
    have h := intervalIntegral.integral_comp_mul_sub
      (f := fun x : ℝ ↦ (legendrePoly m).eval x * (legendrePoly n).eval x)
      (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)) (d := 1) (by norm_num)
    norm_num [smul_eq_mul] at h
    exact h
  rw [hsub]
  split_ifs with hmn
  · subst hmn
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    simp_rw [← sq]
    rw [integral_legendrePoly_sq m, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
  · rw [integral_legendrePoly_mul_eq_zero hmn, mul_zero, mul_zero]

/-- The first `n + 1` orthonormal shifted Legendre polynomials form an orthonormal family in
`Lp ℝ 2` under the uniform `(0, 1)` prior. -/
theorem orthonormal_ex2OrthonormalLegendrePoly_fin (n : ℕ) :
    Orthonormal ℝ (fun k : Fin (n + 1) ↦ ex2OrthonormalLegendrePoly k) :=
  orthonormal_ex2OrthonormalLegendrePoly.comp Fin.val Fin.val_injective

private lemma shiftedLegendrePoly_sequence_span_degreeLE (n : ℕ) :
    Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦
      Polynomial.C (Real.sqrt (2 * (k : ℝ) + 1)) *
        (legendrePoly k).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)) =
      Polynomial.degreeLE ℝ n := by
  let f : ℕ → ℝ[X] := fun k ↦ Polynomial.C (Real.sqrt (2 * (k : ℝ) + 1)) *
    (legendrePoly k).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)
  have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X - 1 : ℝ[X]) =
      Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (-1 : ℝ) := by
    rw [map_neg, map_one]; ring
  have hdeg_lin : (Polynomial.C (2 : ℝ) * Polynomial.X - 1 : ℝ[X]).natDegree = 1 := by
    rw [hlin]; compute_degree!
  have hdeg (k : ℕ) : (f k).degree = k := by
    have hc : Real.sqrt (2 * (k : ℝ) + 1) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hcomp_ne : (legendrePoly k).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) ≠ 0 := by
      intro h0
      have h1 := congrArg (Polynomial.eval (1 : ℝ)) h0
      simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, mul_one] at h1
      norm_num [legendrePoly_eval_one] at h1
    rw [Polynomial.degree_C_mul hc, Polynomial.degree_eq_natDegree hcomp_ne,
      Polynomial.natDegree_comp, natDegree_legendrePoly k, hdeg_lin, mul_one]
  let S : Polynomial.Sequence ℝ := ⟨f, hdeg⟩
  have hspan := Polynomial.Sequence.span_degreeLE (m := n) S fun k _ ↦
    isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (S.ne_zero k))
  have himg : S '' Set.Iic n = Set.range fun k : Fin (n + 1) ↦ f k := by
    ext p; exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, Order.lt_succ_iff.mpr hk⟩, h⟩,
      fun ⟨k, h⟩ ↦ ⟨k, Nat.lt_succ_iff.mp k.isLt, h⟩⟩
  rwa [← himg]

/-- The first `n + 1` orthonormal shifted Legendre polynomials span the range of `unbiasedOp` for
`binomKernel n`. -/
theorem span_ex2OrthonormalLegendrePoly (n : ℕ) :
    Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ ex2OrthonormalLegendrePoly k) =
      (unbiasedOp πU (binomKernel n)).range := by
  rw [ex2_binom_range_unbiasedOp_eq_poly n, ← shiftedLegendrePoly_sequence_span_degreeLE n,
    Submodule.map_span, ← Set.range_comp]; rfl

/-- Orthonormal-basis expansion of the Binomial(`n, θ`)–Uniform(`0, 1`) Bayes operator and
kernel membership of the projection residual: for any orthonormal family
`P : Fin (n + 1) → Lp ℝ 2 π` spanning `range(unbiasedOp)` with `P 0 = 1`,
`bayesOp π (binomKernel n) γ` expands as
`∑ k, ⟪γ, P k⟫ • bayesOp (P k) = (∫₀¹ γ) • 1 + ∑_{k=1}^n ⟪γ, P k⟫ • bayesOp (P k)` and
`γ - ∑ k, ⟪γ, P k⟫ • P k ∈ ker(bayesOp)`. -/
theorem ex2_binom_bayesOp_eq_sum_orthonormal (n : ℕ) (P : Fin (n + 1) → Lp ℝ 2 πU)
    (hP_orth : Orthonormal ℝ P)
    (hP_span : Submodule.span ℝ (Set.range P) = (unbiasedOp πU (binomKernel n)).range)
    (hP_zero : P 0 = Lp.const 2 πU (1 : ℝ)) (γ : Lp ℝ 2 πU) :
    bayesOp πU (binomKernel n) γ =
      ∑ k : Fin (n + 1), ⟪γ, P k⟫_ℝ • bayesOp πU (binomKernel n) (P k) ∧
    bayesOp πU (binomKernel n) γ =
      (∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ) •
          Lp.const 2 (marginalModelMeasure πU (binomKernel n)) (1 : ℝ) +
        ∑ k : Fin n, ⟪γ, P k.succ⟫_ℝ • bayesOp πU (binomKernel n) (P k.succ) ∧
    γ - ∑ k : Fin (n + 1), ⟪γ, P k⟫_ℝ • P k ∈ (bayesOp πU (binomKernel n)).ker := by
  have hK_fin : FiniteDimensional ℝ (unbiasedOp πU (binomKernel n)).range := by
    rw [← hP_span]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range P)
  have hK_closed : IsClosed ((unbiasedOp πU (binomKernel n)).range : Set (Lp ℝ 2 πU)) :=
    (unbiasedOp πU (binomKernel n)).range.isClosed_of_finiteDimensional
  have hK_comp : CompleteSpace (unbiasedOp πU (binomKernel n)).range :=
    hK_closed.completeSpace_coe
  let γ_e : Lp ℝ 2 πU := ∑ k : Fin (n + 1), ⟪γ, P k⟫_ℝ • P k
  have hproj : (unbiasedOp πU (binomKernel n)).range.starProjection γ = γ_e := by
    rw [hP_orth.starProjection_apply_eq_sum hP_span γ]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
  have hker : γ - γ_e ∈ (bayesOp πU (binomKernel n)).ker := by
    rw [← orthogonal_range_unbiasedOp _ (binomKernel n), ← hproj]
    exact Submodule.sub_starProjection_mem_orthogonal γ
  have hbay : bayesOp πU (binomKernel n) γ =
      ∑ k : Fin (n + 1), ⟪γ, P k⟫_ℝ • bayesOp πU (binomKernel n) (P k) := by
    rw [bayesOp_eq_of_decomp (add_sub_cancel γ_e γ).symm hker]; simp only [γ_e, map_sum, map_smul]
  have h0_inner : ⟪γ, P 0⟫_ℝ = ∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ := by
    rw [hP_zero, real_inner_comm, L2.inner_def]
    have hae : (fun θ ↦ inner ℝ ((Lp.const 2 πU (1 : ℝ) : ℝ → ℝ) θ) ((γ : ℝ → ℝ) θ)) =ᵐ[πU]
        fun θ ↦ (γ : ℝ → ℝ) θ :=
      (Lp.coeFn_const 2 πU (1 : ℝ)).mono fun θ h1 ↦ by
        dsimp only; rw [h1, Function.const_apply, real_inner_eq_re_inner, RCLike.inner_apply,
          conj_trivial, RCLike.re_to_real, mul_one]
    rw [integral_congr_ae hae, integral_uniformIoo_eq_interval]
  have h0_bay : bayesOp πU (binomKernel n) (P 0) =
      Lp.const 2 (marginalModelMeasure πU (binomKernel n)) (1 : ℝ) := by
    rw [hP_zero]; exact bayesOp_const_one _ (binomKernel n)
  exact ⟨hbay, by rw [hbay, Fin.sum_univ_succ, h0_inner, h0_bay], hker⟩

/-- Specialization of `ex2_binom_bayesOp_eq_sum_orthonormal` to the canonical shifted Legendre
orthonormal basis `ex2OrthonormalLegendrePoly`. -/
theorem ex2_binom_bayesOp_eq_sum_legendre (n : ℕ) (γ : Lp ℝ 2 πU) :
    bayesOp πU (binomKernel n) γ =
      ∑ k : Fin (n + 1), ⟪γ, ex2OrthonormalLegendrePoly k⟫_ℝ •
        bayesOp πU (binomKernel n) (ex2OrthonormalLegendrePoly k) ∧
    bayesOp πU (binomKernel n) γ =
      (∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ) •
          Lp.const 2 (marginalModelMeasure πU (binomKernel n)) (1 : ℝ) +
        ∑ k : Fin n, ⟪γ, ex2OrthonormalLegendrePoly k.succ⟫_ℝ •
          bayesOp πU (binomKernel n) (ex2OrthonormalLegendrePoly k.succ) ∧
    γ - ∑ k : Fin (n + 1), ⟪γ, ex2OrthonormalLegendrePoly k⟫_ℝ •
        ex2OrthonormalLegendrePoly k ∈ (bayesOp πU (binomKernel n)).ker :=
  ex2_binom_bayesOp_eq_sum_orthonormal n (fun k : Fin (n + 1) ↦ ex2OrthonormalLegendrePoly k)
    (orthonormal_ex2OrthonormalLegendrePoly_fin n) (span_ex2OrthonormalLegendrePoly n)
    ex2OrthonormalLegendrePoly_zero γ

end BinomialExample

end Papers.arxiv_1512_03508
