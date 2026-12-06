module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Data.Fin.Tuple.Spacing
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Semicircle.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Spacing

/-!
# Order-Statistic Weights, Four-Parameter Beta Densities, and Power Semicircle Laws

Foundational probability and distribution constructions for Section 1 of Rasool Roozegar,
*Certain Family of Some Beta Distributions Arising from Distribution of Randomly Weighted Average*
(`arXiv:1508.01731v1`, `main.tex`; all declarations live in `namespace Papers.arxiv_1508_01731`):

1. **Four-parameter Beta law, density, and uniform bridge**: affine pushforward
   `fourParamBetaMeasure p q a b` of Mathlib's `ProbabilityTheory.betaMeasure p q` onto `[a, b]`,
   its normalization, a.e. carrier, topological support, mean, real-valued Lebesgue density
   `fourParamBetaPDFReal`, `withDensity` representation, atomlessness (`NullSingletonClass`),
   exterior-interval nullity, and identification of `fourParamBetaMeasure 1 1 a b` with
   `TauCeti.Probability.uniformMeasure a b`.
2. **Power semicircle family**: `powerSemicircleMeasure θ σ` as
   `fourParamBetaMeasure (θ + 3 / 2) (θ + 3 / 2) (-σ) σ`, its normalization,
   open carrier, closed support, and specializations at `θ = -1` (rescaled arcsine), `θ = -1 / 2`
   (uniform on `(-σ, σ)`), and `θ = 0` (rescaled Wigner semicircle).
3. **Uniform order-statistic spacings, selected cut weights, Dirichlet laws, and RWAs**:
   endpoint-extended order statistics `extendedOrderStatistic`, elementary spacings
   `elementaryOrderWeight`, cut increments `cutStep`, selected block weights `selectedOrderWeight`,
   their joint `TauCeti.Probability.dirichletMeasure` laws via uniform spacings and fiberwise
   Dirichlet aggregation, randomly weighted averages `dirichletWeightedAverage`,
   `randomlyWeightedAverage`, and `selectedRandomlyWeightedAverage`, and their product-measure
   pushforward and independence transport lemmas.

## Main declarations

* `fourParamBetaMeasure`, `fourParamBetaMeasure_def`, `fourParamBetaMeasure_zero_one`,
  `isProbabilityMeasure_fourParamBetaMeasure`, `ae_mem_Ioo_fourParamBetaMeasure`,
  `ae_mem_Icc_fourParamBetaMeasure`, `support_fourParamBetaMeasure`,
  `integral_id_fourParamBetaMeasure`, `fourParamBetaPDFReal`, `fourParamBetaPDFReal_def`,
  `fourParamBetaPDFReal_of_mem_Ioo`, `fourParamBetaPDFReal_of_notMem_Ioo`,
  `fourParamBetaPDFReal_zero_one`, `measurable_fourParamBetaPDFReal`,
  `fourParamBetaPDFReal_nonneg`, `fourParamBetaMeasure_eq_withDensity`,
  `fourParamBetaMeasure_one_one`, `nullSingletonClass_fourParamBetaMeasure`,
  `fourParamBetaMeasure_compl_Icc_eq_zero`.
* `powerSemicircleMeasure`, `powerSemicircleMeasure_def`,
  `isProbabilityMeasure_powerSemicircleMeasure`, `ae_mem_Ioo_powerSemicircleMeasure`,
  `support_powerSemicircleMeasure`, `powerSemicircleMeasure_neg_one`,
  `powerSemicircleMeasure_neg_one_eq_map_arcsineMeasure`, `powerSemicircleMeasure_neg_half`,
  `powerSemicircleMeasure_zero`, `powerSemicircleMeasure_zero_one`.
* `extendedOrderStatistic`, `extendedOrderStatistic_def`, `extendedOrderStatistic_zero`,
  `extendedOrderStatistic_of_ge`, `extendedOrderStatistic_self`,
  `extendedOrderStatistic_of_pos_lt`, `elementaryOrderWeight`, `elementaryOrderWeight_def`,
  `elementaryOrderWeight_succ`, `elementaryOrderWeight_eq_tupleSpacings`,
  `sum_elementaryOrderWeight`, `elementaryOrderWeight_last`, `cutStep`, `cutStep_def`,
  `cutStep_pos`, `sum_cutStep`, `selectedOrderWeight`, `selectedOrderWeight_def`,
  `sum_Iic_selectedOrderWeight`, `selectedOrderWeight_eq_sum_elementaryOrderWeight`,
  `hasLaw_elementaryOrderWeight_dirichletMeasure`, `hasLaw_selectedOrderWeight_dirichletMeasure`,
  `integral_Ioo_printedDirichletFormula_two_one_one`,
  `integral_Ioo_printedDirichletFormula_two_one_one_ne_one`, `dirichletWeightedAverage`,
  `dirichletWeightedAverage_def`, `randomlyWeightedAverage`, `randomlyWeightedAverage_def`,
  `selectedRandomlyWeightedAverage`, `selectedRandomlyWeightedAverage_def`,
  `selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage`,
  `randomlyWeightedAverage_eq_dirichletWeightedAverage`,
  `randomlyWeightedAverage_eq_selectedRandomlyWeightedAverage`,
  `hasLaw_dirichletWeightedAverage_eq_map_prod`, `indepFun_selectedOrderWeight_of_indepFun`,
  `indepFun_elementaryOrderWeight_of_indepFun`.

## Source correspondence

* `main.tex` (`arXiv:1508.01731v1`), Section 1, lines 37–53,
  equations `(1.1)`–`(1.2)`: uniform order statistics, elementary and selected random weights,
  their `Dir(r₁, ..., r_k)` distribution, and randomly weighted averages `S_n` and
  `S_{n : n₁, ..., n_{k-1}}`.
* `main.tex` (`arXiv:1508.01731v1`), Section 1, lines 54–67:
  four-parameter Beta density on `[a, b]` and the power semicircle family `PS(θ, σ)` with its
  arcsine, uniform, and Wigner semicircle specializations.

## Formalization notes

* In `main.tex` (`arXiv:1508.01731v1`), Section 1, line 50, the
  displayed simplex chart density for `Dir(r₁, ..., r_k)` prints the factors `v_j^{r_j}` and
  `(1 - ∑_{j=1}^{k-1} v_j)^{r_k}` rather than `v_j^{r_j - 1}` and
  `(1 - ∑_{j=1}^{k-1} v_j)^{r_k - 1}`. At `n = 2`, `k = 2`, `r₁ = r₂ = 1`, the printed expression
  integrates over `(0, 1)` to `1 / 6 ≠ 1`
  (`integral_Ioo_printedDirichletFormula_two_one_one`,
  `integral_Ioo_printedDirichletFormula_two_one_one_ne_one`), whereas
  `hasLaw_selectedOrderWeight_dirichletMeasure` establishes the standard
  `TauCeti.Probability.dirichletMeasure` law whose chart density carries exponents `r_j - 1`.
-/

public section

namespace Papers.arxiv_1508_01731

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Four-parameter Beta distribution, density, and uniform bridge -/

section FourParamBetaPDF

/-- Four-parameter Beta law with shape parameters `p, q` and support endpoints `a, b`, defined as
the affine pushforward of `ProbabilityTheory.betaMeasure p q` under `x ↦ a + (b - a) * x`. -/
@[expose] noncomputable def fourParamBetaMeasure (p q a b : ℝ) : Measure ℝ :=
  (betaMeasure p q).map (fun x ↦ a + (b - a) * x)

/-- Unfolded pushforward definition of `fourParamBetaMeasure`. -/
theorem fourParamBetaMeasure_def (p q a b : ℝ) :
    fourParamBetaMeasure p q a b = (betaMeasure p q).map (fun x ↦ a + (b - a) * x) := rfl

private lemma measurable_affine_beta (a b : ℝ) :
    Measurable fun x : ℝ ↦ a + (b - a) * x := by fun_prop

/-- On `[0, 1]`, `fourParamBetaMeasure p q 0 1` coincides with `betaMeasure p q`. -/
@[simp, grind =]
theorem fourParamBetaMeasure_zero_one (p q : ℝ) :
    fourParamBetaMeasure p q 0 1 = betaMeasure p q := by
  rw [fourParamBetaMeasure_def, show (fun x : ℝ ↦ (0 : ℝ) + (1 - 0) * x) = id by ext; simp,
    Measure.map_id]

/-- For `0 < p` and `0 < q`, `fourParamBetaMeasure p q a b` is a probability measure. -/
theorem isProbabilityMeasure_fourParamBetaMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    IsProbabilityMeasure (fourParamBetaMeasure p q a b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_affine_beta a b).aemeasurable).mpr
    (isProbabilityMeasureBeta hp hq)

/-- When `a < b`, `fourParamBetaMeasure p q a b` is carried almost everywhere by `(a, b)`. -/
theorem ae_mem_Ioo_fourParamBetaMeasure {p q a b : ℝ} (hab : a < b) :
    ∀ᵐ x ∂fourParamBetaMeasure p q a b, x ∈ Ioo a b := by
  refine (ae_map_iff (measurable_affine_beta a b).aemeasurable measurableSet_Ioo).mpr ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure p q] with x hx
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- When `a ≤ b`, `fourParamBetaMeasure p q a b` is carried almost everywhere by `[a, b]`. -/
theorem ae_mem_Icc_fourParamBetaMeasure {p q a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x ∂fourParamBetaMeasure p q a b, x ∈ Icc a b := by
  refine (ae_map_iff (measurable_affine_beta a b).aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure p q] with x hx
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- Topological support of `fourParamBetaMeasure p q a b` is `[a, b]` for `0 < p, 0 < q, a < b`. -/
@[simp]
theorem support_fourParamBetaMeasure {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hab : a < b) :
    (fourParamBetaMeasure p q a b).support = Icc a b := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [fourParamBetaMeasure_def, TauCeti.Probability.support_map_affine,
    TauCeti.Probability.support_betaMeasure hp hq]
  ext y; simp only [mem_image, mem_Icc]
  refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hx⟩ ↦ ?_, fun ⟨hya, hyb⟩ ↦ ?_⟩
  · subst hx; have hba : 0 < b - a := sub_pos.mpr hab; exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨(y - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hya) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith)⟩, by rw [mul_div_cancel₀ _ hne]; ring⟩

/-- Exact mean of `fourParamBetaMeasure p q a b` for `0 < p` and `0 < q`. -/
@[simp]
theorem integral_id_fourParamBetaMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    ∫ x, x ∂fourParamBetaMeasure p q a b = a + (b - a) * (p / (p + q)) := by
  have _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  have hint : Integrable id (betaMeasure p q) :=
    (TauCeti.Probability.integrable_pow_betaMeasure hp hq 1).congr (ae_of_all _ fun x ↦ pow_one x)
  rw [fourParamBetaMeasure_def, TauCeti.Probability.integral_id_map_affine hint,
    TauCeti.Probability.integral_id_betaMeasure hp hq]

/-- Real-valued probability density function of the four-parameter Beta distribution with shape
parameters `p, q` on `(a, b)`, equal to
`(1 / (beta p q * (b - a) ^ (p + q - 1))) * (x - a) ^ (p - 1) * (b - x) ^ (q - 1)` for `a < x < b`
and `0` outside `(a, b)`. -/
@[expose] noncomputable def fourParamBetaPDFReal (p q a b x : ℝ) : ℝ :=
  if a < x ∧ x < b then
    (1 / (beta p q * (b - a) ^ (p + q - 1))) * (x - a) ^ (p - 1) * (b - x) ^ (q - 1)
  else
    0

/-- Unfolded formula for `fourParamBetaPDFReal`. -/
theorem fourParamBetaPDFReal_def (p q a b x : ℝ) :
    fourParamBetaPDFReal p q a b x =
      if a < x ∧ x < b then
        (1 / (beta p q * (b - a) ^ (p + q - 1))) * (x - a) ^ (p - 1) * (b - x) ^ (q - 1)
      else 0 := rfl

@[simp, grind =]
theorem fourParamBetaPDFReal_of_mem_Ioo {p q a b x : ℝ} (hx : x ∈ Ioo a b) :
    fourParamBetaPDFReal p q a b x =
      (1 / (beta p q * (b - a) ^ (p + q - 1))) * (x - a) ^ (p - 1) * (b - x) ^ (q - 1) :=
  ite_eq_left hx

@[simp, grind =]
theorem fourParamBetaPDFReal_of_notMem_Ioo {p q a b x : ℝ} (hx : x ∉ Ioo a b) :
    fourParamBetaPDFReal p q a b x = 0 :=
  ite_eq_right hx

/-- On `[0, 1]`, `fourParamBetaPDFReal p q 0 1` agrees pointwise with `betaPDFReal p q`. -/
@[simp, grind =]
theorem fourParamBetaPDFReal_zero_one (p q x : ℝ) :
    fourParamBetaPDFReal p q 0 1 x = betaPDFReal p q x := by
  rw [fourParamBetaPDFReal_def, betaPDFReal]
  split_ifs with hx
  · simp [sub_zero]
  · rfl

/-- Measurability of `fourParamBetaPDFReal p q a b`. -/
@[fun_prop]
theorem measurable_fourParamBetaPDFReal (p q a b : ℝ) :
    Measurable (fourParamBetaPDFReal p q a b) :=
  Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-- Nonnegativity of `fourParamBetaPDFReal p q a b` for `0 < p`, `0 < q`, and `a < b`. -/
theorem fourParamBetaPDFReal_nonneg {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hab : a < b)
    (x : ℝ) : 0 ≤ fourParamBetaPDFReal p q a b x := by
  rw [fourParamBetaPDFReal_def]
  split_ifs with hx
  · have hβ : 0 < beta p q := beta_pos hp hq
    have hba : 0 < b - a := sub_pos.mpr hab
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    positivity
  · exact le_rfl

/-- For `0 < p`, `0 < q`, and `a < b`, `fourParamBetaMeasure p q a b` is Lebesgue measure weighted
by `fourParamBetaPDFReal p q a b`. -/
theorem fourParamBetaMeasure_eq_withDensity {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : a < b) :
    fourParamBetaMeasure p q a b =
      volume.withDensity (fun x ↦ ENNReal.ofReal (fourParamBetaPDFReal p q a b x)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hβ : 0 < beta p q := beta_pos hp hq
  rw [fourParamBetaMeasure_def, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.map_affine_withDensity_volume _ hba.ne']
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  rw [TauCeti.Probability.affineDensity_apply, abs_of_pos hba,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hba.le)]
  refine congrArg ENNReal.ofReal ?_
  have hmem : (x - a) / (b - a) ∈ Ioo (0 : ℝ) 1 ↔ x ∈ Ioo a b := by
    simp only [mem_Ioo, div_pos_iff_of_pos_right hba, div_lt_one hba, sub_pos, sub_lt_sub_iff_right]
  by_cases hx : x ∈ Ioo a b
  · have hy : (x - a) / (b - a) ∈ Ioo (0 : ℝ) 1 := hmem.mpr hx
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    rw [fourParamBetaPDFReal_of_mem_Ioo hx, betaPDFReal, ite_eq_left ⟨hy.1, hy.2⟩,
      show 1 - (x - a) / (b - a) = (b - x) / (b - a) by field_simp; ring,
      Real.div_rpow hxa.le hba.le, Real.div_rpow hbx.le hba.le]
    have hpow : (b - a) * (b - a) ^ (p - 1) * (b - a) ^ (q - 1) = (b - a) ^ (p + q - 1) := by
      calc
        (b - a) * (b - a) ^ (p - 1) * (b - a) ^ (q - 1)
            = (b - a) ^ (1 : ℝ) * (b - a) ^ (p - 1) * (b - a) ^ (q - 1) := by rw [Real.rpow_one]
        _ = (b - a) ^ (p + q - 1) := by
          rw [← Real.rpow_add hba, ← Real.rpow_add hba]
          congr 1
          ring
    have hden1 : (b - a) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
    have hden2 : (b - a) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
    have hden3 : (b - a) ^ (p + q - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
    have hβne : beta p q ≠ 0 := hβ.ne'
    field_simp
    rw [← hpow]
  · have hy : ¬ (0 < (x - a) / (b - a) ∧ (x - a) / (b - a) < 1) := mt hmem.mp hx
    rw [fourParamBetaPDFReal_of_notMem_Ioo hx, betaPDFReal, ite_eq_right hy, mul_zero]

/-- At unit shapes `(1, 1)` on `a < b`, `fourParamBetaMeasure 1 1 a b` is the uniform measure on
`(a, b]`. -/
theorem fourParamBetaMeasure_one_one {a b : ℝ} (hab : a < b) :
    fourParamBetaMeasure 1 1 a b = TauCeti.Probability.uniformMeasure a b := by
  rw [fourParamBetaMeasure_def, TauCeti.Probability.betaMeasure_one_one,
    TauCeti.Probability.map_uniformMeasure_affine hab]

/-- For `0 < p`, `0 < q`, and `a < b`, `fourParamBetaMeasure p q a b` assigns measure zero to
every singleton. -/
theorem nullSingletonClass_fourParamBetaMeasure {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : a < b) :
    NullSingletonClass (fourParamBetaMeasure p q a b) := by
  rw [fourParamBetaMeasure_eq_withDensity hp hq hab]
  infer_instance

/-- Whenever `a ≤ b` and `[a, b] ⊆ [-c, c]`, `fourParamBetaMeasure p q a b` assigns zero mass
outside `[-c, c]`. -/
theorem fourParamBetaMeasure_compl_Icc_eq_zero {p q a b c : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc (-c) c) :
    fourParamBetaMeasure p q a b (Icc (-c) c)ᶜ = 0 :=
  ae_iff.mp ((ae_mem_Icc_fourParamBetaMeasure hab).mono fun _ hx ↦ hsub hx)

end FourParamBetaPDF

/-! ### Power semicircle distribution `PS(θ, σ)` -/

section PowerSemicircle

/-- Power semicircle distribution `PS(θ, σ)` on `(-σ, σ)`, realized as the symmetric
four-parameter Beta law `fourParamBetaMeasure (θ + 3 / 2) (θ + 3 / 2) (-σ) σ`. -/
@[expose] noncomputable def powerSemicircleMeasure (θ σ : ℝ) : Measure ℝ :=
  fourParamBetaMeasure (θ + 3 / 2) (θ + 3 / 2) (-σ) σ

/-- Unfolded definition of `powerSemicircleMeasure`. -/
theorem powerSemicircleMeasure_def (θ σ : ℝ) :
    powerSemicircleMeasure θ σ = fourParamBetaMeasure (θ + 3 / 2) (θ + 3 / 2) (-σ) σ := rfl

/-- For `-3 / 2 < θ`, `powerSemicircleMeasure θ σ` is a probability measure. -/
theorem isProbabilityMeasure_powerSemicircleMeasure {θ : ℝ} (hθ : -3 / 2 < θ) (σ : ℝ) :
    IsProbabilityMeasure (powerSemicircleMeasure θ σ) :=
  isProbabilityMeasure_fourParamBetaMeasure (by linarith) (by linarith) (-σ) σ

/-- For `0 < σ`, `powerSemicircleMeasure θ σ` is carried almost everywhere by `(-σ, σ)`. -/
theorem ae_mem_Ioo_powerSemicircleMeasure {θ σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ x ∂powerSemicircleMeasure θ σ, x ∈ Ioo (-σ) σ :=
  ae_mem_Ioo_fourParamBetaMeasure (by linarith)

/-- For `-3 / 2 < θ` and `0 < σ`, the topological support of `powerSemicircleMeasure θ σ` is
`[-σ, σ]`. -/
@[simp]
theorem support_powerSemicircleMeasure {θ σ : ℝ} (hθ : -3 / 2 < θ) (hσ : 0 < σ) :
    (powerSemicircleMeasure θ σ).support = Icc (-σ) σ :=
  support_fourParamBetaMeasure (by linarith) (by linarith) (by linarith)

/-- At `θ = -1`, `powerSemicircleMeasure (-1) σ` is `fourParamBetaMeasure (1 / 2) (1 / 2) (-σ) σ`.
-/
theorem powerSemicircleMeasure_neg_one (σ : ℝ) :
    powerSemicircleMeasure (-1) σ = fourParamBetaMeasure (1 / 2) (1 / 2) (-σ) σ := by
  rw [powerSemicircleMeasure_def]
  norm_num

/-- At `θ = -1`, `powerSemicircleMeasure (-1) σ` is the affine pushforward of the `[0, 1]` arcsine
law onto `[-σ, σ]`. -/
theorem powerSemicircleMeasure_neg_one_eq_map_arcsineMeasure (σ : ℝ) :
    powerSemicircleMeasure (-1) σ =
      TauCeti.Probability.arcsineMeasure.map (fun x ↦ -σ + 2 * σ * x) := by
  rw [powerSemicircleMeasure_neg_one, fourParamBetaMeasure_def,
    TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
  congr 1
  ext x
  ring

/-- At `θ = -1 / 2` and `0 < σ`, `powerSemicircleMeasure (-1 / 2) σ` is the uniform distribution on
`(-σ, σ]`. -/
theorem powerSemicircleMeasure_neg_half {σ : ℝ} (hσ : 0 < σ) :
    powerSemicircleMeasure (-1 / 2) σ = TauCeti.Probability.uniformMeasure (-σ) σ := by
  rw [powerSemicircleMeasure_def, show (-1 / 2 : ℝ) + 3 / 2 = 1 by norm_num]
  exact fourParamBetaMeasure_one_one (by linarith)

/-- At `θ = 0`, `powerSemicircleMeasure 0 σ` is the scale-`σ` image of the unit-radius Wigner
semicircle distribution. -/
theorem powerSemicircleMeasure_zero (σ : ℝ) :
    powerSemicircleMeasure 0 σ =
      TauCeti.Probability.semicircleMeasure.map (fun x ↦ σ * x) := by
  rw [powerSemicircleMeasure_def, zero_add, fourParamBetaMeasure_def,
    TauCeti.Probability.semicircleMeasure_eq_map_betaMeasure,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply]
  ring

@[simp]
theorem powerSemicircleMeasure_zero_one :
    powerSemicircleMeasure 0 1 = TauCeti.Probability.semicircleMeasure := by
  rw [powerSemicircleMeasure_zero, show (fun x : ℝ ↦ (1 : ℝ) * x) = id by ext; simp,
    Measure.map_id]

end PowerSemicircle

/-! ### Extended order statistics, cut increments, and random weights -/

section OrderWeights

/-- Endpoint-extended order statistic of a sample `u : Fin (n - 1) → ℝ`, equal to `0` at `m = 0`,
to the `(m - 1)`-th sorted value `TauCeti.orderStatistic ⟨m - 1, _⟩ u` for `1 ≤ m ≤ n - 1`, and to
`1` for `n ≤ m`. -/
@[expose] noncomputable def extendedOrderStatistic (n : ℕ) (u : Fin (n - 1) → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if h : m - 1 < n - 1 then TauCeti.orderStatistic ⟨m - 1, h⟩ u
  else 1

/-- Unfolded definition of `extendedOrderStatistic`. -/
theorem extendedOrderStatistic_def (n : ℕ) (u : Fin (n - 1) → ℝ) (m : ℕ) :
    extendedOrderStatistic n u m =
      if m = 0 then 0
      else if h : m - 1 < n - 1 then TauCeti.orderStatistic ⟨m - 1, h⟩ u
      else 1 := rfl

@[simp, grind =]
theorem extendedOrderStatistic_zero (n : ℕ) (u : Fin (n - 1) → ℝ) :
    extendedOrderStatistic n u 0 = 0 := by
  simp [extendedOrderStatistic_def]

@[simp, grind =]
theorem extendedOrderStatistic_of_ge {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m)
    (u : Fin (n - 1) → ℝ) : extendedOrderStatistic n u m = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hlt : ¬ (m - 1 < n - 1) := by omega
  simp [extendedOrderStatistic_def, hm0, hlt]

/-- At the upper index `m = n` (with `1 ≤ n`), `extendedOrderStatistic n u n = 1`. -/
@[grind =]
theorem extendedOrderStatistic_self {n : ℕ} (hn : 1 ≤ n) (u : Fin (n - 1) → ℝ) :
    extendedOrderStatistic n u n = 1 :=
  extendedOrderStatistic_of_ge hn le_rfl u

/-- For `0 < m < n`, `extendedOrderStatistic n u m` agrees with the `(m - 1)`-th order statistic of
`u`. -/
theorem extendedOrderStatistic_of_pos_lt {n m : ℕ} (hm0 : 0 < m) (hmn : m < n)
    (u : Fin (n - 1) → ℝ) :
    extendedOrderStatistic n u m = TauCeti.orderStatistic ⟨m - 1, by omega⟩ u := by
  have hm_ne : m ≠ 0 := by omega
  have hlt : m - 1 < n - 1 := by omega
  simp [extendedOrderStatistic_def, hm_ne, hlt]

@[fun_prop]
private lemma measurable_extendedOrderStatistic (n m : ℕ) :
    Measurable (fun u : Fin (n - 1) → ℝ ↦ extendedOrderStatistic n u m) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [extendedOrderStatistic_zero]
    exact measurable_const
  · by_cases hlt : m - 1 < n - 1
    · have heq : (fun u : Fin (n - 1) → ℝ ↦ extendedOrderStatistic n u m) =
          TauCeti.orderStatistic ⟨m - 1, hlt⟩ := by
        ext u
        simp [extendedOrderStatistic_def, hm0, hlt]
      rw [heq]
      exact TauCeti.measurable_orderStatistic ⟨m - 1, hlt⟩
    · have heq : (fun u : Fin (n - 1) → ℝ ↦ extendedOrderStatistic n u m) = fun _ ↦ 1 := by
        ext u
        simp [extendedOrderStatistic_def, hm0, hlt]
      rw [heq]
      exact measurable_const

/-- Elementary uniform order-statistic weight `R_i = U_{(i)} - U_{(i-1)}` (`0`-indexed by
`i : Fin n`). -/
@[expose] noncomputable def elementaryOrderWeight {n : ℕ} (u : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  extendedOrderStatistic n u (i.val + 1) - extendedOrderStatistic n u i.val

/-- Unfolded definition of `elementaryOrderWeight`. -/
theorem elementaryOrderWeight_def {n : ℕ} (u : Fin (n - 1) → ℝ) (i : Fin n) :
    elementaryOrderWeight u i =
      extendedOrderStatistic n u (i.val + 1) - extendedOrderStatistic n u i.val := rfl

@[fun_prop]
private lemma measurable_elementaryOrderWeight (n : ℕ) :
    Measurable (fun u : Fin (n - 1) → ℝ ↦ elementaryOrderWeight u) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_extendedOrderStatistic n (i.val + 1)).sub
      (measurable_extendedOrderStatistic n i.val)

/-- On `n = m + 1` weights from `m` sample points, `elementaryOrderWeight` agrees with
`TauCeti.tupleSpacings 0 1` applied to the sorted tuple of order statistics. -/
theorem elementaryOrderWeight_succ {m : ℕ} (u : Fin m → ℝ) :
    elementaryOrderWeight (n := m + 1) u =
      TauCeti.tupleSpacings 0 1 (fun j : Fin m ↦ TauCeti.orderStatistic j u) := by
  cases m with
  | zero =>
    ext i
    fin_cases i
    simp [elementaryOrderWeight_def]
  | succ m =>
    ext i
    induction i using Fin.lastCases with
    | last =>
      rw [TauCeti.tupleSpacings_last, elementaryOrderWeight_def, Fin.val_last,
        extendedOrderStatistic_self (by omega),
        extendedOrderStatistic_of_pos_lt (by omega) (by omega)]
      rfl
    | cast j =>
      induction j using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, TauCeti.tupleSpacings_zero, elementaryOrderWeight_def, Fin.val_zero,
          zero_add, extendedOrderStatistic_zero,
          extendedOrderStatistic_of_pos_lt (by omega) (by omega)]
        rfl
      | succ j =>
        rw [Fin.castSucc_succ, TauCeti.tupleSpacings_castSucc_succ, elementaryOrderWeight_def,
          Fin.val_succ, Fin.val_castSucc, extendedOrderStatistic_of_pos_lt (by omega) (by omega),
          extendedOrderStatistic_of_pos_lt (by omega) (by omega)]
        rfl

/-- For `1 ≤ n`, `elementaryOrderWeight u` equals `TauCeti.tupleSpacings 0 1` of the sorted order
statistics up to the canonical index cast `Fin n → Fin (n - 1 + 1)`. -/
theorem elementaryOrderWeight_eq_tupleSpacings {n : ℕ} (hn : 1 ≤ n) (u : Fin (n - 1) → ℝ)
    (i : Fin n) :
    elementaryOrderWeight u i =
      TauCeti.tupleSpacings 0 1 (fun j : Fin (n - 1) ↦ TauCeti.orderStatistic j u)
        (i.cast (by omega)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using congrFun (elementaryOrderWeight_succ u) i

/-- For `1 ≤ n`, the elementary order-statistic weights sum to `1`. -/
@[simp]
theorem sum_elementaryOrderWeight {n : ℕ} (hn : 1 ≤ n) (u : Fin (n - 1) → ℝ) :
    ∑ i : Fin n, elementaryOrderWeight u i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [elementaryOrderWeight_succ, TauCeti.sum_tupleSpacings]

/-- For `2 ≤ n`, the final elementary weight `R_n` equals `1 - ∑_{i=1}^{n-1} R_i`. -/
theorem elementaryOrderWeight_last {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 1) → ℝ) :
    elementaryOrderWeight u ⟨n - 1, by omega⟩ =
      1 - ∑ i : Fin (n - 1), elementaryOrderWeight u (Fin.castLE (by omega) i) := by
  rcases n with _ | _ | m
  · omega
  · omega
  · have hsum : ∑ i : Fin (m + 2), elementaryOrderWeight u i = 1 :=
      sum_elementaryOrderWeight (by omega) u
    rw [Fin.sum_univ_castSucc] at hsum
    exact eq_sub_of_add_eq' hsum

/-- Cut increment `r_j = n_j - n_{j-1}` along a sequence `cuts : Fin (k + 1) → ℕ`. -/
@[expose] def cutStep {k : ℕ} (cuts : Fin (k + 1) → ℕ) (j : Fin k) : ℕ :=
  cuts j.succ - cuts j.castSucc

/-- Unfolded definition of `cutStep`. -/
theorem cutStep_def {k : ℕ} (cuts : Fin (k + 1) → ℕ) (j : Fin k) :
    cutStep cuts j = cuts j.succ - cuts j.castSucc := rfl

/-- Along a strictly increasing cut sequence, every cut step `r_j` is strictly positive. -/
theorem cutStep_pos {k : ℕ} {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts) (j : Fin k) :
    0 < cutStep cuts j :=
  Nat.sub_pos_of_lt (hmono Fin.castSucc_lt_succ)

/-- Along a strictly increasing cut sequence starting at `cuts 0 = 0`, the cut steps sum to
`cuts (Fin.last k)`. -/
@[simp]
theorem sum_cutStep {k : ℕ} {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts)
    (h0 : cuts 0 = 0) : ∑ j : Fin k, cutStep cuts j = cuts (Fin.last k) := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum]
  calc
    (∑ j : Fin k, (cutStep cuts j : ℤ)) =
        ∑ j : Fin k, ((cuts j.succ : ℤ) - (cuts j.castSucc : ℤ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cutStep_def, Nat.cast_sub (hmono Fin.castSucc_lt_succ).le]
    _ = (cuts (Fin.last k) : ℤ) - (cuts 0 : ℤ) :=
      Fin.sum_univ_succ_sub_castSucc (fun m ↦ (cuts m : ℤ))
    _ = (cuts (Fin.last k) : ℤ) := by simp [h0]

/-- Selected order-statistic weight `V_j = U_{(n_j)} - U_{(n_{j-1})}` determined by `cuts`. -/
@[expose] noncomputable def selectedOrderWeight {n k : ℕ} (u : Fin (n - 1) → ℝ)
    (cuts : Fin (k + 1) → ℕ) (j : Fin k) : ℝ :=
  extendedOrderStatistic n u (cuts j.succ) - extendedOrderStatistic n u (cuts j.castSucc)

/-- Unfolded definition of `selectedOrderWeight`. -/
theorem selectedOrderWeight_def {n k : ℕ} (u : Fin (n - 1) → ℝ)
    (cuts : Fin (k + 1) → ℕ) (j : Fin k) :
    selectedOrderWeight u cuts j =
      extendedOrderStatistic n u (cuts j.succ) -
        extendedOrderStatistic n u (cuts j.castSucc) := rfl

@[fun_prop]
private lemma measurable_selectedOrderWeight (n k : ℕ) (cuts : Fin (k + 1) → ℕ) :
    Measurable (fun u : Fin (n - 1) → ℝ ↦ selectedOrderWeight u cuts) :=
  measurable_pi_iff.mpr fun j ↦
    (measurable_extendedOrderStatistic n (cuts j.succ)).sub
      (measurable_extendedOrderStatistic n (cuts j.castSucc))

/-- Partial sums of `selectedOrderWeight` recover the selected order statistics:
`∑_{i ≤ j} V_i = U_{(n_j)}` when `cuts 0 = 0`. -/
theorem sum_Iic_selectedOrderWeight {n k : ℕ} (u : Fin (n - 1) → ℝ)
    {cuts : Fin (k + 1) → ℕ} (h0 : cuts 0 = 0) (j : Fin k) :
    ∑ i ≤ j, selectedOrderWeight u cuts i = extendedOrderStatistic n u (cuts j.succ) := by
  have htel := Fin.sum_Iic_sub j (fun m : Fin (k + 1) ↦ extendedOrderStatistic n u (cuts m))
  simpa [selectedOrderWeight_def, h0] using htel

/-- Each selected order-statistic weight is the block sum of elementary weights across its cut
interval: `V_j = ∑_{n_{j-1} ≤ i < n_j} R_i`. -/
theorem selectedOrderWeight_eq_sum_elementaryOrderWeight {n k : ℕ} (u : Fin (n - 1) → ℝ)
    {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts) (hlast : cuts (Fin.last k) = n)
    (j : Fin k) :
    selectedOrderWeight u cuts j =
      ∑ i : Fin n with cuts j.castSucc ≤ i.val ∧ i.val < cuts j.succ,
        elementaryOrderWeight u i := by
  have hab : cuts j.castSucc ≤ cuts j.succ := (hmono Fin.castSucc_lt_succ).le
  have hbn : cuts j.succ ≤ n := hlast ▸ hmono.monotone (Fin.le_last j.succ)
  have hbij :
      (∑ i : Fin n with cuts j.castSucc ≤ i.val ∧ i.val < cuts j.succ,
          elementaryOrderWeight u i) =
        ∑ m ∈ Finset.Ico (cuts j.castSucc) (cuts j.succ),
          (extendedOrderStatistic n u (m + 1) - extendedOrderStatistic n u m) := by
    refine Finset.sum_nbij' (fun i ↦ i.val) (fun m ↦ ⟨m % n, ?_⟩) ?_ ?_ ?_ ?_ ?_
    · have hlt : cuts j.castSucc < cuts j.succ := hmono Fin.castSucc_lt_succ
      exact Nat.mod_lt _ (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr hi
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hmn : m < n := lt_of_lt_of_le hm.2 hbn
      simp [Nat.mod_eq_of_lt hmn, hm.1, hm.2]
    · intro i _
      ext
      exact Nat.mod_eq_of_lt i.isLt
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hm.2 hbn)
    · intro i _
      rfl
  rw [hbij, Finset.sum_Ico_sub (fun m ↦ extendedOrderStatistic n u m) hab,
    selectedOrderWeight_def]

/-! ### Joint Dirichlet laws of elementary and selected order-statistic weights -/

/-- For `1 ≤ n`, the elementary order-statistic weights of an independent `Uniform(0, 1)` sample of
size `n - 1` have the `Dirichlet(1, ..., 1)` distribution on `ℝⁿ`. -/
theorem hasLaw_elementaryOrderWeight_dirichletMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {U : Fin (n - 1) → Ω → ℝ}
    (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
        (elementaryOrderWeight (fun i ↦ U i ω)))
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ))) P := by
  rcases n with _ | m
  · omega
  · rw [show (fun ω ↦ (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (elementaryOrderWeight (fun i ↦ U i ω))) =
      (fun ω ↦ (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (TauCeti.tupleSpacings 0 1 (fun i : Fin m ↦ TauCeti.orderStatistic i (fun j ↦ U j ω)))) by
      funext ω; rw [elementaryOrderWeight_succ]; rfl]
    exact TauCeti.Probability.hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure (n := m)
      hindU hlawU

private lemma existsUnique_cut_interval {n k : ℕ} {cuts : Fin (k + 1) → ℕ}
    (hmono : StrictMono cuts) (h0 : cuts 0 = 0) (hlast : cuts (Fin.last k) = n) (i : Fin n) :
    ∃! j : Fin k, cuts j.castSucc ≤ i.val ∧ i.val < cuts j.succ := by
  let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun m ↦ cuts m ≤ i.val)
  have hS0 : (0 : Fin (k + 1)) ∈ S := by simp [S, h0]
  let m₀ : Fin (k + 1) := S.max' ⟨0, hS0⟩
  have hm₀_mem : m₀ ∈ S := Finset.max'_mem S ⟨0, hS0⟩
  have hm₀_le : cuts m₀ ≤ i.val := (Finset.mem_filter.mp hm₀_mem).2
  have hm₀_ne_last : m₀ ≠ Fin.last k := by
    intro hEq
    rw [hEq, hlast] at hm₀_le
    exact Nat.not_lt.mpr hm₀_le i.isLt
  have hm₀_lt : m₀.val < k := by
    have := m₀.isLt
    have : m₀.val ≠ k := fun hval ↦ hm₀_ne_last (Fin.ext hval)
    omega
  let j₀ : Fin k := ⟨m₀.val, hm₀_lt⟩
  have hj₀_cast : j₀.castSucc = m₀ := Fin.ext rfl
  have hj₀_le : cuts j₀.castSucc ≤ i.val := hj₀_cast ▸ hm₀_le
  have hj₀_succ_notMem : j₀.succ ∉ S := by
    intro hmem
    have hle : j₀.succ ≤ m₀ := Finset.le_max' S j₀.succ hmem
    rw [← hj₀_cast] at hle
    exact (Fin.not_le.mpr Fin.castSucc_lt_succ) hle
  have hj₀_lt : i.val < cuts j₀.succ := by
    simpa [S] using hj₀_succ_notMem
  refine ⟨j₀, ⟨hj₀_le, hj₀_lt⟩, fun j₁ hj₁ ↦ ?_⟩
  rcases lt_trichotomy j₁ j₀ with hlt | rfl | hgt
  · have hsucc_le : j₁.succ ≤ j₀.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have : cuts j₁.succ ≤ cuts j₀.castSucc := hmono.monotone hsucc_le
    omega
  · rfl
  · have hsucc_le : j₀.succ ≤ j₁.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have : cuts j₀.succ ≤ cuts j₁.castSucc := hmono.monotone hsucc_le
    omega

private noncomputable def cutBlockOf {n k : ℕ} {cuts : Fin (k + 1) → ℕ}
    (hmono : StrictMono cuts) (h0 : cuts 0 = 0) (hlast : cuts (Fin.last k) = n)
    (i : Fin n) : Fin k :=
  (existsUnique_cut_interval hmono h0 hlast i).choose

private lemma cutBlockOf_eq_iff {n k : ℕ} {cuts : Fin (k + 1) → ℕ}
    (hmono : StrictMono cuts) (h0 : cuts 0 = 0) (hlast : cuts (Fin.last k) = n)
    (i : Fin n) (j : Fin k) :
    cutBlockOf hmono h0 hlast i = j ↔ cuts j.castSucc ≤ i.val ∧ i.val < cuts j.succ := by
  have hspec := (existsUnique_cut_interval hmono h0 hlast i).choose_spec
  exact ⟨fun h ↦ h ▸ hspec.1, fun hj ↦ (hspec.2 j hj).symm⟩

private lemma surjective_cutBlockOf {n k : ℕ} {cuts : Fin (k + 1) → ℕ}
    (hmono : StrictMono cuts) (h0 : cuts 0 = 0) (hlast : cuts (Fin.last k) = n) :
    Function.Surjective (cutBlockOf hmono h0 hlast) := by
  intro j
  have hlt : cuts j.castSucc < cuts j.succ := hmono Fin.castSucc_lt_succ
  have hbn : cuts j.succ ≤ n := hlast ▸ hmono.monotone (Fin.le_last j.succ)
  refine ⟨⟨cuts j.castSucc, lt_of_lt_of_le hlt hbn⟩, ?_⟩
  rw [cutBlockOf_eq_iff]
  exact ⟨le_rfl, hlt⟩

private lemma sum_fiber_cutBlockOf_one {n k : ℕ} {cuts : Fin (k + 1) → ℕ}
    (hmono : StrictMono cuts) (h0 : cuts 0 = 0) (hlast : cuts (Fin.last k) = n) (j : Fin k) :
    (∑ i : Fin n with cutBlockOf hmono h0 hlast i = j, (1 : ℝ)) = (cutStep cuts j : ℝ) := by
  have hbn : cuts j.succ ≤ n := hlast ▸ hmono.monotone (Fin.le_last j.succ)
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ cutBlockOf hmono h0 hlast i = j).card =
        (Finset.Ico (cuts j.castSucc) (cuts j.succ)).card := by
    refine Finset.card_nbij' (fun i ↦ i.val) (fun m ↦ ⟨m % n, ?_⟩) ?_ ?_ ?_ ?_
    · have hlt : cuts j.castSucc < cuts j.succ := hmono Fin.castSucc_lt_succ
      exact Nat.mod_lt _ (by omega)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        cutBlockOf_eq_iff] at hi
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr hi)
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Ico] at hm
      have hmn : m < n := lt_of_lt_of_le hm.2 hbn
      simp [cutBlockOf_eq_iff, Nat.mod_eq_of_lt hmn, hm.1, hm.2]
    · intro i _
      ext
      exact Nat.mod_eq_of_lt i.isLt
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Ico] at hm
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hm.2 hbn)
  rw [Finset.sum_const, nsmul_one, hcard, Nat.card_Ico, cutStep_def]

/-- For `1 ≤ k` and cuts `0 = n_0 < n_1 < ⋯ < n_k = n`, the selected order-statistic weights of an
independent `Uniform(0, 1)` sample of size `n - 1` have the `Dirichlet(r_1, ..., r_k)` law with
`r_j = n_j - n_{j-1}`. -/
theorem hasLaw_selectedOrderWeight_dirichletMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n k : ℕ} (hk : 1 ≤ k) {cuts : Fin (k + 1) → ℕ}
    (hmono : StrictMono cuts) (h0 : cuts 0 = 0) (hlast : cuts (Fin.last k) = n)
    {U : Fin (n - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm
        (selectedOrderWeight (fun i ↦ U i ω) cuts))
      (TauCeti.Probability.dirichletMeasure (fun j : Fin k ↦ (cutStep cuts j : ℝ))) P := by
  have hn : 1 ≤ n := by
    have h0lt : (0 : Fin (k + 1)) < Fin.last k := by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
      omega
    have := hmono h0lt
    omega
  let blockOf : Fin n → Fin k := cutBlockOf hmono h0 hlast
  have hlawR := hasLaw_elementaryOrderWeight_dirichletMeasure hn hindU hlawU
  have hmap :
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ))).map
          (TauCeti.euclideanFiberSum blockOf) =
        TauCeti.Probability.dirichletMeasure (fun j : Fin k ↦ (cutStep cuts j : ℝ)) := by
    rw [TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure
      (surjective_cutBlockOf hmono h0 hlast) (fun _ ↦ zero_lt_one)]
    congr 1
    ext j
    exact sum_fiber_cutBlockOf_one hmono h0 hlast j
  have hmp : MeasurePreserving (TauCeti.euclideanFiberSum blockOf)
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ)))
      (TauCeti.Probability.dirichletMeasure (fun j : Fin k ↦ (cutStep cuts j : ℝ))) :=
    ⟨TauCeti.measurable_euclideanFiberSum blockOf, hmap⟩
  have hcomp := hmp.fun_comp_hasLaw hlawR
  have hfun :
      (fun ω ↦ TauCeti.euclideanFiberSum blockOf
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (elementaryOrderWeight (fun i ↦ U i ω)))) =
        fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm
          (selectedOrderWeight (fun i ↦ U i ω) cuts) := by
    funext ω
    apply (EuclideanSpace.equiv (Fin k) ℝ).injective
    ext j
    change (TauCeti.euclideanFiberSum blockOf
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (elementaryOrderWeight (fun i ↦ U i ω)))) j =
      selectedOrderWeight (fun i ↦ U i ω) cuts j
    rw [TauCeti.euclideanFiberSum_apply]
    simp only [blockOf, cutBlockOf_eq_iff]
    exact (selectedOrderWeight_eq_sum_elementaryOrderWeight (fun i ↦ U i ω) hmono hlast j).symm
  rwa [hfun] at hcomp

/-! ### Printed Dirichlet chart formula witness (`n = 2, k = 2, r₁ = r₂ = 1`) -/

/-- At `n = 2`, `k = 2`, `r₁ = r₂ = 1`, the unshifted simplex integrand
`(Γ(2) / (Γ(1) * Γ(1))) * v ^ 1 * (1 - v) ^ 1` integrates over `(0, 1)` to `1 / 6`. -/
theorem integral_Ioo_printedDirichletFormula_two_one_one :
    (∫ v in Ioo (0 : ℝ) 1,
      (Real.Gamma 2 / (Real.Gamma 1 * Real.Gamma 1)) * v ^ (1 : ℝ) * (1 - v) ^ (1 : ℝ)) =
      1 / 6 := by
  have hfun :
      (fun v : ℝ ↦
        (Real.Gamma 2 / (Real.Gamma 1 * Real.Gamma 1)) * v ^ (1 : ℝ) * (1 - v) ^ (1 : ℝ)) =
      fun v : ℝ ↦ v - v ^ 2 := by
    ext v
    rw [Real.Gamma_two, Real.Gamma_one, Real.rpow_one, Real.rpow_one]
    ring
  rw [hfun, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
      ((continuous_pow 2).intervalIntegrable 0 1),
    integral_id, integral_pow]
  norm_num

/-- At `n = 2`, `k = 2`, `r₁ = r₂ = 1`, the unshifted simplex integrand
`(Γ(2) / (Γ(1) * Γ(1))) * v ^ 1 * (1 - v) ^ 1` does not integrate to `1` over `(0, 1)`. -/
theorem integral_Ioo_printedDirichletFormula_two_one_one_ne_one :
    (∫ v in Ioo (0 : ℝ) 1,
      (Real.Gamma 2 / (Real.Gamma 1 * Real.Gamma 1)) * v ^ (1 : ℝ) * (1 - v) ^ (1 : ℝ)) ≠ 1 := by
  rw [integral_Ioo_printedDirichletFormula_two_one_one]
  norm_num

/-! ### Randomly weighted averages and joint pushforward laws -/

/-- Randomly weighted average `∑ j, V_j X_j` against a random weight vector
`V : Ω → EuclideanSpace ℝ (Fin k)`. -/
@[expose] noncomputable def dirichletWeightedAverage {Ω : Type*} {k : ℕ}
    (V : Ω → EuclideanSpace ℝ (Fin k)) (X : Fin k → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin k, V ω j * X j ω

/-- Unfolded definition of `dirichletWeightedAverage`. -/
theorem dirichletWeightedAverage_def {Ω : Type*} {k : ℕ}
    (V : Ω → EuclideanSpace ℝ (Fin k)) (X : Fin k → Ω → ℝ) (ω : Ω) :
    dirichletWeightedAverage V X ω = ∑ j : Fin k, V ω j * X j ω := rfl

/-- Elementary randomly weighted average `S_n = ∑ i, R_i X_i` weighted by the elementary uniform
order-statistic spacings of `U`. -/
@[expose] noncomputable def randomlyWeightedAverage {Ω : Type*} {n : ℕ}
    (U : Fin (n - 1) → Ω → ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, elementaryOrderWeight (fun m ↦ U m ω) i * X i ω

/-- Unfolded definition of `randomlyWeightedAverage`. -/
theorem randomlyWeightedAverage_def {Ω : Type*} {n : ℕ}
    (U : Fin (n - 1) → Ω → ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    randomlyWeightedAverage U X ω =
      ∑ i : Fin n, elementaryOrderWeight (fun m ↦ U m ω) i * X i ω := rfl

/-- Selected randomly weighted average `S_{n : n_1, ..., n_{k-1}} = ∑ j, V_j X_j` weighted by the
selected uniform order-statistic increments along `cuts`. -/
@[expose] noncomputable def selectedRandomlyWeightedAverage {Ω : Type*} {n k : ℕ}
    (U : Fin (n - 1) → Ω → ℝ) (cuts : Fin (k + 1) → ℕ) (X : Fin k → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin k, selectedOrderWeight (fun m ↦ U m ω) cuts j * X j ω

/-- Unfolded definition of `selectedRandomlyWeightedAverage`. -/
theorem selectedRandomlyWeightedAverage_def {Ω : Type*} {n k : ℕ}
    (U : Fin (n - 1) → Ω → ℝ) (cuts : Fin (k + 1) → ℕ) (X : Fin k → Ω → ℝ) (ω : Ω) :
    selectedRandomlyWeightedAverage U cuts X ω =
      ∑ j : Fin k, selectedOrderWeight (fun m ↦ U m ω) cuts j * X j ω := rfl

/-- `selectedRandomlyWeightedAverage` expressed as `dirichletWeightedAverage` of the Euclidean
weight vector `selectedOrderWeight`. -/
theorem selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage {Ω : Type*} {n k : ℕ}
    (U : Fin (n - 1) → Ω → ℝ) (cuts : Fin (k + 1) → ℕ) (X : Fin k → Ω → ℝ) :
    selectedRandomlyWeightedAverage U cuts X =
      dirichletWeightedAverage
        (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm
          (selectedOrderWeight (fun m ↦ U m ω) cuts))
        X := by
  ext ω
  simp [selectedRandomlyWeightedAverage_def, dirichletWeightedAverage_def]

/-- `randomlyWeightedAverage` expressed as `dirichletWeightedAverage` of the Euclidean weight
vector `elementaryOrderWeight`. -/
theorem randomlyWeightedAverage_eq_dirichletWeightedAverage {Ω : Type*} {n : ℕ}
    (U : Fin (n - 1) → Ω → ℝ) (X : Fin n → Ω → ℝ) :
    randomlyWeightedAverage U X =
      dirichletWeightedAverage
        (fun ω ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
          (elementaryOrderWeight (fun m ↦ U m ω)))
        X := by
  ext ω
  simp [randomlyWeightedAverage_def, dirichletWeightedAverage_def]

/-- `randomlyWeightedAverage` is the special case of `selectedRandomlyWeightedAverage` for the
consecutive cuts `m ↦ m.val` on `Fin (n + 1)`. -/
theorem randomlyWeightedAverage_eq_selectedRandomlyWeightedAverage {Ω : Type*} {n : ℕ}
    (U : Fin (n - 1) → Ω → ℝ) (X : Fin n → Ω → ℝ) :
    randomlyWeightedAverage U X =
      selectedRandomlyWeightedAverage U (fun m : Fin (n + 1) ↦ m.val) X := by
  ext ω
  simp [randomlyWeightedAverage_def, selectedRandomlyWeightedAverage_def,
    elementaryOrderWeight_def, selectedOrderWeight_def]

/-- When `V` has law `dirichletMeasure r`, the `X_j` are mutually independent with marginal laws
`F_j`, and `V` is independent of `(X_1, ..., X_k)`, the randomly weighted average
`dirichletWeightedAverage V X` has law given by pushing `(dirichletMeasure r).prod (Measure.pi F)`
forward along `(v, x) ↦ ∑ j, v_j * x_j`. -/
theorem hasLaw_dirichletWeightedAverage_eq_map_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {r : Fin k → ℝ}
    {F : Fin k → Measure ℝ} {V : Ω → EuclideanSpace ℝ (Fin k)} {X : Fin k → Ω → ℝ}
    (hV : HasLaw V (TauCeti.Probability.dirichletMeasure r) P)
    (hindX : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (F j) P)
    (hVX : V ⟂ᵢ[P] (fun ω j ↦ X j ω)) :
    HasLaw (dirichletWeightedAverage V X)
      (((TauCeti.Probability.dirichletMeasure r).prod (Measure.pi F)).map
        (fun vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦ ∑ j : Fin k, vx.1 j * vx.2 j))
      P := by
  have hprod : HasLaw (fun ω ↦ (V ω, fun j ↦ X j ω))
      ((TauCeti.Probability.dirichletMeasure r).prod (Measure.pi F)) P :=
    hVX.hasLaw_prod hV (hindX.hasLaw_pi hX)
  have hmeas : Measurable
      (fun vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦ ∑ j : Fin k, vx.1 j * vx.2 j) := by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact ((EuclideanSpace.proj j).continuous.measurable.comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)
  exact (hasLaw_map hmeas.aemeasurable).fun_comp hprod

/-- Independence between the uniform sample `U` and `X` transports to the Euclidean vector of
selected order-statistic weights. -/
theorem indepFun_selectedOrderWeight_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n k : ℕ} {U : Fin (n - 1) → Ω → ℝ} {cuts : Fin (k + 1) → ℕ}
    {X : Fin k → Ω → ℝ} (hUX : (fun ω i ↦ U i ω) ⟂ᵢ[P] (fun ω j ↦ X j ω)) :
    (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm
      (selectedOrderWeight (fun i ↦ U i ω) cuts)) ⟂ᵢ[P] (fun ω j ↦ X j ω) := by
  have hg : Measurable (fun u : Fin (n - 1) → ℝ ↦
      (EuclideanSpace.equiv (Fin k) ℝ).symm (selectedOrderWeight u cuts)) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp
      (measurable_selectedOrderWeight n k cuts)
  exact hUX.comp hg measurable_id

/-- Independence between the uniform sample `U` and `X` transports to the Euclidean vector of
elementary order-statistic weights. -/
theorem indepFun_elementaryOrderWeight_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {U : Fin (n - 1) → Ω → ℝ} {X : Fin n → Ω → ℝ}
    (hUX : (fun ω i ↦ U i ω) ⟂ᵢ[P] (fun ω j ↦ X j ω)) :
    (fun ω ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
      (elementaryOrderWeight (fun i ↦ U i ω))) ⟂ᵢ[P] (fun ω j ↦ X j ω) := by
  have hg : Measurable (fun u : Fin (n - 1) → ℝ ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm (elementaryOrderWeight u)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
      (measurable_elementaryOrderWeight n)
  exact hUX.comp hg measurable_id

end OrderWeights

end Papers.arxiv_1508_01731
