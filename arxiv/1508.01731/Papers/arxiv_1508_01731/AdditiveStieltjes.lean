module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Additive Stieltjes Transform and Dirichlet-Weighted Average Factorization

This module develops the generalized Stieltjes transform (GST), the additive Stieltjes transform
(AST) of real measures, and the factorization identity for Dirichlet randomly weighted averages
(all declarations live in `namespace Papers.arxiv_1508_01731`):

1. **Generalized and additive Stieltjes transforms**: generalized Stieltjes transform
   `genStieltjesTransform`, complex and real additive Stieltjes kernels
   `additiveStieltjesTransform` and `realAdditiveStieltjesTransform`,
   expectation representations via `ProbabilityTheory.HasLaw`, real-axis compatibility on
   `(-1 / a, 1 / a)`, and the bridge relation between the two transforms.
2. **Power-series expansion and moment determinacy**: binomial-moment power series on the disk
   `‖z‖ < 1 / a` (`|z| < 1 / a`), uniqueness of compactly supported finite measures from
   equality of their additive Stieltjes transforms for `0 < d`, and a sharpness witness at `d = 0`.
3. **Dirichlet-weighted average law**: `dirichletWeightedLaw` and multiplicative
   factorization of its additive and generalized Stieltjes transforms into coordinate factors.

## Main declarations

* `genStieltjesTransform`, `genStieltjesTransform_def`, `genStieltjesTransform_zero_measure`,
  `genStieltjesTransform_dirac`.
* `additiveStieltjesTransform`, `realAdditiveStieltjesTransform`.
* `additiveStieltjesTransform_of_hasLaw`, `realAdditiveStieltjesTransform_of_hasLaw`,
  `additiveStieltjesTransform_ofReal`.
* `additiveStieltjesTransform_eq_genStieltjesTransform`,
  `additiveStieltjesTransform_nat_eq_genStieltjesTransform`.
* `hasSum_one_sub_cpow_neg`, `hasSum_one_sub_rpow_neg_gamma`,
  `hasSum_realAdditiveStieltjesTransform`, `hasSum_additiveStieltjesTransform`.
* `eq_of_realAdditiveStieltjesTransform_eq`, `eq_of_additiveStieltjesTransform_eq`,
  `eq_of_realAdditiveStieltjesTransform_eq_of_Icc`, `eq_of_additiveStieltjesTransform_eq_of_Icc`,
  `exists_ne_and_additiveStieltjesTransform_zero_eq`.
* `dirichletWeightedLaw`, `isProbabilityMeasure_dirichletWeightedLaw`,
  `dirichletWeightedLaw_compl_Icc_eq_zero`, `additiveStieltjesTransform_dirichletWeightedLaw`,
  `realAdditiveStieltjesTransform_dirichletWeightedLaw`,
  `genStieltjesTransform_dirichletWeightedLaw_nat`,
  `genStieltjesTransform_dirichletWeightedLaw_of_im_ne_zero`,
  `genStieltjesTransform_dirichletWeightedLaw_of_Icc`.

## Source correspondence

* `main.tex` (`arXiv:1508.01731v1`):
  - Section 1, eq. (1.2)–(1.3): `genStieltjesTransform`, `dirichletWeightedLaw`,
    `genStieltjesTransform_dirichletWeightedLaw_of_im_ne_zero`,
    `genStieltjesTransform_dirichletWeightedLaw_of_Icc`,
    `genStieltjesTransform_dirichletWeightedLaw_nat`.
  - Section 2, Definition 2.1: `additiveStieltjesTransform`, `realAdditiveStieltjesTransform`,
    `additiveStieltjesTransform_of_hasLaw`, `realAdditiveStieltjesTransform_of_hasLaw`,
    `additiveStieltjesTransform_ofReal`.
  - Section 2, eq. (2.1): `additiveStieltjesTransform_eq_genStieltjesTransform`,
    `additiveStieltjesTransform_nat_eq_genStieltjesTransform`.
  - Section 2, eq. (2.3)–(2.4) and Theorem 2.1:
    `hasSum_one_sub_cpow_neg`, `hasSum_one_sub_rpow_neg_gamma`,
    `hasSum_realAdditiveStieltjesTransform`, `hasSum_additiveStieltjesTransform`,
    `eq_of_realAdditiveStieltjesTransform_eq`, `eq_of_additiveStieltjesTransform_eq`,
    `exists_ne_and_additiveStieltjesTransform_zero_eq`.
  - Section 2, Theorem 2.2:
    `additiveStieltjesTransform_dirichletWeightedLaw`,
    `realAdditiveStieltjesTransform_dirichletWeightedLaw`.
-/

public section

noncomputable section

namespace Papers.arxiv_1508_01731

open MeasureTheory Complex Filter Set Metric ProbabilityTheory
open scoped Topology ENNReal NNReal Nat

/-! ### Generalized Stieltjes Transform and Upper-Half-Plane Analyticity -/

/-- Generalized Stieltjes transform of order `c` of a real measure `τ`,
defined by `∫ x : ℝ, (z - (x : ℂ)) ^ (-(c : ℂ)) ∂τ`. -/
@[expose] def genStieltjesTransform (c : ℝ) (τ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (z - (x : ℂ)) ^ (-(c : ℂ)) ∂τ

/-- Integral unfolding formula for `genStieltjesTransform`. -/
theorem genStieltjesTransform_def (c : ℝ) (τ : Measure ℝ) (z : ℂ) :
    genStieltjesTransform c τ z = ∫ x : ℝ, (z - (x : ℂ)) ^ (-(c : ℂ)) ∂τ := rfl

@[simp, grind =]
theorem genStieltjesTransform_zero_measure (c : ℝ) (z : ℂ) :
    genStieltjesTransform c (0 : Measure ℝ) z = 0 := by
  simp [genStieltjesTransform_def]

@[simp, grind =]
theorem genStieltjesTransform_dirac (c x : ℝ) (z : ℂ) :
    genStieltjesTransform c (Measure.dirac x) z = (z - (x : ℂ)) ^ (-(c : ℂ)) := by
  simp [genStieltjesTransform_def]

private lemma isOpen_upperHalfPlane : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma sub_ofReal_mem_slitPlane {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    z - (x : ℂ) ∈ Complex.slitPlane := Or.inr (by simpa using hz.ne')

private lemma im_le_norm_sub_ofReal {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    z.im ≤ ‖z - (x : ℂ)‖ := by
  simpa [abs_of_pos hz] using Complex.abs_im_le_norm (z - (x : ℂ))

private lemma ball_im_gt_half {z w : ℂ} (hw : w ∈ Metric.ball z (z.im / 2)) :
    z.im / 2 < w.im := by
  have hdist : ‖w - z‖ < z.im / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have him : |w.im - z.im| ≤ ‖w - z‖ := by simpa using Complex.abs_im_le_norm (w - z)
  linarith [(abs_lt.mp (him.trans_lt hdist)).1]

private lemma norm_cpow_neg_sub_le {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    ‖(z - (x : ℂ)) ^ (-(c : ℂ))‖ ≤ z.im ^ (-c) := by
  rw [show (-(c : ℂ)) = ((-c : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos hz (im_le_norm_sub_ofReal hz x) (neg_nonpos.mpr hc)

private lemma continuous_cpow_neg_sub (c : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun x : ℝ ↦ (z - (x : ℂ)) ^ (-(c : ℂ))) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (continuousAt_cpow_const (sub_ofReal_mem_slitPlane hz x)).tendsto.comp
      ((continuous_const.sub Complex.continuous_ofReal).continuousAt (x := x))

private lemma hasDerivAt_genStieltjesTransform {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ}
    [IsFiniteMeasure τ] {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (genStieltjesTransform c τ)
      (-(c : ℂ) * genStieltjesTransform (c + 1) τ z) z := by
  let s : Set ℂ := Metric.ball z (z.im / 2)
  have hs : s ∈ 𝓝 z := Metric.ball_mem_nhds z (half_pos hz)
  let F : ℂ → ℝ → ℂ := fun w x ↦ (w - (x : ℂ)) ^ (-(c : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w x ↦ -(c : ℂ) * (w - (x : ℂ)) ^ (-((c + 1 : ℝ) : ℂ))
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) τ := by
    filter_upwards [hs] with _ hw
    exact (continuous_cpow_neg_sub c
      (lt_trans (half_pos hz) (ball_im_gt_half hw))).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' z) τ :=
    (continuous_const.mul (continuous_cpow_neg_sub (c + 1) hz)).aestronglyMeasurable
  have hc1 : 0 ≤ c + 1 := by linarith
  have hbound : ∀ᵐ x ∂τ, ∀ w ∈ s, ‖F' w x‖ ≤ c * (z.im / 2) ^ (-(c + 1)) :=
    ae_of_all _ fun x w hw ↦ by
      have hwim : z.im / 2 < w.im := ball_im_gt_half hw
      dsimp only [F']; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left
        ((norm_cpow_neg_sub_le hc1 (lt_trans (half_pos hz) hwim) x).trans
          (Real.rpow_le_rpow_of_nonpos (half_pos hz) hwim.le (neg_nonpos.mpr hc1))) hc
  have hdiff : ∀ᵐ x ∂τ, ∀ w ∈ s, HasDerivAt (fun u : ℂ ↦ F u x) (F' w x) w :=
    ae_of_all _ fun x w hw ↦ by
      have h1 := ((hasDerivAt_id' w).sub_const (x : ℂ)).cpow_const (c := -(c : ℂ))
        (sub_ofReal_mem_slitPlane (lt_trans (half_pos hz) (ball_im_gt_half hw)) x)
      have heq : -(c : ℂ) * (w - (x : ℂ)) ^ (-(c : ℂ) - 1) * 1 = F' w x := by
        dsimp only [F']
        rw [show -(c : ℂ) - 1 = -((c + 1 : ℝ) : ℂ) by push_cast; ring, mul_one]
      rwa [heq] at h1
  have hint : Integrable (F z) τ :=
    (integrable_const (z.im ^ (-c))).mono' (continuous_cpow_neg_sub c hz).aestronglyMeasurable
      (ae_of_all _ fun x ↦ norm_cpow_neg_sub_le hc hz x)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas
    hint hmeas' hbound (integrable_const _) hdiff).2
  rwa [show ∫ a : ℝ, F' z a ∂τ = -(c : ℂ) * genStieltjesTransform (c + 1) τ z by
    dsimp only [F']; rw [integral_const_mul, genStieltjesTransform_def]] at hmain

private lemma analyticOnNhd_genStieltjesTransform {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ}
    [IsFiniteMeasure τ] : AnalyticOnNhd ℂ (genStieltjesTransform c τ) {z : ℂ | 0 < z.im} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_genStieltjesTransform hc hz).differentiableAt.differentiableWithinAt)
    isOpen_upperHalfPlane

/-! ### Definition and Basic API of the Additive Stieltjes Transform -/

/-- Complex additive Stieltjes transform of order `d` of a real measure `μ`,
defined by `∫ x : ℝ, (1 - z * (x : ℂ)) ^ (-(d : ℂ)) ∂μ`. -/
@[expose] noncomputable def additiveStieltjesTransform (μ : Measure ℝ) (d : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (1 - z * (x : ℂ)) ^ (-(d : ℂ)) ∂μ

/-- Real additive Stieltjes transform of order `d` of a real measure `μ`,
defined by `∫ x : ℝ, (1 - z * x) ^ (-d) ∂μ`. -/
@[expose] noncomputable def realAdditiveStieltjesTransform (μ : Measure ℝ) (d : ℝ) (z : ℝ) : ℝ :=
  ∫ x : ℝ, (1 - z * x) ^ (-d) ∂μ

/-- Integral unfolding formula for `additiveStieltjesTransform`. -/
theorem additiveStieltjesTransform_def (μ : Measure ℝ) (d : ℝ) (z : ℂ) :
    additiveStieltjesTransform μ d z = ∫ x : ℝ, (1 - z * (x : ℂ)) ^ (-(d : ℂ)) ∂μ := rfl

/-- Integral unfolding formula for `realAdditiveStieltjesTransform`. -/
theorem realAdditiveStieltjesTransform_def (μ : Measure ℝ) (d : ℝ) (z : ℝ) :
    realAdditiveStieltjesTransform μ d z = ∫ x : ℝ, (1 - z * x) ^ (-d) ∂μ := rfl

@[simp, grind =]
theorem additiveStieltjesTransform_zero_measure (d : ℝ) (z : ℂ) :
    additiveStieltjesTransform (0 : Measure ℝ) d z = 0 := by simp [additiveStieltjesTransform_def]

@[simp, grind =] theorem realAdditiveStieltjesTransform_zero_measure (d : ℝ) (z : ℝ) :
    realAdditiveStieltjesTransform (0 : Measure ℝ) d z = 0 := by
  simp [realAdditiveStieltjesTransform_def]

@[simp, grind =] theorem additiveStieltjesTransform_dirac (x d : ℝ) (z : ℂ) :
    additiveStieltjesTransform (Measure.dirac x) d z = (1 - z * (x : ℂ)) ^ (-(d : ℂ)) := by
  simp [additiveStieltjesTransform_def]

@[simp, grind =] theorem realAdditiveStieltjesTransform_dirac (x d z : ℝ) :
    realAdditiveStieltjesTransform (Measure.dirac x) d z = (1 - z * x) ^ (-d) := by
  simp [realAdditiveStieltjesTransform_def]

/-- At `z = 0`, `additiveStieltjesTransform` equals the complexified real mass `μ.real Set.univ`. -/
theorem additiveStieltjesTransform_zero_right_eq_measureReal (μ : Measure ℝ) (d : ℝ) :
    additiveStieltjesTransform μ d 0 = (μ.real Set.univ : ℂ) := by
  simp [additiveStieltjesTransform_def, Complex.real_smul]

/-- At `z = 0`, `realAdditiveStieltjesTransform` equals the real mass `μ.real Set.univ`. -/
theorem realAdditiveStieltjesTransform_zero_right_eq_measureReal (μ : Measure ℝ) (d : ℝ) :
    realAdditiveStieltjesTransform μ d 0 = μ.real Set.univ := by
  simp [realAdditiveStieltjesTransform_def]

@[simp, grind =] theorem additiveStieltjesTransform_zero_right (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (d : ℝ) : additiveStieltjesTransform μ d 0 = 1 := by
  simp [additiveStieltjesTransform_zero_right_eq_measureReal]

@[simp, grind =]
theorem realAdditiveStieltjesTransform_zero_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d : ℝ) : realAdditiveStieltjesTransform μ d 0 = 1 := by
  simp [realAdditiveStieltjesTransform_zero_right_eq_measureReal]

/-- Expectation representation of `additiveStieltjesTransform` for a random variable `X`
with law `μ` under `P`. -/
theorem additiveStieltjesTransform_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : ProbabilityTheory.HasLaw X μ P) (d : ℝ) (z : ℂ) :
    additiveStieltjesTransform μ d z = ∫ ω, (1 - z * (X ω : ℂ)) ^ (-(d : ℂ)) ∂P := by
  have hm : Measurable (fun x : ℝ ↦ (1 - z * (x : ℂ)) ^ (-(d : ℂ))) := by fun_prop
  rw [additiveStieltjesTransform_def, ← hX.map_eq,
    integral_map hX.aemeasurable hm.aestronglyMeasurable]

/-- Expectation representation of `realAdditiveStieltjesTransform` for a random variable `X`
with law `μ` under `P`. -/
theorem realAdditiveStieltjesTransform_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : ProbabilityTheory.HasLaw X μ P) (d : ℝ) (z : ℝ) :
    realAdditiveStieltjesTransform μ d z = ∫ ω, (1 - z * X ω) ^ (-d) ∂P := by
  have hm : Measurable (fun x : ℝ ↦ (1 - z * x) ^ (-d)) := by fun_prop
  rw [realAdditiveStieltjesTransform_def, ← hX.map_eq,
    integral_map hX.aemeasurable hm.aestronglyMeasurable]

private lemma norm_mul_ofReal_lt_one {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < 1 / a)
    {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    ‖z * (x : ℂ)‖ < 1 := by
  have hx_abs : |x| ≤ a := abs_le.mpr hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖z‖ * |x| ≤ ‖z‖ * a := mul_le_mul_of_nonneg_left hx_abs (norm_nonneg z)
    _ < (1 / a) * a := mul_lt_mul_of_pos_right hz ha
    _ = 1 := one_div_mul_cancel ha.ne'

/-- Compatibility between complex and real additive Stieltjes transforms for `z : ℝ` with
`|z| < 1 / a` when `μ` is supported on `[-a, a]`. -/
theorem additiveStieltjesTransform_ofReal {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (hμ : μ (Set.Icc (-a) a)ᶜ = 0) (d : ℝ) {z : ℝ} (hz : |z| < 1 / a) :
    additiveStieltjesTransform μ d (z : ℂ) = (realAdditiveStieltjesTransform μ d z : ℂ) := by
  rw [additiveStieltjesTransform_def, realAdditiveStieltjesTransform_def,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.mpr hμ] with x hx
  have hzx : |z * x| < 1 := by
    have hz_c : ‖(z : ℂ)‖ < 1 / a := by simpa [Real.norm_eq_abs] using hz
    simpa [abs_mul] using norm_mul_ofReal_lt_one ha hz_c hx
  have hpos : 0 ≤ 1 - z * x := by linarith [(abs_lt.mp hzx).2]
  rw [Complex.ofReal_cpow hpos]
  push_cast
  rfl

/-! ### Relation to the Generalized Stieltjes Transform -/

private lemma cpow_one_sub_mul_eq_div_cpow_mul_inv_sub {a : ℝ} (ha : 0 < a) (d : ℝ) {z : ℂ}
    (hz_slit : z ∈ Complex.slitPlane) (hz : ‖z‖ < 1 / a) {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    (1 - z * (x : ℂ)) ^ (-(d : ℂ)) =
      (1 / z ^ (d : ℂ)) * (1 / z - (x : ℂ)) ^ (-(d : ℂ)) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  set w : ℂ := 1 / z - (x : ℂ)
  have hzw : z * w = 1 - z * (x : ℂ) := by dsimp only [w]; rw [mul_sub, mul_one_div_cancel hz0]
  have hnorm : ‖z * (x : ℂ)‖ < 1 := norm_mul_ofReal_lt_one ha hz hx
  have h1zx_ne : 1 - z * (x : ℂ) ≠ 0 := fun h0 ↦
    hnorm.ne (by simp [(sub_eq_zero.mp h0).symm])
  have hw0 : w ≠ 0 := right_ne_zero_of_mul (hzw ▸ h1zx_ne)
  have harg_z_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have harg_z_lt : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz_slit)
  have harg_sum : z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rcases lt_trichotomy z.im 0 with hzim_neg | hzim_zero | hzim_pos
    · have hz_arg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr hzim_neg
      have hw_im_pos : 0 < w.im := by
        simpa [w, one_div, Complex.inv_im] using
          div_pos (neg_pos.mpr hzim_neg) (Complex.normSq_pos.mpr hz0)
      have hw_arg_lt : w.arg < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.slitPlane_arg_ne_pi (Or.inr hw_im_pos.ne'))
      have hw_arg_nonneg : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw_im_pos.le
      exact ⟨by linarith, by linarith⟩
    · have hz_re_pos : 0 < z.re := hz_slit.resolve_right (· hzim_zero)
      have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim_zero])
      have hz_re_lt : z.re < 1 / a := by
        have h1 := hz; rwa [hzeq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_re_pos] at h1
      have hwx_pos : 0 < 1 / z.re - x := by linarith [hx.2, (lt_one_div ha hz_re_pos).mpr hz_re_lt]
      have hweq : w = ((1 / z.re - x : ℝ) : ℂ) := by
        dsimp only [w]; conv_lhs => rw [hzeq]
        push_cast; rfl
      rw [hzeq, Complex.arg_ofReal_of_nonneg hz_re_pos.le, hweq,
        Complex.arg_ofReal_of_nonneg hwx_pos.le, add_zero]
      exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    · have hz_arg_nonneg : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hzim_pos.le
      have hw_im_neg : w.im < 0 := by
        simpa [w, one_div, Complex.inv_im] using
          div_neg_of_neg_of_pos (neg_neg_of_pos hzim_pos) (Complex.normSq_pos.mpr hz0)
      exact ⟨by linarith [Complex.neg_pi_lt_arg w],
        by linarith [Complex.arg_neg_iff.mpr hw_im_neg]⟩
  rw [← hzw, Complex.cpow_def_of_ne_zero (hzw ▸ h1zx_ne), Complex.log_mul hz0 hw0 harg_sum,
    Complex.cpow_def_of_ne_zero hz0, Complex.cpow_def_of_ne_zero hw0, one_div,
    ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring

/-- Relationship between the additive Stieltjes transform and the generalized Stieltjes transform
for arbitrary real order `d` on `Complex.slitPlane` within `‖z‖ < 1 / a`. -/
theorem additiveStieltjesTransform_eq_genStieltjesTransform {μ : Measure ℝ} {a : ℝ}
    (ha : 0 < a) (hμ : μ (Set.Icc (-a) a)ᶜ = 0) (d : ℝ) {z : ℂ}
    (hz_slit : z ∈ Complex.slitPlane) (hz : ‖z‖ < 1 / a) :
    additiveStieltjesTransform μ d z = (1 / z ^ (d : ℂ)) * genStieltjesTransform d μ (1 / z) := by
  rw [additiveStieltjesTransform_def, genStieltjesTransform_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.mpr hμ] with x hx
  exact cpow_one_sub_mul_eq_div_cpow_mul_inv_sub ha d hz_slit hz hx

/-- Relationship between the additive Stieltjes transform and the generalized Stieltjes transform
at natural-number order `d = n` for every nonzero `z : ℂ`. -/
theorem additiveStieltjesTransform_nat_eq_genStieltjesTransform (μ : Measure ℝ) (n : ℕ)
    {z : ℂ} (hz : z ≠ 0) :
    additiveStieltjesTransform μ (n : ℝ) z =
      (1 / z ^ ((n : ℝ) : ℂ)) * genStieltjesTransform (n : ℝ) μ (1 / z) := by
  rw [additiveStieltjesTransform_def, genStieltjesTransform_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  simp_rw [Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast]
  rw [one_div, ← mul_inv, ← mul_pow, mul_sub, mul_one_div_cancel hz]

/-! ### Power-Series Expansion and Compact Moment Determinacy -/

private lemma gamma_add_nat_div_gamma {d : ℝ} (hd : 0 < d) (m : ℕ) :
    Real.Gamma (d + m) / Real.Gamma d = (ascPochhammer ℝ m).eval d := by
  have hd_ne : Real.Gamma d ≠ 0 := (Real.Gamma_pos_of_pos hd).ne'
  induction m with
  | zero => simp [div_self hd_ne]
  | succ m ih =>
    have hdm_pos : 0 < d + (m : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hdm_pos.ne',
      ascPochhammer_succ_eval, mul_div_assoc, ih, mul_comm]

private lemma neg_one_pow_mul_ringChoose_neg_real {d : ℝ} (hd : 0 < d) (m : ℕ) :
    (-1 : ℝ) ^ m * Ring.choose (-d) m =
      Real.Gamma (d + m) / (Real.Gamma d * (m.factorial : ℝ)) := by
  rw [div_mul_eq_div_div, gamma_add_nat_div_gamma hd]
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev : (-1 : ℝ) ^ m * Ring.choose (-d) m * (m ! : ℝ) =
        (ascPochhammer ℝ m).eval d :=
      (eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)).mp ih
    have hchoose : ((m + 1 : ℕ) : ℝ) * Ring.choose (-d) (m + 1) =
        Ring.choose (-d) m * (-d - m) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-d) (Nat.le_add_right m 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ m * (m ! : ℝ) * (-hchoose) + (d + (m : ℝ)) * hprev

/-- Complex binomial power-series expansion of `(1 - w) ^ (-(d : ℂ))` on the open unit disk
`‖w‖ < 1` with Gamma-ratio coefficients for `0 < d`. -/
theorem hasSum_one_sub_cpow_neg {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun m : ℕ ↦
      ((Real.Gamma (d + m) / (Real.Gamma d * (m.factorial : ℝ)) : ℝ) : ℂ) * w ^ m)
      ((1 - w) ^ (-(d : ℂ))) := by
  have hw_ball : -w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hw
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -(d : ℂ))).hasSum hw_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun m ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have hchoose_cast : Ring.choose (-(d : ℂ)) m = ((Ring.choose (-d) m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_choose]
  rw [hchoose_cast, neg_eq_neg_one_mul w, mul_pow, ← mul_assoc,
    show Ring.choose (-d) m * (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m * Ring.choose (-d) m : ℝ) : ℂ) by
      push_cast; ring,
    neg_one_pow_mul_ringChoose_neg_real hd]

/-- Real binomial power-series expansion of `(1 - r) ^ (-d)` on the open interval `(-1, 1)`
with Gamma-ratio coefficients for `0 < d`. -/
theorem hasSum_one_sub_rpow_neg_gamma {d : ℝ} (hd : 0 < d) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun m : ℕ ↦
      (Real.Gamma (d + m) / (Real.Gamma d * (m.factorial : ℝ))) * r ^ m)
      ((1 - r) ^ (-d)) := by
  have hr_ball : -r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hr
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -d)).hasSum hr_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun m ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul r, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-d) m),
    neg_one_pow_mul_ringChoose_neg_real hd]

private lemma gamma_coeff_pos {d : ℝ} (hd : 0 < d) (m : ℕ) :
    0 < Real.Gamma (d + m) / (Real.Gamma d * (m.factorial : ℝ)) :=
  div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.Gamma_pos_of_pos hd) (Nat.cast_pos.mpr m.factorial_pos))

/-- Moment power-series expansion of `additiveStieltjesTransform μ d z` on the disk
`‖z‖ < 1 / a` for a finite measure `μ` supported on `[-a, a]` and `0 < d`. -/
theorem hasSum_additiveStieltjesTransform {μ : Measure ℝ} [IsFiniteMeasure μ] {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hμ : μ (Set.Icc (-a) a)ᶜ = 0) {z : ℂ} (hz : ‖z‖ < 1 / a) :
    HasSum (fun m : ℕ ↦
      ((Real.Gamma (d + m) / (Real.Gamma d * (m.factorial : ℝ)) : ℝ) : ℂ) * z ^ m *
        ((∫ x : ℝ, x ^ m ∂μ : ℝ) : ℂ))
      (additiveStieltjesTransform μ d z) := by
  let c : ℕ → ℝ := fun m ↦ Real.Gamma (d + m) / (Real.Gamma d * (m.factorial : ℝ))
  let r : ℝ := ‖z‖ * a
  have hr_nonneg : 0 ≤ r := mul_nonneg (norm_nonneg z) ha.le
  have hr_lt : |r| < 1 := by
    rw [abs_of_nonneg hr_nonneg]
    calc ‖z‖ * a < (1 / a) * a := mul_lt_mul_of_pos_right hz ha
      _ = 1 := one_div_mul_cancel ha.ne'
  have hsum_bound : Summable (fun m : ℕ ↦ c m * r ^ m) :=
    (hasSum_one_sub_rpow_neg_gamma hd hr_lt).summable
  let F : ℕ → ℝ → ℂ := fun m x ↦ (c m : ℂ) * z ^ m * ((x ^ m : ℝ) : ℂ)
  have hmain : HasSum (fun m : ℕ ↦ ∫ x : ℝ, F m x ∂μ)
      (∫ x : ℝ, (1 - z * (x : ℂ)) ^ (-(d : ℂ)) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun m _ ↦ c m * r ^ m)
      (fun m ↦ by dsimp only [F]; fun_prop) (fun m ↦ ?_)
      (ae_of_all _ fun _ ↦ hsum_bound) (integrable_const _) ?_
    · filter_upwards [mem_ae_iff.mpr hμ] with x hx
      have hc_pos : 0 ≤ c m := (gamma_coeff_pos hd m).le
      have hx_abs : |x| ≤ a := abs_le.mpr hx
      dsimp only [F]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow,
        Real.norm_of_nonneg hc_pos, Real.norm_eq_abs, abs_pow, mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hx_abs (norm_nonneg z)) m) hc_pos
    · filter_upwards [mem_ae_iff.mpr hμ] with x hx
      refine (hasSum_one_sub_cpow_neg hd (norm_mul_ofReal_lt_one ha hz hx)).congr_fun fun m ↦ ?_
      dsimp only [F, c]; push_cast; ring
  rw [additiveStieltjesTransform_def]
  refine hmain.congr_fun fun m ↦ ?_
  dsimp only [F, c]; rw [mul_assoc, integral_const_mul, integral_complex_ofReal, ← mul_assoc]

/-- Moment power-series expansion of `realAdditiveStieltjesTransform μ d z` on the interval
`(-1 / a, 1 / a)` for a finite measure `μ` supported on `[-a, a]` and `0 < d`. -/
theorem hasSum_realAdditiveStieltjesTransform {μ : Measure ℝ} [IsFiniteMeasure μ] {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hμ : μ (Set.Icc (-a) a)ᶜ = 0) {z : ℝ} (hz : |z| < 1 / a) :
    HasSum (fun m : ℕ ↦
      (Real.Gamma (d + m) / (Real.Gamma d * (m.factorial : ℝ))) * z ^ m * ∫ x : ℝ, x ^ m ∂μ)
      (realAdditiveStieltjesTransform μ d z) := by
  have hc := hasSum_additiveStieltjesTransform ha hd hμ
    (by simpa [Real.norm_eq_abs] using hz : ‖(z : ℂ)‖ < 1 / a)
  rw [additiveStieltjesTransform_ofReal ha hμ d hz] at hc
  have h := hc.map Complex.reCLM Complex.reCLM.continuous
  rw [Complex.reCLM_apply, Complex.ofReal_re] at h
  refine h.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, Complex.reCLM_apply]; norm_cast

private lemma norm_integral_pow_le_of_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ}
    (hμ : μ (Set.Icc (-a) a)ᶜ = 0) (m : ℕ) :
    |∫ x : ℝ, x ^ m ∂μ| ≤ μ.real Set.univ * a ^ m := by
  rw [← Real.norm_eq_abs, mul_comm]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [mem_ae_iff.mpr hμ] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) m

private lemma hasFPowerSeriesAt_realAdditiveStieltjesTransform {μ : Measure ℝ}
    [IsFiniteMeasure μ] {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hμ : μ (Set.Icc (-a) a)ᶜ = 0) :
    HasFPowerSeriesAt (realAdditiveStieltjesTransform μ d)
      (FormalMultilinearSeries.ofScalars ℝ fun m : ℕ ↦
        (Real.Gamma (d + m) / (Real.Gamma d * (m.factorial : ℝ))) * ∫ x : ℝ, x ^ m ∂μ) 0 := by
  let b : ℕ → ℝ := fun m ↦ Real.Gamma (d + m) / (Real.Gamma d * (m.factorial : ℝ))
  let c : ℕ → ℝ := fun m ↦ b m * ∫ x : ℝ, x ^ m ∂μ
  let r0 : ℝ≥0 := Real.toNNReal (1 / (2 * a))
  have hr0_pos : (0 : ℝ) < 1 / (2 * a) := by positivity
  have hr0_coe : (r0 : ℝ) = 1 / (2 * a) := Real.coe_toNNReal _ hr0_pos.le
  refine ⟨(r0 : ℝ≥0∞), ⟨?_, ?_, ?_⟩⟩
  · apply FormalMultilinearSeries.le_radius_of_summable
    have hhalf : Summable (fun m : ℕ ↦ μ.real Set.univ * (b m * (1 / 2 : ℝ) ^ m)) :=
      (hasSum_one_sub_rpow_neg_gamma hd (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.mul_left _
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hhalf
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul,
      abs_of_pos (gamma_coeff_pos hd m), hr0_coe]
    calc b m * |∫ x : ℝ, x ^ m ∂μ| * (1 / (2 * a)) ^ m
        ≤ b m * (μ.real Set.univ * a ^ m) * (1 / (2 * a)) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_integral_pow_le_of_Icc hμ m)
              (gamma_coeff_pos hd m).le) (by positivity)
      _ = μ.real Set.univ * (b m * (a * (1 / (2 * a))) ^ m) := by
          rw [mul_pow]; ring
      _ = μ.real Set.univ * (b m * (1 / 2 : ℝ) ^ m) := by
          have ha_cancel : a * (1 / (2 * a)) = 1 / 2 := by field_simp [ha.ne']
          rw [ha_cancel]
  · exact ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr hr0_pos)
  · intro y hy
    have hy_lt_half : |y| < 1 / (2 * a) := by
      rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff hr0_pos).mp hy
    have hy_lt : |y| < 1 / a := hy_lt_half.trans (by
      rw [one_div_lt_one_div (by positivity) ha]; linarith)
    rw [zero_add]
    refine (hasSum_realAdditiveStieltjesTransform ha hd hμ hy_lt).congr_fun fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring

/-- Two finite measures supported on a subset `S ⊆ [-a, a]` (`0 < a`) whose real additive
Stieltjes transforms of order `0 < d` agree on `(-1 / a, 1 / a)` are equal. -/
theorem eq_of_realAdditiveStieltjesTransform_eq {H₁ H₂ : Measure ℝ} [IsFiniteMeasure H₁]
    [IsFiniteMeasure H₂] {a d : ℝ} {S : Set ℝ} (ha : 0 < a) (hd : 0 < d)
    (hS : S ⊆ Set.Icc (-a) a) (hH₁ : H₁ Sᶜ = 0) (hH₂ : H₂ Sᶜ = 0)
    (heq : ∀ z : ℝ, |z| < 1 / a →
      realAdditiveStieltjesTransform H₁ d z = realAdditiveStieltjesTransform H₂ d z) :
    H₁ = H₂ := by
  have hIcc₁ : H₁ (Set.Icc (-a) a)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hS) hH₁
  have hIcc₂ : H₂ (Set.Icc (-a) a)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hS) hH₂
  have hp₁ := hasFPowerSeriesAt_realAdditiveStieltjesTransform ha hd hIcc₁
  have hp₂ := hasFPowerSeriesAt_realAdditiveStieltjesTransform ha hd hIcc₂
  have hev : realAdditiveStieltjesTransform H₁ d =ᶠ[𝓝 (0 : ℝ)]
      realAdditiveStieltjesTransform H₂ d := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (one_div_pos.mpr ha)] with z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
    exact heq z hz
  have hcoeff := FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (hp₁.eq_formalMultilinearSeries_of_eventually hp₂ hev)
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc hIcc₁ hIcc₂
    fun m ↦ ?_
  have hm := congrFun hcoeff m
  exact mul_left_cancel₀ (gamma_coeff_pos hd m).ne' hm

/-- Two finite measures supported on a subset `S ⊆ [-a, a]` (`0 < a`) whose complex additive
Stieltjes transforms of order `0 < d` agree on the open disk `‖z‖ < 1 / a` are equal. -/
theorem eq_of_additiveStieltjesTransform_eq {H₁ H₂ : Measure ℝ} [IsFiniteMeasure H₁]
    [IsFiniteMeasure H₂] {a d : ℝ} {S : Set ℝ} (ha : 0 < a) (hd : 0 < d)
    (hS : S ⊆ Set.Icc (-a) a) (hH₁ : H₁ Sᶜ = 0) (hH₂ : H₂ Sᶜ = 0)
    (heq : ∀ z : ℂ, ‖z‖ < 1 / a →
      additiveStieltjesTransform H₁ d z = additiveStieltjesTransform H₂ d z) :
    H₁ = H₂ := by
  have hIcc₁ : H₁ (Set.Icc (-a) a)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hS) hH₁
  have hIcc₂ : H₂ (Set.Icc (-a) a)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hS) hH₂
  refine eq_of_realAdditiveStieltjesTransform_eq ha hd hS hH₁ hH₂ fun z hz ↦ ?_
  have hzc : additiveStieltjesTransform H₁ d (z : ℂ) =
      additiveStieltjesTransform H₂ d (z : ℂ) :=
    heq (z : ℂ) (by simpa [Real.norm_eq_abs] using hz)
  rw [additiveStieltjesTransform_ofReal ha hIcc₁ d hz,
    additiveStieltjesTransform_ofReal ha hIcc₂ d hz] at hzc
  exact Complex.ofReal_injective hzc

/-- Specialization of `eq_of_realAdditiveStieltjesTransform_eq` to `S = Set.Icc (-a) a`. -/
theorem eq_of_realAdditiveStieltjesTransform_eq_of_Icc {H₁ H₂ : Measure ℝ}
    [IsFiniteMeasure H₁] [IsFiniteMeasure H₂] {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hH₁ : H₁ (Set.Icc (-a) a)ᶜ = 0) (hH₂ : H₂ (Set.Icc (-a) a)ᶜ = 0)
    (heq : ∀ z : ℝ, |z| < 1 / a →
      realAdditiveStieltjesTransform H₁ d z = realAdditiveStieltjesTransform H₂ d z) :
    H₁ = H₂ :=
  eq_of_realAdditiveStieltjesTransform_eq ha hd Subset.rfl hH₁ hH₂ heq

/-- Specialization of `eq_of_additiveStieltjesTransform_eq` to `S = Set.Icc (-a) a`. -/
theorem eq_of_additiveStieltjesTransform_eq_of_Icc {H₁ H₂ : Measure ℝ}
    [IsFiniteMeasure H₁] [IsFiniteMeasure H₂] {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hH₁ : H₁ (Set.Icc (-a) a)ᶜ = 0) (hH₂ : H₂ (Set.Icc (-a) a)ᶜ = 0)
    (heq : ∀ z : ℂ, ‖z‖ < 1 / a →
      additiveStieltjesTransform H₁ d z = additiveStieltjesTransform H₂ d z) :
    H₁ = H₂ :=
  eq_of_additiveStieltjesTransform_eq ha hd Subset.rfl hH₁ hH₂ heq

/-- Sharpness of the hypothesis `0 < d`: at `d = 0`, `Measure.dirac 0` and `Measure.dirac 1`
are distinct probability measures supported in `[-1, 1]` whose additive Stieltjes transforms
agree at every `z : ℂ`. -/
theorem exists_ne_and_additiveStieltjesTransform_zero_eq :
    ∃ H₁ H₂ : Measure ℝ, IsProbabilityMeasure H₁ ∧ IsProbabilityMeasure H₂ ∧
      H₁ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧ H₂ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧ H₁ ≠ H₂ ∧
      ∀ z : ℂ, additiveStieltjesTransform H₁ 0 z = additiveStieltjesTransform H₂ 0 z := by
  refine ⟨Measure.dirac (0 : ℝ), Measure.dirac (1 : ℝ), inferInstance, inferInstance, ?_, ?_, ?_,
    fun z ↦ by simp⟩
  · rw [Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
      Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ (Set.Icc (-1 : ℝ) 1)ᶜ)]
  · rw [Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ (Set.Icc (-1 : ℝ) 1)ᶜ)]
  · intro heq; have h0 := congrArg (fun μ : Measure ℝ ↦ μ {(0 : ℝ)}) heq; simp at h0

/-! ### Dirichlet-Weighted Average Law and Transform Factorization -/

/-- Law of the randomly weighted average `∑ i : Fin k, V i * X i`, where `V` has law
`TauCeti.Probability.dirichletMeasure r` and `(X₁, …, Xₖ)` is independent of `V` with product
law `Measure.pi F`. -/
@[expose] noncomputable def dirichletWeightedLaw {k : ℕ} (r : Fin k → ℝ) (F : Fin k → Measure ℝ) :
    Measure ℝ :=
  ((TauCeti.Probability.dirichletMeasure r).prod (Measure.pi F)).map
    (fun vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦ ∑ i : Fin k, vx.1 i * vx.2 i)

/-- Unfolding formula for `dirichletWeightedLaw`. -/
theorem dirichletWeightedLaw_def {k : ℕ} (r : Fin k → ℝ) (F : Fin k → Measure ℝ) :
    dirichletWeightedLaw r F =
      ((TauCeti.Probability.dirichletMeasure r).prod (Measure.pi F)).map
        (fun vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦ ∑ i : Fin k, vx.1 i * vx.2 i) := rfl

private lemma continuous_dirichletWeightedSum (k : ℕ) :
    Continuous (fun vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦
      ∑ i : Fin k, vx.1 i * vx.2 i) := by
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have h1 : Continuous (fun vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦ vx.1 i) :=
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin k) ℝ).continuous).comp continuous_fst
  have h2 : Continuous (fun vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦ vx.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact h1.mul h2

/-- For `1 ≤ k`, positive Dirichlet parameters `r`, and probability measures `F i`,
`dirichletWeightedLaw r F` is a probability measure. -/
theorem isProbabilityMeasure_dirichletWeightedLaw {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] :
    IsProbabilityMeasure (dirichletWeightedLaw r F) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hr
  rw [dirichletWeightedLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_dirichletWeightedSum k).measurable.aemeasurable).mpr inferInstance

/-- Support preservation on `[a, b]`: if every coordinate law `F i` puts zero mass outside
`Set.Icc a b` (`a ≤ b`), then `dirichletWeightedLaw r F` also puts zero mass outside
`Set.Icc a b`. -/
theorem dirichletWeightedLaw_compl_Icc_eq_zero {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] {a b : ℝ}
    (hab : a ≤ b) (hF : ∀ i, F i (Set.Icc a b)ᶜ = 0) :
    dirichletWeightedLaw r F (Set.Icc a b)ᶜ = 0 := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hr
  let ν := TauCeti.Probability.dirichletMeasure r
  let π := Measure.pi F
  have hae_v : ∀ᵐ v ∂ν, (∀ i, 0 < v i) ∧ ∑ i, v i = 1 :=
    TauCeti.Probability.ae_pos_dirichletMeasure.and
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure
  have hae_x : ∀ᵐ x ∂π, ∀ i : Fin k, x i ∈ Set.Icc a b := by
    rw [eventually_all]
    intro i
    exact (MeasureTheory.measurePreserving_eval F i).quasiMeasurePreserving.ae
      (mem_ae_iff.mpr (hF i))
  have hae_prod : ∀ᵐ vx ∂(ν.prod π),
      ((∀ i, 0 < vx.1 i) ∧ ∑ i, vx.1 i = 1) ∧ ∀ i : Fin k, vx.2 i ∈ Set.Icc a b :=
    (Measure.quasiMeasurePreserving_fst.ae hae_v).and
      (Measure.quasiMeasurePreserving_snd.ae hae_x)
  suffices ∀ᵐ y ∂dirichletWeightedLaw r F, y ∈ Set.Icc a b by
    exact mem_ae_iff.mp this
  rw [dirichletWeightedLaw_def,
    ae_map_iff (p := (· ∈ Set.Icc a b))
      (continuous_dirichletWeightedSum k).measurable.aemeasurable isClosed_Icc.measurableSet]
  filter_upwards [hae_prod] with vx ⟨⟨hv_pos, hv_sum⟩, hx_mem⟩
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hx_eq : ∀ i, vx.2 i = a := fun i ↦ Set.mem_Icc.mp (hx_mem i) |>.1.antisymm
      (Set.mem_Icc.mp (hx_mem i) |>.2) |> Eq.symm
    simp [hx_eq, ← Finset.sum_mul, hv_sum]
  · have hba : 0 < b - a := sub_pos.mpr hab_lt
    have hlow : 0 ≤ ∑ i : Fin k, vx.1 i * ((vx.2 i - a) / (b - a)) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv_pos i).le
        (div_nonneg (sub_nonneg.mpr (hx_mem i).1) hba.le)
    have hhigh : ∑ i : Fin k, vx.1 i * ((vx.2 i - a) / (b - a)) ≤ 1 := by
      calc ∑ i : Fin k, vx.1 i * ((vx.2 i - a) / (b - a))
          ≤ ∑ i : Fin k, vx.1 i * 1 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              ((div_le_one hba).mpr (sub_le_sub_right (hx_mem i).2 a)) (hv_pos i).le
        _ = 1 := by simpa using hv_sum
    have hident : ∑ i : Fin k, vx.1 i * vx.2 i =
        a + (b - a) * ∑ i : Fin k, vx.1 i * ((vx.2 i - a) / (b - a)) := by
      calc ∑ i : Fin k, vx.1 i * vx.2 i
          = ∑ i : Fin k, (vx.1 i * a + (b - a) * (vx.1 i * ((vx.2 i - a) / (b - a)))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hba.ne']
            ring
        _ = (∑ i : Fin k, vx.1 i) * a +
              (b - a) * ∑ i : Fin k, vx.1 i * ((vx.2 i - a) / (b - a)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = a + (b - a) * ∑ i : Fin k, vx.1 i * ((vx.2 i - a) / (b - a)) := by
            rw [hv_sum, one_mul]
    rw [hident]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma integrable_pow_of_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ}
    (hμ : μ (Set.Icc (-a) a)ᶜ = 0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) μ := by
  refine (integrable_const (a ^ n)).mono' (continuous_pow n).aestronglyMeasurable ?_
  filter_upwards [mem_ae_iff.mpr hμ] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) n

private lemma integral_pow_dirichletWeightedLaw {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] {a : ℝ}
    (hF : ∀ i, F i (Set.Icc (-a) a)ᶜ = 0) (m : ℕ) :
    (Real.Gamma ((∑ i : Fin k, r i) + m) /
        (Real.Gamma (∑ i : Fin k, r i) * (m.factorial : ℝ))) *
        ∫ y : ℝ, y ^ m ∂(dirichletWeightedLaw r F) =
      ∑ α ∈ Finset.piAntidiag Finset.univ m,
        ∏ i : Fin k,
          (Real.Gamma (r i + α i) / (Real.Gamma (r i) * ((α i).factorial : ℝ))) *
            ∫ t : ℝ, t ^ α i ∂(F i) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hr
  let ν := TauCeti.Probability.dirichletMeasure r
  let π := Measure.pi F
  let R : ℝ := ∑ i : Fin k, r i
  have hR_pos : 0 < R := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have hm_map : ∫ y : ℝ, y ^ m ∂(dirichletWeightedLaw r F) =
      ∫ vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ),
        (∑ i : Fin k, vx.1 i * vx.2 i) ^ m ∂(ν.prod π) := by
    rw [dirichletWeightedLaw_def,
      integral_map (continuous_dirichletWeightedSum k).measurable.aemeasurable
        (continuous_pow m).aestronglyMeasurable]
  have hpow_expand : (fun vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦
      (∑ i : Fin k, vx.1 i * vx.2 i) ^ m) =
      fun vx ↦ ∑ α ∈ Finset.piAntidiag Finset.univ m,
        (Nat.multinomial Finset.univ α : ℝ) *
          ((∏ i : Fin k, vx.1 i ^ α i) * (∏ i : Fin k, vx.2 i ^ α i)) := by
    ext vx; rw [Finset.sum_pow_eq_sum_piAntidiag]
    exact Finset.sum_congr rfl fun α _ ↦ by simp_rw [mul_pow, Finset.prod_mul_distrib]
  have hint_term : ∀ α ∈ Finset.piAntidiag Finset.univ m,
      Integrable (fun vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦
        (Nat.multinomial Finset.univ α : ℝ) *
          ((∏ i : Fin k, vx.1 i ^ α i) * (∏ i : Fin k, vx.2 i ^ α i))) (ν.prod π) := fun α _ ↦
    ((TauCeti.Probability.integrable_prod_pow_dirichletMeasure r α).mul_prod
      (Integrable.fintype_prod fun i ↦ integrable_pow_of_Icc (hF i) (α i))).const_mul _
  rw [hm_map, hpow_expand, integral_finsetSum _ hint_term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_sum : ∑ i : Fin k, α i = m := (Finset.mem_piAntidiag.mp hα).1
  have hα_sum_real : ∑ i : Fin k, (α i : ℝ) = (m : ℝ) := by exact_mod_cast hα_sum
  have hmulti : (∏ i : Fin k, ((α i).factorial : ℝ)) * (Nat.multinomial Finset.univ α : ℝ) =
      (m.factorial : ℝ) := by exact_mod_cast (hα_sum ▸ Nat.multinomial_spec Finset.univ α)
  rw [integral_const_mul,
    integral_prod_mul (fun v : EuclideanSpace ℝ (Fin k) ↦ ∏ i : Fin k, v i ^ α i)
      (fun x : Fin k → ℝ ↦ ∏ i : Fin k, x i ^ α i),
    TauCeti.Probability.integral_prod_pow_dirichletMeasure hr α,
    MeasureTheory.integral_fintype_prod_eq_prod (fun i (t : ℝ) ↦ t ^ α i), hα_sum_real]
  have hΓR : Real.Gamma R ≠ 0 := (Real.Gamma_pos_of_pos hR_pos).ne'
  have hΓRm : Real.Gamma (R + m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hmulti_ne : (Nat.multinomial Finset.univ α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ α).ne'
  have hprod_fac : (∏ i : Fin k, ((α i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (α i).factorial_ne_zero
  have hprod_Γ : (∏ i : Fin k, Real.Gamma (r i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (hr i)).ne'
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_div_distrib,
    Finset.prod_mul_distrib]
  change (Real.Gamma (R + m) / (Real.Gamma R * (m.factorial : ℝ))) *
      ((Nat.multinomial Finset.univ α : ℝ) *
        ((Real.Gamma R / Real.Gamma (R + m) *
          ((∏ x : Fin k, Real.Gamma (r x + α x)) / ∏ x : Fin k, Real.Gamma (r x))) *
          ∏ i : Fin k, ∫ t : ℝ, t ^ α i ∂F i)) =
    ((∏ x : Fin k, Real.Gamma (r x + α x)) /
      ((∏ x : Fin k, Real.Gamma (r x)) * ∏ x : Fin k, ((α x).factorial : ℝ))) *
      ∏ x : Fin k, ∫ t : ℝ, t ^ α x ∂F x
  rw [← hmulti]; field_simp [hΓR, hΓRm, hmulti_ne, hprod_fac, hprod_Γ]

private lemma summable_and_hasSum_piAntidiag {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ → ℂ) (S : ι → ℂ) (hg_sum : ∀ i ∈ s, HasSum (g i) (S i))
    (hg_norm : ∀ i ∈ s, Summable (fun n : ℕ ↦ ‖g i n‖)) :
    Summable (fun m : ℕ ↦ ‖∑ α ∈ Finset.piAntidiag s m, ∏ i ∈ s, g i (α i)‖) ∧
      HasSum (fun m : ℕ ↦ ∑ α ∈ Finset.piAntidiag s m, ∏ i ∈ s, g i (α i)) (∏ i ∈ s, S i) := by
  induction s using Finset.cons_induction with
  | empty =>
    have hfun : (fun m : ℕ ↦ ∑ α ∈ Finset.piAntidiag (∅ : Finset ι) m,
        ∏ i ∈ (∅ : Finset ι), g i (α i)) = Pi.single 0 (1 : ℂ) := by
      ext (_ | m)
      · simp
      · simp [Finset.piAntidiag_empty_of_ne_zero (Nat.succ_ne_zero m)]
    rw [hfun, Finset.prod_empty]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_, hasSum_pi_single 0 1⟩
    rw [Finset.mem_singleton] at hm; simp [hm]
  | cons a s has ih =>
    obtain ⟨hs_norm, hs_sum⟩ := ih (fun i hi ↦ hg_sum i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hg_norm i (Finset.mem_cons_of_mem hi))
    have ha_sum : HasSum (g a) (S a) := hg_sum a (Finset.mem_cons_self a s)
    have ha_norm : Summable (fun n : ℕ ↦ ‖g a n‖) := hg_norm a (Finset.mem_cons_self a s)
    let Gs : ℕ → ℂ := fun m ↦ ∑ α ∈ Finset.piAntidiag s m, ∏ i ∈ s, g i (α i)
    have hstep : ∀ m : ℕ, (∑ α ∈ Finset.piAntidiag (s.cons a has) m,
        ∏ i ∈ s.cons a has, g i (α i)) =
        ∑ p ∈ Finset.antidiagonal m, g a p.1 * Gs p.2 := fun m ↦ by
      rw [Finset.piAntidiag_cons has m, Finset.sum_disjiUnion]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      have hfa : f a = 0 := by by_contra hne; exact has ((Finset.mem_piAntidiag.1 hf).2 a hne)
      rw [Finset.prod_cons]
      simp only [addRightEmbedding_apply, Pi.add_apply, ↓reduceIte, hfa, zero_add]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ by simp [ne_of_mem_of_not_mem hj has]
    simp_rw [hstep]
    have hnorm' : Summable (fun m : ℕ ↦ ‖∑ p ∈ Finset.antidiagonal m, g a p.1 * Gs p.2‖) :=
      summable_norm_sum_mul_antidiagonal_of_summable_norm ha_norm hs_norm
    refine ⟨hnorm', ?_⟩
    rw [Finset.prod_cons, ← ha_sum.tsum_eq, ← hs_sum.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hs_norm]
    exact hnorm'.of_norm.hasSum

/-- Multiplicative factorization of the complex additive Stieltjes transform of
`dirichletWeightedLaw r F` on `‖z‖ < 1 / a` when `1 ≤ k`, `0 < r i`, and every coordinate law
`F i` is supported on `[-a, a]`. -/
theorem additiveStieltjesTransform_dirichletWeightedLaw {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] {a : ℝ}
    (ha : 0 < a) (hF : ∀ i, F i (Set.Icc (-a) a)ᶜ = 0) {z : ℂ} (hz : ‖z‖ < 1 / a) :
    additiveStieltjesTransform (dirichletWeightedLaw r F) (∑ i : Fin k, r i) z =
      ∏ i : Fin k, additiveStieltjesTransform (F i) (r i) z := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have : IsProbabilityMeasure (dirichletWeightedLaw r F) :=
    isProbabilityMeasure_dirichletWeightedLaw hk hr
  have hR : 0 < ∑ i : Fin k, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have hsupp : dirichletWeightedLaw r F (Set.Icc (-a) a)ᶜ = 0 :=
    dirichletWeightedLaw_compl_Icc_eq_zero hk hr (by linarith) hF
  let g : Fin k → ℕ → ℂ := fun i n ↦
    ((Real.Gamma (r i + n) / (Real.Gamma (r i) * (n.factorial : ℝ)) : ℝ) : ℂ) * z ^ n *
      ((∫ t : ℝ, t ^ n ∂(F i) : ℝ) : ℂ)
  have hg_sum : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      HasSum (g i) (additiveStieltjesTransform (F i) (r i) z) :=
    fun i _ ↦ hasSum_additiveStieltjesTransform ha (hr i) (hF i) hz
  have hg_norm : ∀ i ∈ (Finset.univ : Finset (Fin k)), Summable (fun n : ℕ ↦ ‖g i n‖) := by
    intro i _
    have hza : |‖z‖ * a| < 1 := by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg z) ha.le)]
      calc ‖z‖ * a < (1 / a) * a := mul_lt_mul_of_pos_right hz ha
        _ = 1 := one_div_mul_cancel ha.ne'
    have hdom := (hasSum_one_sub_rpow_neg_gamma (hr i) hza).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
    dsimp only [g]
    have hc_pos : 0 ≤ Real.Gamma (r i + n) / (Real.Gamma (r i) * (n.factorial : ℝ)) :=
      (gamma_coeff_pos (hr i) n).le
    have hint_le : |∫ t : ℝ, t ^ n ∂(F i)| ≤ a ^ n := by
      simpa using norm_integral_pow_le_of_Icc (hF i) n
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow,
      Real.norm_of_nonneg hc_pos, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hint_le (pow_nonneg (norm_nonneg z) n)).trans_eq
        (mul_pow ‖z‖ a n).symm) hc_pos
  have hprod := (summable_and_hasSum_piAntidiag Finset.univ g _ hg_sum hg_norm).2
  have hlhs := hasSum_additiveStieltjesTransform ha hR hsupp hz
  refine hlhs.unique (hprod.congr_fun fun m ↦ ?_)
  have hm := congrArg Complex.ofReal (integral_pow_dirichletWeightedLaw hk hr hF m)
  have hterm : (((Real.Gamma ((∑ i : Fin k, r i) + m) /
      (Real.Gamma (∑ i : Fin k, r i) * (m.factorial : ℝ)) : ℝ) : ℂ) * z ^ m *
      ((∫ y : ℝ, y ^ m ∂(dirichletWeightedLaw r F) : ℝ) : ℂ)) =
      z ^ m * (((Real.Gamma ((∑ i : Fin k, r i) + m) /
        (Real.Gamma (∑ i : Fin k, r i) * (m.factorial : ℝ)) *
          ∫ y : ℝ, y ^ m ∂(dirichletWeightedLaw r F) : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hterm, hm]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hz_pow : z ^ m = ∏ i : Fin k, z ^ α i := by
    rw [← (Finset.mem_piAntidiag.mp hα).1, Finset.prod_pow_eq_pow_sum]
  rw [hz_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [g]; push_cast; ring

/-- Multiplicative factorization of the real additive Stieltjes transform of
`dirichletWeightedLaw r F` on `(-1 / a, 1 / a)` when `1 ≤ k`, `0 < r i`, and every coordinate
law `F i` is supported on `[-a, a]`. -/
theorem realAdditiveStieltjesTransform_dirichletWeightedLaw {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] {a : ℝ}
    (ha : 0 < a) (hF : ∀ i, F i (Set.Icc (-a) a)ᶜ = 0) {z : ℝ} (hz : |z| < 1 / a) :
    realAdditiveStieltjesTransform (dirichletWeightedLaw r F) (∑ i : Fin k, r i) z =
      ∏ i : Fin k, realAdditiveStieltjesTransform (F i) (r i) z := by
  have h := additiveStieltjesTransform_dirichletWeightedLaw hk hr ha hF
    (by simpa [Real.norm_eq_abs] using hz : ‖(z : ℂ)‖ < 1 / a)
  rw [additiveStieltjesTransform_ofReal ha
      (dirichletWeightedLaw_compl_Icc_eq_zero hk hr (by linarith) hF) _ hz,
    show (∏ i : Fin k, additiveStieltjesTransform (F i) (r i) (z : ℂ)) =
      ((∏ i : Fin k, realAdditiveStieltjesTransform (F i) (r i) z : ℝ) : ℂ) by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦
        additiveStieltjesTransform_ofReal ha (hF i) (r i) hz] at h
  exact Complex.ofReal_injective h

private lemma genStieltjesTransform_nat_eq_mul_additiveStieltjesTransform (μ : Measure ℝ)
    (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    genStieltjesTransform (n : ℝ) μ z =
      (z ^ n)⁻¹ * additiveStieltjesTransform μ (n : ℝ) (1 / z) := by
  have h := additiveStieltjesTransform_nat_eq_genStieltjesTransform μ n (one_div_ne_zero hz)
  rw [one_div_one_div, Complex.ofReal_natCast, Complex.cpow_natCast, one_div_pow,
    one_div_one_div] at h
  rw [h, inv_mul_cancel_left₀ (pow_ne_zero n hz)]

/-- Multiplicative factorization of the generalized Stieltjes transform of
`dirichletWeightedLaw (fun i ↦ (r i : ℝ)) F` at natural-number orders `0 < r i` on the exterior
domain `a < ‖z‖`. -/
theorem genStieltjesTransform_dirichletWeightedLaw_nat {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] {a : ℝ}
    (ha : 0 < a) (hF : ∀ i, F i (Set.Icc (-a) a)ᶜ = 0) {z : ℂ} (hz : a < ‖z‖) :
    genStieltjesTransform (∑ i : Fin k, (r i : ℝ))
        (dirichletWeightedLaw (fun i ↦ (r i : ℝ)) F) z =
      ∏ i : Fin k, genStieltjesTransform (r i : ℝ) (F i) z := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (ha.trans hz).ne'
  have hinv_lt : ‖(1 / z : ℂ)‖ < 1 / a := by
    rw [one_div, norm_inv, ← one_div]; exact one_div_lt_one_div_of_lt ha hz
  have hsum_cast : (∑ i : Fin k, (r i : ℝ)) = ((∑ i : Fin k, r i : ℕ) : ℝ) :=
    (Nat.cast_sum Finset.univ r).symm
  rw [hsum_cast, genStieltjesTransform_nat_eq_mul_additiveStieltjesTransform _ _ hz_ne,
    ← hsum_cast, additiveStieltjesTransform_dirichletWeightedLaw hk
      (fun i ↦ Nat.cast_pos.mpr (hr i)) ha hF hinv_lt,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦
    (genStieltjesTransform_nat_eq_mul_additiveStieltjesTransform (F i) (r i) hz_ne).symm

private lemma genStieltjesTransform_dirichletWeightedLaw_of_im_pos_of_Icc {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {a : ℝ} (ha : 0 < a)
    (hF : ∀ i, F i (Set.Icc (-a) a)ᶜ = 0) {z : ℂ} (hz : 0 < z.im) :
    genStieltjesTransform (∑ i : Fin k, (r i : ℝ))
        (dirichletWeightedLaw (fun i ↦ (r i : ℝ)) F) z =
      ∏ i : Fin k, genStieltjesTransform (r i : ℝ) (F i) z := by
  have : IsProbabilityMeasure (dirichletWeightedLaw (fun i ↦ (r i : ℝ)) F) :=
    isProbabilityMeasure_dirichletWeightedLaw hk fun i ↦ Nat.cast_pos.mpr (hr i)
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hf : AnalyticOnNhd ℂ (genStieltjesTransform (∑ i : Fin k, (r i : ℝ))
      (dirichletWeightedLaw (fun i ↦ (r i : ℝ)) F)) U :=
    analyticOnNhd_genStieltjesTransform (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (r i))
  have hg : AnalyticOnNhd ℂ (fun w ↦ ∏ i : Fin k, genStieltjesTransform (r i : ℝ) (F i) w) U := by
    rw [show (fun w ↦ ∏ i : Fin k, genStieltjesTransform (r i : ℝ) (F i) w) =
      ∏ i : Fin k, genStieltjesTransform (r i : ℝ) (F i) by ext w; simp]
    exact Finset.prod_induction _ (fun g ↦ AnalyticOnNhd ℂ g U) (fun _ _ h₁ h₂ ↦ h₁.mul h₂)
      analyticOnNhd_const (fun i _ ↦ analyticOnNhd_genStieltjesTransform (Nat.cast_nonneg (r i)))
  let z₀ : ℂ := ((a + 1 : ℝ) : ℂ) * Complex.I
  have hz₀_im : z₀.im = a + 1 := by simp [z₀]
  have hz₀U : z₀ ∈ U := by change 0 < z₀.im; linarith
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hU hz₀U ?_ hz
  filter_upwards [Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
  have hdist : ‖w - z₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have him : |w.im - z₀.im| ≤ ‖w - z₀‖ := by simpa using Complex.abs_im_le_norm (w - z₀)
  have hw_im : a < w.im := by linarith [(abs_lt.mp (him.trans_lt hdist)).1, hz₀_im]
  exact genStieltjesTransform_dirichletWeightedLaw_nat hk hr ha hF
    (hw_im.trans_le ((le_abs_self w.im).trans (Complex.abs_im_le_norm w)))

private lemma dirichletWeightedLaw_map {k : ℕ} (r : Fin k → ℝ) (F : Fin k → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] {g : ℝ → ℝ} (hg : Measurable g) :
    dirichletWeightedLaw r (fun i ↦ (F i).map g) =
      ((TauCeti.Probability.dirichletMeasure r).prod (Measure.pi F)).map
        (fun vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦ ∑ i : Fin k, vx.1 i * g (vx.2 i)) := by
  have : ∀ i : Fin k, IsProbabilityMeasure ((F i).map g) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hg_pi : Measurable (fun (x : Fin k → ℝ) (i : Fin k) ↦ g (x i)) :=
    measurable_pi_iff.mpr fun i ↦ hg.comp (measurable_pi_apply i)
  rw [dirichletWeightedLaw_def, (Measure.pi_map_pi fun _ ↦ hg.aemeasurable).symm]
  conv_lhs => rw [← Measure.map_id (μ := TauCeti.Probability.dirichletMeasure r)]
  rw [Measure.map_prod_map _ _ measurable_id hg_pi,
    Measure.map_map (continuous_dirichletWeightedSum k).measurable (measurable_id.prodMap hg_pi)]
  rfl

private def clampBound (N : ℕ) (x : ℝ) : ℝ := max (-((N : ℝ) + 1)) (min ((N : ℝ) + 1) x)

private lemma continuous_clampBound (N : ℕ) : Continuous (clampBound N) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampBound_eq_self_of_ceil_le {x : ℝ} {N : ℕ} (hN : Nat.ceil |x| ≤ N) :
    clampBound N x = x := by
  rcases abs_le.mp (by linarith [(Nat.le_ceil |x|).trans (Nat.cast_le.mpr hN)] :
    |x| ≤ (N : ℝ) + 1) with ⟨hlow, hhigh⟩
  simp only [clampBound, min_eq_right hhigh, max_eq_right hlow]

private lemma tendsto_genStieltjesTransform_map_of_eventually_eq {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {g : ℕ → α → ℝ} {g₀ : α → ℝ} (hg : ∀ N, Measurable (g N)) (hg₀ : Measurable g₀)
    (hev : ∀ x, ∀ᶠ N in atTop, g N x = g₀ x) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun N : ℕ ↦ genStieltjesTransform c (P.map (g N)) z)
      atTop (𝓝 (genStieltjesTransform c (P.map g₀) z)) := by
  have hm : Measurable (fun y : ℝ ↦ (z - (y : ℂ)) ^ (-(c : ℂ))) := by fun_prop
  rw [genStieltjesTransform_def, integral_map hg₀.aemeasurable hm.aestronglyMeasurable]
  refine (tendsto_integral_of_dominated_convergence
    (F := fun N x ↦ (z - (g N x : ℂ)) ^ (-(c : ℂ))) (fun _ ↦ z.im ^ (-c))
    (fun N ↦ (hm.comp (hg N)).aestronglyMeasurable) (integrable_const _)
    (fun N ↦ ae_of_all _ fun x ↦ norm_cpow_neg_sub_le hc hz (g N x))
    (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
      ((hev x).mono fun N hN ↦ by dsimp only; rw [hN]))).congr fun N ↦ ?_
  rw [genStieltjesTransform_def, integral_map (hg N).aemeasurable hm.aestronglyMeasurable]

private lemma genStieltjesTransform_dirichletWeightedLaw_of_im_pos {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {z : ℂ} (hz : 0 < z.im) :
    genStieltjesTransform (∑ i : Fin k, (r i : ℝ))
        (dirichletWeightedLaw (fun i ↦ (r i : ℝ)) F) z =
      ∏ i : Fin k, genStieltjesTransform (r i : ℝ) (F i) z := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun i ↦ (r i : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun i ↦ Nat.cast_pos.mpr (hr i)
  let FN : ℕ → Fin k → Measure ℝ := fun N i ↦ (F i).map (clampBound N)
  have : ∀ (N : ℕ) (i : Fin k), IsProbabilityMeasure (FN N i) := fun N _ ↦
    (Measure.isProbabilityMeasure_map_iff (continuous_clampBound N).measurable.aemeasurable).mpr
      inferInstance
  have hstep : ∀ N : ℕ, genStieltjesTransform (∑ i : Fin k, (r i : ℝ))
      (dirichletWeightedLaw (fun i ↦ (r i : ℝ)) (FN N)) z =
        ∏ i : Fin k, genStieltjesTransform (r i : ℝ) (FN N i) z := fun N ↦ by
    refine genStieltjesTransform_dirichletWeightedLaw_of_im_pos_of_Icc hk hr
      (by positivity : 0 < (N : ℝ) + 1) (fun i ↦ ?_) hz
    have hemp : clampBound N ⁻¹' (Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1))ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx
        ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_left _ _)⟩
    rw [Measure.map_apply (continuous_clampBound N).measurable isClosed_Icc.measurableSet.compl,
      hemp, measure_empty]
  have hrhs : ∀ s : Finset (Fin k),
      Tendsto (fun N : ℕ ↦ ∏ i ∈ s, genStieltjesTransform (r i : ℝ) (FN N i) z)
        atTop (𝓝 (∏ i ∈ s, genStieltjesTransform (r i : ℝ) (F i) z)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      simp_rw [Finset.prod_cons]
      have hi := tendsto_genStieltjesTransform_map_of_eventually_eq (P := F i)
        (Nat.cast_nonneg (r i)) (fun N ↦ (continuous_clampBound N).measurable) measurable_id
        (fun x ↦ (eventually_ge_atTop (Nat.ceil |x|)).mono fun _ hN ↦
          clampBound_eq_self_of_ceil_le hN) hz
      rw [Measure.map_id] at hi; exact hi.mul ih
  have hlhs := tendsto_genStieltjesTransform_map_of_eventually_eq
    (P := (TauCeti.Probability.dirichletMeasure (fun i ↦ (r i : ℝ))).prod (Measure.pi F))
    (c := ∑ i : Fin k, (r i : ℝ))
    (g := fun N (vx : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ)) ↦
      ∑ i : Fin k, vx.1 i * clampBound N (vx.2 i))
    (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (r i))
    (fun N ↦ (continuous_dirichletWeightedSum k).measurable.comp (measurable_id.prodMap
      (measurable_pi_iff.mpr fun i ↦ (continuous_clampBound N).measurable.comp
        (measurable_pi_apply i))))
    (continuous_dirichletWeightedSum k).measurable
    (fun vx ↦ (eventually_ge_atTop (Finset.univ.sup fun i : Fin k ↦ Nat.ceil |vx.2 i|)).mono
      fun N hN ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [clampBound_eq_self_of_ceil_le ((Finset.le_sup (Finset.mem_univ i)).trans hN)]) hz
  have hlhs' := hlhs.congr fun N ↦ by
    rw [← dirichletWeightedLaw_map _ F (continuous_clampBound N).measurable]
  rw [← dirichletWeightedLaw_def] at hlhs'
  exact tendsto_nhds_unique hlhs' ((hrhs Finset.univ).congr fun N ↦ (hstep N).symm)

private lemma genStieltjesTransform_nat_star (m : ℕ) (μ : Measure ℝ) (z : ℂ) :
    genStieltjesTransform (m : ℝ) μ (star z) = star (genStieltjesTransform (m : ℝ) μ z) := by
  rw [genStieltjesTransform_def, genStieltjesTransform_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; simp_rw [Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast]
  rw [map_inv₀, map_pow, map_sub, Complex.conj_ofReal]

/-- Multiplicative factorization of the generalized Stieltjes transform of
`dirichletWeightedLaw (fun i ↦ (r i : ℝ)) F` at positive natural-number orders `0 < r i` for
arbitrary coordinate probability measures `F i` and every non-real `z : ℂ` (`z.im ≠ 0`). -/
theorem genStieltjesTransform_dirichletWeightedLaw_of_im_ne_zero {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {z : ℂ} (hz : z.im ≠ 0) :
    genStieltjesTransform (∑ i : Fin k, (r i : ℝ))
        (dirichletWeightedLaw (fun i ↦ (r i : ℝ)) F) z =
      ∏ i : Fin k, genStieltjesTransform (r i : ℝ) (F i) z := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hstar := genStieltjesTransform_dirichletWeightedLaw_of_im_pos hk hr (F := F)
      (z := star z) (by rw [Complex.star_def, Complex.conj_im]; linarith)
    have hsum : (∑ i : Fin k, (r i : ℝ)) = ((∑ i : Fin k, r i : ℕ) : ℝ) :=
      (Nat.cast_sum Finset.univ r).symm
    rw [hsum, genStieltjesTransform_nat_star, ← hsum, show
      (∏ i : Fin k, genStieltjesTransform (r i : ℝ) (F i) (star z)) =
        star (∏ i : Fin k, genStieltjesTransform (r i : ℝ) (F i) z) by
      rw [star_prod]; exact Finset.prod_congr rfl fun i _ ↦
        genStieltjesTransform_nat_star (r i) (F i) z] at hstar
    exact star_injective hstar
  · exact genStieltjesTransform_dirichletWeightedLaw_of_im_pos hk hr hpos

private lemma genStieltjesTransform_map_sub_const (d : ℝ) (μ : Measure ℝ) (c : ℝ) (w : ℂ) :
    genStieltjesTransform d (μ.map (· - c)) (w - (c : ℂ)) = genStieltjesTransform d μ w := by
  have hm : Measurable (fun y : ℝ ↦ ((w - (c : ℂ)) - (y : ℂ)) ^ (-(d : ℂ))) := by fun_prop
  rw [genStieltjesTransform_def, genStieltjesTransform_def,
    integral_map (measurable_sub_const c).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [show (w - (c : ℂ)) - ((x - c : ℝ) : ℂ) = w - (x : ℂ) by push_cast; ring]

private lemma dirichletWeightedLaw_map_sub_const {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i) (F : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)] (c : ℝ) :
    dirichletWeightedLaw r (fun i ↦ (F i).map (· - c)) =
      (dirichletWeightedLaw r F).map (· - c) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hr
  rw [dirichletWeightedLaw_map r F (measurable_sub_const c), dirichletWeightedLaw_def,
    Measure.map_map (measurable_sub_const c) (continuous_dirichletWeightedSum k).measurable]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure] with vx hv_sum
  dsimp only [Function.comp_apply]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv_sum, one_mul]

/-- Multiplicative factorization of the generalized Stieltjes transform of
`dirichletWeightedLaw (fun i ↦ (r i : ℝ)) F` at positive natural-number orders `0 < r i` on the
full complement `z ∉ Complex.ofReal '' Set.Icc a b` when every coordinate law `F i` is supported
on `Set.Icc a b` (`a ≤ b`). -/
theorem genStieltjesTransform_dirichletWeightedLaw_of_Icc {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ i, F i (Set.Icc a b)ᶜ = 0) {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc a b) :
    genStieltjesTransform (∑ i : Fin k, (r i : ℝ))
        (dirichletWeightedLaw (fun i ↦ (r i : ℝ)) F) z =
      ∏ i : Fin k, genStieltjesTransform (r i : ℝ) (F i) z := by
  rcases ne_or_eq z.im 0 with hzim | hzim
  · exact genStieltjesTransform_dirichletWeightedLaw_of_im_ne_zero hk hr hzim
  · have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    have hz_out : z.re < a ∨ b < z.re := by
      by_contra! h; exact hz ⟨z.re, ⟨h.1, h.2⟩, hzeq.symm⟩
    set c : ℝ := (a + b) / 2 with hc_def
    have hdist_gt : (b - a) / 2 < |z.re - c| :=
      hz_out.elim (fun _ ↦ by linarith [hc_def, neg_le_abs (z.re - c)])
        (fun _ ↦ by linarith [hc_def, le_abs_self (z.re - c)])
    set R : ℝ := ((b - a) / 2 + |z.re - c|) / 2 with hR_def
    have hR_pos : 0 < R := by linarith [hR_def]
    have hba_le_R : (b - a) / 2 ≤ R := by linarith [hR_def]
    have hR_lt_norm : R < ‖z - (c : ℂ)‖ := by
      rw [hzeq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith [hR_def]
    let G : Fin k → Measure ℝ := fun i ↦ (F i).map (· - c)
    have : ∀ i : Fin k, IsProbabilityMeasure (G i) := fun _ ↦
      (Measure.isProbabilityMeasure_map_iff (measurable_sub_const c).aemeasurable).mpr
        inferInstance
    have hG_supp : ∀ i : Fin k, G i (Set.Icc (-R) R)ᶜ = 0 := fun i ↦ by
      have hsub : (· - c) ⁻¹' (Set.Icc (-R) R)ᶜ ⊆ (Set.Icc a b)ᶜ := fun x hx hmem ↦
        hx ⟨by linarith [hc_def, hmem.1, hba_le_R], by linarith [hc_def, hmem.2, hba_le_R]⟩
      rw [Measure.map_apply (measurable_sub_const c) isClosed_Icc.measurableSet.compl]
      exact measure_mono_null hsub (hF i)
    have hnat := genStieltjesTransform_dirichletWeightedLaw_nat hk hr hR_pos hG_supp hR_lt_norm
    rw [dirichletWeightedLaw_map_sub_const hk (fun i ↦ Nat.cast_pos.mpr (hr i)) F c,
      genStieltjesTransform_map_sub_const] at hnat
    exact hnat.trans (Finset.prod_congr rfl fun i _ ↦
      genStieltjesTransform_map_sub_const _ (F i) c z)

end Papers.arxiv_1508_01731
