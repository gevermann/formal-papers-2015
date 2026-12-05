module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Fang, Wuyang Zhou, "An Effective
   Handover Analysis for the Randomly Distributed Heterogeneous Cellular Networks",
   arXiv:1501.01450 (v1), https://arxiv.org/abs/1501.01450. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1501_01450.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Angular Integration and Handover Rate Theorem

Formalizes Section 7.3 (Eqs. (45)–(50)) and Theorem 1 (Eqs. (19)–(21)) of Fang and Zhou
(`arXiv:1501.01450v1`), together with the repaired general unequal-`α` handover rate theorem and
integrability and positivity results for the inner angular integral, radial handover integrand,
associated base-station distance PDF, and handover arrival rates.

## Main declarations

* `angular_integral_part1`, `angular_integral_part2`, `angular_integral_part3`: angular
  expectations of the three piecewise terms (Eqs. (48)–(50)) via `z = cos θ` substitution and
  integration by parts.
* `angular_avg_badRegionDerivLimit` and `angular_avg_badRegionDerivLimitTrue`: angular averages
  of `badRegionDerivLimit` (Eq. (18)) and `badRegionDerivLimitTrue` (repaired Eq. (18)).
* `theorem_01_instantaneousHandoverRate` and `theorem_01_instantaneousHandoverRate_general`:
  Theorem 1 (Eq. (19)) expressing `instantaneousHandoverRate` and its general unequal-`α`
  geometric counterpart `instantaneousHandoverRateGeneral` as the radial expectation of the
  angularly averaged bad-region derivative.
* `avgHandoverRateTier_eq_integral`, `avgHandoverRateTierGeneral_eq_integral`, and
  `totalAvgHandoverRate_eq_integral`: speed-averaged tier-to-tier (Eq. (21)) and total (Eq. (20))
  handover arrival rates.
* `handoverInnerIntegral_pos`, `integrableOn_handoverRadial`,
  `integrableOn_handoverRadialGeneral`, `instantaneousHandoverRate_pos`,
  `instantaneousHandoverRateGeneral_pos`, `tierAssocProb_pos`: positivity and integrability bounds
  on `ℝ_{>0}`.

## Source correspondence

Formalizes Section 4.3 (Theorem 1, Eqs. (19)–(21)) and Section 7.3 (Eqs. (45)–(50)) of
`bmc_article.tex` (`arXiv:1501.01450v1`).
-/

public section

open Real Set MeasureTheory intervalIntegral
open scoped BigOperators

namespace Papers.arxiv_1501_01450

section TrigonometricChangeOfVars

private lemma subLeft_preimage_Ioo (c a b : ℝ) :
    (fun t : ℝ ↦ c - t) ⁻¹' Ioo a b = Ioo (c - b) (c - a) := by
  ext t; simp only [mem_preimage, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma arccos_lt_pi_div_two_of_pos {c : ℝ} (hc : 0 < c) : Real.arccos c < Real.pi / 2 :=
  Real.arccos_lt_pi_div_two.mpr hc

private lemma sin_pos_of_mem_Ioo_arccos {c θ : ℝ}
    (hθ : θ ∈ Ioo (Real.arccos c) (Real.pi / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt (Real.arccos_nonneg c) hθ.1)
    (by linarith [hθ.2, Real.pi_pos])

private lemma cos_injOn_Ioo_arccos {c : ℝ} :
    InjOn Real.cos (Ioo (Real.arccos c) (Real.pi / 2)) :=
  Real.strictAntiOn_cos.injOn.mono fun _ hθ ↦
    (⟨le_trans (Real.arccos_nonneg c) hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ : _ ∈ Icc 0 Real.pi)

private lemma cos_image_Ioo_arccos {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    Real.cos '' Ioo (Real.arccos c) (Real.pi / 2) = Ioo 0 c := by
  ext z; simp only [mem_image, mem_Ioo]
  refine ⟨?_, fun ⟨hz0, hzc⟩ ↦ ⟨Real.arccos z, ⟨Real.arccos_lt_arccos (by linarith) hzc hc1,
    arccos_lt_pi_div_two_of_pos hz0⟩, Real.cos_arccos (by linarith) (by linarith)⟩⟩
  rintro ⟨θ, ⟨h1, h2⟩, rfl⟩; have hθ0 : 0 ≤ θ := le_trans (Real.arccos_nonneg c) h1.le
  have hθpi : θ ≤ Real.pi := by linarith [Real.pi_pos]
  exact ⟨by simpa [Real.cos_pi_div_two] using
      Real.strictAntiOn_cos ⟨hθ0, hθpi⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ h2,
    by rw [← Real.cos_arccos (by linarith) hc1]; exact
      Real.strictAntiOn_cos ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩ ⟨hθ0, hθpi⟩ h1⟩

private lemma cos_change_of_vars {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (g : ℝ → ℝ) :
    ∫ z in Ioo 0 c, g z =
      ∫ θ in Ioo (Real.arccos c) (Real.pi / 2), Real.sin θ * g (Real.cos θ) := by
  rw [← cos_image_Ioo_arccos hc0 hc1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt) cos_injOn_Ioo_arccos]
  exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by
    rw [smul_eq_mul, abs_neg, abs_of_pos (sin_pos_of_mem_Ioo_arccos hθ)]

private lemma cos_integrableOn_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (g : ℝ → ℝ) :
    IntegrableOn g (Ioo 0 c) ↔
      IntegrableOn (fun θ ↦ Real.sin θ * g (Real.cos θ)) (Ioo (Real.arccos c) (Real.pi / 2)) := by
  rw [← cos_image_Ioo_arccos hc0 hc1,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt) cos_injOn_Ioo_arccos]
  exact integrableOn_congr_fun (fun θ hθ ↦ by
    rw [smul_eq_mul, abs_neg, abs_of_pos (sin_pos_of_mem_Ioo_arccos hθ)]) measurableSet_Ioo

end TrigonometricChangeOfVars

section InnerKernelProperties

private lemma integrableOn_sub_rpow_Ioo {c : ℝ} (hc0 : 0 < c) :
    IntegrableOn (fun z : ℝ ↦ (c - z) ^ (-(1 / 2 : ℝ))) (Ioo 0 c) := by
  have hmp := (Measure.measurePreserving_sub_left volume c).integrableOn_comp_preimage
    (f := fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Homeomorph.subLeft c).measurableEmbedding (s := Ioo 0 c)
  rw [subLeft_preimage_Ioo, sub_zero, sub_self] at hmp
  exact hmp.mpr ((integrableOn_Ioo_rpow_iff hc0).mpr (by norm_num))

private lemma integral_sub_rpow_Ioo {c : ℝ} (hc0 : 0 < c) :
    ∫ z in Ioo 0 c, (c - z) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt c := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc0.le]
  have hderiv : ∀ z ∈ Ioo 0 c,
      HasDerivAt (fun t : ℝ ↦ -2 * (c - t) ^ (1 / 2 : ℝ)) ((c - z) ^ (-(1 / 2 : ℝ))) z := by
    intro z hz; have h1 : HasDerivAt (fun t : ℝ ↦ c - t) (-1) z := (hasDerivAt_id z).const_sub c
    have h2 : HasDerivAt (fun t : ℝ ↦ (c - t) ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * (c - z) ^ ((1 / 2 : ℝ) - 1) * (-1)) z := by
      convert h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (sub_pos.mpr hz.2).ne') using 1; ring
    convert h2.const_mul (-2 : ℝ) using 1
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc0.le (by fun_prop) hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hc0.le).mpr (integrableOn_sub_rpow_Ioo hc0))]
  simp [Real.sqrt_eq_rpow]

private lemma innerKernel_left_le {a z : ℝ} (ha : 0 < a) (hz : z ∈ Ioo 0 (min 1 a)) :
    Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2)) ≤
      (1 / Real.sqrt (min 1 a)) * (min 1 a - z) ^ (-(1 / 2 : ℝ)) := by
  set c := min 1 a; have hc0 : 0 < c := lt_min zero_lt_one ha
  have hzc : 0 < c - z := sub_pos.mpr hz.2
  rw [Real.sqrt_div (by nlinarith [hz.1, hz.2, min_le_left 1 a])]
  have hden : Real.sqrt c * (c - z) ^ (1 / 2 : ℝ) ≤ Real.sqrt (a ^ 2 - z ^ 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hc0.le]
    exact Real.sqrt_le_sqrt (by nlinarith [hz.1, hz.2, min_le_right 1 a])
  calc Real.sqrt (1 - z ^ 2) / Real.sqrt (a ^ 2 - z ^ 2)
      ≤ 1 / (Real.sqrt c * (c - z) ^ (1 / 2 : ℝ)) :=
        div_le_div₀ zero_le_one (Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [hz.1]⟩)
          (mul_pos (Real.sqrt_pos.mpr hc0) (rpow_pos_of_pos hzc _)) hden
    _ = (1 / Real.sqrt c) * (c - z) ^ (-(1 / 2 : ℝ)) := by
        rw [rpow_neg hzc.le, one_div (Real.sqrt c * _), mul_inv, one_div (Real.sqrt c)]

private lemma innerKernel_right_le {a z : ℝ} (ha : 0 < a) (hz : z ∈ Ioo 0 (min 1 a)) :
    Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2)) ≤ a * (1 - z) ^ (-(1 / 2 : ℝ)) := by
  have hc1 : min 1 a ≤ 1 := min_le_left 1 a; have hz1 : 0 < 1 - z := by linarith [hz.2, hc1]
  rw [Real.sqrt_div (by nlinarith [hz.1, hz.2, min_le_right 1 a])]
  have hden : (1 - z) ^ (1 / 2 : ℝ) ≤ Real.sqrt (1 - z ^ 2) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by nlinarith [hz.1, hz.2, hc1])
  calc Real.sqrt (a ^ 2 - z ^ 2) / Real.sqrt (1 - z ^ 2)
      ≤ a / (1 - z) ^ (1 / 2 : ℝ) := div_le_div₀ ha.le
        (Real.sqrt_le_iff.mpr ⟨ha.le, by nlinarith [hz.1]⟩) (rpow_pos_of_pos hz1 _) hden
    _ = a * (1 - z) ^ (-(1 / 2 : ℝ)) := by rw [rpow_neg hz1.le, div_eq_mul_inv]

private lemma integrableOn_innerKernel_left {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℝ ↦ Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2))) (Ioo 0 (min 1 a)) := by
  refine ((integrableOn_sub_rpow_Ioo (lt_min zero_lt_one ha)).const_mul
    (1 / Real.sqrt (min 1 a))).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact innerKernel_left_le ha hz

private lemma integrableOn_innerKernel_right {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℝ ↦ Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2))) (Ioo 0 (min 1 a)) := by
  refine (((integrableOn_sub_rpow_Ioo zero_lt_one).mono_set
    (Ioo_subset_Ioo_right (min_le_left 1 a))).const_mul a).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact innerKernel_right_le ha hz

/-- The elliptic-type angular kernel `handoverInnerKernel a` is integrable on
`Ioo 0 (min 1 a)` for every `a > 0`. -/
theorem integrableOn_handoverInnerKernel {a : ℝ} (ha : 0 < a) :
    IntegrableOn (handoverInnerKernel a) (Ioo 0 (min 1 a)) := by
  have heq : handoverInnerKernel a = fun z ↦
      Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2)) + Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2)) := by
    ext z; exact handoverInnerKernel_def a z
  rw [heq]; exact (integrableOn_innerKernel_left ha).add (integrableOn_innerKernel_right ha)

/-- Uniform upper bound `handoverInnerIntegral a ≤ 2 + 2 * a` for `a > 0`. -/
theorem handoverInnerIntegral_le {a : ℝ} (ha : 0 < a) : handoverInnerIntegral a ≤ 2 + 2 * a := by
  set c := min 1 a; have hc0 : 0 < c := lt_min zero_lt_one ha; have hc1 : c ≤ 1 := min_le_left 1 a
  rw [handoverInnerIntegral_def]; have heq : ∫ z in Ioo 0 c, handoverInnerKernel a z =
      (∫ z in Ioo 0 c, Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2))) +
        (∫ z in Ioo 0 c, Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2))) := by
    rw [← integral_add (integrableOn_innerKernel_left ha) (integrableOn_innerKernel_right ha)]
    exact setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ handoverInnerKernel_def a z
  rw [heq]; refine add_le_add ?_ ?_
  · refine (setIntegral_mono_on (integrableOn_innerKernel_left ha)
      ((integrableOn_sub_rpow_Ioo hc0).const_mul _) measurableSet_Ioo
      (fun z hz ↦ innerKernel_left_le ha hz)).trans_eq ?_
    rw [MeasureTheory.integral_const_mul, integral_sub_rpow_Ioo hc0]
    field_simp [(Real.sqrt_pos.mpr hc0).ne']; rfl
  · have hbase := (integrableOn_sub_rpow_Ioo zero_lt_one).mono_set (Ioo_subset_Ioo_right hc1)
    have hle1 := setIntegral_mono_on (integrableOn_innerKernel_right ha)
      (hbase.const_mul a) measurableSet_Ioo (fun z hz ↦ innerKernel_right_le ha hz)
    have hle2 : ∫ z in Ioo 0 c, (1 - z) ^ (-(1 / 2 : ℝ)) ≤
        ∫ z in Ioo 0 (1 : ℝ), (1 - z) ^ (-(1 / 2 : ℝ)) :=
      setIntegral_mono_set (integrableOn_sub_rpow_Ioo zero_lt_one)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
            exact rpow_nonneg (sub_nonneg.mpr hz.2.le) _)
        (Filter.Eventually.of_forall (Ioo_subset_Ioo_right hc1))
    calc ∫ z in Ioo 0 c, Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2))
        ≤ ∫ z in Ioo 0 c, a * (1 - z) ^ (-(1 / 2 : ℝ)) := hle1
      _ ≤ a * ∫ z in Ioo 0 (1 : ℝ), (1 - z) ^ (-(1 / 2 : ℝ)) := by
          rw [MeasureTheory.integral_const_mul]; exact mul_le_mul_of_nonneg_left hle2 ha.le
      _ = 2 * a := by rw [integral_sub_rpow_Ioo zero_lt_one, Real.sqrt_one]; ring

/-- Strict positivity of `handoverInnerIntegral a` for `a > 0`. -/
theorem handoverInnerIntegral_pos {a : ℝ} (ha : 0 < a) : 0 < handoverInnerIntegral a := by
  set c := min 1 a; have hc0 : 0 < c := lt_min zero_lt_one ha; rw [handoverInnerIntegral_def,
    setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_handoverInnerKernel ha)]
  · have hsub : Ioo 0 c ⊆ Function.support (handoverInnerKernel a) ∩ Ioo 0 c := by
      intro z hz; refine ⟨ne_of_gt ?_, hz⟩; rw [handoverInnerKernel_def]; exact add_pos
        (Real.sqrt_pos.mpr (div_pos (by nlinarith [hz.1, hz.2, min_le_left 1 a])
          (by nlinarith [hz.1, hz.2, min_le_right 1 a])))
        (Real.sqrt_pos.mpr (div_pos (by nlinarith [hz.1, hz.2, min_le_right 1 a])
          (by nlinarith [hz.1, hz.2, min_le_left 1 a])))
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo, hc0]) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z _
    rw [handoverInnerKernel_def]; exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact evaluation `handoverInnerIntegral 1 = 2` for identical tier thresholds (Eq. (23)). -/
theorem handoverInnerIntegral_one : handoverInnerIntegral 1 = 2 := by
  rw [handoverInnerIntegral_def, min_self]
  have hcongr : ∫ z in Ioo (0 : ℝ) 1, handoverInnerKernel 1 z = ∫ _ in Ioo (0 : ℝ) 1, (2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    rw [handoverInnerKernel_def, one_pow, div_self (by nlinarith [hz.1, hz.2] : 1 - z ^ 2 ≠ 0),
      Real.sqrt_one]; norm_num
  rw [hcongr]; simp

private lemma measurable_handoverInnerIntegral : Measurable handoverInnerIntegral := by
  have heq : handoverInnerIntegral =
      fun a : ℝ ↦ ∫ z : ℝ, Set.indicator (Ioo 0 (min 1 a)) (fun t ↦ handoverInnerKernel a t) z := by
    ext a; rw [handoverInnerIntegral_def, MeasureTheory.integral_indicator measurableSet_Ioo]
  rw [heq]; have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < min 1 p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.min measurable_fst))
  have hind : (fun p : ℝ × ℝ ↦
      Set.indicator (Ioo 0 (min 1 p.1)) (fun t ↦ handoverInnerKernel p.1 t) p.2) =
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < min 1 p.1}.indicator
        (fun p : ℝ × ℝ ↦ handoverInnerKernel p.1 p.2) := by ext ⟨a, z⟩; simp [Set.indicator]
  have hm : StronglyMeasurable
      (fun p : ℝ × ℝ ↦
        Set.indicator (Ioo 0 (min 1 p.1)) (fun t ↦ handoverInnerKernel p.1 t) p.2) := by
    rw [hind]; refine (Measurable.stronglyMeasurable ?_).indicator hs
    simp_rw [handoverInnerKernel_def]; fun_prop
  exact hm.integral_prod_right'.measurable

end InnerKernelProperties

section AngularIntegrals

private lemma Ioo_union_Ioo_ae_eq {x m y : ℝ} (hxm : x ≤ m) (hmy : m ≤ y) :
    (Ioo x m ∪ Ioo m y : Set ℝ) =ᵐ[volume] Ioo x y := by
  have hsub : Ioo x m ∪ Ioo m y ⊆ Ioo x y :=
    union_subset (Ioo_subset_Ioo_right hmy) (Ioo_subset_Ioo_left hxm)
  have hdiff : Ioo x y \ (Ioo x m ∪ Ioo m y) ⊆ {m} := by
    intro θ hθ; simp only [mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hθ
    rcases hθ.2.1 with h1 | h2; · linarith [hθ.1.1]
    rcases hθ.2.2 with h3 | h4; · exact le_antisymm h3 h2
    linarith [hθ.1.2]
  rw [ae_eq_set]; exact ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp),
    measure_mono_null hdiff (by simp)⟩

private lemma integrableOn_bounded_Ioo {a b : ℝ} (M : ℝ) (f : ℝ → ℝ)
    (hmeas : Measurable f) (hbnd : ∀ x ∈ Ioo a b, ‖f x‖ ≤ M) : IntegrableOn f (Ioo a b) := by
  have hfin : volume (Ioo a b) < ⊤ := by simp [Real.volume_Ioo]
  refine (integrableOn_const (C := M) hfin.ne).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact hbnd x hx

private lemma measurable_ite_cos_abs_lt {a : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun θ : ℝ ↦ if -a < Real.cos θ ∧ Real.cos θ < a then g θ else 0) :=
  Measurable.ite ((measurableSet_lt measurable_const Real.continuous_cos.measurable).inter
    (measurableSet_lt Real.continuous_cos.measurable measurable_const)) hg measurable_const

private lemma integral_Ioo_two_pi_cos {f : ℝ → ℝ}
    (hf : IntegrableOn (fun θ ↦ f (Real.cos θ)) (Ioo 0 (2 * Real.pi))) :
    ∫ θ in Ioo 0 (2 * Real.pi), f (Real.cos θ) = 2 * ∫ θ in Ioo 0 Real.pi, f (Real.cos θ) := by
  have h1 := hf.mono_set (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]))
  have h2 := hf.mono_set (Ioo_subset_Ioo_left Real.pi_pos.le)
  have hdisj : Disjoint (Ioo 0 Real.pi) (Ioo Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  have hsymm : ∫ θ in Ioo Real.pi (2 * Real.pi), f (Real.cos θ) =
      ∫ θ in Ioo 0 Real.pi, f (Real.cos θ) := by
    have hmp := (Measure.measurePreserving_sub_left volume (2 * Real.pi)).setIntegral_preimage_emb
      (Homeomorph.subLeft (2 * Real.pi)).measurableEmbedding
      (fun θ ↦ f (Real.cos θ)) (Ioo 0 Real.pi)
    rw [subLeft_preimage_Ioo, sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hmp
    exact (setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by rw [Real.cos_two_pi_sub]).trans hmp
  rw [← setIntegral_congr_set (Ioo_union_Ioo_ae_eq Real.pi_pos.le (by linarith [Real.pi_pos])),
    setIntegral_union hdisj measurableSet_Ioo h1 h2, hsymm]; ring

private lemma mem_Ioo_arccos_iff_cos_bounds {a θ : ℝ} (ha : 0 < a) (hθ : θ ∈ Ioo 0 Real.pi) :
    (-a < Real.cos θ ∧ Real.cos θ < a) ↔
      θ ∈ Ioo (Real.arccos (min 1 a)) (Real.pi - Real.arccos (min 1 a)) := by
  set c := min 1 a; set φ := Real.arccos c
  have hc0 : 0 < c := lt_min zero_lt_one ha; have hc1 : c ≤ 1 := min_le_left 1 a
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg c; have hφpi : φ ≤ Real.pi := Real.arccos_le_pi c
  have hcosφ : Real.cos φ = c := Real.cos_arccos (by linarith) hc1
  have hcospφ : Real.cos (Real.pi - φ) = -c := by rw [Real.cos_pi_sub, hcosφ]
  have hcos1 : Real.cos θ < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have hcos_neg1 : -1 < Real.cos θ := by
    simpa [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  have hbnd : (-a < Real.cos θ ∧ Real.cos θ < a) ↔ (-c < Real.cos θ ∧ Real.cos θ < c) := by
    rcases le_or_gt 1 a with ha1 | ha1
    · have hc : c = 1 := min_eq_left ha1
      rw [hc]; exact ⟨fun _ ↦ ⟨hcos_neg1, hcos1⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    · have hc : c = a := min_eq_right ha1.le; rw [hc]
  rw [hbnd, mem_Ioo]; refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra hle; push Not at hle
    have := Real.strictAntiOn_cos.antitoneOn ⟨hθ.1.le, hθ.2.le⟩ ⟨hφ0, hφpi⟩ hle; linarith
  · by_contra hle; push Not at hle
    have := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hθ.1.le, hθ.2.le⟩ hle
    linarith
  · rw [← hcospφ]; exact Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨by linarith, by linarith⟩ h2
  · rw [← hcosφ]; exact Real.strictAntiOn_cos ⟨hφ0, hφpi⟩ ⟨hθ.1.le, hθ.2.le⟩ h1

private lemma integral_Ioo_pi_mid_cos {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ)
    (hg : IntegrableOn (fun θ ↦ g (Real.cos θ)) (Ioo 0 Real.pi)) :
    ∫ θ in Ioo 0 Real.pi, (if -a < Real.cos θ ∧ Real.cos θ < a then g (Real.cos θ) else 0) =
      ∫ θ in Ioo (Real.arccos (min 1 a)) (Real.pi / 2), (g (Real.cos θ) + g (-Real.cos θ)) := by
  set c := min 1 a; set φ := Real.arccos c; have hφ0 : 0 ≤ φ := Real.arccos_nonneg c
  have hφhalf : φ < Real.pi / 2 := arccos_lt_pi_div_two_of_pos (lt_min zero_lt_one ha)
  have hsub : Ioo φ (Real.pi - φ) ⊆ Ioo 0 Real.pi :=
    fun _ hθ ↦ ⟨lt_of_le_of_lt hφ0 hθ.1, by linarith [hθ.2]⟩
  have h0 : ∫ θ in Ioo 0 Real.pi,
      (if -a < Real.cos θ ∧ Real.cos θ < a then g (Real.cos θ) else 0) =
      ∫ θ in Ioo 0 Real.pi, (Ioo φ (Real.pi - φ)).indicator (fun θ ↦ g (Real.cos θ)) θ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    by_cases h1 : -a < Real.cos θ ∧ Real.cos θ < a
    · have h2 : θ ∈ Ioo φ (Real.pi - φ) := (mem_Ioo_arccos_iff_cos_bounds ha hθ).mp h1
      simp [h1, h2]
    · have h2 : θ ∉ Ioo φ (Real.pi - φ) :=
        fun h2 ↦ h1 ((mem_Ioo_arccos_iff_cos_bounds ha hθ).mpr h2)
      simp [h1, h2]
  have h1 : ∫ θ in Ioo 0 Real.pi,
      (if -a < Real.cos θ ∧ Real.cos θ < a then g (Real.cos θ) else 0) =
      ∫ θ in Ioo φ (Real.pi - φ), g (Real.cos θ) := by
    rw [h0, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
  have hg_sub := hg.mono_set hsub; have hg_left := hg_sub.mono_set
    (Ioo_subset_Ioo_right (show Real.pi / 2 ≤ Real.pi - φ by linarith))
  have hg_right := hg_sub.mono_set (Ioo_subset_Ioo_left (show φ ≤ Real.pi / 2 by linarith))
  have hdisj : Disjoint (Ioo φ (Real.pi / 2)) (Ioo (Real.pi / 2) (Real.pi - φ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  have hsymm : ∫ θ in Ioo (Real.pi / 2) (Real.pi - φ), g (Real.cos θ) =
      ∫ θ in Ioo φ (Real.pi / 2), g (-Real.cos θ) := by
    have hmp := (Measure.measurePreserving_sub_left volume Real.pi).setIntegral_preimage_emb
      (Homeomorph.subLeft Real.pi).measurableEmbedding
      (fun θ ↦ g (-Real.cos θ)) (Ioo φ (Real.pi / 2))
    rw [subLeft_preimage_Ioo, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hmp
    exact (setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by simp [Real.cos_pi_sub]).trans hmp
  have hg_neg : IntegrableOn (fun θ ↦ g (-Real.cos θ)) (Ioo φ (Real.pi / 2)) := by
    have hmp := (Measure.measurePreserving_sub_left volume Real.pi).integrableOn_comp_preimage
      (f := fun θ ↦ g (Real.cos θ)) (Homeomorph.subLeft Real.pi).measurableEmbedding
      (s := Ioo (Real.pi / 2) (Real.pi - φ))
    rw [subLeft_preimage_Ioo, sub_sub_cancel,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hmp
    exact (hmp.mpr hg_right).congr_fun (fun θ _ ↦ by simp [Real.cos_pi_sub]) measurableSet_Ioo
  rw [h1, ← setIntegral_congr_set
    (Ioo_union_Ioo_ae_eq (x := φ) (m := Real.pi / 2) (y := Real.pi - φ)
      (by linarith) (by linarith)),
    setIntegral_union hdisj measurableSet_Ioo hg_left hg_right, hsymm, integral_add hg_left hg_neg]

private lemma integral_cos_mul_arccos_Ioo {a : ℝ} (ha : 0 < a) :
    ∫ θ in Ioo (Real.arccos (min 1 a)) (Real.pi / 2),
      Real.cos θ * Real.arccos ((1 / a) * Real.cos θ) =
      Real.pi / 2 - ∫ z in Ioo 0 (min 1 a), Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2)) := by
  set c := min 1 a; set φ := Real.arccos c
  have hc0 : 0 < c := lt_min zero_lt_one ha; have hc1 : c ≤ 1 := min_le_left 1 a
  have hca : c ≤ a := min_le_right 1 a
  have hφ : φ ≤ Real.pi / 2 := (arccos_lt_pi_div_two_of_pos hc0).le
  set F : ℝ → ℝ := fun θ ↦ Real.arccos ((1 / a) * Real.cos θ) * Real.sin θ
  set F' : ℝ → ℝ := fun θ ↦
    Real.sin θ * Real.sqrt ((1 - Real.cos θ ^ 2) / (a ^ 2 - Real.cos θ ^ 2)) +
      Real.cos θ * Real.arccos ((1 / a) * Real.cos θ)
  have hderiv : ∀ θ ∈ Ioo φ (Real.pi / 2), HasDerivAt F (F' θ) θ := by
    intro θ hθ; have hcos_mem : Real.cos θ ∈ Ioo 0 c := by
      rw [← cos_image_Ioo_arccos hc0 hc1]; exact mem_image_of_mem Real.cos hθ
    have hsin : 0 < Real.sin θ := sin_pos_of_mem_Ioo_arccos hθ
    have harg_pos : 0 < (1 / a) * Real.cos θ := mul_pos (one_div_pos.mpr ha) hcos_mem.1
    have harg_lt : (1 / a) * Real.cos θ < 1 := by
      rw [one_div, inv_mul_lt_iff₀ ha, mul_one]; exact lt_of_lt_of_le hcos_mem.2 hca
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / a) * Real.cos t) ((1 / a) * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul (1 / a)
    have h2 := (Real.hasDerivAt_arccos
      (by linarith : (-1 : ℝ) < (1 / a) * Real.cos θ).ne' harg_lt.ne).comp θ h1
    dsimp only [Function.comp_def] at h2; refine (h2.mul (Real.hasDerivAt_sin θ)).congr_deriv ?_
    have haz : 0 < a ^ 2 - Real.cos θ ^ 2 := by nlinarith [hcos_mem.1, hcos_mem.2, hca]
    have h1z : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hsq1 : 1 - ((1 / a) * Real.cos θ) ^ 2 = (a ^ 2 - Real.cos θ ^ 2) / a ^ 2 := by
      field_simp [ha.ne']
    have hsqrt1 : Real.sqrt (1 - ((1 / a) * Real.cos θ) ^ 2) =
        Real.sqrt (a ^ 2 - Real.cos θ ^ 2) / a := by
      rw [hsq1, Real.sqrt_div haz.le, Real.sqrt_sq ha.le]
    have hsqrt2 : Real.sqrt ((1 - Real.cos θ ^ 2) / (a ^ 2 - Real.cos θ ^ 2)) =
        Real.sin θ / Real.sqrt (a ^ 2 - Real.cos θ ^ 2) := by
      rw [h1z, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsin.le]
    dsimp only [F']; rw [hsqrt1, hsqrt2]; field_simp [ha.ne', (Real.sqrt_pos.mpr haz).ne']
  have hint1 : IntegrableOn
      (fun θ ↦ Real.sin θ * Real.sqrt ((1 - Real.cos θ ^ 2) / (a ^ 2 - Real.cos θ ^ 2)))
      (Ioo φ (Real.pi / 2)) :=
    (cos_integrableOn_iff hc0 hc1
      (fun z ↦ Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2)))).mp (integrableOn_innerKernel_left ha)
  have hint2 : IntegrableOn
      (fun θ ↦ Real.cos θ * Real.arccos ((1 / a) * Real.cos θ)) (Ioo φ (Real.pi / 2)) :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hφ
    (by unfold F; fun_prop) hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hφ).mpr (hint1.add hint2))
  have hF_bot : F φ = 0 := by
    have hcosφ : Real.cos φ = c := Real.cos_arccos (by linarith) hc1
    dsimp only [F]; rw [hcosφ]; rcases le_or_gt a 1 with ha1 | ha1
    · have hc : c = a := min_eq_right ha1
      rw [hc, one_div_mul_cancel ha.ne', Real.arccos_one, zero_mul]
    · have hc : c = 1 := min_eq_left ha1.le
      have hφ0 : φ = 0 := by simp [φ, hc]
      rw [hφ0, Real.sin_zero, mul_zero]
  rw [intervalIntegral.integral_of_le hφ, integral_Ioc_eq_integral_Ioo] at hftc
  dsimp only [F'] at hftc; rw [integral_add hint1 hint2, hF_bot, sub_zero,
    ← cos_change_of_vars hc0 hc1 (fun z ↦ Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2)))] at hftc
  have hF_top : F (Real.pi / 2) = Real.pi / 2 := by
    simp [F, Real.cos_pi_div_two, Real.sin_pi_div_two]
  linarith

private lemma integrableOn_part1_integrand (a L R : ℝ) (hL : 0 < L) (hR : 0 < R) :
    IntegrableOn
      (fun θ : ℝ ↦ if Real.cos θ < -a then -2 * Real.pi * (L ^ 2 / R) * Real.cos θ else 0)
      (Ioo 0 (2 * Real.pi)) := by
  refine integrableOn_bounded_Ioo (2 * Real.pi * (L ^ 2 / R)) _
    (Measurable.ite (measurableSet_lt Real.continuous_cos.measurable measurable_const)
      (by fun_prop) measurable_const) fun θ _ ↦ ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_two,
      abs_of_pos Real.pi_pos, abs_of_pos (div_pos (sq_pos_of_pos hL) hR)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (by positivity)
  · simp only [norm_zero]; positivity

private lemma integrableOn_part2_integrand (a L R : ℝ) (hL : 0 < L) (hR : 0 < R) :
    IntegrableOn
      (fun θ : ℝ ↦ if -a < Real.cos θ ∧ Real.cos θ < a then
        -2 * (L ^ 2 / R) * Real.cos θ * Real.arccos ((1 / a) * Real.cos θ) else 0)
      (Ioo 0 (2 * Real.pi)) := by
  refine integrableOn_bounded_Ioo (2 * (L ^ 2 / R) * Real.pi) _
    (measurable_ite_cos_abs_lt (by fun_prop)) fun θ _ ↦ ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_two,
      abs_of_pos (div_pos (sq_pos_of_pos hL) hR), abs_of_nonneg (Real.arccos_nonneg _)]
    have h1 := mul_le_mul (Real.abs_cos_le_one θ) (Real.arccos_le_pi ((1 / a) * Real.cos θ))
      (Real.arccos_nonneg _) zero_le_one
    nlinarith [div_pos (sq_pos_of_pos hL) hR]
  · simp only [norm_zero]; positivity

private lemma integrableOn_part3_integrand (a L R : ℝ) (hL : 0 < L) :
    IntegrableOn
      (fun θ : ℝ ↦ if -a < Real.cos θ ∧ Real.cos θ < a then
        2 * Real.sqrt (L ^ 2 - ((L ^ 2 / R) * Real.cos θ) ^ 2) else 0)
      (Ioo 0 (2 * Real.pi)) := by
  refine integrableOn_bounded_Ioo (2 * L) _ (measurable_ite_cos_abs_lt (by fun_prop)) fun θ _ ↦ ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt (L ^ 2 - ((L ^ 2 / R) * Real.cos θ) ^ 2) ≤ L := by
      conv_rhs => rw [← Real.sqrt_sq hL.le]
      exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
    linarith
  · simp only [norm_zero]; positivity

private lemma angular_integral_part1_aux {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    let a := R / L
    let c := min 1 a
    (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi),
      (if Real.cos θ < -a then -2 * Real.pi * (L ^ 2 / R) * Real.cos θ else 0) =
    2 * (L ^ 2 / R) * Real.sqrt (1 - c ^ 2) := by
  dsimp only; set a := R / L; set c := min 1 a
  have ha : 0 < a := div_pos hR hL
  set f : ℝ → ℝ := fun z ↦ if z < -a then -2 * Real.pi * (L ^ 2 / R) * z else 0
  change (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi), f (Real.cos θ) = _
  rw [integral_Ioo_two_pi_cos (integrableOn_part1_integrand a L R hL hR)]
  rcases le_or_gt 1 a with ha1 | ha1
  · have hc : c = 1 := min_eq_left ha1
    have hzero : ∫ θ in Ioo 0 Real.pi, f (Real.cos θ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦
        ite_eq_right_iff.mpr fun hlt ↦ False.elim (by linarith [Real.neg_one_le_cos θ])
    rw [hzero, hc]; simp
  · have hc : c = a := min_eq_right ha1.le; set φ := Real.arccos a
    have hφ0 : 0 ≤ φ := Real.arccos_nonneg a; have hφpi : φ ≤ Real.pi := Real.arccos_le_pi a
    have hcospφ : Real.cos (Real.pi - φ) = -a := by
      rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) ha1.le]
    have hiff : ∀ θ ∈ Ioo 0 Real.pi, Real.cos θ < -a ↔ θ ∈ Ioo (Real.pi - φ) Real.pi := by
      intro θ hθ; rw [mem_Ioo]; refine ⟨fun hlt ↦ ⟨?_, hθ.2⟩, fun ⟨h1, _⟩ ↦ ?_⟩
      · by_contra hle; push Not at hle
        have := Real.strictAntiOn_cos.antitoneOn ⟨hθ.1.le, hθ.2.le⟩ ⟨by linarith, by linarith⟩ hle
        linarith
      · rw [← hcospφ]; exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hθ.1.le, hθ.2.le⟩ h1
    have hind : ∫ θ in Ioo 0 Real.pi,
        (Ioo (Real.pi - φ) Real.pi).indicator
          (fun θ ↦ (-2 * Real.pi * (L ^ 2 / R)) * Real.cos θ) θ =
        ∫ θ in Ioo (Real.pi - φ) Real.pi, (-2 * Real.pi * (L ^ 2 / R)) * Real.cos θ := by
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_left (by linarith))]
    have hint_pi : ∫ θ in Ioo 0 Real.pi, f (Real.cos θ) =
        (-2 * Real.pi * (L ^ 2 / R)) * ∫ θ in Ioo (Real.pi - φ) Real.pi, Real.cos θ := by
      rw [← MeasureTheory.integral_const_mul, ← hind]
      exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by
        simp only [f, Set.indicator, hiff θ hθ]
    have hcos_int : ∫ θ in Ioo (Real.pi - φ) Real.pi, Real.cos θ = -Real.sqrt (1 - a ^ 2) := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith), integral_cos]
      simp [Real.sin_pi, Real.sin_pi_sub, φ, Real.sin_arccos]
    rw [hint_pi, hcos_int, hc]; field_simp [Real.pi_ne_zero]

private lemma angular_integral_part2_aux {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    let a := R / L
    let c := min 1 a
    (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi),
      (if -a < Real.cos θ ∧ Real.cos θ < a then
        -2 * (L ^ 2 / R) * Real.cos θ * Real.arccos ((1 / a) * Real.cos θ)
      else 0) =
    -2 * (L ^ 2 / R) * Real.sqrt (1 - c ^ 2) +
      (4 / Real.pi) * (L ^ 2 / R) * ∫ z in Ioo 0 c, Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2)) := by
  dsimp only; set a := R / L; set c := min 1 a
  have ha : 0 < a := div_pos hR hL
  set g : ℝ → ℝ := fun z ↦ -2 * (L ^ 2 / R) * z * Real.arccos ((1 / a) * z)
  have hg_cont : Continuous fun θ ↦ g (Real.cos θ) := by dsimp only [g]; fun_prop
  have h1 := integral_Ioo_two_pi_cos (f := fun z ↦ if -a < z ∧ z < a then g z else 0)
    (integrableOn_part2_integrand a L R hL hR)
  have h2 := integral_Ioo_pi_mid_cos ha g
    (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hsum_eq : ∀ θ : ℝ, g (Real.cos θ) + g (-Real.cos θ) =
      2 * Real.pi * (L ^ 2 / R) * Real.cos θ -
        4 * (L ^ 2 / R) * (Real.cos θ * Real.arccos ((1 / a) * Real.cos θ)) := by
    intro θ; dsimp only [g]
    rw [show (1 / a) * -Real.cos θ = -((1 / a) * Real.cos θ) by ring, Real.arccos_neg]; ring
  have hint_cos : IntegrableOn (fun θ ↦ 2 * Real.pi * (L ^ 2 / R) * Real.cos θ)
      (Ioo (Real.arccos c) (Real.pi / 2)) :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_prod : IntegrableOn
      (fun θ ↦ 4 * (L ^ 2 / R) * (Real.cos θ * Real.arccos ((1 / a) * Real.cos θ)))
      (Ioo (Real.arccos c) (Real.pi / 2)) :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h3 : ∫ θ in Ioo (Real.arccos c) (Real.pi / 2), (g (Real.cos θ) + g (-Real.cos θ)) =
      2 * Real.pi * (L ^ 2 / R) * (1 - Real.sqrt (1 - c ^ 2)) -
        4 * (L ^ 2 / R) *
          (Real.pi / 2 - ∫ z in Ioo 0 c, Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2))) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun θ _ ↦ hsum_eq θ),
      integral_sub hint_cos hint_prod, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_cos_mul_arccos_Ioo ha]
    have hφ : Real.arccos c ≤ Real.pi / 2 :=
      (arccos_lt_pi_div_two_of_pos (lt_min zero_lt_one ha)).le
    have hcos_int : ∫ θ in Ioo (Real.arccos c) (Real.pi / 2), Real.cos θ =
        1 - Real.sqrt (1 - c ^ 2) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hφ, integral_cos]
      simp [Real.sin_pi_div_two, Real.sin_arccos]
    rw [hcos_int]
  change (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi),
      (if -a < Real.cos θ ∧ Real.cos θ < a then g (Real.cos θ) else 0) = _
  rw [h1, h2, h3]; field_simp [Real.pi_ne_zero]; ring

private lemma angular_integral_part3_aux {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    let a := R / L
    let c := min 1 a
    (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi),
      (if -a < Real.cos θ ∧ Real.cos θ < a then
        2 * Real.sqrt (L ^ 2 - ((L ^ 2 / R) * Real.cos θ) ^ 2)
      else 0) =
    (4 / Real.pi) * (L ^ 2 / R) * ∫ z in Ioo 0 c, Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2)) := by
  dsimp only; set a := R / L; set c := min 1 a
  have ha : 0 < a := div_pos hR hL
  have hc0 : 0 < c := lt_min zero_lt_one ha; have hc1 : c ≤ 1 := min_le_left 1 a
  set g : ℝ → ℝ := fun z ↦ 2 * Real.sqrt (L ^ 2 - ((L ^ 2 / R) * z) ^ 2)
  have hg_cont : Continuous fun θ ↦ g (Real.cos θ) := by dsimp only [g]; fun_prop
  have h1 := integral_Ioo_two_pi_cos (f := fun z ↦ if -a < z ∧ z < a then g z else 0)
    (integrableOn_part3_integrand a L R hL)
  have h2 := integral_Ioo_pi_mid_cos ha g
    (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have h3 : ∫ θ in Ioo (Real.arccos c) (Real.pi / 2), (g (Real.cos θ) + g (-Real.cos θ)) =
      (4 * (L ^ 2 / R)) * ∫ z in Ioo 0 c, Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2)) := by
    rw [cos_change_of_vars hc0 hc1 (fun z ↦ Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2))),
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin : 0 < Real.sin θ := sin_pos_of_mem_Ioo_arccos hθ
    have h1z : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hcos_mem : Real.cos θ ∈ Ioo 0 c := by
      rw [← cos_image_Ioo_arccos hc0 hc1]; exact mem_image_of_mem Real.cos hθ
    have haz : 0 ≤ a ^ 2 - Real.cos θ ^ 2 := by nlinarith [hcos_mem.1, hcos_mem.2, min_le_right 1 a]
    have hrad : L ^ 2 - ((L ^ 2 / R) * Real.cos θ) ^ 2 =
        ((L ^ 2 / R) * Real.sqrt (a ^ 2 - Real.cos θ ^ 2)) ^ 2 := by
      calc L ^ 2 - ((L ^ 2 / R) * Real.cos θ) ^ 2
          = (L ^ 2 / R) ^ 2 * (a ^ 2 - Real.cos θ ^ 2) := by
              dsimp only [a]; field_simp [hR.ne', hL.ne']
        _ = ((L ^ 2 / R) * Real.sqrt (a ^ 2 - Real.cos θ ^ 2)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt haz]
    dsimp only [g]
    rw [show ((L ^ 2 / R) * -Real.cos θ) ^ 2 = ((L ^ 2 / R) * Real.cos θ) ^ 2 by ring,
      hrad, Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
      h1z, Real.sqrt_div haz, Real.sqrt_sq hsin.le]
    field_simp [hsin.ne']; ring
  change (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi),
      (if -a < Real.cos θ ∧ Real.cos θ < a then g (Real.cos θ) else 0) = _
  rw [h1, h2, h3]; field_simp [Real.pi_ne_zero]

private lemma angular_avg_piecewise {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    let a := R / L
    (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi),
      (if Real.cos θ < -a then
        -2 * Real.pi * (L ^ 2 / R) * Real.cos θ
      else if -a < Real.cos θ ∧ Real.cos θ < a then
        -2 * (L ^ 2 / R) * Real.cos θ * Real.arccos ((L / R) * Real.cos θ) +
          2 * Real.sqrt (L ^ 2 - ((L ^ 2 / R) * Real.cos θ) ^ 2)
      else 0) =
    (4 / Real.pi) * (L ^ 2 / R) * handoverInnerIntegral (R / L) := by
  dsimp only; set a := R / L; set c := min 1 a
  have ha : 0 < a := div_pos hR hL
  set f1 : ℝ → ℝ := fun θ ↦ if Real.cos θ < -a then -2 * Real.pi * (L ^ 2 / R) * Real.cos θ else 0
  set f2 : ℝ → ℝ := fun θ ↦ if -a < Real.cos θ ∧ Real.cos θ < a then
    -2 * (L ^ 2 / R) * Real.cos θ * Real.arccos ((1 / a) * Real.cos θ) else 0
  set f3 : ℝ → ℝ := fun θ ↦ if -a < Real.cos θ ∧ Real.cos θ < a then
    2 * Real.sqrt (L ^ 2 - ((L ^ 2 / R) * Real.cos θ) ^ 2) else 0
  have hsplit : ∀ θ : ℝ,
      (if Real.cos θ < -a then
        -2 * Real.pi * (L ^ 2 / R) * Real.cos θ
      else if -a < Real.cos θ ∧ Real.cos θ < a then
        -2 * (L ^ 2 / R) * Real.cos θ * Real.arccos ((L / R) * Real.cos θ) +
          2 * Real.sqrt (L ^ 2 - ((L ^ 2 / R) * Real.cos θ) ^ 2)
      else 0) = (f1 + f2) θ + f3 θ := by
    intro θ; dsimp only [Pi.add_apply, f1, f2, f3, a]
    rw [show L / R = 1 / (R / L) by field_simp [hR.ne', hL.ne']]
    split_ifs with hlt hmid; · exfalso; linarith [hlt, hmid.1, ha]
    all_goals ring
  have hint1 := integrableOn_part1_integrand a L R hL hR
  have hint2 := integrableOn_part2_integrand a L R hL hR
  have hint3 := integrableOn_part3_integrand a L R hL
  rw [setIntegral_congr_fun measurableSet_Ioo (fun θ _ ↦ hsplit θ),
    integral_add (hint1.add hint2) hint3]
  simp only [Pi.add_apply]; rw [integral_add hint1 hint2]
  have hp1 := angular_integral_part1_aux hL hR; have hp2 := angular_integral_part2_aux hL hR
  have hp3 := angular_integral_part3_aux hL hR
  dsimp only at hp1 hp2 hp3
  have hinner : handoverInnerIntegral a =
      (∫ z in Ioo 0 c, Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2))) +
        (∫ z in Ioo 0 c, Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2))) :=
    (handoverInnerIntegral_def a).trans
      ((setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ handoverInnerKernel_def a z).trans
        (integral_add (integrableOn_innerKernel_left ha) (integrableOn_innerKernel_right ha)))
  rw [mul_add, mul_add, hp1, hp2, hp3, hinner]; ring

/-- First angular integral (Section 7.3, Eq. (48)). -/
theorem angular_integral_part1 {N : ℕ} (M : HCNModel N) (m n : Fin N) {R : ℝ} (hR : 0 < R) :
    let a := R / distLowerBound M m n R
    let c := min 1 a
    (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi),
      (if Real.cos θ < -a then
        -2 * Real.pi * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ
      else 0) =
    2 * ((distLowerBound M m n R) ^ 2 / R) * Real.sqrt (1 - c ^ 2) :=
  angular_integral_part1_aux (distLowerBound_pos M m n hR) hR

/-- Second angular integral (Section 7.3, Eq. (49)), proved via `z = cos θ` substitution
and integration by parts. -/
theorem angular_integral_part2 {N : ℕ} (M : HCNModel N) (m n : Fin N) {R : ℝ} (hR : 0 < R) :
    let a := R / distLowerBound M m n R
    let c := min 1 a
    (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi),
      (if -a < Real.cos θ ∧ Real.cos θ < a then
        -2 * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ *
          Real.arccos ((1 / a) * Real.cos θ)
      else 0) =
    -2 * ((distLowerBound M m n R) ^ 2 / R) * Real.sqrt (1 - c ^ 2) +
      (4 / Real.pi) * ((distLowerBound M m n R) ^ 2 / R) *
        ∫ z in Ioo 0 c, Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2)) :=
  angular_integral_part2_aux (distLowerBound_pos M m n hR) hR

/-- Third angular integral (Section 7.3, Eq. (50)). -/
theorem angular_integral_part3 {N : ℕ} (M : HCNModel N) (m n : Fin N) {R : ℝ} (hR : 0 < R) :
    let a := R / distLowerBound M m n R
    let c := min 1 a
    (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi),
      (if -a < Real.cos θ ∧ Real.cos θ < a then
        2 * Real.sqrt ((distLowerBound M m n R) ^ 2 -
          (((distLowerBound M m n R) ^ 2 / R) * Real.cos θ) ^ 2)
      else 0) =
    (4 / Real.pi) * ((distLowerBound M m n R) ^ 2 / R) *
      ∫ z in Ioo 0 c, Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2)) :=
  angular_integral_part3_aux (distLowerBound_pos M m n hR) hR

/-- Combining Eqs. (47)–(50) gives the angular average of `badRegionDerivLimit`. -/
theorem angular_avg_badRegionDerivLimit {N : ℕ} (M : HCNModel N) (m n : Fin N)
    {R : ℝ} (hR : 0 < R) :
    (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi), badRegionDerivLimit M m n R θ =
      (4 / Real.pi) * ((distLowerBound M m n R) ^ 2 / R) *
        handoverInnerIntegral (R / distLowerBound M m n R) := by
  simpa only [badRegionDerivLimit_def] using
    angular_avg_piecewise (distLowerBound_pos M m n hR) hR

/-- Angular average of the exact general unequal-`α` derivative limit `badRegionDerivLimitTrue`
(repaired Section 7.3, Eqs. (47)–(50)), valid for all path-loss exponents `α_m, α_n > 2`. -/
theorem angular_avg_badRegionDerivLimitTrue {N : ℕ} (M : HCNModel N) (m n : Fin N)
    {R : ℝ} (hR : 0 < R) :
    (1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi), badRegionDerivLimitTrue M m n R θ =
      (4 / Real.pi) * (M.alpha m / M.alpha n) * ((distLowerBound M m n R) ^ 2 / R) *
        handoverInnerIntegral ((M.alpha n / M.alpha m) * (R / distLowerBound M m n R)) := by
  set L := distLowerBound M m n R
  set R' := (M.alpha n / M.alpha m) * R
  have hL : 0 < L := distLowerBound_pos M m n hR
  have hR' : 0 < R' := mul_pos (div_pos (M.alpha_pos n) (M.alpha_pos m)) hR
  have h1 : R' / L = (M.alpha n / M.alpha m) * (R / L) := by dsimp [R']; ring
  have h2 : L ^ 2 / R' = (M.alpha m / M.alpha n) * (L ^ 2 / R) := by
    dsimp [R']; field_simp [M.alpha_ne_zero m, M.alpha_ne_zero n, hR.ne']
  have h3 : L / R' = (M.alpha m / M.alpha n) * (L / R) := by
    dsimp [R']; field_simp [M.alpha_ne_zero m, M.alpha_ne_zero n, hR.ne']
  have hmain := angular_avg_piecewise hL hR'
  dsimp only at hmain
  rw [h1] at hmain
  have hcongr : ∀ θ : ℝ, badRegionDerivLimitTrue M m n R θ =
      (if Real.cos θ < -((M.alpha n / M.alpha m) * (R / L)) then
        -2 * Real.pi * (L ^ 2 / R') * Real.cos θ
      else if -((M.alpha n / M.alpha m) * (R / L)) < Real.cos θ ∧
          Real.cos θ < (M.alpha n / M.alpha m) * (R / L) then
        -2 * (L ^ 2 / R') * Real.cos θ * Real.arccos ((L / R') * Real.cos θ) +
          2 * Real.sqrt (L ^ 2 - ((L ^ 2 / R') * Real.cos θ) ^ 2)
      else 0) := by
    intro θ; rw [badRegionDerivLimitTrue_def]; dsimp only
    rw [h2, h3]; dsimp only [L]
    split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioo (fun θ _ ↦ hcongr θ), hmain, h2]
  ring

end AngularIntegrals

section HandoverRatesAndIntegrability

private lemma exp_neg_pi_sum_le {N : ℕ} (M : HCNModel N) (m : Fin N) (R : ℝ) :
    Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2) ≤
      Real.exp (-(Real.pi * M.lambda m) * R ^ 2) := by
  refine Real.exp_le_exp.mpr ?_
  have hterm := Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (M.lambda_pos i).le (sq_nonneg (distLowerBound M m i R)))
    (Finset.mem_univ m)
  rw [distLowerBound_self] at hterm; nlinarith [Real.pi_pos]

private lemma setIntegral_pos_Ioi_of_pos {f : ℝ → ℝ}
    (hint : IntegrableOn f (Ioi (0 : ℝ))) (hpos : ∀ R : ℝ, 0 < R → 0 < f R) :
    0 < ∫ R in Ioi (0 : ℝ), f R := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hint]
  · exact lt_of_lt_of_le (by simp)
      (measure_mono fun R hR ↦ ⟨ne_of_gt (hpos R (mem_Ioi.mp hR)), hR⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
    exact (hpos R (mem_Ioi.mp hR)).le

/-- Integrability of the radial handover integrand on `(0, ∞)`. -/
theorem integrableOn_handoverRadial {N : ℕ} (M : HCNModel N) (m n : Fin N) :
    IntegrableOn
      (fun R : ℝ ↦
        handoverInnerIntegral (R / distLowerBound M m n R) * (distLowerBound M m n R) ^ 2 *
          Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2))
      (Ioi (0 : ℝ)) := by
  set K := ((M.power n * M.bias n) / (M.power m * M.bias m)) ^ (1 / M.alpha n)
  set q := M.alpha m / M.alpha n
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos (M.power_bias_pos n) (M.power_bias_pos m)) _
  have hq : 0 < q := div_pos (M.alpha_pos m) (M.alpha_pos n)
  have hb : 0 < Real.pi * M.lambda m := mul_pos Real.pi_pos (M.lambda_pos m)
  refine (((integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2 * q) (by linarith)).const_mul
    (2 * K ^ 2)).add ((integrableOn_rpow_mul_exp_neg_mul_sq hb (s := q + 1) (by linarith)).const_mul
      (2 * K))).mono' ?_ ?_
  · have hm_L : ∀ i : Fin N, Measurable (fun R : ℝ ↦ distLowerBound M m i R) := by
      intro i; simp_rw [distLowerBound_def]; fun_prop
    refine ((measurable_handoverInnerIntegral.comp (measurable_id.div (hm_L n))).mul
      ((hm_L n).pow_const 2) |>.mul (Real.measurable_exp.comp (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((hm_L i).pow_const 2))))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
    rw [mem_Ioi] at hR; have hL : 0 < distLowerBound M m n R := distLowerBound_pos M m n hR
    have ha : 0 < R / distLowerBound M m n R := div_pos hR hL
    have hL_eq : distLowerBound M m n R = K * R ^ q := distLowerBound_def M m n R
    have hL_sq : (distLowerBound M m n R) ^ 2 = K ^ 2 * R ^ (2 * q) := by
      rw [hL_eq, mul_pow, ← Real.rpow_natCast (R ^ q) 2, ← Real.rpow_mul hR.le]; ring_nf
    have hRL : R * distLowerBound M m n R = K * R ^ (q + 1) := by
      rw [hL_eq, Real.rpow_add hR, Real.rpow_one]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (handoverInnerIntegral_pos ha).le
      (sq_nonneg _)) (Real.exp_pos _).le)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (handoverInnerIntegral_le ha) (sq_nonneg _))
      (exp_neg_pi_sum_le M m R) (Real.exp_pos _).le
      (mul_nonneg (by positivity) (sq_nonneg _))).trans_eq ?_
    have : (2 + 2 * (R / distLowerBound M m n R)) * (distLowerBound M m n R) ^ 2 =
        2 * (distLowerBound M m n R) ^ 2 + 2 * (R * distLowerBound M m n R) := by
      field_simp [hL.ne']
    rw [this, hL_sq, hRL]; dsimp only [Pi.add_apply]; ring

/-- Integrability of the general unequal-`α` radial handover integrand on `(0, ∞)`. -/
theorem integrableOn_handoverRadialGeneral {N : ℕ} (M : HCNModel N) (m n : Fin N) :
    IntegrableOn
      (fun R : ℝ ↦
        handoverInnerIntegral ((M.alpha n / M.alpha m) * (R / distLowerBound M m n R)) *
          (distLowerBound M m n R) ^ 2 *
          Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2))
      (Ioi (0 : ℝ)) := by
  set K := ((M.power n * M.bias n) / (M.power m * M.bias m)) ^ (1 / M.alpha n)
  set q := M.alpha m / M.alpha n
  set s := M.alpha n / M.alpha m
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos (M.power_bias_pos n) (M.power_bias_pos m)) _
  have hq : 0 < q := div_pos (M.alpha_pos m) (M.alpha_pos n)
  have hs : 0 < s := div_pos (M.alpha_pos n) (M.alpha_pos m)
  have hb : 0 < Real.pi * M.lambda m := mul_pos Real.pi_pos (M.lambda_pos m)
  refine (((integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2 * q) (by linarith)).const_mul
    (2 * K ^ 2)).add ((integrableOn_rpow_mul_exp_neg_mul_sq hb (s := q + 1) (by linarith)).const_mul
      (2 * s * K))).mono' ?_ ?_
  · have hm_L : ∀ i : Fin N, Measurable (fun R : ℝ ↦ distLowerBound M m i R) := by
      intro i; simp_rw [distLowerBound_def]; fun_prop
    refine ((measurable_handoverInnerIntegral.comp
      (measurable_const.mul (measurable_id.div (hm_L n)))).mul
      ((hm_L n).pow_const 2) |>.mul (Real.measurable_exp.comp (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((hm_L i).pow_const 2))))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
    rw [mem_Ioi] at hR; have hL : 0 < distLowerBound M m n R := distLowerBound_pos M m n hR
    have ha : 0 < s * (R / distLowerBound M m n R) := mul_pos hs (div_pos hR hL)
    have hL_eq : distLowerBound M m n R = K * R ^ q := distLowerBound_def M m n R
    have hL_sq : (distLowerBound M m n R) ^ 2 = K ^ 2 * R ^ (2 * q) := by
      rw [hL_eq, mul_pow, ← Real.rpow_natCast (R ^ q) 2, ← Real.rpow_mul hR.le]; ring_nf
    have hRL : R * distLowerBound M m n R = K * R ^ (q + 1) := by
      rw [hL_eq, Real.rpow_add hR, Real.rpow_one]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (handoverInnerIntegral_pos ha).le
      (sq_nonneg _)) (Real.exp_pos _).le)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (handoverInnerIntegral_le ha) (sq_nonneg _))
      (exp_neg_pi_sum_le M m R) (Real.exp_pos _).le
      (mul_nonneg (by positivity) (sq_nonneg _))).trans_eq ?_
    have : (2 + 2 * (s * (R / distLowerBound M m n R))) * (distLowerBound M m n R) ^ 2 =
        2 * (distLowerBound M m n R) ^ 2 + 2 * s * (R * distLowerBound M m n R) := by
      field_simp [hL.ne']
    rw [this, hL_sq, hRL]; dsimp only [Pi.add_apply]; ring

/-- Theorem 1 (Eq. (19)): the instantaneous handover rate `H_k^{m-n}` equals the radial and
angular expectation of `λ_n v lim_{r→0^+} dA_{mn}/dr`. -/
theorem theorem_01_instantaneousHandoverRate {N : ℕ} (M : HCNModel N)
    (m n : Fin N) (v : ℝ) :
    M.lambda n * v * ∫ R in Ioi (0 : ℝ),
      ((1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi), badRegionDerivLimit M m n R θ) *
        assocDistPDF M m R =
      instantaneousHandoverRate M m n v := by
  rw [instantaneousHandoverRate_def, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun R hR ↦ ?_
  rw [mem_Ioi] at hR; rw [angular_avg_badRegionDerivLimit M m n hR, assocDistPDF_def]
  field_simp [hR.ne', Real.pi_ne_zero]; ring

/-- Repaired general unequal-`α` Theorem 1 (repaired Eq. (19)): integrating the exact geometric
derivative limit `badRegionDerivLimitTrue` (carrying the chain-rule factor `α_m / α_n`) over
`(R, θ)` yields `instantaneousHandoverRateGeneral` for all path-loss exponents `α_m, α_n > 2`. -/
theorem theorem_01_instantaneousHandoverRate_general {N : ℕ} (M : HCNModel N)
    (m n : Fin N) (v : ℝ) :
    M.lambda n * v * ∫ R in Ioi (0 : ℝ),
      ((1 / (2 * Real.pi)) * ∫ θ in Ioo 0 (2 * Real.pi), badRegionDerivLimitTrue M m n R θ) *
        assocDistPDF M m R =
      instantaneousHandoverRateGeneral M m n v := by
  rw [instantaneousHandoverRateGeneral_def, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun R hR ↦ ?_
  rw [mem_Ioi] at hR; rw [angular_avg_badRegionDerivLimitTrue M m n hR, assocDistPDF_def]
  field_simp [hR.ne', Real.pi_ne_zero]; ring

private lemma instantaneousHandoverRate_tier_mul_eq {N : ℕ} (M : HCNModel N)
    (m n : Fin N) (f_u S v : ℝ) (f_v : ℝ → ℝ) :
    instantaneousHandoverRate M m n v * f_u * S * f_v v =
      (f_u * S * (8 * M.lambda n * M.lambda m *
        ∫ R in Ioi (0 : ℝ),
          handoverInnerIntegral (R / distLowerBound M m n R) * (distLowerBound M m n R) ^ 2 *
            Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2))) *
        (v * f_v v) := by
  rw [instantaneousHandoverRate_def]; ring

/-- Speed-averaged tier-to-tier handover arrival rate `λ_h^{m-n}` (Eq. (21)). -/
theorem avgHandoverRateTier_eq_integral {N : ℕ} (M : HCNModel N)
    (m n : Fin N) (f_u S : ℝ) (f_v : ℝ → ℝ) :
    (∫ v in Ioi (0 : ℝ), instantaneousHandoverRate M m n v * f_u * S * f_v v) =
      avgHandoverRateTier M m n f_u S f_v := by
  simp_rw [instantaneousHandoverRate_tier_mul_eq M m n f_u S _ f_v]
  rw [MeasureTheory.integral_const_mul, avgHandoverRateTier_def]; ring

/-- Speed-averaged general unequal-`α` tier-to-tier handover arrival rate (repaired Eq. (21)). -/
theorem avgHandoverRateTierGeneral_eq_integral {N : ℕ} (M : HCNModel N)
    (m n : Fin N) (f_u S : ℝ) (f_v : ℝ → ℝ) :
    (∫ v in Ioi (0 : ℝ), instantaneousHandoverRateGeneral M m n v * f_u * S * f_v v) =
      avgHandoverRateTierGeneral M m n f_u S f_v := by
  have hmul : ∀ v : ℝ,
      instantaneousHandoverRateGeneral M m n v * f_u * S * f_v v =
        (f_u * S * (8 * M.lambda n * M.lambda m * (M.alpha m / M.alpha n) *
          ∫ R in Ioi (0 : ℝ),
            handoverInnerIntegral ((M.alpha n / M.alpha m) * (R / distLowerBound M m n R)) *
              (distLowerBound M m n R) ^ 2 *
              Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2))) *
          (v * f_v v) := by
    intro v; rw [instantaneousHandoverRateGeneral_def]; ring
  simp_rw [hmul]
  rw [MeasureTheory.integral_const_mul, avgHandoverRateTierGeneral_def]; ring

private lemma integrableOn_sum_fin {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (A : Set ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) A) : IntegrableOn (fun x ↦ ∑ i ∈ s, g i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fin {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (A : Set ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) A) :
    (∫ x in A, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in A, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrableOn_sum_fin s g A fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Speed-averaged total handover arrival rate `λ_h` (Eq. (20)). -/
theorem totalAvgHandoverRate_eq_integral {N : ℕ} (M : HCNModel N)
    (f_u S : ℝ) (f_v : ℝ → ℝ)
    (hv : IntegrableOn (fun v : ℝ ↦ v * f_v v) (Ioi (0 : ℝ))) :
    (∫ v in Ioi (0 : ℝ),
      (∑ m : Fin N, ∑ n : Fin N, instantaneousHandoverRate M m n v * f_u * S) * f_v v) =
      totalAvgHandoverRate M f_u S f_v := by
  have hint_term : ∀ m n : Fin N,
      IntegrableOn (fun v : ℝ ↦ instantaneousHandoverRate M m n v * f_u * S * f_v v)
        (Ioi (0 : ℝ)) := by
    intro m n; simp_rw [instantaneousHandoverRate_tier_mul_eq M m n f_u S _ f_v]
    exact hv.const_mul _
  have hcongr : ∀ v : ℝ,
      (∑ m : Fin N, ∑ n : Fin N, instantaneousHandoverRate M m n v * f_u * S) * f_v v =
        ∑ m : Fin N, ∑ n : Fin N, instantaneousHandoverRate M m n v * f_u * S * f_v v := by
    intro v; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_mul _ _ _
  simp_rw [hcongr]
  rw [integral_sum_fin Finset.univ _ (Ioi (0 : ℝ)) (fun m _ ↦
    integrableOn_sum_fin Finset.univ _ (Ioi (0 : ℝ)) fun n _ ↦ hint_term m n),
    totalAvgHandoverRate_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_sum_fin Finset.univ _ (Ioi (0 : ℝ)) (fun n _ ↦ hint_term m n)]
  exact Finset.sum_congr rfl fun n _ ↦ avgHandoverRateTier_eq_integral M m n f_u S f_v

/-- Strict positivity of the tier-to-tier instantaneous handover rate `H_k^{m-n}` for `v > 0`. -/
theorem instantaneousHandoverRate_pos {N : ℕ} (M : HCNModel N)
    (m n : Fin N) {v : ℝ} (hv : 0 < v) :
    0 < instantaneousHandoverRate M m n v := by
  rw [instantaneousHandoverRate_def]
  refine mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (M.lambda_pos n)) (M.lambda_pos m)) hv) ?_
  refine setIntegral_pos_Ioi_of_pos (integrableOn_handoverRadial M m n) fun R hR ↦ ?_
  have hL : 0 < distLowerBound M m n R := distLowerBound_pos M m n hR
  exact mul_pos (mul_pos (handoverInnerIntegral_pos (div_pos hR hL)) (sq_pos_of_pos hL))
    (Real.exp_pos _)

/-- Strict positivity of the general unequal-`α` instantaneous handover rate for `v > 0`. -/
theorem instantaneousHandoverRateGeneral_pos {N : ℕ} (M : HCNModel N)
    (m n : Fin N) {v : ℝ} (hv : 0 < v) :
    0 < instantaneousHandoverRateGeneral M m n v := by
  rw [instantaneousHandoverRateGeneral_def]
  refine mul_pos
    (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (M.lambda_pos n)) (M.lambda_pos m))
      (div_pos (M.alpha_pos m) (M.alpha_pos n))) hv) ?_
  refine setIntegral_pos_Ioi_of_pos (integrableOn_handoverRadialGeneral M m n) fun R hR ↦ ?_
  have hL : 0 < distLowerBound M m n R := distLowerBound_pos M m n hR
  exact mul_pos
    (mul_pos (handoverInnerIntegral_pos
      (mul_pos (div_pos (M.alpha_pos n) (M.alpha_pos m)) (div_pos hR hL))) (sq_pos_of_pos hL))
    (Real.exp_pos _)

/-- Strict positivity of the total instantaneous handover rate `H_k^m` out of tier `m` for `v > 0`
in any non-empty network (`N ≥ 1`). -/
theorem totalInstantaneousHandoverRate_pos {N : ℕ} [Nonempty (Fin N)] (M : HCNModel N)
    (m : Fin N) {v : ℝ} (hv : 0 < v) :
    0 < totalInstantaneousHandoverRate M m v := by
  rw [totalInstantaneousHandoverRate_def]
  exact Finset.sum_pos (fun n _ ↦ instantaneousHandoverRate_pos M m n hv) Finset.univ_nonempty

/-- Integrability of the associated tier-`m` base-station distance PDF `f(R_{mk})` on `(0, ∞)`. -/
theorem integrableOn_assocDistPDF {N : ℕ} (M : HCNModel N) (m : Fin N) :
    IntegrableOn (assocDistPDF M m) (Ioi (0 : ℝ)) := by
  have hb : 0 < Real.pi * M.lambda m := mul_pos Real.pi_pos (M.lambda_pos m)
  refine ((integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 1) (by norm_num)).const_mul
    (2 * Real.pi * M.lambda m)).mono' ?_ ?_
  · have hm_pdf : Measurable (assocDistPDF M m) := by
      have heq : assocDistPDF M m = fun R : ℝ ↦ 2 * Real.pi * M.lambda m * R *
          Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2) := by
        ext R; exact assocDistPDF_def M m R
      rw [heq]; simp_rw [distLowerBound_def]; fun_prop
    exact hm_pdf.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
    rw [mem_Ioi] at hR; have hpref : 0 ≤ 2 * Real.pi * M.lambda m * R :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (M.lambda_pos m).le) hR.le
    rw [assocDistPDF_def, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpref (Real.exp_pos _).le),
      Real.rpow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_neg_pi_sum_le M m R) hpref

/-- Strict positivity of the tier-`m` association probability `γ_m` (Eq. (27)). -/
theorem tierAssocProb_pos {N : ℕ} (M : HCNModel N) (m : Fin N) :
    0 < tierAssocProb M m := by
  rw [tierAssocProb_def]
  refine setIntegral_pos_Ioi_of_pos (integrableOn_assocDistPDF M m) fun R hR ↦ ?_
  rw [assocDistPDF_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) (M.lambda_pos m)) hR)
    (Real.exp_pos _)

end HandoverRatesAndIntegrability

end Papers.arxiv_1501_01450
