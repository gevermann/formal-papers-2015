module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souad Benchaira, Djamel Meraghni,
   Abdelhakim Necir, "Tail product-limit process for truncated data with application to extreme
   value index estimation", arXiv:1507.01548, https://arxiv.org/abs/1507.01548. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_01548.Defs
public import PaperLib.Analysis.Asymptotics.SecondOrderVariation
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Burr Type XII Model and Non-Vacuity of Standing Hypotheses

This module formalizes the Burr Type XII distribution family from Section 4 of Benchaira,
Meraghni, and Necir (`arXiv:1507.01548`), proving that `burrMeasure δ γ` is a continuous
probability distribution supported on `(0, ∞)` with explicit CDF, survival function, tail quantile
function, first-order regular variation of the survival function, second-order regular variation
of the tail quantile function, exact random right-truncation observation probability
$p = \gamma_2 / (\gamma_1 + \gamma_2)$, and observed marginal CDF/survival with harmonic tail
index $\gamma = \gamma_1 \gamma_2 / (\gamma_1 + \gamma_2)$. It also establishes
`standingHypotheses_nonvacuous`, exhibiting concrete Burr distributions and intermediate order
sequence $k(n) = \lfloor n^{1/3} \rfloor$ satisfying all standing hypotheses of the paper under
standard Lean axioms.

## Source correspondence

Corresponds to `main.tex`, Section 4 (`\label{sec4}`), and the
standing assumptions of Sections 1–3.

## Formalization notes

None.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_1507_01548

private noncomputable def burrDensityFun (δ γ x : ℝ) : ℝ :=
  (1 / γ) * x ^ (1 / δ - 1) * (1 + x ^ (1 / δ)) ^ (-δ / γ - 1)

private lemma burrDensityFun_pos {δ γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    0 < burrDensityFun δ γ x := by
  have hpow_pos : 0 < x ^ (1 / δ) := Real.rpow_pos_of_pos hx _
  have hbase_pos : 0 < 1 + x ^ (1 / δ) := by positivity
  dsimp only [burrDensityFun]
  positivity

private lemma burrDensityFun_nonneg {δ γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    0 ≤ burrDensityFun δ γ x :=
  (burrDensityFun_pos hγ hx).le

private lemma hasDerivAt_burrAntideriv {δ γ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -(1 + t ^ (1 / δ)) ^ (-δ / γ)) (burrDensityFun δ γ x) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / δ)) (1 * (1 / δ) * x ^ (1 / δ - 1)) x :=
    (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ (1 / δ)) (1 * (1 / δ) * x ^ (1 / δ - 1)) x :=
    h0.const_add 1
  have hbase_ne : 1 + x ^ (1 / δ) ≠ 0 := by
    have hpow_pos : 0 < x ^ (1 / δ) := Real.rpow_pos_of_pos hx _
    positivity
  have h2 := h1.rpow_const (p := -δ / γ) (Or.inl hbase_ne)
  convert h2.neg using 1
  dsimp only [burrDensityFun]
  field_simp [hδ.ne']

private lemma continuousWithinAt_burrAntideriv {δ γ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) :
    ContinuousWithinAt (fun t : ℝ ↦ -(1 + t ^ (1 / δ)) ^ (-δ / γ)) (Ici a) a := by
  have hpow_cont : Continuous (fun t : ℝ ↦ t ^ (1 / δ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hδ).le
  have hbase_pos : 1 + a ^ (1 / δ) ≠ 0 := by
    have hpow_nn : 0 ≤ a ^ (1 / δ) := Real.rpow_nonneg ha _
    linarith
  have hcont : ContinuousAt (fun t : ℝ ↦ -(1 + t ^ (1 / δ)) ^ (-δ / γ)) a :=
    ((continuousAt_const.add hpow_cont.continuousAt).rpow_const (Or.inl hbase_pos)).neg
  exact hcont.continuousWithinAt

private lemma tendsto_burrAntideriv_atTop {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ ↦ -(1 + t ^ (1 / δ)) ^ (-δ / γ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 + t ^ (1 / δ)) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_rpow_atTop (one_div_pos.mpr hδ))
  have h2 : Tendsto (fun t : ℝ ↦ (1 + t ^ (1 / δ)) ^ (-δ / γ)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (div_pos hδ hγ)).comp h1).congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [neg_div]
  simpa only [neg_zero] using h2.neg

private lemma integrableOn_burrDensityFun_Ioi {δ γ a : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (ha : 0 ≤ a) : IntegrableOn (burrDensityFun δ γ) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_burrAntideriv hδ ha)
    (fun _ hx ↦ hasDerivAt_burrAntideriv hδ (ha.trans_lt hx))
    (fun _ hx ↦ burrDensityFun_nonneg hγ (ha.trans_lt hx))
    (tendsto_burrAntideriv_atTop hδ hγ)

private lemma integral_burrDensityFun_Ioi {δ γ a : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (ha : 0 ≤ a) :
    ∫ x in Ioi a, burrDensityFun δ γ x = (1 + a ^ (1 / δ)) ^ (-δ / γ) := by
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_burrAntideriv hδ ha)
    (fun _ hx ↦ hasDerivAt_burrAntideriv hδ (ha.trans_lt hx))
    (fun _ hx ↦ burrDensityFun_nonneg hγ (ha.trans_lt hx))
    (tendsto_burrAntideriv_atTop hδ hγ)
  simpa only [zero_sub, neg_neg] using hint

private lemma burrMeasure_Ioi {δ γ a : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (ha : 0 ≤ a) :
    burrMeasure δ γ (Ioi a) = ENNReal.ofReal ((1 + a ^ (1 / δ)) ^ (-δ / γ)) := by
  rw [burrMeasure_def, withDensity_apply _ measurableSet_Ioi]
  have hcongr : ∫⁻ x in Ioi a,
      (if 0 < x then
        ENNReal.ofReal ((1 / γ) * x ^ (1 / δ - 1) * (1 + x ^ (1 / δ)) ^ (-δ / γ - 1))
      else 0) ∂volume =
      ∫⁻ x in Ioi a, ENNReal.ofReal (burrDensityFun δ γ x) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_lt hx) h]
    rfl
  rw [hcongr, ← integral_burrDensityFun_Ioi hδ hγ ha]
  refine (ofReal_integral_eq_lintegral_ofReal (integrableOn_burrDensityFun_Ioi hδ hγ ha) ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact burrDensityFun_nonneg hγ (ha.trans_lt hx)

/-- The Burr Type XII measure assigns zero mass to `(-∞, 0]`. -/
theorem burrMeasure_Iic_zero (δ γ : ℝ) : burrMeasure δ γ (Iic 0) = 0 := by
  rw [burrMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine (setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0) fun x hx ↦ ?_).trans ?_
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
  · simp

/-- The Burr Type XII measure has no atoms. -/
theorem nullSingletonClass_burrMeasure (δ γ : ℝ) : NullSingletonClass (burrMeasure δ γ) := by
  refine ⟨fun x ↦ ?_⟩
  rw [burrMeasure_def]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- For `δ > 0` and `γ > 0`, `burrMeasure δ γ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_burrMeasure {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    IsProbabilityMeasure (burrMeasure δ γ) := by
  refine ⟨?_⟩
  have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
  have hIoi : burrMeasure δ γ (Ioi 0) = 1 := by
    rw [burrMeasure_Ioi hδ hγ le_rfl, Real.zero_rpow (one_div_pos.mpr hδ).ne', add_zero,
      Real.one_rpow, ENNReal.ofReal_one]
  rw [huniv, measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, burrMeasure_Iic_zero,
    zero_add, hIoi]

/-- The cumulative distribution function of `burrMeasure δ γ` is continuous when `δ, γ > 0`. -/
theorem continuous_cdf_burrMeasure {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    Continuous (cdf (burrMeasure δ γ)) :=
  @Measure.continuous_cdf_of_noAtoms (burrMeasure δ γ)
    (isProbabilityMeasure_burrMeasure hδ hγ) (nullSingletonClass_burrMeasure δ γ)

/-- Closed-form cumulative distribution function of `burrMeasure δ γ` for `δ, γ > 0`. -/
theorem cdf_burrMeasure {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : ℝ) :
    cdf (burrMeasure δ γ) x = if x ≤ 0 then 0 else 1 - (1 + x ^ (1 / δ)) ^ (-δ / γ) := by
  have := isProbabilityMeasure_burrMeasure hδ hγ
  split_ifs with hx
  · rw [cdf_eq_real, measureReal_def,
      measure_mono_null (Iic_subset_Iic.mpr hx) (burrMeasure_Iic_zero δ γ), ENNReal.toReal_zero]
  · have hx_pos : 0 < x := lt_of_not_ge hx
    have hIoi := Measure.measureReal_Ioi_eq_one_sub_cdf (burrMeasure δ γ) x
    have hval : (burrMeasure δ γ).real (Ioi x) = (1 + x ^ (1 / δ)) ^ (-δ / γ) := by
      rw [measureReal_def, burrMeasure_Ioi hδ hγ hx_pos.le, ENNReal.toReal_ofReal (by positivity)]
    linarith

/-- Closed-form survival function of `burrMeasure δ γ` for `x ≥ 0`. -/
theorem survivalFun_cdf_burrMeasure {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) {x : ℝ} (hx : 0 ≤ x) :
    survivalFun (cdf (burrMeasure δ γ)) x = (1 + x ^ (1 / δ)) ^ (-δ / γ) := by
  rw [survivalFun_apply, cdf_burrMeasure hδ hγ x]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, sub_zero,
      Real.zero_rpow (one_div_pos.mpr hδ).ne', add_zero, Real.one_rpow]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_pos.not_ge]
    ring

/-- Closed-form tail quantile function `U(t) = (t ^ (γ / δ) - 1) ^ δ` of `burrMeasure δ γ` for
`t > 1`. -/
theorem tailQuantile_burrMeasure {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) {t : ℝ} (ht : 1 < t) :
    tailQuantile (burrMeasure δ γ) t = (t ^ (γ / δ) - 1) ^ δ := by
  rw [tailQuantile_apply]
  have hu_mem : 1 - 1 / t ∈ Ioo (0 : ℝ) 1 := by
    have ht_pos : 0 < t := zero_lt_one.trans ht
    exact ⟨sub_pos.mpr ((div_lt_one ht_pos).mpr ht), sub_lt_self 1 (one_div_pos.mpr ht_pos)⟩
  set q : ℝ := (t ^ (γ / δ) - 1) ^ δ
  have hbase : 0 < t ^ (γ / δ) - 1 := sub_pos.mpr (Real.one_lt_rpow ht (div_pos hγ hδ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hbase δ
  have hcdf_q : cdf (burrMeasure δ γ) q = 1 - 1 / t := by
    rw [cdf_burrMeasure hδ hγ q, ite_eq_right_iff.mpr fun h ↦ absurd h hq_pos.not_ge]
    have hq_pow : q ^ (1 / δ) = t ^ (γ / δ) - 1 := by
      dsimp only [q]
      rw [← Real.rpow_mul hbase.le, mul_one_div_cancel hδ.ne', Real.rpow_one]
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [hq_pow, add_sub_cancel, ← Real.rpow_mul ht_pos.le,
      show (γ / δ) * (-δ / γ) = -1 by field_simp [hδ.ne', hγ.ne'], Real.rpow_neg_one, one_div]
  have hmono : StrictMonoOn (cdf (burrMeasure δ γ)) (cdf (burrMeasure δ γ) ⁻¹' Ioo 0 1) := by
    intro a ha b hb hab
    have ha_pos : 0 < a := by
      by_contra ha_le
      have h0 : cdf (burrMeasure δ γ) a = 0 := by
        rw [cdf_burrMeasure hδ hγ a, ite_eq_left_iff.mpr fun h ↦ absurd (not_lt.mp ha_le) h]
      have hmem := ha
      rw [mem_preimage, h0] at hmem
      exact (lt_irrefl (0 : ℝ)) hmem.1
    have hb_pos : 0 < b := ha_pos.trans hab
    rw [cdf_burrMeasure hδ hγ a, ite_eq_right_iff.mpr fun h ↦ absurd h ha_pos.not_ge,
      cdf_burrMeasure hδ hγ b, ite_eq_right_iff.mpr fun h ↦ absurd h hb_pos.not_ge]
    have hpow : a ^ (1 / δ) < b ^ (1 / δ) :=
      Real.rpow_lt_rpow ha_pos.le hab (one_div_pos.mpr hδ)
    have hneg : -δ / γ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) hγ
    have h1a : 0 < 1 + a ^ (1 / δ) := by positivity
    have h2 : (1 + b ^ (1 / δ)) ^ (-δ / γ) < (1 + a ^ (1 / δ)) ^ (-δ / γ) :=
      Real.rpow_lt_rpow_of_neg h1a (by linarith) hneg
    linarith
  exact Measure.quantile_eq_of_cdf_eq (burrMeasure δ γ) hmono hcdf_q hu_mem

/-- First-order regular variation of the Burr Type XII survival function with index `-1 / γ`. -/
theorem isRegularlyVarying_survivalFun_burrMeasure {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    IsRegularlyVarying (survivalFun (cdf (burrMeasure δ γ))) (-1 / γ) := by
  have heq : survivalFun (cdf (burrMeasure δ γ)) ~[atTop] fun x : ℝ ↦ x ^ (-1 / γ) := by
    rw [isEquivalent_iff_tendsto_one
      (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ (Real.rpow_pos_of_pos hx _).ne')]
    have hlim : Tendsto (fun x : ℝ ↦ (x ^ (-1 / δ) + 1) ^ (-δ / γ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ (-1 / δ)) atTop (𝓝 0) := by
        simpa only [neg_div] using tendsto_rpow_neg_atTop (one_div_pos.mpr hδ)
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-1 / δ) + 1) atTop (𝓝 1) := by
        simpa only [zero_add] using h0.add_const 1
      have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (-δ / γ)) 1 :=
        Real.continuousAt_rpow_const 1 (-δ / γ) (Or.inl one_ne_zero)
      have hres := hcont.tendsto.comp h1
      rwa [Real.one_rpow] at hres
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Pi.div_def]
    rw [survivalFun_cdf_burrMeasure hδ hγ hx.le]
    have hpow_den : x ^ (-1 / γ) = (x ^ (1 / δ)) ^ (-δ / γ) := by
      rw [← Real.rpow_mul hx.le]
      congr 1
      field_simp [hδ.ne']
    have hpow_pos : 0 < x ^ (1 / δ) := Real.rpow_pos_of_pos hx _
    have hbase_nn : 0 ≤ 1 + x ^ (1 / δ) := by positivity
    rw [hpow_den, ← Real.div_rpow hbase_nn hpow_pos.le, add_div, div_self hpow_pos.ne',
      one_div, ← Real.rpow_neg hx.le, neg_div]
  exact (isRegularlyVarying_rpow (-1 / γ)).of_isEquivalent heq

/-- Second-order regular variation of the Burr Type XII tail quantile function `U(t)` with
first-order index `γ`, second-order index `-γ / δ`, and auxiliary function
`A(t) = γ * t ^ (-γ / δ)`. -/
theorem hasSecondOrderRegularVariation_tailQuantile_burrMeasure {δ γ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) :
    HasSecondOrderRegularVariation (tailQuantile (burrMeasure δ γ)) γ (-γ / δ)
      (fun t ↦ γ * t ^ (-γ / δ)) := by
  let A : ℝ → ℝ := fun t ↦ γ * t ^ (-γ / δ)
  have hτ : -γ / δ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hγ.ne') hδ.ne'
  have hA_ne : ∀ᶠ t in atTop, A t ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
      mul_ne_zero hγ.ne' (Real.rpow_pos_of_pos ht _).ne'
  have hA_rv : IsRegularlyVarying (fun t ↦ |A t|) (-γ / δ) := by
    have hbase : IsRegularlyVarying (fun t : ℝ ↦ t ^ (-γ / δ) * γ) (-γ / δ) :=
      (isSlowlyVarying_const hγ).rpow_mul (-γ / δ)
    refine hbase.congr ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [A]
    rw [abs_of_pos (mul_pos hγ (Real.rpow_pos_of_pos ht _)), mul_comm]
  have hA_div : ∀ x > 0, Tendsto (fun t ↦ A (x * t) / A t) atTop (𝓝 (x ^ (-γ / δ))) := by
    intro x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [A]
    rw [Real.mul_rpow hx.le ht.le]
    field_simp [hγ.ne', (Real.rpow_pos_of_pos ht _).ne']
  have hA0 : Tendsto A atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ γ * t ^ (-γ / δ)) atTop (𝓝 (γ * 0)) :=
      ((tendsto_rpow_neg_atTop (div_pos hγ hδ)).const_mul γ).congr fun t ↦ by
        rw [neg_div]
    simpa only [mul_zero] using h0
  have hrem : Tendsto (fun t : ℝ ↦ (tailQuantile (burrMeasure δ γ) t / (1 * t ^ γ) - 1) / A t)
      atTop (𝓝 (1 / (-γ / δ))) := by
    let ds : ℝ → ℝ := dslope (fun v : ℝ ↦ v ^ δ) 1
    have h_d1 : HasDerivAt (fun v : ℝ ↦ v ^ δ) (1 * δ * (1 : ℝ) ^ (δ - 1)) 1 :=
      (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
    have hds_val : ds 1 = δ := by
      dsimp only [ds]
      rw [dslope_same, h_d1.deriv]
      simp
    have hv_lim : Tendsto (fun t : ℝ ↦ 1 - t ^ (-γ / δ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ t ^ (-γ / δ)) atTop (𝓝 0) := by
        simpa only [neg_div] using tendsto_rpow_neg_atTop (div_pos hγ hδ)
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hds_lim : Tendsto (fun t : ℝ ↦ -(1 / γ) * ds (1 - t ^ (-γ / δ))) atTop
        (𝓝 (-(1 / γ) * δ)) := by
      have hcomp := (continuousAt_dslope_same.mpr h_d1.differentiableAt).tendsto.comp hv_lim
      dsimp only [ds] at hds_val
      rw [hds_val] at hcomp
      exact hcomp.const_mul (-(1 / γ))
    have hlim_eq : -(1 / γ) * δ = 1 / (-γ / δ) := by
      field_simp [hγ.ne', hδ.ne']
    rw [hlim_eq] at hds_lim
    refine hds_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have hpow_pos : 0 < t ^ (γ / δ) := Real.rpow_pos_of_pos ht_pos _
    have hsub_nn : 0 ≤ t ^ (γ / δ) - 1 := sub_nonneg.mpr (Real.one_lt_rpow ht (div_pos hγ hδ)).le
    have h_ratio : tailQuantile (burrMeasure δ γ) t / (1 * t ^ γ) = (1 - t ^ (-γ / δ)) ^ δ := by
      rw [tailQuantile_burrMeasure hδ hγ ht, one_mul]
      have h_tγ : t ^ γ = (t ^ (γ / δ)) ^ δ := by
        rw [← Real.rpow_mul ht_pos.le, div_mul_cancel₀ _ hδ.ne']
      rw [h_tγ, ← Real.div_rpow hsub_nn hpow_pos.le, sub_div, div_self hpow_pos.ne',
        one_div, ← Real.rpow_neg ht_pos.le, neg_div]
    have h_dslope : (1 - t ^ (-γ / δ)) ^ δ - 1 = (-(t ^ (-γ / δ))) * ds (1 - t ^ (-γ / δ)) := by
      have hs := sub_smul_dslope (fun v : ℝ ↦ v ^ δ) 1 (1 - t ^ (-γ / δ))
      simpa only [sub_sub_cancel_left, smul_eq_mul, Real.one_rpow] using hs.symm
    have h_pow_ne : t ^ (-γ / δ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    dsimp only [A]
    rw [h_ratio, h_dslope]
    field_simp [hγ.ne', h_pow_ne]
  exact hasSecondOrderRegularVariation_of_tendsto_div_rpow_sub_one_div_aux
    hτ hA_ne hA_rv hA_div hA0 zero_lt_one hrem

private lemma burrMeasure_Ici {δ γ x : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    burrMeasure δ γ (Ici x) =
      if x ≤ 0 then 1 else ENNReal.ofReal ((1 + x ^ (1 / δ)) ^ (-δ / γ)) := by
  have := isProbabilityMeasure_burrMeasure hδ hγ
  split_ifs with hx
  · have hsub : Ioi (0 : ℝ) ⊆ Ici x := fun y hy ↦ hx.trans hy.le
    have h1 : (1 : ℝ≥0∞) ≤ burrMeasure δ γ (Ici x) := by
      have hIoi : burrMeasure δ γ (Ioi 0) = 1 := by
        rw [burrMeasure_Ioi hδ hγ le_rfl, Real.zero_rpow (one_div_pos.mpr hδ).ne', add_zero,
          Real.one_rpow, ENNReal.ofReal_one]
      exact hIoi.symm.trans_le (measure_mono hsub)
    exact le_antisymm (prob_le_one) h1
  · have hx_pos : 0 < x := lt_of_not_ge hx
    have hae : Ioi x =ᵐ[burrMeasure δ γ] Ici x :=
      Ioi_ae_eq_Ici' ((nullSingletonClass_burrMeasure δ γ).measure_singleton x)
    rw [← measure_congr hae, burrMeasure_Ioi hδ hγ hx_pos.le]

private lemma burrMeasure_lintegral_Ici_Ioi {δ γ₁ γ₂ a : ℝ}
    (hδ : 0 < δ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (ha : 0 ≤ a) :
    ∫⁻ x in Ioi a, burrMeasure δ γ₂ (Ici x) ∂(burrMeasure δ γ₁) =
      ENNReal.ofReal ((γ₂ / (γ₁ + γ₂)) * (1 + a ^ (1 / δ)) ^ (-δ / harmonicTailIndex γ₁ γ₂)) := by
  let gY : ℝ → ℝ≥0∞ := fun x ↦
    if x ≤ 0 then 1 else ENNReal.ofReal ((1 + x ^ (1 / δ)) ^ (-δ / γ₂))
  have hgY_meas : Measurable gY := by
    refine Measurable.ite (measurableSet_Iic) measurable_const ?_
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.add (measurable_id.pow_const _)).pow_const _)
  have hgY_eq : ∀ x, burrMeasure δ γ₂ (Ici x) = gY x := fun x ↦ burrMeasure_Ici hδ hγ₂
  simp_rw [hgY_eq]
  let fX : ℝ → ℝ≥0∞ := fun x ↦
    if 0 < x then
      ENNReal.ofReal ((1 / γ₁) * x ^ (1 / δ - 1) * (1 + x ^ (1 / δ)) ^ (-δ / γ₁ - 1))
    else 0
  have hfX_meas : Measurable fX := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_id.pow_const _)).mul
        ((measurable_const.add (measurable_id.pow_const _)).pow_const _))
  have hdef : burrMeasure δ γ₁ = volume.withDensity fX := burrMeasure_def δ γ₁
  rw [hdef, setLIntegral_withDensity_eq_setLIntegral_mul _ hfX_meas hgY_meas measurableSet_Ioi]
  let γ := harmonicTailIndex γ₁ γ₂
  have hγ : 0 < γ := by
    dsimp only [γ]
    rw [harmonicTailIndex_apply]
    positivity
  have hprod : ∫⁻ x in Ioi a, (fX * gY) x ∂volume =
      ∫⁻ x in Ioi a, ENNReal.ofReal ((γ₂ / (γ₁ + γ₂)) * burrDensityFun δ γ x) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := ha.trans_lt hx
    dsimp only [Pi.mul_apply, fX, gY]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx_pos.not_ge]
    have hpow_nn : 0 ≤ (1 + x ^ (1 / δ)) ^ (-δ / γ₂) := by positivity
    have hdens_nn : 0 ≤ (1 / γ₁) * x ^ (1 / δ - 1) * (1 + x ^ (1 / δ)) ^ (-δ / γ₁ - 1) := by
      have hpow_pos : 0 < x ^ (1 / δ) := Real.rpow_pos_of_pos hx_pos _
      have hbase_pos : 0 < 1 + x ^ (1 / δ) := by positivity
      positivity
    rw [← ENNReal.ofReal_mul hdens_nn]
    congr 1
    have hbase_pos : 0 < 1 + x ^ (1 / δ) := by
      have hpow_pos : 0 < x ^ (1 / δ) := Real.rpow_pos_of_pos hx_pos _
      positivity
    dsimp only [burrDensityFun, γ]
    rw [harmonicTailIndex_apply]
    have hsum_pos : 0 < γ₁ + γ₂ := add_pos hγ₁ hγ₂
    calc ((1 / γ₁) * x ^ (1 / δ - 1) * (1 + x ^ (1 / δ)) ^ (-δ / γ₁ - 1)) *
          (1 + x ^ (1 / δ)) ^ (-δ / γ₂)
        = (1 / γ₁) * x ^ (1 / δ - 1) *
            ((1 + x ^ (1 / δ)) ^ (-δ / γ₁ - 1) * (1 + x ^ (1 / δ)) ^ (-δ / γ₂)) := by ring
      _ = (1 / γ₁) * x ^ (1 / δ - 1) *
            (1 + x ^ (1 / δ)) ^ ((-δ / γ₁ - 1) + (-δ / γ₂)) := by
          rw [← Real.rpow_add hbase_pos]
      _ = (γ₂ / (γ₁ + γ₂)) *
            ((1 / (γ₁ * γ₂ / (γ₁ + γ₂))) * x ^ (1 / δ - 1) *
              (1 + x ^ (1 / δ)) ^ (-δ / (γ₁ * γ₂ / (γ₁ + γ₂)) - 1)) := by
          have hexp : (-δ / γ₁ - 1) + (-δ / γ₂) = -δ / (γ₁ * γ₂ / (γ₁ + γ₂)) - 1 := by
            field_simp [hγ₁.ne', hγ₂.ne', hsum_pos.ne']
            ring
          have hcoef : (1 / γ₁) = (γ₂ / (γ₁ + γ₂)) * (1 / (γ₁ * γ₂ / (γ₁ + γ₂))) := by
            field_simp [hγ₁.ne', hγ₂.ne', hsum_pos.ne']
          rw [hexp, hcoef]
          ring
  rw [hprod]
  have hint_const : IntegrableOn (fun x ↦ (γ₂ / (γ₁ + γ₂)) * burrDensityFun δ γ x) (Ioi a) :=
    (integrableOn_burrDensityFun_Ioi hδ hγ ha).const_mul (γ₂ / (γ₁ + γ₂))
  have hint_val : ∫ x in Ioi a, (γ₂ / (γ₁ + γ₂)) * burrDensityFun δ γ x =
      (γ₂ / (γ₁ + γ₂)) * (1 + a ^ (1 / δ)) ^ (-δ / γ) := by
    rw [integral_const_mul, integral_burrDensityFun_Ioi hδ hγ ha]
  rw [← hint_val]
  refine (ofReal_integral_eq_lintegral_ofReal hint_const ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (div_nonneg hγ₂.le (add_pos hγ₁ hγ₂).le)
    (burrDensityFun_nonneg hγ (ha.trans_lt hx))

/-- Random right-truncation observation probability `P(X ≤ Y) = γ₂ / (γ₁ + γ₂)` for two Burr
Type XII distributions sharing shape parameter `δ`. -/
theorem truncationProb_burrMeasure {δ γ₁ γ₂ : ℝ} (hδ : 0 < δ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    truncationProb (burrMeasure δ γ₁) (burrMeasure δ γ₂) = γ₂ / (γ₁ + γ₂) := by
  rw [truncationProb_def, measureReal_def]
  have := isProbabilityMeasure_burrMeasure hδ hγ₁
  have := isProbabilityMeasure_burrMeasure hδ hγ₂
  have hs : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
    measurableSet_le measurable_fst measurable_snd
  rw [Measure.prod_apply hs]
  have hpre : ∀ x : ℝ, Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 ≤ q.2} = Ici x := fun x ↦ rfl
  simp_rw [hpre]
  have hsplit : ∫⁻ x, burrMeasure δ γ₂ (Ici x) ∂(burrMeasure δ γ₁) =
      ∫⁻ x in Iic 0, burrMeasure δ γ₂ (Ici x) ∂(burrMeasure δ γ₁) +
        ∫⁻ x in Ioi 0, burrMeasure δ γ₂ (Ici x) ∂(burrMeasure δ γ₁) := by
    rw [← setLIntegral_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm,
      lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
  rw [hsplit, setLIntegral_measure_zero (Iic 0) _ (burrMeasure_Iic_zero δ γ₁), zero_add,
    burrMeasure_lintegral_Ici_Ioi hδ hγ₁ hγ₂ le_rfl,
    Real.zero_rpow (one_div_pos.mpr hδ).ne', add_zero, Real.one_rpow, mul_one,
    ENNReal.toReal_ofReal (div_nonneg hγ₂.le (add_pos hγ₁ hγ₂).le)]

/-- Closed-form observed marginal survival function of `X` under Burr Type XII random
right-truncation (`x ≥ 0`). -/
theorem observedXSurvival_burrMeasure {δ γ₁ γ₂ : ℝ} (hδ : 0 < δ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ} (hx : 0 ≤ x) :
    observedXSurvival (burrMeasure δ γ₁) (burrMeasure δ γ₂) x =
      (1 + x ^ (1 / δ)) ^ (-δ / harmonicTailIndex γ₁ γ₂) := by
  rw [observedXSurvival_apply, truncationProb_burrMeasure hδ hγ₁ hγ₂]
  have := isProbabilityMeasure_burrMeasure hδ hγ₁
  have := isProbabilityMeasure_burrMeasure hδ hγ₂
  have hmeas_int : ∫ z in Ioi x, survivalFun (cdf (burrMeasure δ γ₂)) z ∂(burrMeasure δ γ₁) =
      (γ₂ / (γ₁ + γ₂)) * (1 + x ^ (1 / δ)) ^ (-δ / harmonicTailIndex γ₁ γ₂) := by
    have hint : IntegrableOn (survivalFun (cdf (burrMeasure δ γ₂)))
        (Ioi x) (burrMeasure δ γ₁) := by
      rw [survivalFun_def]
      refine IntegrableOn.of_bound (measure_lt_top _ _) ?_ 1 ?_
      · exact (continuous_const.sub (continuous_cdf_burrMeasure hδ hγ₂)).aestronglyMeasurable
      · filter_upwards with z
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))]
        linarith [cdf_nonneg (burrMeasure δ γ₂) z]
    have hofReal : ENNReal.ofReal
        (∫ z in Ioi x, survivalFun (cdf (burrMeasure δ γ₂)) z ∂(burrMeasure δ γ₁)) =
        ∫⁻ z in Ioi x, ENNReal.ofReal (survivalFun (cdf (burrMeasure δ γ₂)) z)
          ∂(burrMeasure δ γ₁) := by
      refine ofReal_integral_eq_lintegral_ofReal hint ?_
      filter_upwards with z
      rw [survivalFun_apply]
      exact sub_nonneg.mpr (cdf_le_one _ _)
    have hl_eq : ∫⁻ z in Ioi x, ENNReal.ofReal (survivalFun (cdf (burrMeasure δ γ₂)) z)
        ∂(burrMeasure δ γ₁) =
        ∫⁻ z in Ioi x, burrMeasure δ γ₂ (Ici z) ∂(burrMeasure δ γ₁) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      rw [survivalFun_cdf_burrMeasure hδ hγ₂ (hx.trans hz.le), burrMeasure_Ici hδ hγ₂,
        ite_eq_right_iff.mpr fun h ↦ absurd h (hx.trans_lt hz).not_ge]
    rw [hl_eq, burrMeasure_lintegral_Ici_Ioi hδ hγ₁ hγ₂ hx] at hofReal
    have h_res := congrArg ENNReal.toReal hofReal
    have h_lhs_nn : 0 ≤ ∫ z in Ioi x, survivalFun (cdf (burrMeasure δ γ₂)) z
        ∂(burrMeasure δ γ₁) := by
      refine setIntegral_nonneg measurableSet_Ioi fun z _ ↦ ?_
      rw [survivalFun_apply]
      exact sub_nonneg.mpr (cdf_le_one _ _)
    rw [ENNReal.toReal_ofReal h_lhs_nn, ENNReal.toReal_ofReal (by positivity)] at h_res
    exact h_res
  rw [hmeas_int]
  have hp_ne : γ₂ / (γ₁ + γ₂) ≠ 0 := div_ne_zero hγ₂.ne' (add_pos hγ₁ hγ₂).ne'
  field_simp [hp_ne]

/-- Closed-form observed marginal CDF of `X` under Burr Type XII random right-truncation. -/
theorem observedXCdf_burrMeasure {δ γ₁ γ₂ : ℝ} (hδ : 0 < δ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (x : ℝ) :
    observedXCdf (burrMeasure δ γ₁) (burrMeasure δ γ₂) x =
      if x ≤ 0 then 0 else 1 - (1 + x ^ (1 / δ)) ^ (-δ / harmonicTailIndex γ₁ γ₂) := by
  rw [observedXCdf_apply]
  split_ifs with hx
  · rw [Ioc_eq_empty (not_lt.mpr hx), setIntegral_empty, mul_zero]
  · have hx_pos : 0 < x := lt_of_not_ge hx
    have := isProbabilityMeasure_burrMeasure hδ hγ₁
    have := isProbabilityMeasure_burrMeasure hδ hγ₂
    have hint0 : IntegrableOn (survivalFun (cdf (burrMeasure δ γ₂))) (Ioi 0)
        (burrMeasure δ γ₁) := by
      rw [survivalFun_def]
      refine IntegrableOn.of_bound (measure_lt_top _ _) ?_ 1 ?_
      · exact (continuous_const.sub (continuous_cdf_burrMeasure hδ hγ₂)).aestronglyMeasurable
      · filter_upwards with z
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))]
        linarith [cdf_nonneg (burrMeasure δ γ₂) z]
    have hsplit : ∫ z in Ioi (0 : ℝ), survivalFun (cdf (burrMeasure δ γ₂)) z ∂(burrMeasure δ γ₁) =
        ∫ z in Ioc 0 x, survivalFun (cdf (burrMeasure δ γ₂)) z ∂(burrMeasure δ γ₁) +
          ∫ z in Ioi x, survivalFun (cdf (burrMeasure δ γ₂)) z ∂(burrMeasure δ γ₁) := by
      rw [← Ioc_union_Ioi_eq_Ioi hx_pos.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint0.mono_set Ioc_subset_Ioi_self) (hint0.mono_set (Ioi_subset_Ioi hx_pos.le))]
    have hS0 := observedXSurvival_burrMeasure hδ hγ₁ hγ₂ (le_refl (0 : ℝ))
    have hSx := observedXSurvival_burrMeasure hδ hγ₁ hγ₂ hx_pos.le
    rw [observedXSurvival_apply] at hS0 hSx
    rw [Real.zero_rpow (one_div_pos.mpr hδ).ne', add_zero, Real.one_rpow] at hS0
    have h_eq : (truncationProb (burrMeasure δ γ₁) (burrMeasure δ γ₂))⁻¹ *
        ∫ z in Ioc 0 x, survivalFun (cdf (burrMeasure δ γ₂)) z ∂(burrMeasure δ γ₁) =
        (truncationProb (burrMeasure δ γ₁) (burrMeasure δ γ₂))⁻¹ *
          ∫ z in Ioi 0, survivalFun (cdf (burrMeasure δ γ₂)) z ∂(burrMeasure δ γ₁) -
          (truncationProb (burrMeasure δ γ₁) (burrMeasure δ γ₂))⁻¹ *
            ∫ z in Ioi x, survivalFun (cdf (burrMeasure δ γ₂)) z ∂(burrMeasure δ γ₁) := by
      rw [hsplit]; ring
    rw [h_eq, hS0, hSx]

private lemma cdf_map_fst_cond_burrMeasure {δ γ₁ γ₂ : ℝ} (hδ : 0 < δ) (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (x : ℝ) :
    cdf ((cond ((burrMeasure δ γ₁).prod (burrMeasure δ γ₂)) {q : ℝ × ℝ | q.1 ≤ q.2}).map Prod.fst)
        x =
      cdf (burrMeasure δ (harmonicTailIndex γ₁ γ₂)) x := by
  let μX := burrMeasure δ γ₁
  let μY := burrMeasure δ γ₂
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ≤ q.2}
  have := isProbabilityMeasure_burrMeasure hδ hγ₁
  have := isProbabilityMeasure_burrMeasure hδ hγ₂
  have hs : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have hp_pos : 0 < truncationProb μX μY := by
    rw [truncationProb_burrMeasure hδ hγ₁ hγ₂]
    positivity
  have hS_ne0 : (μX.prod μY) S ≠ 0 := by
    intro h0
    rw [truncationProb_def, measureReal_def, h0, ENNReal.toReal_zero] at hp_pos
    exact (lt_irrefl (0 : ℝ)) hp_pos
  have hcond_prob : IsProbabilityMeasure (cond (μX.prod μY) S) :=
    cond_isProbabilityMeasure hS_ne0
  rw [Measure.cdf_map _ _ measurable_fst.aemeasurable x, measureReal_def,
    cond_apply hs (μX.prod μY) (Prod.fst ⁻¹' Iic x), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← truncationProb_def]
  have hγ : 0 < harmonicTailIndex γ₁ γ₂ := by
    rw [harmonicTailIndex_apply]
    positivity
  rw [cdf_burrMeasure hδ hγ x, ← observedXCdf_burrMeasure hδ hγ₁ hγ₂ x, observedXCdf_apply]
  congr 1
  have hinter : S ∩ Prod.fst ⁻¹' Iic x = {q : ℝ × ℝ | q.1 ≤ q.2 ∧ q.1 ≤ x} := rfl
  rw [Measure.prod_apply (hs.inter (measurable_fst measurableSet_Iic)), hinter]
  have hsec : ∀ z : ℝ,
      Prod.mk z ⁻¹' {q : ℝ × ℝ | q.1 ≤ q.2 ∧ q.1 ≤ x} = if z ≤ x then Ici z else ∅ := by
    intro z
    ext y
    by_cases hz : z ≤ x <;> simp [hz]
  have hlint_split :
      ∫⁻ z, μY (Prod.mk z ⁻¹' {q : ℝ × ℝ | q.1 ≤ q.2 ∧ q.1 ≤ x}) ∂μX =
        ∫⁻ z in Ioc 0 x, μY (Ici z) ∂μX := by
    have hcongr1 :
        ∫⁻ z, μY (Prod.mk z ⁻¹' {q : ℝ × ℝ | q.1 ≤ q.2 ∧ q.1 ≤ x}) ∂μX =
          ∫⁻ z in Iic x, μY (Ici z) ∂μX := by
      rw [← lintegral_indicator measurableSet_Iic]
      refine lintegral_congr fun z ↦ ?_
      rw [hsec z]
      by_cases hz : z ≤ x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, indicator_of_mem hz]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, measure_empty, indicator_of_notMem hz]
    rw [hcongr1]
    rcases le_or_gt x 0 with hx | hx
    · rw [Ioc_eq_empty (not_lt.mpr hx), setLIntegral_empty]
      exact setLIntegral_measure_zero (Iic x) _ (measure_mono_null (Iic_subset_Iic.mpr hx)
        (burrMeasure_Iic_zero δ γ₁))
    · have hIic : Iic x = Iic 0 ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx.le).symm
      rw [hIic, lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
        setLIntegral_measure_zero (Iic 0) _ (burrMeasure_Iic_zero δ γ₁), zero_add]
  rw [hlint_split]
  have hint_surv : IntegrableOn (survivalFun (cdf μY)) (Ioc 0 x) μX := by
    rw [survivalFun_def]
    refine IntegrableOn.of_bound (measure_lt_top _ _) ?_ 1 ?_
    · exact (continuous_const.sub (continuous_cdf_burrMeasure hδ hγ₂)).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))]
      linarith [cdf_nonneg μY z]
  have hofReal : ENNReal.ofReal (∫ z in Ioc 0 x, survivalFun (cdf μY) z ∂μX) =
      ∫⁻ z in Ioc 0 x, μY (Ici z) ∂μX := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_surv]
    · refine setLIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      rw [survivalFun_cdf_burrMeasure hδ hγ₂ hz.1.le, burrMeasure_Ici hδ hγ₂,
        ite_eq_right_iff.mpr fun h ↦ absurd h hz.1.not_ge]
    · filter_upwards with z
      rw [survivalFun_apply]
      exact sub_nonneg.mpr (cdf_le_one _ _)
  rw [← hofReal, ENNReal.toReal_ofReal]
  refine setIntegral_nonneg measurableSet_Ioc fun z _ ↦ ?_
  rw [survivalFun_apply]
  exact sub_nonneg.mpr (cdf_le_one _ _)

/-- Non-vacuity of all standing assumptions in Benchaira–Meraghni–Necir (`arXiv:1507.01548`):
exhibits Burr Type XII distributions (`δ = 1`, `γ₁ = 1`, `γ₂ = 4`) and intermediate order
sequence `k(n) = ⌊n^(1/3)⌋` satisfying the second-order regular variation conditions,
`γ₁ < γ₂`, `0 < truncationProb μX μY`, and `√(k n) * A₀(n / k n) → 0`. -/
theorem standingHypotheses_nonvacuous :
    ∃ (μX μY : Measure ℝ) (γ₁ γ₂ τ₁ τ₂ : ℝ) (A_F A_G : ℝ → ℝ) (k : ℕ → ℕ),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      NullSingletonClass μX ∧ NullSingletonClass μY ∧
      μX (Iic 0) = 0 ∧ μY (Iic 0) = 0 ∧
      0 < γ₁ ∧ 0 < γ₂ ∧ γ₁ < γ₂ ∧ τ₁ < 0 ∧ τ₂ < 0 ∧
      Measurable A_F ∧ Measurable A_G ∧
      HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F ∧
      HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G ∧
      0 < truncationProb μX μY ∧
      (∀ᶠ n in atTop, 1 < k n ∧ k n < n) ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) ∧
      ∀ A₀ : ℝ → ℝ,
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX)
            (tailQuantile ((cond (μX.prod μY) {q : ℝ × ℝ | q.1 ≤ q.2}).map Prod.fst) t))) →
        Tendsto (fun n ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n)) atTop (𝓝 0) := by
  let μX : Measure ℝ := burrMeasure 1 1
  let μY : Measure ℝ := burrMeasure 1 4
  let γ₁ : ℝ := 1
  let γ₂ : ℝ := 4
  let τ₁ : ℝ := -1
  let τ₂ : ℝ := -4
  let A_F : ℝ → ℝ := fun t ↦ t⁻¹
  let A_G : ℝ → ℝ := fun t ↦ 4 * t ^ (-4 : ℝ)
  let k : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  refine ⟨μX, μY, γ₁, γ₂, τ₁, τ₂, A_F, A_G, k,
    isProbabilityMeasure_burrMeasure zero_lt_one zero_lt_one,
    isProbabilityMeasure_burrMeasure zero_lt_one (by norm_num),
    nullSingletonClass_burrMeasure 1 1,
    nullSingletonClass_burrMeasure 1 4,
    burrMeasure_Iic_zero 1 1,
    burrMeasure_Iic_zero 1 4,
    zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num,
    measurable_inv,
    measurable_const.mul (measurable_id.pow_const (-4 : ℝ)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [neg_div, div_one, one_mul, Real.rpow_neg_one] using
      hasSecondOrderRegularVariation_tailQuantile_burrMeasure zero_lt_one zero_lt_one
  · simpa only [neg_div, div_one] using
      hasSecondOrderRegularVariation_tailQuantile_burrMeasure zero_lt_one (by norm_num)
  · dsimp only [μX, μY]
    rw [truncationProb_burrMeasure zero_lt_one zero_lt_one (by norm_num)]
    norm_num
  · rw [eventually_atTop]
    refine ⟨8, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
      have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have h2cube : (2 : ℝ) = ((8 : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h2cube]
        exact Real.rpow_le_rpow (by norm_num) hn8 (by norm_num)
      have h2_nat : (2 : ℕ) ≤ k n := Nat.le_floor h2_le
      omega
    · have hn1 : (1 : ℝ) < n := by
        have : (8 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h_lt : (n : ℝ) ^ ((1 : ℝ) / 3) < (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)
      rw [Real.rpow_one] at h_lt
      have h_le : (k n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      exact_mod_cast h_le.trans_lt h_lt
  · exact tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  · have h_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / 3)) atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        tendsto_natCast_atTop_atTop |>.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [neg_div]
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ h_rpow
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h_floor : (k n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have h_div : (k n : ℝ) / n ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / n :=
      div_le_div_of_nonneg_right h_floor hn_pos.le
    refine h_div.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    congr 1
    norm_num
  · intro A₀ hA₀
    let μObs : Measure ℝ := (cond (μX.prod μY) {q : ℝ × ℝ | q.1 ≤ q.2}).map Prod.fst
    have hAF_ev : (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile μObs t))) =ᶠ[atTop]
        fun t ↦ t ^ (-(4 : ℝ) / 5) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have hq : tailQuantile μObs t = t ^ ((4 : ℝ) / 5) - 1 := by
        have hq_eq : tailQuantile μObs t =
            tailQuantile (burrMeasure 1 (harmonicTailIndex 1 4)) t := by
          rw [tailQuantile_apply, tailQuantile_apply]
          refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
          rw [cdf_map_fst_cond_burrMeasure zero_lt_one zero_lt_one (by norm_num)]
        rw [hq_eq, tailQuantile_burrMeasure zero_lt_one
          (by rw [harmonicTailIndex_apply]; norm_num) ht, Real.rpow_one,
          show harmonicTailIndex 1 4 / 1 = 4 / 5 by rw [harmonicTailIndex_apply]; norm_num]
      have hq_nn : 0 ≤ tailQuantile μObs t := by
        rw [hq]
        exact sub_nonneg.mpr (Real.one_lt_rpow ht (by norm_num)).le
      dsimp only [μX]
      rw [survivalFun_cdf_burrMeasure zero_lt_one zero_lt_one hq_nn, hq]
      simp only [A_F, div_one, Real.rpow_one, add_sub_cancel, neg_div]
      rw [Real.rpow_neg (Real.rpow_pos_of_pos ht_pos _).le, Real.rpow_one, one_div, inv_inv,
        Real.rpow_neg ht_pos.le]
    have hA₀_pow : A₀ ~[atTop] fun t ↦ t ^ (-(4 : ℝ) / 5) := hA₀.trans hAF_ev.isEquivalent
    have h_div_lim : Tendsto (fun t ↦ A₀ t / t ^ (-(4 : ℝ) / 5)) atTop (𝓝 1) :=
      (isEquivalent_iff_tendsto_one
        ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (Real.rpow_pos_of_pos ht _).ne')).mp
          hA₀_pow
    have hA₀_bd : ∀ᶠ t in atTop, |A₀ t| ≤ 2 * t ^ (-(4 : ℝ) / 5) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_order.mp h_div_lim.abs).2 2 (by norm_num)] with t ht hlt
      have hpow_pos : 0 < t ^ (-(4 : ℝ) / 5) := Real.rpow_pos_of_pos ht _
      change |A₀ t / t ^ (-(4 : ℝ) / 5)| < 2 at hlt
      rw [abs_div, abs_of_pos hpow_pos] at hlt
      exact (div_lt_iff₀ hpow_pos).mp hlt |>.le
    have h_k_ge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < k n ∧ (k n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      filter_upwards [eventually_ge_atTop 8] with n hn
      have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
      have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have h2cube : (2 : ℝ) = ((8 : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h2cube]
        exact Real.rpow_le_rpow (by norm_num) hn8 (by norm_num)
      have h2_nat : (2 : ℕ) ≤ k n := Nat.le_floor h2_le
      refine ⟨by exact_mod_cast (by omega : 1 < k n), ?_⟩
      exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h_nk_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / k n) atTop atTop := by
      have h_pow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
      refine tendsto_atTop_mono' atTop ?_ h_pow_top
      filter_upwards [eventually_ge_atTop 1, h_k_ge] with n hn ⟨hk1, hk_le⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < k n := zero_lt_one.trans hk1
      calc (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 3) := by
            congr 1; norm_num
        _ = (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [Real.rpow_sub hn_pos, Real.rpow_one]
        _ ≤ (n : ℝ) / k n :=
            div_le_div_of_nonneg_left hn_pos.le hk_pos hk_le
    have h_dom : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(11 : ℝ) / 30)) atTop (𝓝 0) := by
      have h_pow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(11 : ℝ) / 30)) atTop (𝓝 0) := by
        refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 30)).comp
          tendsto_natCast_atTop_atTop |>.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [neg_div]
      simpa only [mul_zero] using h_pow0.const_mul 2
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_dom)
    filter_upwards [eventually_ge_atTop 1, h_k_ge, h_nk_top.eventually hA₀_bd]
      with n hn ⟨hk1, hk_le⟩ hbd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < k n := zero_lt_one.trans hk1
    have hsqrt_le : Real.sqrt (k n) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow]
      calc ((k n : ℝ)) ^ ((1 : ℝ) / 2) ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hk_pos.le hk_le (by norm_num)
        _ = (n : ℝ) ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_mul hn_pos.le]; norm_num
    have hnk_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) / k n := by
      calc (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 3) := by
            congr 1; norm_num
        _ = (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [Real.rpow_sub hn_pos, Real.rpow_one]
        _ ≤ (n : ℝ) / k n :=
            div_le_div_of_nonneg_left hn_pos.le hk_pos hk_le
    have hpow_bd : ((n : ℝ) / k n) ^ (-(4 : ℝ) / 5) ≤ (n : ℝ) ^ (-(8 : ℝ) / 15) := by
      calc ((n : ℝ) / k n) ^ (-(4 : ℝ) / 5) ≤ ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (-(4 : ℝ) / 5) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hnk_ge (by norm_num)
        _ = (n : ℝ) ^ (-(8 : ℝ) / 15) := by
            rw [← Real.rpow_mul hn_pos.le]; norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (k n) * |A₀ ((n : ℝ) / k n)|
        ≤ (n : ℝ) ^ ((1 : ℝ) / 6) * (2 * ((n : ℝ) / k n) ^ (-(4 : ℝ) / 5)) :=
          mul_le_mul hsqrt_le hbd (abs_nonneg _) (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) * (2 * (n : ℝ) ^ (-(8 : ℝ) / 15)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_bd zero_le_two)
            (Real.rpow_nonneg hn_pos.le _)
      _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ (-(8 : ℝ) / 15)) := by ring
      _ = 2 * (n : ℝ) ^ (-(11 : ℝ) / 30) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num

end Papers.arxiv_1507_01548
