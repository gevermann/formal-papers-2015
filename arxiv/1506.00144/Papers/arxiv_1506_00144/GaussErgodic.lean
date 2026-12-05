module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José de Jesús Hernández Serda, "On the
   classificaction of irrational numbers", arXiv:1506.00144 (v2),
   https://arxiv.org/abs/1506.00144v2. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import PaperLib.Dynamics.Circle.ConvergentError
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Algebra.GeneralisedGaussKuzmin.Equidistribution
import PaperLib.Analysis.LectureErgodicTransformations.Mixing
import PaperLib.Dynamics.Circle.Ostrowski
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ZetaValues

/-!
# Classical Gauss Ergodicity, Absolute Continuity, and Khinchin–Lévy Bridges

This module provides self-contained internal bridges in `Papers.arxiv_1506_00144` built on the
canonical `PaperLib` continued-fraction, Gauss-measure, and equidistribution libraries under
standard Lean axioms:

- Absolute continuity equivalence between `GenContFract.gaussMeasure` and
  `volume.restrict (Set.Icc 0 1)`.
- Exact Khinchin–Lévy logarithmic moment `∫ x, (-Real.log x) ∂GenContFract.gaussMeasure =
  Real.pi ^ 2 / (12 * Real.log 2)` and integrability of `x ↦ -Real.log x`.
- Uniform `Real.log 2` discrepancy bound between `Real.log (Dynamics.convDen x k)` and the
  Gauss-orbit Birkhoff sum `∑ j < k, (-Real.log (GenContFract.gaussMap^[j] x))`.
- Strong mixing and ergodicity of `GenContFract.gaussMap` with respect to
  `GenContFract.gaussMeasure`.
-/

namespace Papers.arxiv_1506_00144

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

/-! ### 1. Absolute Continuity Bridges -/

/-- Restricted Lebesgue measure on `[0, 1]` is absolutely continuous with respect to
`GenContFract.gaussMeasure`, since the Gauss density is strictly positive on `[0, 1]`. -/
theorem volume_restrict_Icc_absolutelyContinuous_gaussMeasure :
    volume.restrict (Icc (0 : ℝ) 1) ≪ GenContFract.gaussMeasure := by
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_def]
  refine withDensity_absolutelyContinuous'
    ((GenContFract.measurable_genGaussDensity 1).ennreal_ofReal.aemeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun x hx ↦ ?_
  exact ENNReal.ofReal_ne_zero_iff.mpr (GenContFract.genGaussDensity_pos zero_lt_one hx.1)

private lemma gaussMeasure_absolutelyContinuous_volume_restrict_Icc :
    GenContFract.gaussMeasure ≪ volume.restrict (Icc (0 : ℝ) 1) := by
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- A Borel measure `μ` on `ℝ` is absolutely continuous with respect to `GenContFract.gaussMeasure`
if and only if it is absolutely continuous with respect to `volume.restrict (Icc 0 1)`. -/
theorem absolutelyContinuous_gaussMeasure_iff_volume_restrict_Icc (μ : Measure ℝ) :
    μ ≪ GenContFract.gaussMeasure ↔ μ ≪ volume.restrict (Icc (0 : ℝ) 1) :=
  ⟨fun h ↦ h.trans gaussMeasure_absolutelyContinuous_volume_restrict_Icc,
   fun h ↦ h.trans volume_restrict_Icc_absolutelyContinuous_gaussMeasure⟩

/-! ### 2. Exact Khinchin–Lévy Logarithmic Moment -/

private lemma integral_gaussMeasure_real (f : ℝ → ℝ) :
    ∫ x, f x ∂GenContFract.gaussMeasure =
      ∫ x in Icc (0 : ℝ) 1, f x * GenContFract.gaussDensity x := by
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (GenContFract.measurable_genGaussDensity 1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (GenContFract.genGaussDensity_nonneg zero_lt_one hx.1),
    smul_eq_mul, mul_comm, GenContFract.gaussDensity_def]

private lemma intervalIntegrable_pow_mul_neg_log (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ n * (-Real.log x)) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb, ← integrableOn_Icc_iff_integrableOn_Ioc]
  have hlog : IntegrableOn Real.log (Icc 0 b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      intervalIntegral.intervalIntegrable_log'
  have hmul : IntegrableOn (fun x : ℝ ↦ Real.log x * (-(x ^ n))) (Icc 0 b) :=
    hlog.mul_continuousOn ((continuous_pow n).neg.continuousOn) isCompact_Icc
  exact hmul.congr_fun (fun x _ ↦ by ring) measurableSet_Icc

private lemma integral_pow_mul_neg_log_zero_to (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x in (0 : ℝ)..b, x ^ n * (-Real.log x) =
      b ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - (b ^ (n + 1) * Real.log b) / ((n : ℝ) + 1) := by
  let F : ℝ → ℝ := fun x ↦
    x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - (x ^ (n + 1) * Real.log x) / ((n : ℝ) + 1)
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt F (x ^ n * (-Real.log x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
      have hp := hasDerivAt_pow (n + 1) x
      rwa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hp
    have hmul : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) * Real.log t)
        (((n : ℝ) + 1) * x ^ n * Real.log x + x ^ (n + 1) * x⁻¹) x :=
      hpow.mul (Real.hasDerivAt_log hx0)
    have hF : HasDerivAt F
        ((((n : ℝ) + 1) * x ^ n) / ((n : ℝ) + 1) ^ 2 -
          (((n : ℝ) + 1) * x ^ n * Real.log x + x ^ (n + 1) * x⁻¹) / ((n : ℝ) + 1)) x :=
      (hpow.div_const _).sub (hmul.div_const _)
    convert hF using 1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ x n, mul_assoc (x ^ n) x x⁻¹, mul_inv_cancel₀ hx0, mul_one]
    field_simp [hn1]
    ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) 0 := by fun_prop
      simpa only [zero_pow (Nat.succ_ne_zero n), zero_div] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ (x ^ (n + 1) * Real.log x) / ((n : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hpow0 : Tendsto (fun x : ℝ ↦ x ^ n) (𝓝[>] 0) (𝓝 (0 ^ n)) :=
        ((continuous_pow n).tendsto 0).mono_left nhdsWithin_le_nhds
      have hml := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      have hprod : Tendsto (fun x : ℝ ↦ x ^ n * (Real.log x * x)) (𝓝[>] 0) (𝓝 (0 ^ n * 0)) :=
        hpow0.mul (by simpa only [Real.rpow_one] using hml)
      have heq : (fun x : ℝ ↦ (x ^ (n + 1) * Real.log x) / ((n : ℝ) + 1)) =
          fun x : ℝ ↦ (x ^ n * (Real.log x * x)) / ((n : ℝ) + 1) := by
        ext x
        rw [pow_succ]
        ring
      rw [heq]
      simpa only [mul_zero, zero_div] using hprod.div_const ((n : ℝ) + 1)
    simpa only [sub_zero] using h1.sub h2
  have hlimb : Tendsto F (𝓝[<] b) (𝓝 (F b)) := by
    have hc : ContinuousAt F b := by
      unfold F
      exact (((continuous_pow (n + 1)).div_const _).continuousAt).sub
        ((((continuous_pow (n + 1)).continuousAt.mul (Real.continuousAt_log hb.ne'))).div_const _)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb
    hF_deriv (intervalIntegrable_pow_mul_neg_log n hb.le) hlim0 hlimb

private lemma setIntegral_pow_mul_neg_log_unit (n : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ n * (-Real.log x) = 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow_mul_neg_log_zero_to n zero_lt_one]
  simp

private lemma hasSum_alternating_inv_sq :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 12) := by
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2
  let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2
  have hpos : HasSum f (Real.pi ^ 2 / 6) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    have heq : (fun x : ℕ ↦ (1 : ℝ) / ((x + 1 : ℕ) : ℝ) ^ 2) = f := by
      ext x
      dsimp only [f]
      rw [Nat.cast_add, Nat.cast_one]
    rw [heq] at hs
    simpa only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] using hs
  have hs_all : Summable f := hpos.summable
  have hs_alt : Summable g :=
    hs_all.of_norm_bounded fun n ↦ by
      dsimp only [f, g]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity)]
  have hs_ev : Summable fun k : ℕ ↦ f (2 * k) := hs_all.comp_injective fun a b h ↦ by omega
  have hs_od : Summable fun k : ℕ ↦ f (2 * k + 1) := hs_all.comp_injective fun a b h ↦ by omega
  have hsum_split : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = Real.pi ^ 2 / 6 := by
    rw [tsum_even_add_odd hs_ev hs_od, hpos.tsum_eq]
  have hod_eq : (∑' k : ℕ, f (2 * k + 1)) = Real.pi ^ 2 / 24 := by
    have h4 : (fun k : ℕ ↦ f (2 * k + 1)) = fun k : ℕ ↦ (1 / 4 : ℝ) * f k := by
      ext k
      dsimp only [f]
      have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h2k : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
      rw [h2k]
      field_simp [hne]
      ring
    rw [h4, tsum_mul_left, hpos.tsum_eq]
    ring
  have halt_ev : Summable fun k : ℕ ↦ g (2 * k) := hs_alt.comp_injective fun a b h ↦ by omega
  have halt_od : Summable fun k : ℕ ↦ g (2 * k + 1) := hs_alt.comp_injective fun a b h ↦ by omega
  have halt_sum : (∑' n : ℕ, g n) = Real.pi ^ 2 / 12 := by
    rw [← tsum_even_add_odd halt_ev halt_od]
    have h1 : (fun k : ℕ ↦ g (2 * k)) = fun k : ℕ ↦ f (2 * k) := by
      ext k
      dsimp only [f, g]
      rw [pow_mul, neg_one_sq, one_pow]
    have h2 : (fun k : ℕ ↦ g (2 * k + 1)) = fun k : ℕ ↦ -f (2 * k + 1) := by
      ext k
      dsimp only [f, g]
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      ring
    rw [h1, h2, tsum_neg]
    linarith
  exact halt_sum ▸ hs_alt.hasSum

private lemma setIntegral_neg_log_div_one_add_unit :
    ∫ x in Icc (0 : ℝ) 1, (-Real.log x) / (1 + x) = Real.pi ^ 2 / 12 := by
  let μ₀ : Measure ℝ := volume.restrict (Icc 0 1)
  let F : ℕ → ℝ → ℝ := fun n x ↦ (-1 : ℝ) ^ n * (x ^ n * (-Real.log x))
  have hF_int : ∀ n : ℕ, Integrable (F n) μ₀ := fun n ↦ by
    have hi := intervalIntegrable_pow_mul_neg_log n zero_le_one
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      ← integrableOn_Icc_iff_integrableOn_Ioc] at hi
    exact hi.const_mul ((-1 : ℝ) ^ n)
  have hF_norm : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂μ₀ = 1 / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    have h_ae : ∀ᵐ x ∂μ₀, ‖F n x‖ = x ^ n * (-Real.log x) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg]
      rcases hx.1.eq_or_lt with rfl | _
      · cases n <;> simp
      · exact mul_nonneg (pow_nonneg hx.1 n) (neg_nonneg.mpr (Real.log_nonpos hx.1 hx.2))
    rw [integral_congr_ae h_ae]
    exact setIntegral_pow_mul_neg_log_unit n
  have hF_sum : Summable fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ₀ := by
    simp_rw [hF_norm]
    exact (hasSum_alternating_inv_sq.summable.abs).congr fun n ↦ by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  have h_geom : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ F n x) ((-Real.log x) / (1 + x)) := by
    intro x hx
    have hnorm : ‖-x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos hx.1]
      exact hx.2
    have hsum : HasSum (fun n : ℕ ↦ (-x) ^ n) (1 / (1 + x)) := by
      simpa only [sub_neg_eq_add, one_div] using hasSum_geometric_of_norm_lt_one hnorm
    have hmul := hsum.mul_right (-Real.log x)
    rw [show (1 / (1 + x)) * (-Real.log x) = (-Real.log x) / (1 + x) by ring] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    dsimp only [F]
    rw [neg_pow]
    ring
  have h_hasSum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have h_ae_sum : (fun x : ℝ ↦ ∑' n : ℕ, F n x) =ᵐ[μ₀] fun x : ℝ ↦ (-Real.log x) / (1 + x) := by
    have hae_Ioo : ∀ᵐ x ∂μ₀, x ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      have hdiff : {x : ℝ | x ∉ Ioo (0 : ℝ) 1} ∩ Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
        intro x ⟨hnot, hIcc⟩
        by_contra hnot01
        apply hnot
        have h0 : x ≠ 0 := fun h ↦ hnot01 (Or.inl h)
        have h1 : x ≠ 1 := fun h ↦ hnot01 (Or.inr h)
        exact ⟨lt_of_le_of_ne hIcc.1 h0.symm, lt_of_le_of_ne hIcc.2 h1⟩
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null hdiff ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)
    filter_upwards [hae_Ioo] with x hx
    exact (h_geom x hx).tsum_eq
  rw [integral_congr_ae h_ae_sum] at h_hasSum
  have h_lhs : (fun n : ℕ ↦ ∫ x, F n x ∂μ₀) =
      fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 := by
    ext n
    dsimp only [F]
    rw [integral_const_mul, setIntegral_pow_mul_neg_log_unit n]
    ring
  rw [h_lhs] at h_hasSum
  change HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2)
    (∫ x in Icc (0 : ℝ) 1, (-Real.log x) / (1 + x)) at h_hasSum
  exact h_hasSum.unique hasSum_alternating_inv_sq

/-- Integrability of `x ↦ -Real.log x` against `GenContFract.gaussMeasure`. -/
theorem integrable_neg_log_gaussMeasure :
    Integrable (fun x : ℝ ↦ -Real.log x) GenContFract.gaussMeasure := by
  have hlog_int : IntegrableOn (fun x : ℝ ↦ -Real.log x) (Icc 0 1) := by
    have hi := intervalIntegrable_pow_mul_neg_log 0 zero_le_one
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      ← integrableOn_Icc_iff_integrableOn_Ioc] at hi
    simpa only [pow_zero, one_mul] using hi
  have hdens_int :
      IntegrableOn (fun x : ℝ ↦ (-Real.log x) * GenContFract.genGaussDensity 1 x) (Icc 0 1) := by
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmeas :
        AEStronglyMeasurable (fun x : ℝ ↦ (-Real.log x) * GenContFract.genGaussDensity 1 x)
          (volume.restrict (Icc 0 1)) :=
      Real.measurable_log.neg.aestronglyMeasurable.mul
        (GenContFract.measurable_genGaussDensity 1).aestronglyMeasurable
    refine (hlog_int.const_mul 2).mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hgd_nn : 0 ≤ GenContFract.genGaussDensity 1 x :=
      GenContFract.genGaussDensity_nonneg zero_lt_one hx.1
    have hgd_le : GenContFract.genGaussDensity 1 x ≤ (Real.log 2)⁻¹ := by
      rw [← GenContFract.gaussDensity_def, GenContFract.gaussDensity_eq,
        inv_le_inv₀ (mul_pos hlog_pos (by linarith [hx.1])) hlog_pos]
      nlinarith [hx.1]
    have hlog_lt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hgd_le2 : GenContFract.genGaussDensity 1 x ≤ 2 := hgd_le.trans (by
      rw [inv_le_comm₀ hlog_pos (by norm_num)]
      linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgd_nn]
    rcases hx.1.eq_or_lt with rfl | hpos
    · simp
    · have hnl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hpos.le hx.2)
      rw [abs_of_nonneg hnl]
      nlinarith
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_def]
  refine (integrable_withDensity_iff ((GenContFract.measurable_genGaussDensity 1).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
  refine hdens_int.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
  dsimp only
  rw [ENNReal.toReal_ofReal (GenContFract.genGaussDensity_nonneg zero_lt_one hx.1), mul_comm]

/-- Exact Khinchin–Lévy logarithmic moment:
`∫ x, (-Real.log x) ∂GenContFract.gaussMeasure = Real.pi ^ 2 / (12 * Real.log 2)`. -/
theorem integral_neg_log_gaussMeasure :
    ∫ x : ℝ, (-Real.log x) ∂GenContFract.gaussMeasure = Real.pi ^ 2 / (12 * Real.log 2) := by
  rw [integral_gaussMeasure_real]
  have heq : (∫ x in Icc (0 : ℝ) 1, (-Real.log x) * GenContFract.gaussDensity x) =
      (Real.log 2)⁻¹ * ∫ x in Icc (0 : ℝ) 1, (-Real.log x) / (1 + x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [GenContFract.gaussDensity_eq, mul_inv]
    ring
  rw [heq, setIntegral_neg_log_div_one_add_unit]
  ring

/-! ### 3. Gauss-Orbit Product Identity and `log q_k` Discrepancy -/

private lemma cfDenSeq_mul_sub_cfNumSeq_eq_prod {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) :
    ∀ k : ℕ,
      (GenContFract.cfDenSeq (GenContFract.cfDigit x) k : ℝ) * x -
          (GenContFract.cfNumSeq (GenContFract.cfDigit x) k : ℝ) =
        (-1 : ℝ) ^ k * ∏ j ∈ Finset.range (k + 1), GenContFract.gaussMap^[j] x := by
  have hd : ∀ n, 1 ≤ n → 1 ≤ GenContFract.cfDigit x n :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit hx).mp hirr
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | _ | m
    · simp [Finset.range_one]
    · simp only [GenContFract.cfDenSeq_one, GenContFract.cfNumSeq_one, GenContFract.cfDigit_zero,
        zero_mul, zero_add, Nat.cast_one, pow_one, neg_one_mul, Finset.prod_range_succ,
        Finset.range_one, Finset.prod_singleton, Function.iterate_zero, id_eq,
        Function.iterate_one]
      have hx_pos : 0 < x := by
        simpa only [Function.iterate_zero, id_eq] using
          (GenContFract.one_le_cfDigit_succ_iff hx 0).mp (hd 1 le_rfl)
      have hgm := GenContFract.gaussDigit_add_gaussMap x
      rw [← Function.iterate_zero_apply GenContFract.gaussMap x,
        ← GenContFract.cfDigit_succ_cast_real hx 0, Function.iterate_zero_apply] at hgm
      have hmul : ((GenContFract.cfDigit x 1 : ℝ) + GenContFract.gaussMap x) * x = x⁻¹ * x :=
        congrArg (· * x) hgm
      rw [inv_mul_cancel₀ hx_pos.ne'] at hmul
      linarith
    · have ihm1 := ih (m + 1) (by omega)
      have ihm := ih m (by omega)
      rw [GenContFract.cfDenSeq_add_two, GenContFract.cfNumSeq_add_two]
      push_cast
      have hlin :
          (((GenContFract.cfDigit x (m + 2) : ℝ) *
              GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) +
              GenContFract.cfDenSeq (GenContFract.cfDigit x) m) * x -
            ((GenContFract.cfDigit x (m + 2) : ℝ) *
              GenContFract.cfNumSeq (GenContFract.cfDigit x) (m + 1) +
              GenContFract.cfNumSeq (GenContFract.cfDigit x) m)) =
          (GenContFract.cfDigit x (m + 2) : ℝ) *
            ((GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) * x -
              GenContFract.cfNumSeq (GenContFract.cfDigit x) (m + 1)) +
            ((GenContFract.cfDenSeq (GenContFract.cfDigit x) m : ℝ) * x -
              GenContFract.cfNumSeq (GenContFract.cfDigit x) m) := by ring
      rw [hlin, ihm1, ihm]
      let P : ℝ := ∏ j ∈ Finset.range (m + 1), GenContFract.gaussMap^[j] x
      let y : ℝ := GenContFract.gaussMap^[m + 1] x
      have hy_pos : 0 < y :=
        (GenContFract.one_le_cfDigit_succ_iff hx (m + 1)).mp (hd (m + 2) (by omega))
      have hgm := GenContFract.gaussDigit_add_gaussMap y
      rw [← GenContFract.cfDigit_succ_cast_real hx (m + 1)] at hgm
      have hmul :
          ((GenContFract.cfDigit x (m + 2) : ℝ) + GenContFract.gaussMap y) * y = y⁻¹ * y :=
        congrArg (· * y) hgm
      rw [inv_mul_cancel₀ hy_pos.ne'] at hmul
      have hP1 : (∏ j ∈ Finset.range (m + 1 + 1), GenContFract.gaussMap^[j] x) = P * y :=
        Finset.prod_range_succ _ (m + 1)
      have hP2 :
          (∏ j ∈ Finset.range (m + 2 + 1), GenContFract.gaussMap^[j] x) =
            P * y * GenContFract.gaussMap y := by
        rw [Finset.prod_range_succ, hP1, Function.iterate_succ_apply']
      rw [hP1, hP2]
      have hy_rel :
          (GenContFract.cfDigit x (m + 2) : ℝ) * y - 1 = -(y * GenContFract.gaussMap y) := by
        linarith
      calc (GenContFract.cfDigit x (m + 2) : ℝ) * ((-1 : ℝ) ^ (m + 1) * (P * y)) +
            (-1 : ℝ) ^ m * P
          = (-1 : ℝ) ^ (m + 1) * P * ((GenContFract.cfDigit x (m + 2) : ℝ) * y - 1) := by
            rw [pow_succ (-1 : ℝ) m]
            ring
        _ = (-1 : ℝ) ^ (m + 1) * P * (-(y * GenContFract.gaussMap y)) := by rw [hy_rel]
        _ = (-1 : ℝ) ^ (m + 2) * (P * y * GenContFract.gaussMap y) := by
            rw [pow_succ (-1 : ℝ) (m + 1)]
            ring

private lemma mul_cfDenSeq_add_iterate_gaussMap_mul_cfDenPrev {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) (k : ℕ) :
    (∏ j ∈ Finset.range k, GenContFract.gaussMap^[j] x) =
      1 / ((GenContFract.cfDenSeq (GenContFract.cfDigit x) k : ℝ) +
        GenContFract.gaussMap^[k] x *
          (GenContFract.cfDenPrev (GenContFract.cfDigit x) k : ℝ)) := by
  rcases k with _ | m
  · simp
  · have hd : ∀ n, 1 ≤ n → 1 ≤ GenContFract.cfDigit x n :=
      (GenContFract.irrational_iff_forall_one_le_cfDigit hx).mp hirr
    have hq_pos : (0 : ℝ) < GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) :=
      Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ hd j hj)
    have hy_pos : 0 < GenContFract.gaussMap^[m + 1] x :=
      (GenContFract.one_le_cfDigit_succ_iff hx (m + 1)).mp (hd (m + 2) (by omega))
    have herr := GenContFract.sub_cfNumSeq_div_cfDenSeq_eq_gaussMap hx (by omega : 1 ≤ m + 1)
      fun j hj _ ↦ hd j hj
    rw [Nat.add_sub_cancel] at herr
    have hmul : (GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) *
        (x - (GenContFract.cfNumSeq (GenContFract.cfDigit x) (m + 1) : ℝ) /
          GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1)) =
        (GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) * x -
          GenContFract.cfNumSeq (GenContFract.cfDigit x) (m + 1) := by
      field_simp [hq_pos.ne']
    rw [herr] at hmul
    have hdiv : (GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) *
        ((-1 : ℝ) ^ (m + 1) * GenContFract.gaussMap^[m + 1] x /
          ((GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) *
            ((GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) +
              GenContFract.gaussMap^[m + 1] x *
                (GenContFract.cfDenSeq (GenContFract.cfDigit x) m : ℝ)))) =
        (-1 : ℝ) ^ (m + 1) * GenContFract.gaussMap^[m + 1] x /
          ((GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) +
            GenContFract.gaussMap^[m + 1] x *
              (GenContFract.cfDenSeq (GenContFract.cfDigit x) m : ℝ)) := by
      have hden_pos : 0 < (GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) +
          GenContFract.gaussMap^[m + 1] x *
            (GenContFract.cfDenSeq (GenContFract.cfDigit x) m : ℝ) := by positivity
      field_simp [hq_pos.ne', hden_pos.ne']
    rw [hdiv] at hmul
    have hprod := cfDenSeq_mul_sub_cfNumSeq_eq_prod hx hirr (m + 1)
    rw [Finset.prod_range_succ] at hprod
    have heq : (-1 : ℝ) ^ (m + 1) *
        ((∏ j ∈ Finset.range (m + 1), GenContFract.gaussMap^[j] x) *
          GenContFract.gaussMap^[m + 1] x) =
        (-1 : ℝ) ^ (m + 1) * GenContFract.gaussMap^[m + 1] x /
          ((GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) +
            GenContFract.gaussMap^[m + 1] x *
              (GenContFract.cfDenSeq (GenContFract.cfDigit x) m : ℝ)) := by
      rw [← hprod, ← hmul]
    have hcanc : (-1 : ℝ) ^ (m + 1) * GenContFract.gaussMap^[m + 1] x ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hy_pos.ne'
    have heq' : ((-1 : ℝ) ^ (m + 1) * GenContFract.gaussMap^[m + 1] x) *
        (∏ j ∈ Finset.range (m + 1), GenContFract.gaussMap^[j] x) =
        ((-1 : ℝ) ^ (m + 1) * GenContFract.gaussMap^[m + 1] x) *
          (1 / ((GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) +
            GenContFract.gaussMap^[m + 1] x *
              (GenContFract.cfDenSeq (GenContFract.cfDigit x) m : ℝ))) := by
      calc _ = (-1 : ℝ) ^ (m + 1) *
            ((∏ j ∈ Finset.range (m + 1), GenContFract.gaussMap^[j] x) *
              GenContFract.gaussMap^[m + 1] x) := by ring
        _ = (-1 : ℝ) ^ (m + 1) * GenContFract.gaussMap^[m + 1] x /
            ((GenContFract.cfDenSeq (GenContFract.cfDigit x) (m + 1) : ℝ) +
              GenContFract.gaussMap^[m + 1] x *
                (GenContFract.cfDenSeq (GenContFract.cfDigit x) m : ℝ)) := heq
        _ = _ := by ring
    rw [GenContFract.cfDenPrev_succ]
    exact mul_left_cancel₀ hcanc heq'

/-- Uniform logarithmic discrepancy bound `|log q_k(x) - ∑_{j < k} (-log (T^j x))| ≤ log 2` for
every irrational `x ∈ [0, 1)` and `k : ℕ`. -/
theorem abs_log_convDen_sub_sum_neg_log_le {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) (k : ℕ) :
    |Real.log (Dynamics.convDen x k : ℝ) -
        ∑ j ∈ Finset.range k, (-Real.log (GenContFract.gaussMap^[j] x))| ≤ Real.log 2 := by
  have hd : ∀ n, 1 ≤ n → 1 ≤ GenContFract.cfDigit x n :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit hx).mp hirr
  rw [← GenContFract.cfDenSeq_cfDigit_eq_convDen hx k]
  have hprod := mul_cfDenSeq_add_iterate_gaussMap_mul_cfDenPrev hx hirr k
  have hj_pos : ∀ j ∈ Finset.range k, GenContFract.gaussMap^[j] x ≠ 0 := fun j _ ↦
    ((GenContFract.one_le_cfDigit_succ_iff hx j).mp (hd (j + 1) (by omega))).ne'
  have hlog_prod :
      Real.log (∏ j ∈ Finset.range k, GenContFract.gaussMap^[j] x) =
        ∑ j ∈ Finset.range k, Real.log (GenContFract.gaussMap^[j] x) :=
    Real.log_prod hj_pos
  let q : ℝ := GenContFract.cfDenSeq (GenContFract.cfDigit x) k
  let q' : ℝ := GenContFract.cfDenPrev (GenContFract.cfDigit x) k
  have hq : 0 < q := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ hd j hj)
  have hqp : 0 ≤ q' := Nat.cast_nonneg _
  have hq_le : q' ≤ q := Nat.cast_le.mpr (GenContFract.cfDenPrev_le_cfDenSeq fun j hj _ ↦ hd j hj)
  have hiter := GenContFract.iterate_gaussMap_mem_Ico hx k
  have hD_lo : q ≤ q + GenContFract.gaussMap^[k] x * q' :=
    le_add_of_nonneg_right (mul_nonneg hiter.1 hqp)
  have hD_hi : q + GenContFract.gaussMap^[k] x * q' ≤ 2 * q := by
    have h1 : GenContFract.gaussMap^[k] x * q' ≤ 1 * q :=
      mul_le_mul hiter.2.le hq_le hqp zero_le_one
    linarith
  have hD_pos : 0 < q + GenContFract.gaussMap^[k] x * q' := lt_of_lt_of_le hq hD_lo
  have hsum_eq : ∑ j ∈ Finset.range k, (-Real.log (GenContFract.gaussMap^[j] x)) =
      Real.log (q + GenContFract.gaussMap^[k] x * q') := by
    rw [Finset.sum_neg_distrib, ← hlog_prod, hprod, one_div, Real.log_inv]
    ring
  rw [hsum_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hq hD_lo))]
  have hlog_hi : Real.log (q + GenContFract.gaussMap^[k] x * q') ≤ Real.log 2 + Real.log q := by
    rw [← Real.log_mul (by norm_num) hq.ne']
    exact Real.log_le_log hD_pos hD_hi
  linarith

/-! ### 4. Strong Mixing and Ergodicity of `GenContFract.gaussMap` -/

private lemma integrable_gaussMeasure_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) : Integrable f GenContFract.gaussMeasure := by
  have hmeas : AEStronglyMeasurable f GenContFract.gaussMeasure := by
    rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_def]
    exact (hf.aestronglyMeasurable measurableSet_Icc).mono_ac (withDensity_absolutelyContinuous _ _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine Integrable.of_bound hmeas M ?_
  have hae : ∀ᵐ x ∂GenContFract.gaussMeasure, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact GenContFract.gaussMeasure_compl_Icc
  filter_upwards [hae] with x hx
  exact hM x hx

private lemma lipschitzOnWith_one_add_mul_mul_gaussDensity {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc 0 1)) :
    LipschitzOnWith (Real.toNNReal (Real.log 2)⁻¹ * K)
      (fun y ↦ (1 + y) * (u y * GenContFract.gaussDensity y)) (Icc 0 1) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hEq : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 + t) * (u t * GenContFract.gaussDensity t) = (Real.log 2)⁻¹ * u t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    rw [GenContFract.gaussDensity_eq, mul_inv]
    field_simp [ht1, hlog_pos.ne']
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [hEq x hx, hEq y hy, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hlog_pos), NNReal.coe_mul,
    Real.coe_toNNReal _ (inv_nonneg.mpr hlog_pos.le)]
  have hlip : |u x - u y| ≤ (K : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hu.dist_le_mul x hx y hy
  calc
    (Real.log 2)⁻¹ * |u x - u y|
        ≤ (Real.log 2)⁻¹ * ((K : ℝ) * |x - y|) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hlog_pos.le)
    _ = (Real.log 2)⁻¹ * (K : ℝ) * dist x y := by rw [Real.dist_eq, mul_assoc]

private lemma abs_setIntegral_preimage_iterate_gaussMap_measure_sub_le (n : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) {K : ℝ≥0} {u : ℝ → ℝ} (hu : LipschitzOnWith K u (Icc 0 1)) :
    |(∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A, u y ∂GenContFract.gaussMeasure) -
        GenContFract.gaussMeasure.real A * ∫ y, u y ∂GenContFract.gaussMeasure| ≤
      (23 / 24 : ℝ) ^ n * (K : ℝ) * GenContFract.gaussMeasure.real A := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ_eq : GenContFract.gaussDensity = GenContFract.genGaussDensity 1 :=
    funext GenContFract.gaussDensity_def
  have hρ_cont : ContinuousOn GenContFract.gaussDensity (Icc 0 1) :=
    hρ_eq ▸ GenContFract.continuousOn_genGaussDensity_unit zero_lt_one
  let f : ℝ → ℝ := fun y ↦ u y * GenContFract.gaussDensity y
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    hu.continuousOn.mul hρ_cont
  have hf_lip := lipschitzOnWith_one_add_mul_mul_gaussDensity hu
  have hmap : (GenContFract.gaussMap : ℝ → ℝ) = GenContFract.genGaussMap ((1 : ℕ) : ℝ) := by
    ext x
    rw [GenContFract.gaussMap_def, Nat.cast_one]
  have hop : GenContFract.gaussTransferOp = GenContFract.genGaussTransferOp 1 := by
    ext g x
    rw [GenContFract.gaussTransferOp_def]
  have hpre_meas : MeasurableSet ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A) :=
    hA.preimage (GenContFract.measurable_gaussMap.iterate n)
  have hLHS :
      (∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A, u y ∂GenContFract.gaussMeasure) =
        ∫ x in A ∩ Icc (0 : ℝ) 1, (GenContFract.gaussTransferOp^[n] f) x := by
    rw [← integral_indicator hpre_meas, integral_gaussMeasure_real]
    have hind :
        (fun y ↦ ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A).indicator u y *
            GenContFract.gaussDensity y) =
          ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A).indicator f := by
      ext y
      by_cases hy : (GenContFract.gaussMap : ℝ → ℝ)^[n] y ∈ A <;> simp [f, hy]
    rw [hind, setIntegral_indicator hpre_meas, inter_comm]
    have htr := GenContFract.setIntegral_preimage_iterate_genGaussMap_of_continuousOn
      (N := 1) le_rfl n hA hf_cont
    simpa only [← hmap, ← hop] using htr
  have hProd :
      GenContFract.gaussMeasure.real A * (∫ y, u y ∂GenContFract.gaussMeasure) =
        ∫ x in A ∩ Icc (0 : ℝ) 1,
          (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x := by
    rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_real_apply zero_lt_one hA,
      ← GenContFract.gaussMeasure_def, integral_gaussMeasure_real, ← integral_mul_const]
    exact setIntegral_congr_fun (hA.inter measurableSet_Icc) fun x _ ↦ by
      rw [GenContFract.gaussDensity_def, mul_comm]
  have hLn_cont : ContinuousOn (GenContFract.gaussTransferOp^[n] f) (Icc 0 1) := by
    rw [hop]
    exact GenContFract.continuousOn_iterate_genGaussTransferOp le_rfl n hf_cont
  have h1_int : IntegrableOn (GenContFract.gaussTransferOp^[n] f) (A ∩ Icc 0 1) volume :=
    hLn_cont.integrableOn_Icc.mono_set inter_subset_right
  have h2_int :
      IntegrableOn (fun x ↦ (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x)
        (A ∩ Icc 0 1) volume :=
    ((continuousOn_const.mul hρ_cont).integrableOn_Icc).mono_set inter_subset_right
  have hρ_int : IntegrableOn GenContFract.gaussDensity (A ∩ Icc 0 1) volume :=
    (hρ_eq ▸ GenContFract.integrableOn_genGaussDensity_unit zero_lt_one).mono_set
      inter_subset_right
  have hA_real :
      (∫ x in A ∩ Icc (0 : ℝ) 1, GenContFract.gaussDensity x) =
        GenContFract.gaussMeasure.real A := by
    rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_real_apply zero_lt_one hA]
    exact setIntegral_congr_fun (hA.inter measurableSet_Icc) fun x _ ↦
      GenContFract.gaussDensity_def x
  rw [hLHS, hProd, ← integral_sub h1_int h2_int]
  calc
    |∫ x in A ∩ Icc (0 : ℝ) 1,
        ((GenContFract.gaussTransferOp^[n] f) x -
          (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x)|
        ≤ ∫ x in A ∩ Icc (0 : ℝ) 1,
            |(GenContFract.gaussTransferOp^[n] f) x -
              (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ x in A ∩ Icc (0 : ℝ) 1,
          ((23 / 24 : ℝ) ^ n * (K : ℝ)) * GenContFract.gaussDensity x := by
          refine setIntegral_mono_on (h1_int.sub' h2_int).abs
            (hρ_int.const_mul ((23 / 24 : ℝ) ^ n * (K : ℝ)))
            (hA.inter measurableSet_Icc) fun x hx ↦ ?_
          have hpt := GenContFract.abs_iterate_gaussTransferOp_sub_density_le n hf_lip hx.2
          have hrhs :
              (23 / 24 : ℝ) ^ n * ((Real.toNNReal (Real.log 2)⁻¹ * K : ℝ≥0) : ℝ) / (1 + x) =
                (23 / 24 : ℝ) ^ n * (K : ℝ) * GenContFract.gaussDensity x := by
            rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hlog_pos.le),
              GenContFract.gaussDensity_eq, mul_inv]
            ring
          rwa [hrhs] at hpt
    _ = (23 / 24 : ℝ) ^ n * (K : ℝ) * ∫ x in A ∩ Icc (0 : ℝ) 1, GenContFract.gaussDensity x :=
          integral_const_mul _ _
    _ = (23 / 24 : ℝ) ^ n * (K : ℝ) * GenContFract.gaussMeasure.real A := by rw [hA_real]

private noncomputable def intervalInnerApprox (a b δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - a) / δ) ((b - x) / δ)))

private lemma intervalInnerApprox_nonneg (a b δ x : ℝ) :
    0 ≤ intervalInnerApprox a b δ x :=
  le_max_left _ _

private lemma intervalInnerApprox_le_one (a b δ x : ℝ) :
    intervalInnerApprox a b δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma intervalInnerApprox_le_indicator {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    intervalInnerApprox a b δ x ≤ (Ioc a b).indicator (1 : ℝ → ℝ) x := by
  by_cases hx : x ∈ Ioc a b
  · rw [indicator_of_mem hx, Pi.one_apply]
    exact intervalInnerApprox_le_one a b δ x
  · rw [indicator_of_notMem hx]
    refine max_le le_rfl (min_le_of_right_le ?_)
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hxa | hbx
    · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxa) hδ.le)
    · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbx.le) hδ.le)

private lemma intervalInnerApprox_eq_one {a b δ x : ℝ} (hδ : 0 < δ)
    (h1 : a + δ ≤ x) (h2 : x ≤ b - δ) : intervalInnerApprox a b δ x = 1 := by
  have hleft : 1 ≤ (x - a) / δ := (one_le_div hδ).mpr (by linarith)
  have hright : 1 ≤ (b - x) / δ := (one_le_div hδ).mpr (by linarith)
  have hmin : min 1 (min ((x - a) / δ) ((b - x) / δ)) = 1 :=
    min_eq_left (le_min hleft hright)
  rw [intervalInnerApprox, hmin, max_eq_right zero_le_one]

private lemma lipschitzWith_intervalInnerApprox (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal δ⁻¹) (intervalInnerApprox a b δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, intervalInnerApprox, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
  have h1 : |(x - a) / δ - (y - a) / δ| = δ⁻¹ * |x - y| := by
    rw [← sub_div, show x - a - (y - a) = x - y by ring, abs_div, abs_of_pos hδ, div_eq_inv_mul]
  have h2 : |(b - x) / δ - (b - y) / δ| = δ⁻¹ * |x - y| := by
    rw [← sub_div, show b - x - (b - y) = -(x - y) by ring, abs_div, abs_neg, abs_of_pos hδ,
      div_eq_inv_mul]
  calc
    |max 0 (min 1 (min ((x - a) / δ) ((b - x) / δ))) -
        max 0 (min 1 (min ((y - a) / δ) ((b - y) / δ)))|
        ≤ max |(0 : ℝ) - 0|
            |min 1 (min ((x - a) / δ) ((b - x) / δ)) -
              min 1 (min ((y - a) / δ) ((b - y) / δ))| := abs_max_sub_max_le_max _ _ _ _
    _ = |min 1 (min ((x - a) / δ) ((b - x) / δ)) -
          min 1 (min ((y - a) / δ) ((b - y) / δ))| := by
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ ≤ max |(1 : ℝ) - 1|
            |min ((x - a) / δ) ((b - x) / δ) - min ((y - a) / δ) ((b - y) / δ)| :=
          abs_min_sub_min_le_max _ _ _ _
    _ = |min ((x - a) / δ) ((b - x) / δ) - min ((y - a) / δ) ((b - y) / δ)| := by
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ ≤ max |(x - a) / δ - (y - a) / δ| |(b - x) / δ - (b - y) / δ| :=
          abs_min_sub_min_le_max _ _ _ _
    _ = δ⁻¹ * |x - y| := by rw [h1, h2, max_self]

private lemma gaussMeasure_real_Ioc_le {c d : ℝ} (hcd : c ≤ d) :
    GenContFract.gaussMeasure.real (Ioc c d) ≤ (Real.log 2)⁻¹ * (d - c) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_real_apply zero_lt_one
    measurableSet_Ioc]
  calc
    ∫ t in Ioc c d ∩ Icc (0 : ℝ) 1, GenContFract.genGaussDensity 1 t
        ≤ ∫ _ in Ioc c d ∩ Icc (0 : ℝ) 1, (Real.log 2)⁻¹ := by
          refine setIntegral_mono_on
            ((GenContFract.integrableOn_genGaussDensity_unit zero_lt_one).mono_set
              inter_subset_right)
            (integrableOn_const ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne)
            (measurableSet_Ioc.inter measurableSet_Icc) fun t ht ↦ ?_
          rw [GenContFract.genGaussDensity_def, GenContFract.genGaussNormConst_one]
          exact div_le_self (inv_nonneg.mpr hlog_pos.le) (by linarith [ht.2.1])
    _ = volume.real (Ioc c d ∩ Icc (0 : ℝ) 1) * (Real.log 2)⁻¹ := by
          rw [setIntegral_const, smul_eq_mul]
    _ ≤ volume.real (Ioc c d) * (Real.log 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hlog_pos.le)
          exact measureReal_mono inter_subset_left measure_Ioc_lt_top.ne
    _ = (Real.log 2)⁻¹ * (d - c) := by
          rw [Real.volume_real_Ioc_of_le hcd, mul_comm]

private lemma integral_indicator_sub_intervalInnerApprox_le {a b δ : ℝ} (hδ : 0 < δ) :
    ∫ x, ((Ioc a b).indicator (1 : ℝ → ℝ) x - intervalInnerApprox a b δ x)
        ∂GenContFract.gaussMeasure ≤ 2 * (Real.log 2)⁻¹ * δ := by
  let E : Set ℝ := Ioc a (a + δ) ∪ Ioc (b - δ) b
  have hE : MeasurableSet E := measurableSet_Ioc.union measurableSet_Ioc
  have hpt : ∀ x : ℝ,
      (Ioc a b).indicator (1 : ℝ → ℝ) x - intervalInnerApprox a b δ x ≤
        E.indicator (1 : ℝ → ℝ) x := by
    intro x
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE, Pi.one_apply]
      have h1 : (Ioc a b).indicator (1 : ℝ → ℝ) x ≤ 1 := by
        by_cases hx : x ∈ Ioc a b <;> simp [hx]
      linarith [intervalInnerApprox_nonneg a b δ x]
    · rw [indicator_of_notMem hxE]
      by_cases hx : x ∈ Ioc a b
      · have hnot1 : x ∉ Ioc a (a + δ) := fun h ↦ hxE (Or.inl h)
        have hnot2 : x ∉ Ioc (b - δ) b := fun h ↦ hxE (Or.inr h)
        have haδ : a + δ ≤ x := by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot1
          rcases hnot1 with h | h
          · linarith [hx.1]
          · exact h.le
        have hbδ : x ≤ b - δ := by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot2
          rcases hnot2 with h | h
          · exact h
          · linarith [hx.2]
        rw [indicator_of_mem hx, Pi.one_apply, intervalInnerApprox_eq_one hδ haδ hbδ, sub_self]
      · have h0 : intervalInnerApprox a b δ x = 0 :=
          le_antisymm
            ((intervalInnerApprox_le_indicator hδ x).trans (by rw [indicator_of_notMem hx]))
            (intervalInnerApprox_nonneg a b δ x)
        rw [indicator_of_notMem hx, h0, sub_self]
  have hint_ind : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) GenContFract.gaussMeasure :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hint_u : Integrable (intervalInnerApprox a b δ) GenContFract.gaussMeasure :=
    integrable_gaussMeasure_of_continuousOn
      (lipschitzWith_intervalInnerApprox a b hδ).continuous.continuousOn
  have hint_E : Integrable (E.indicator (1 : ℝ → ℝ)) GenContFract.gaussMeasure :=
    (integrable_const (1 : ℝ)).indicator hE
  calc
    ∫ x, ((Ioc a b).indicator (1 : ℝ → ℝ) x - intervalInnerApprox a b δ x)
          ∂GenContFract.gaussMeasure
        ≤ ∫ x, E.indicator (1 : ℝ → ℝ) x ∂GenContFract.gaussMeasure :=
          integral_mono (hint_ind.sub hint_u) hint_E hpt
    _ = GenContFract.gaussMeasure.real E := integral_indicator_one hE
    _ ≤ GenContFract.gaussMeasure.real (Ioc a (a + δ)) +
          GenContFract.gaussMeasure.real (Ioc (b - δ) b) :=
          measureReal_union_le _ _
    _ ≤ (Real.log 2)⁻¹ * (a + δ - a) + (Real.log 2)⁻¹ * (b - (b - δ)) :=
          add_le_add (gaussMeasure_real_Ioc_le (by linarith))
            (gaussMeasure_real_Ioc_le (by linarith))
    _ = 2 * (Real.log 2)⁻¹ * δ := by ring

private lemma tendsto_gaussMeasure_real_preimage_iterate_inter_Ioc {A : Set ℝ}
    (hA : MeasurableSet A) (a b : ℝ) :
    Tendsto
      (fun n : ℕ ↦ GenContFract.gaussMeasure.real ((GenContFract.gaussMap : ℝ →
        ℝ)^[n] ⁻¹' A ∩ Ioc a b))
      atTop (𝓝 (GenContFract.gaussMeasure.real A * GenContFract.gaussMeasure.real (Ioc a b))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := (Real.log 2)⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  let δ : ℝ := ε / (8 * C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let u : ℝ → ℝ := intervalInnerApprox a b δ
  have hu_lip : LipschitzOnWith (Real.toNNReal δ⁻¹) u (Icc 0 1) :=
    (lipschitzWith_intervalInnerApprox a b hδ).lipschitzOnWith
  have herr_small : 4 * C * δ < ε / 2 := by
    have hden : (0 : ℝ) < 8 * C + 1 := by positivity
    calc
      4 * C * δ = (4 * C / (8 * C + 1)) * ε := by dsimp only [δ]; ring
      _ < (1 / 2) * ε := by
            refine mul_lt_mul_of_pos_right ?_ hε
            rw [div_lt_div_iff₀ hden two_pos]
            linarith
      _ = ε / 2 := by ring
  have hpow : Tendsto (fun n : ℕ ↦ (23 / 24 : ℝ) ^ n * δ⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const δ⁻¹
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hμA_le : GenContFract.gaussMeasure.real A ≤ 1 :=
    (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hint_ind : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) GenContFract.gaussMeasure :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hint_u : Integrable u GenContFract.gaussMeasure :=
    integrable_gaussMeasure_of_continuousOn
      (lipschitzWith_intervalInnerApprox a b hδ).continuous.continuousOn
  have hpre_meas : MeasurableSet ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A) :=
    hA.preimage (GenContFract.measurable_gaussMap.iterate n)
  have hint_inter :
      GenContFract.gaussMeasure.real ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A ∩ Ioc a b) =
        ∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A,
          (Ioc a b).indicator (1 : ℝ → ℝ) y ∂GenContFract.gaussMeasure := by
    rw [setIntegral_indicator measurableSet_Ioc]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
  have hμB : GenContFract.gaussMeasure.real (Ioc a b) =
      ∫ y, (Ioc a b).indicator (1 : ℝ → ℝ) y ∂GenContFract.gaussMeasure :=
    (integral_indicator_one measurableSet_Ioc).symm
  have hsplit :
      GenContFract.gaussMeasure.real ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A ∩ Ioc a b) -
          GenContFract.gaussMeasure.real A * GenContFract.gaussMeasure.real (Ioc a b) =
        (∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A,
            ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure) +
          ((∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A, u y ∂GenContFract.gaussMeasure) -
            GenContFract.gaussMeasure.real A * ∫ y, u y ∂GenContFract.gaussMeasure) -
          GenContFract.gaussMeasure.real A *
            ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure := by
    rw [hint_inter, hμB,
      integral_sub hint_ind.integrableOn hint_u.integrableOn,
      integral_sub hint_ind hint_u]
    ring
  have hdiff_nn : ∀ y, 0 ≤ (Ioc a b).indicator (1 : ℝ → ℝ) y - u y := fun y ↦
    sub_nonneg.mpr (intervalInnerApprox_le_indicator hδ y)
  have hdiff_int_le :
      ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure ≤ 2 * C * δ :=
    integral_indicator_sub_intervalInnerApprox_le hδ
  have hterm1 :
      |∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A,
          ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure| ≤ 2 * C * δ := by
    have hnn : 0 ≤ ∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A,
        ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure :=
      setIntegral_nonneg hpre_meas fun y _ ↦ hdiff_nn y
    rw [abs_of_nonneg hnn]
    exact (setIntegral_le_integral (hint_ind.sub hint_u) (ae_of_all _ hdiff_nn)).trans hdiff_int_le
  have hterm2 :
      |(∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A, u y ∂GenContFract.gaussMeasure) -
          GenContFract.gaussMeasure.real A * ∫ y, u y ∂GenContFract.gaussMeasure| < ε / 2 := by
    have hcor := abs_setIntegral_preimage_iterate_gaussMap_measure_sub_le n hA hu_lip
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)] at hcor
    have hle : (23 / 24 : ℝ) ^ n * δ⁻¹ * GenContFract.gaussMeasure.real A ≤
        (23 / 24 : ℝ) ^ n * δ⁻¹ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hμA_le (mul_nonneg (pow_nonneg (by norm_num) n)
          (inv_nonneg.mpr hδ.le))
    have hlt : (23 / 24 : ℝ) ^ n * δ⁻¹ < ε / 2 := by
      have hdist := hN₀ n hn
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    exact (hcor.trans hle).trans_lt hlt
  have hterm3 :
      |GenContFract.gaussMeasure.real A *
          ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure| ≤
        2 * C * δ := by
    have hnn : 0 ≤ ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure :=
      integral_nonneg hdiff_nn
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg hnn]
    calc
      GenContFract.gaussMeasure.real A *
          ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure
          ≤ 1 * (2 * C * δ) :=
            mul_le_mul hμA_le hdiff_int_le hnn zero_le_one
      _ = 2 * C * δ := one_mul _
  rw [hsplit]
  have htri1 := abs_sub
    ((∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A,
        ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure) +
      ((∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A, u y ∂GenContFract.gaussMeasure) -
        GenContFract.gaussMeasure.real A * ∫ y, u y ∂GenContFract.gaussMeasure))
    (GenContFract.gaussMeasure.real A *
      ∫ y, ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure)
  have htri2 := abs_add_le
    (∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A,
      ((Ioc a b).indicator (1 : ℝ → ℝ) y - u y) ∂GenContFract.gaussMeasure)
    ((∫ y in (GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' A, u y ∂GenContFract.gaussMeasure) -
      GenContFract.gaussMeasure.real A * ∫ y, u y ∂GenContFract.gaussMeasure)
  linarith

private lemma isStronglyMixing_gaussMap :
    IsStronglyMixing (GenContFract.gaussMap : ℝ → ℝ) GenContFract.gaussMeasure := by
  let C : Set (Set ℝ) := {s : Set ℝ | ∃ u v : ℝ, u ≤ v ∧ s = Ioc u v}
  have hcov : ∃ D : Set (Set ℝ), D.Countable ∧ D ⊆ C ∧
      GenContFract.gaussMeasure (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Ioc (-1 : ℝ) 1}, countable_singleton _,
      singleton_subset_iff.mpr ⟨-1, 1, by norm_num, rfl⟩, ?_⟩
    rw [sUnion_singleton]
    refine measure_mono_null (compl_subset_compl.mpr ?_) GenContFract.gaussMeasure_compl_Icc
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C := by
    refine BorelSpace.measurable_eq.trans ((borel_eq_generateFrom_Ioc_le ℝ).trans ?_)
    congr 1
    ext s
    simp only [C, mem_ofPred_eq, eq_comm]
  refine IsStronglyMixing.of_generateFrom_isSetSemiring (C := C)
    GenContFract.measurePreserving_gaussMap IsSetSemiring.Ioc hcov hgen ?_
  rintro A B ⟨a₁, b₁, _, rfl⟩ ⟨a₂, b₂, _, rfl⟩
  simpa only [probReal_univ, mul_one] using
    tendsto_gaussMeasure_real_preimage_iterate_inter_Ioc measurableSet_Ioc a₂ b₂

/-- Ergodicity of the classical Gauss map `GenContFract.gaussMap` with respect to
`GenContFract.gaussMeasure`. -/
theorem ergodic_gaussMap : Ergodic (GenContFract.gaussMap : ℝ → ℝ) GenContFract.gaussMeasure :=
  isStronglyMixing_gaussMap.ergodic

end

end Papers.arxiv_1506_00144
