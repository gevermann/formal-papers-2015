/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the Ambarzumyan's
   theorem for the Quasi-periodic Problem", arXiv:1503.01869v1, https://arxiv.org/abs/1503.01869.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1503_01869.FormBridge
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Order.Northcott
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralCutoff
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Operator Identification and Discrete Spectrum of `L_t(q)`

Identifies the Kato form operator of `quasiPeriodicForm` on `CircleSobolev 1 ℂ` with the classical
differential operator `quasiPeriodicSLOperator` on `L²(0, 1)`, and deduces self-adjointness,
lower boundedness, compact resolvent, and purely discrete point spectrum `σ(L_t(q)) = σ_p(L_t(q))`
for every real potential `q ∈ L¹(0, 1)`.

## Main declarations

* `Papers.arxiv_1503_01869.formOperator_eq_quasiPeriodicSLOperator`: exact operator equality
  `formOperator (sobolevInclusion t) (quasiPeriodicForm t q hq) = quasiPeriodicSLOperator t q`.
* `Papers.arxiv_1503_01869.isSelfAdjoint_quasiPeriodicSLOperator` and
  `Papers.arxiv_1503_01869.hasCompactResolvent_quasiPeriodicSLOperator`: self-adjointness and
  compact resolvent of `L_t(q)`.
* `Papers.arxiv_1503_01869.spectrum_quasiPeriodicSLOperator_eq_pointSpectrum`: equality of full
  spectrum and point spectrum `σ(L_t(q)) = σ_p(L_t(q))`, nonemptiness, and lower boundedness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1503.01869v1`):
* Self-adjointness and discrete eigenvalue spectrum of `L_t(q)` (Section 1, lines 127–133):
  `isSelfAdjoint_quasiPeriodicSLOperator`, `spectrum_quasiPeriodicSLOperator_eq_pointSpectrum`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ComplexConjugate Real Topology

namespace Papers.arxiv_1503_01869

/-! ### Inner product and Fourier helpers -/

private lemma inner_circleSobolev_zero_eq_integral (a b : TauCeti.CircleSobolev 0 ℂ) :
    ⟪a, b⟫_ℂ = ∫ x in (0 : ℝ)..1,
      conj (⇑(circleLpToIoc (@TauCeti.CircleSobolev.toLpₗᵢ 1 fact_one_pos a)) x) *
        ⇑(circleLpToIoc (@TauCeti.CircleSobolev.toLpₗᵢ 1 fact_one_pos b)) x := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  have h1 : ⟪a, b⟫_ℂ = ⟪TauCeti.CircleSobolev.toLpₗᵢ 1 a, TauCeti.CircleSobolev.toLpₗᵢ 1 b⟫_ℂ :=
    ((TauCeti.CircleSobolev.toLpₗᵢ 1).inner_map_map a b).symm
  have h2 : ⟪TauCeti.CircleSobolev.toLpₗᵢ 1 a, TauCeti.CircleSobolev.toLpₗᵢ 1 b⟫_ℂ =
      ⟪circleLpToIoc (TauCeti.CircleSobolev.toLpₗᵢ 1 a),
        circleLpToIoc (TauCeti.CircleSobolev.toLpₗᵢ 1 b)⟫_ℂ :=
    (circleLpToIoc.inner_map_map _ _).symm
  rw [h1, h2, L2.inner_def, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [RCLike.inner_apply, mul_comm]

lemma single_eval_continuousMap (n : ℤ) (x : ℝ) :
    TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1)
      (TauCeti.CircleSobolev.single n (1 : ℂ)) (x : UnitAddCircle) =
      fourier (T := 1) n (x : UnitAddCircle) := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  rw [TauCeti.CircleSobolev.toContinuousMap_single]
  simp

private lemma covariantDeriv_single_apply_ae (t : ℝ) (n : ℤ) :
    ⇑(circleLpToIoc (@TauCeti.CircleSobolev.toLpₗᵢ 1 fact_one_pos
        (covariantDeriv t (TauCeti.CircleSobolev.single n (1 : ℂ))))) =ᵐ[VolUnitInterval]
      fun x : ℝ ↦ ((2 * π * I * (n : ℂ) + I * (t : ℂ)) *
        fourier (T := 1) n (x : UnitAddCircle)) := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  have hcov : covariantDeriv t (TauCeti.CircleSobolev.single n (1 : ℂ)) =
      TauCeti.CircleSobolev.single n (2 * π * I * (n : ℂ) + I * (t : ℂ)) := by
    simp only [covariantDeriv_apply, TauCeti.CircleSobolev.derivative_single,
      TauCeti.CircleSobolev.inclusion_single, Complex.ofReal_one, div_one, smul_eq_mul, mul_one,
      ← map_smul, ← map_add]
  rw [hcov]
  have hinc : TauCeti.CircleSobolev.single (s := 0) n (2 * π * I * (n : ℂ) + I * (t : ℂ)) =
      TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (TauCeti.CircleSobolev.single (s := 1) n (2 * π * I * (n : ℂ) + I * (t : ℂ))) := by
    rw [TauCeti.CircleSobolev.inclusion_single]
  rw [hinc]
  filter_upwards [coeFn_circleSobolev_H1
    (TauCeti.CircleSobolev.single (s := 1) n (2 * π * I * (n : ℂ) + I * (t : ℂ)))] with x hx
  rw [hx, TauCeti.CircleSobolev.toContinuousMap_single]
  simp [smul_eq_mul, mul_comm]

/-! ### Regularity upgrade: `formOperator ≤ quasiPeriodicSLOperator` -/

private lemma formOperator_le_quasiPeriodicSLOperator (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    MagneticSchrodinger.formOperator (sobolevInclusion t) (quasiPeriodicForm t q hq)
      (sobolevInclusion_injective t) (denseRange_sobolevInclusion t) ≤
      quasiPeriodicSLOperator t q := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  set FOp := MagneticSchrodinger.formOperator (sobolevInclusion t) (quasiPeriodicForm t q hq)
    (sobolevInclusion_injective t) (denseRange_sobolevInclusion t)
  suffices hmain : ∀ u : FOp.domain, ∃ hu : (u : L2UnitInterval) ∈
      (quasiPeriodicSLOperator t q).domain,
      quasiPeriodicSLOperator t q ⟨(u : L2UnitInterval), hu⟩ = FOp u by
    refine ⟨fun x hx ↦ (hmain ⟨x, hx⟩).1, fun u v huv ↦ ?_⟩
    obtain ⟨hu, heq⟩ := hmain u
    have hv_eq : v = ⟨(u : L2UnitInterval), hu⟩ := Subtype.ext huv.symm
    rw [hv_eq, heq]
  intro u
  obtain ⟨w, hw_eq, hform⟩ := MagneticSchrodinger.exists_preimage_formOperator
    (sobolevInclusion_injective t) (denseRange_sobolevInclusion t) u
  set φ : ℝ → ℂ := fun x ↦
    TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) w (x : UnitAddCircle)
  set g : ℝ → ℂ := ⇑(circleLpToIoc (@TauCeti.CircleSobolev.toLpₗᵢ 1 fact_one_pos
    (@TauCeti.CircleSobolev.derivative 0 1 ℂ _ _ 1 fact_one_pos
      (by norm_num : (0 : ℝ) + 1 ≤ 1) w)))
  obtain ⟨hφ_ac, _, _, hφ_deriv⟩ := ae_hasDerivAt_circleSobolev w
  have hφ_per : φ 0 = φ 1 := by
    dsimp only [φ]
    congr 1
    exact (AddCircle.coe_period (1 : ℝ)).symm.trans (by simp)
  set f : ℝ → ℂ := ⇑(FOp u)
  have hf_memLp : MemLp f 2 VolUnitInterval := Lp.memLp (FOp u)
  have hf_int : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hf_memLp.integrable one_le_two
  set p : ℝ → ℂ := fun x ↦ g x + I * (t : ℂ) * φ x
  have hp_memLp : MemLp p 2 VolUnitInterval := by
    have hg_memLp : MemLp g 2 VolUnitInterval := Lp.memLp _
    have hφ_cont : Continuous φ :=
      (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) w).continuous.comp
        (AddCircle.continuous_mk' 1)
    have hφ_memLp : MemLp φ 2 VolUnitInterval :=
      (hφ_cont.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self).mono_exponent le_top
    exact hg_memLp.add (hφ_memLp.const_smul (I * (t : ℂ)))
  have hp_int : IntervalIntegrable p volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hp_memLp.integrable one_le_two
  have hp_ae : ⇑(circleLpToIoc (@TauCeti.CircleSobolev.toLpₗᵢ 1 fact_one_pos
      (covariantDeriv t w))) =ᵐ[VolUnitInterval] p := by
    have hlin := covariantDeriv_apply t w
    have hmap : circleLpToIoc (TauCeti.CircleSobolev.toLpₗᵢ 1 (covariantDeriv t w)) =
        circleLpToIoc (TauCeti.CircleSobolev.toLpₗᵢ 1
          (TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) w)) +
        (I * (t : ℂ)) • circleLpToIoc (TauCeti.CircleSobolev.toLpₗᵢ 1
          (TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w)) := by
      rw [hlin, map_add, map_smul, map_add, map_smul]
    have hadd_ae := Lp.coeFn_add
      (circleLpToIoc (TauCeti.CircleSobolev.toLpₗᵢ 1
        (TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) w)))
      ((I * (t : ℂ)) • circleLpToIoc (TauCeti.CircleSobolev.toLpₗᵢ 1
        (TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w)))
    have hsm_ae := Lp.coeFn_smul (I * (t : ℂ))
      (circleLpToIoc (TauCeti.CircleSobolev.toLpₗᵢ 1
        (TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w)))
    filter_upwards [hadd_ae, hsm_ae, coeFn_circleSobolev_H1 w] with x hadd hsm hinc
    rw [hmap, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hinc]
  set h : ℝ → ℂ := fun x ↦ -I * (t : ℂ) * p x + (q x : ℂ) * φ x - gaugeFun (-t) x * f x
  have hh_int : IntervalIntegrable h volume 0 1 := by
    have hqI : IntervalIntegrable (fun x : ℝ ↦ (q x : ℂ)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hq.ofReal
    have hφ_cont : ContinuousOn φ (uIcc 0 1) :=
      ((TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) w).continuous.comp
        (AddCircle.continuous_mk' 1)).continuousOn
    have hg_cont : ContinuousOn (gaugeFun (-t)) (uIcc 0 1) :=
      (gaugeFun_continuous (-t)).continuousOn
    have h1 : IntervalIntegrable (fun x ↦ -I * (t : ℂ) * p x) volume 0 1 :=
      hp_int.const_mul (-I * (t : ℂ))
    have h2 : IntervalIntegrable (fun x ↦ (q x : ℂ) * φ x) volume 0 1 :=
      hqI.mul_continuousOn hφ_cont
    have h3 : IntervalIntegrable (fun x ↦ gaugeFun (-t) x * f x) volume 0 1 :=
      hf_int.continuousOn_smul hg_cont
    exact (h1.add h2).sub h3
  set H₀ : ℝ → ℂ := fun x ↦ ∫ s in (0 : ℝ)..x, h s
  have hH₀_ac : AbsolutelyContinuousOnInterval H₀ 0 1 :=
    hh_int.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) (by simp)
  have hH₀_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt H₀ (h x) x := by
    filter_upwards [hh_int.ae_hasDerivAt_integral] with x hx hxmem
    exact hx (uIoc_subset_uIcc hxmem) 0 (by simp)
  -- Test form identity on `single n 1` to compute Fourier coefficients of `p` and `h`
  have hfc_id (n : ℤ) :
      (2 * π * I * (n : ℂ)) * fourierCoeffOn zero_lt_one p n =
        fourierCoeffOn zero_lt_one h n := by
    have hv := hform (TauCeti.CircleSobolev.single n (1 : ℂ))
    rw [quasiPeriodicForm_apply, freeForm_apply, potentialForm_apply,
      inner_circleSobolev_zero_eq_integral] at hv
    have hfree_int :
        ∫ x in (0 : ℝ)..1,
          conj (⇑(circleLpToIoc (@TauCeti.CircleSobolev.toLpₗᵢ 1 fact_one_pos
              (covariantDeriv t (TauCeti.CircleSobolev.single n (1 : ℂ))))) x) *
            ⇑(circleLpToIoc (@TauCeti.CircleSobolev.toLpₗᵢ 1 fact_one_pos
              (covariantDeriv t w))) x =
          ((-2 * π * I * (n : ℂ) - I * (t : ℂ))) * fourierCoeffOn zero_lt_one p n := by
      rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
        intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [covariantDeriv_single_apply_ae t n, hp_ae] with x hsing hpx
      rw [hsing, hpx, map_mul, ← fourier_neg, map_add, map_mul, map_mul, map_mul, map_mul,
        Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
        Complex.conj_ofReal, smul_eq_mul]
      ring
    have hpot_int :
        ∫ x in (0 : ℝ)..1, (q x : ℂ) *
          conj (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1)
            (TauCeti.CircleSobolev.single n (1 : ℂ)) (x : UnitAddCircle)) *
          TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) w
            (x : UnitAddCircle) =
          fourierCoeffOn zero_lt_one (fun x ↦ (q x : ℂ) * φ x) n := by
      rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [single_eval_continuousMap, ← fourier_neg, smul_eq_mul]
      ring
    have hrhs_int :
        ⟪sobolevInclusion t (TauCeti.CircleSobolev.single n (1 : ℂ)), FOp u⟫_ℂ =
          fourierCoeffOn zero_lt_one (fun x ↦ gaugeFun (-t) x * f x) n := by
      rw [L2.inner_def, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
        intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae ?_
      filter_upwards [sobolevInclusion_apply_ae t (TauCeti.CircleSobolev.single n (1 : ℂ))]
        with x hinc
      rw [RCLike.inner_apply, hinc, single_eval_continuousMap, map_mul, conj_gaugeFun,
        ← fourier_neg, smul_eq_mul]
      ring
    rw [hfree_int, hpot_int, hrhs_int] at hv
    have hqφ_int : IntervalIntegrable (fun x ↦ (q x : ℂ) * φ x) volume 0 1 := by
      have hqI : IntervalIntegrable (fun x : ℝ ↦ (q x : ℂ)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]; exact hq.ofReal
      exact hqI.mul_continuousOn
        (((TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) w).continuous.comp
          (AddCircle.continuous_mk' 1)).continuousOn)
    have hgf_int : IntervalIntegrable (fun x ↦ gaugeFun (-t) x * f x) volume 0 1 :=
      hf_int.continuousOn_smul (gaugeFun_continuous (-t)).continuousOn
    have itp_int : IntervalIntegrable (fun x ↦ -I * (t : ℂ) * p x) volume 0 1 :=
      hp_int.const_mul (-I * (t : ℂ))
    have hitp_fc : fourierCoeffOn zero_lt_one (fun x ↦ -I * (t : ℂ) * p x) n =
        (-I * (t : ℂ)) * fourierCoeffOn zero_lt_one p n := by
      rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
        one_smul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [smul_eq_mul]; ring
    have hh_fc : fourierCoeffOn zero_lt_one h n =
        (-I * (t : ℂ)) * fourierCoeffOn zero_lt_one p n +
          fourierCoeffOn zero_lt_one (fun x ↦ (q x : ℂ) * φ x) n -
          fourierCoeffOn zero_lt_one (fun x ↦ gaugeFun (-t) x * f x) n := by
      have h1 := TauCeti.fourierCoeffOn_sub zero_lt_one (itp_int.add hqφ_int) hgf_int n
      have h2 := TauCeti.fourierCoeffOn_add zero_lt_one itp_int hqφ_int n
      dsimp only [h]
      rw [h1, h2, hitp_fc]
    rw [hh_fc]
    linear_combination -hv
  -- Periodicity `H₀ 0 = H₀ 1` from `n = 0`
  have hH₀_per : H₀ 0 = H₀ 1 := by
    have h0 := hfc_id 0
    simp only [Int.cast_zero, mul_zero, zero_mul] at h0
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul] at h0
    have hint0 : ∫ x in (0 : ℝ)..1, h x = 0 := by simpa using h0.symm
    simp only [H₀, intervalIntegral.integral_same, hint0]
  -- Fourier coefficients of `p - H₀` vanish for all `n`
  let c₀ : ℂ := fourierCoeffOn zero_lt_one p 0 - fourierCoeffOn zero_lt_one H₀ 0
  have hp_sub_fc (n : ℤ) :
      fourierCoeffOn zero_lt_one (fun x ↦ p x - (c₀ + H₀ x)) n = 0 := by
    have hcH_int : IntervalIntegrable (fun x ↦ c₀ + H₀ x) volume 0 1 :=
      intervalIntegrable_const.add hH₀_ac.continuousOn.intervalIntegrable
    rw [TauCeti.fourierCoeffOn_sub zero_lt_one hp_int hcH_int,
      TauCeti.fourierCoeffOn_add zero_lt_one intervalIntegrable_const
        hH₀_ac.continuousOn.intervalIntegrable]
    rcases eq_or_ne n 0 with rfl | hn
    · have hc0 : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ c₀) 0 = c₀ := by
        simp [fourierCoeffOn_eq_integral]
      rw [hc0]; dsimp only [c₀]; ring
    · have hc_n : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ c₀) n = 0 := by
        have h1 : fourierCoeffOn zero_lt_one
            (fun x : ℝ ↦ c₀ + (0 : ℂ) * fourier (0 : ℤ) (x : AddCircle ((1 : ℝ) - 0))) n =
            (Pi.single (0 : ℤ) c₀ : ℤ → ℂ) n + (Pi.single (0 : ℤ) (0 : ℂ) : ℤ → ℂ) n :=
          TauCeti.fourierCoeffOn_const_add_mul_fourier zero_lt_one c₀ (0 : ℂ) (0 : ℤ) n
        simpa [Pi.single_eq_of_ne hn] using h1
      have hd := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints zero_lt_one
        hH₀_ac hH₀_deriv hH₀_per n
      rw [Complex.ofReal_zero, sub_zero, Complex.ofReal_one, div_one, smul_eq_mul, ← hfc_id n] at hd
      have hne : (2 * π * I * (n : ℂ)) ≠ 0 := by simp [hn, Real.pi_ne_zero, I_ne_zero]
      have heq_n : fourierCoeffOn zero_lt_one p n = fourierCoeffOn zero_lt_one H₀ n :=
        mul_left_cancel₀ hne hd
      rw [hc_n, zero_add, heq_n, sub_self]
  have hp_diff_memLp : MemLp (fun x ↦ p x - (c₀ + H₀ x)) 2 VolUnitInterval := by
    have hcH_cont : ContinuousOn (fun x ↦ c₀ + H₀ x) (Icc 0 1) :=
      continuousOn_const.add (by simpa using hH₀_ac.continuousOn)
    have hcH_memLp : MemLp (fun x ↦ c₀ + H₀ x) 2 VolUnitInterval :=
      (hcH_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self).mono_exponent le_top
    exact hp_memLp.sub hcH_memLp
  have hp_eq_ae : p =ᵐ[VolUnitInterval] fun x ↦ c₀ + H₀ x := by
    have hz := MeasureTheory.IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero zero_lt_one
      (hp_diff_memLp.integrable one_le_two) hp_sub_fc
    filter_upwards [hz] with x hx
    exact sub_eq_zero.mp hx
  -- Construct continuous quasi-periodic representatives `(y, y', y'', f)`
  set P : ℝ → ℂ := fun x ↦ c₀ + H₀ x
  have hP_ac : AbsolutelyContinuousOnInterval P 0 1 := by
    have hc_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c₀) 0 1 := by
      simp only [AbsolutelyContinuousOnInterval, dist_self, Finset.sum_const_zero]
      exact tendsto_const_nhds
    exact hc_ac.add hH₀_ac
  have hP_per : P 0 = P 1 := by simp only [P, hH₀_per]
  have hP_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt P (h x) x := by
    filter_upwards [hH₀_deriv] with x hx hxmem
    exact (hx hxmem).const_add c₀
  set y : ℝ → ℂ := fun x ↦ gaugeFun t x * φ x
  set y' : ℝ → ℂ := fun x ↦ gaugeFun t x * P x
  set y'' : ℝ → ℂ := fun x ↦ gaugeFun t x * (h x + I * (t : ℂ) * P x)
  have hexp_t : ContDiff ℝ 1 (gaugeFun t) := gaugeFun_contDiff t
  have hdt_gauge (x : ℝ) : HasDerivAt (gaugeFun t) (I * (t : ℂ) * gaugeFun t x) x :=
    gaugeFun_hasDerivAt t x
  have hy_ac : AbsolutelyContinuousOnInterval y 0 1 :=
    AbsolutelyContinuousOnInterval.smul (M := ℂ)
      (hexp_t.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := 1)) hφ_ac
  have hy'_ac : AbsolutelyContinuousOnInterval y' 0 1 :=
    AbsolutelyContinuousOnInterval.smul (M := ℂ)
      (hexp_t.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := 1)) hP_ac
  have hy_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt y (y' x) x := by
    have hp_ae_vol : ∀ᵐ x : ℝ, x ∈ Ioc (0 : ℝ) 1 → p x = P x :=
      (ae_restrict_iff' measurableSet_Ioc).mp hp_eq_ae
    filter_upwards [hφ_deriv, hp_ae_vol] with x hφx hpx hxmem
    have hmem_ioc : x ∈ Ioc (0 : ℝ) 1 := by rwa [uIoc_of_le zero_le_one] at hxmem
    have hprod := (hdt_gauge x).mul (hφx hxmem)
    refine hprod.congr_deriv ?_
    have hpP := hpx hmem_ioc
    dsimp only [y', p] at hpP ⊢
    rw [← hpP]
    ring
  have hy'_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt y' (y'' x) x := by
    filter_upwards [hP_deriv] with x hPx hxmem
    have hprod := (hdt_gauge x).mul (hPx hxmem)
    refine hprod.congr_deriv ?_
    dsimp only [y'']
    ring
  have hy''_int : IntervalIntegrable y'' volume 0 1 :=
    hy'_ac.intervalIntegrable_of_ae_hasDerivAt hy'_deriv
  have hy'_int_eq : ∀ x ∈ Icc (0 : ℝ) 1, y' x = y' 0 + ∫ s in (0 : ℝ)..x, y'' s := fun x hx ↦ by
    have hsub : uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2
    have hder_x : ∀ᵐ s, s ∈ uIoc (0 : ℝ) x → HasDerivAt y' (y'' s) s := by
      filter_upwards [hy'_deriv] with s hs hsmem
      apply hs
      rw [uIoc_of_le hx.1] at hsmem
      rw [uIoc_of_le zero_le_one]
      exact ⟨hsmem.1, hsmem.2.trans hx.2⟩
    have hftc := (hy'_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt hder_x
    linear_combination -hftc
  have hy_int_eq : ∀ x ∈ Icc (0 : ℝ) 1, y x = y 0 + ∫ s in (0 : ℝ)..x, y' s := fun x hx ↦ by
    have hsub : uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2
    have hder_x : ∀ᵐ s, s ∈ uIoc (0 : ℝ) x → HasDerivAt y (y' s) s := by
      filter_upwards [hy_deriv] with s hs hsmem
      apply hs
      rw [uIoc_of_le hx.1] at hsmem
      rw [uIoc_of_le zero_le_one]
      exact ⟨hsmem.1, hsmem.2.trans hx.2⟩
    have hftc := (hy_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt hder_x
    linear_combination -hftc
  have hbc_y : y 1 = exp (I * (t : ℂ)) * y 0 := by
    simp only [y, gaugeFun_apply, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      exp_zero, one_mul, ← hφ_per]
  have hbc_y' : y' 1 = exp (I * (t : ℂ)) * y' 0 := by
    simp only [y', gaugeFun_apply, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      exp_zero, one_mul, ← hP_per]
  have hde_ae : ∀ᵐ x ∂VolUnitInterval, -y'' x + (q x : ℂ) * y x = f x := by
    filter_upwards [hp_eq_ae] with x hpx
    dsimp only [y'', y, h]
    rw [hpx]
    have hg1 := gaugeFun_mul_neg t x
    linear_combination f x * hg1
  have hSL : IsQuasiPeriodicSLFun t q y y' y'' f :=
    (isQuasiPeriodicSLFun_def t q y y' y'' f).mpr
      ⟨hy''_int, hy'_int_eq, hy_int_eq, hbc_y, hbc_y', hde_ae, hf_memLp⟩
  have hy_memLp : MemLp y 2 VolUnitInterval := hSL.memLp_val
  have hy_toLp : hy_memLp.toLp y = (u : L2UnitInterval) := by
    rw [← hw_eq]
    refine Lp.ext ?_
    filter_upwards [hy_memLp.coeFn_toLp, sobolevInclusion_apply_ae t w] with x hx1 hx2
    exact hx1.trans hx2.symm
  have hu_dom : (u : L2UnitInterval) ∈ (quasiPeriodicSLOperator t q).domain :=
    (mem_quasiPeriodicSLOperator_domain_iff t q (u : L2UnitInterval)).mpr
      ⟨y, y', y'', f, hSL, hy_memLp, hy_toLp⟩
  refine ⟨hu_dom, ?_⟩
  rw [quasiPeriodicSLOperator_apply_eq ⟨(u : L2UnitInterval), hu_dom⟩ hSL hy_toLp]
  refine Lp.ext ?_
  exact hSL.memLp_rhs.coeFn_toLp

/-! ### Self-adjointness, compact resolvent, and discrete spectrum of `L_t(q)` -/

/-- Exact operator equality between the Kato form operator on `CircleSobolev 1 ℂ` and the classical
quasi-periodic Sturm–Liouville differential operator `quasiPeriodicSLOperator t q`. -/
theorem formOperator_eq_quasiPeriodicSLOperator (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    MagneticSchrodinger.formOperator (sobolevInclusion t) (quasiPeriodicForm t q hq)
      (sobolevInclusion_injective t) (denseRange_sobolevInclusion t) =
      quasiPeriodicSLOperator t q :=
  (isSelfAdjoint_formOperator_quasiPeriodic t q hq).1.eq_of_le_of_isFormalAdjoint
    (isFormalAdjoint_quasiPeriodicSLOperator t q)
    (formOperator_le_quasiPeriodicSLOperator t q hq)

/-- The Sturm–Liouville operator `L_t(q)` is self-adjoint in `L²(0, 1)` for every `q ∈ L¹(0, 1)`
and `t ∈ ℝ`. -/
theorem isSelfAdjoint_quasiPeriodicSLOperator (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    IsSelfAdjoint (quasiPeriodicSLOperator t q) := by
  rw [← formOperator_eq_quasiPeriodicSLOperator t q hq]
  exact (isSelfAdjoint_formOperator_quasiPeriodic t q hq).1

/-- The Sturm–Liouville operator `L_t(q)` is bounded below in `L²(0, 1)` for `q ∈ L¹(0, 1)`. -/
theorem exists_hasLowerBound_quasiPeriodicSLOperator (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    ∃ γ : ℝ, (quasiPeriodicSLOperator t q).HasLowerBound γ := by
  obtain ⟨_, c, hlb, _⟩ := isSelfAdjoint_formOperator_quasiPeriodic t q hq
  rw [formOperator_eq_quasiPeriodicSLOperator t q hq] at hlb
  exact ⟨-c, hlb⟩

/-- The Sturm–Liouville operator `L_t(q)` has compact resolvent for `q ∈ L¹(0, 1)`. -/
theorem hasCompactResolvent_quasiPeriodicSLOperator (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    (quasiPeriodicSLOperator t q).HasCompactResolvent := by
  rw [← formOperator_eq_quasiPeriodicSLOperator t q hq]
  exact hasCompactResolvent_formOperator_quasiPeriodic t q hq

lemma nontrivial_L2UnitInterval : Nontrivial L2UnitInterval := by
  obtain ⟨hy, _, hne, _⟩ := zero_potential_eigenfunction 0 0
  exact ⟨⟨hy.toLp _, 0, hne⟩⟩

/-- For `q ∈ L¹(0, 1)`, the spectrum of `L_t(q)` consists purely of eigenvalues accumulating only
at `+∞`: `σ(L_t(q)) = σ_p(L_t(q))`, the real spectrum is nonempty, and bounded below. -/
theorem spectrum_quasiPeriodicSLOperator_eq_pointSpectrum (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    (quasiPeriodicSLOperator t q).spectrum = (quasiPeriodicSLOperator t q).pointSpectrum ∧
      {r : ℝ | (r : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum}.Nonempty ∧
      BddBelow {r : ℝ | (r : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum} := by
  have hSA := isSelfAdjoint_quasiPeriodicSLOperator t q hq
  have hCR := hasCompactResolvent_quasiPeriodicSLOperator t q hq
  obtain ⟨γ, hlb⟩ := exists_hasLowerBound_quasiPeriodicSLOperator t q hq
  obtain ⟨κ, b, lam, hAb⟩ :=
    hSA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hCR
  have hlam_lb (k : κ) : γ ≤ lam k := by
    obtain ⟨hk, heq⟩ := hAb k
    have h1 := hlb.le_re_inner ⟨b k, hk⟩
    have hnorm1 : ‖b k‖ = 1 := b.orthonormal.1 k
    have hinner1 : RCLike.re ⟪b k, (lam k : ℂ) • b k⟫_ℂ = lam k := by
      rw [inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hb2 : (⟪b k, b k⟫_ℂ).re = ‖b k‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using
          (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (b k)).symm
      rw [hb2, hnorm1, one_pow, mul_one]
    rw [heq, hinner1, Submodule.coe_mk, hnorm1, one_pow, mul_one] at h1
    exact h1
  have hnorth : Northcott fun k ↦ ‖(lam k : ℂ)‖ :=
    hCR.northcott_norm_of_orthonormal b.orthonormal hAb
  have htend_abs : Tendsto (fun k ↦ |lam k|) cofinite atTop := by
    have h := (northcott_iff_tendsto (h := fun k ↦ ‖(lam k : ℂ)‖)).mp hnorth
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h
  have htend : Tendsto lam cofinite atTop := by
    rw [tendsto_atTop]
    intro M
    filter_upwards [htend_abs.eventually_ge_atTop (max M (|γ| + 1))] with k hk
    have hk_pos : 0 ≤ lam k := by
      by_contra hneg
      push Not at hneg
      have habs : |lam k| = -lam k := abs_of_neg hneg
      have hγ_le := le_abs_self (-γ)
      rw [abs_neg] at hγ_le
      linarith [hlam_lb k, le_max_right M (|γ| + 1)]
    rw [abs_of_nonneg hk_pos] at hk
    exact (le_max_left M (|γ| + 1)).trans hk
  have hspec_range := MagneticSchrodinger.spectrum_eq_range_of_hilbertBasis hSA b hAb htend
  have hrange_sub : (((↑) : ℝ → ℂ) '' Set.range lam) ⊆
      (quasiPeriodicSLOperator t q).pointSpectrum := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨hk, heq⟩ := hAb k
    have hbk_ne : b k ≠ 0 := by
      intro h0
      have hn := b.orthonormal.1 k
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    exact (LinearPMap.mem_pointSpectrum_iff).mpr ⟨⟨b k, hk⟩, hbk_ne, heq⟩
  have hspec_eq : (quasiPeriodicSLOperator t q).spectrum =
      (quasiPeriodicSLOperator t q).pointSpectrum :=
    Subset.antisymm (hspec_range ▸ hrange_sub) (LinearPMap.pointSpectrum_subset_spectrum _)
  have hκ_nonempty : Nonempty κ := by
    have : Nontrivial L2UnitInterval := nontrivial_L2UnitInterval
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    obtain ⟨u, hu⟩ := exists_ne (0 : L2UnitInterval)
    have hsum := b.hasSum_repr u
    have h0 : u = 0 := by
      refine hsum.unique ?_
      have heq0 : (fun i : κ ↦ (b.repr u i) • b i) = 0 := by
        ext k
        exact hempty.elim k
      rw [heq0]
      exact hasSum_zero
    exact hu h0
  obtain ⟨k₀⟩ := hκ_nonempty
  have hmem0 : ((lam k₀ : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum) := by
    rw [hspec_range]
    exact ⟨lam k₀, ⟨k₀, rfl⟩, rfl⟩
  have hbdd : BddBelow {r : ℝ | (r : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum} :=
    ⟨γ, fun r hr ↦ hSA.hasLowerBound_imp_bddBelow_realSpectrum hlb r hr⟩
  exact ⟨hspec_eq, ⟨lam k₀, hmem0⟩, hbdd⟩

end Papers.arxiv_1503_01869
