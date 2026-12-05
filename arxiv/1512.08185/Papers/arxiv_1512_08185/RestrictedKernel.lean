module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, M. V.
   Melikian, "Phase diagram for one-way traffic flow with local control", arXiv:1512.08185 (v1),
   https://arxiv.org/abs/1512.08185. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_08185.Defs
public import Papers.arxiv_1512_08185.ODE
public import Papers.arxiv_1512_08185.Spectrum
public import Papers.arxiv_1512_08185.RestrictedContour
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Restricted Contour Kernel ODEs and Solution Representation

This module computes the initial values of the restricted-contour kernel `gammaKernel α ω m p`
at `t = 0` for `0 < α ≤ 2ω`, proves parametric time differentiation and the inhomogeneous ODE
hierarchy `gammaKernel_ode_zero` and `gammaKernel_ode_succ`, and derives the exact restricted
contour integral representation `isAuxiliarySolution_eq_gammaContour` for auxiliary solutions.

## Main declarations

- `Papers.arxiv_1512_08185.gammaKernel_zero_zero_zero`,
  `Papers.arxiv_1512_08185.gammaKernel_succ_zero_zero`,
  `Papers.arxiv_1512_08185.gammaKernel_zero_one_zero`,
  `Papers.arxiv_1512_08185.gammaKernel_succ_one_zero`: exact kernel initial values at `t = 0`.
- `Papers.arxiv_1512_08185.hasDerivAt_gammaKernel`,
  `Papers.arxiv_1512_08185.continuous_gammaKernel`: time differentiation `(d/dt)` and
  continuity of `gammaKernel`.
- `Papers.arxiv_1512_08185.gammaKernel_ode_zero`,
  `Papers.arxiv_1512_08185.gammaKernel_ode_succ`: second-order ODE recurrence in `m`.
- `Papers.arxiv_1512_08185.isAuxiliarySolution_eq_gammaContour`: exact contour representation
  `q_k(t) = gammaLinearTerm ... + gammaForcingTerm ...` for `0 < α ≤ 2ω`.

## Source correspondence

Corresponds to Section 3.4 (Equations (34)–(37) on lines 854–866) of `arXiv:1512.08185v1`
(`main.tex`).

## Formalization Notes

None in the contour representation itself (the parameter condition typo `\sqrt{2} ≤ α ≤ 2ω` in
Lemma 3 on line 836 is noted in `RestrictedContour.lean` and `RestrictedStability.lean`).
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory intervalIntegral Complex

/-! ### Initial Values of `gammaKernel` at `t = 0` -/

private lemma gammaIntegral_critical_eq_circleIntegral {ω : ℝ} (hω : 0 < ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (-(ω : ℂ)) ω)) :
    gammaIntegral (2 * ω) ω f = ∮ z in C((-(ω : ℂ)), ω), f z := by
  have hr : underdampedTau (2 * ω) ω = 0 := by
    rw [underdampedTau_def]; norm_num [show ω ^ 2 - (2 * ω) ^ 2 / 4 = 0 by ring]
  have hθ : gammaTheta (2 * ω) ω = 0 := by
    rw [gammaTheta_apply, hr, zero_div, Real.arcsin_zero]
  have hU_eq : ∀ θ : ℝ, zUpper (2 * ω) ω θ = circleMap (-(ω : ℂ)) ω θ := by
    intro θ; rw [zUpper_apply, hr, circleMap]; push_cast; ring
  have hL_eq : ∀ θ : ℝ, zLower (2 * ω) ω θ = circleMap (-(ω : ℂ)) ω θ := by
    intro θ; rw [zLower_apply, hr, circleMap]; push_cast; ring
  have hint1 : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap (-(ω : ℂ)) ω) θ • f (circleMap (-(ω : ℂ)) ω θ))
      volume 0 Real.pi := by
    have hc : ContinuousOn (fun θ : ℝ ↦ (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) *
        f (circleMap (-(ω : ℂ)) ω θ)) (Set.Icc 0 Real.pi) := by
      refine (Continuous.continuousOn (f := fun θ : ℝ ↦
          I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) (by fun_prop)).mul
        (hf.comp ?_ fun (θ : ℝ) _ ↦ ?_)
      · exact (continuous_circleMap (-(ω : ℂ)) ω).continuousOn
      · exact circleMap_mem_sphere (-(ω : ℂ)) hω.le θ
    refine (hc.intervalIntegrable_of_Icc Real.pi_pos.le).congr fun θ _ ↦ ?_
    rw [smul_eq_mul, deriv_circleMap]
    simp only [circleMap, zero_add]
    ring
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap (-(ω : ℂ)) ω) θ • f (circleMap (-(ω : ℂ)) ω θ))
      volume Real.pi (2 * Real.pi) := by
    have hc : ContinuousOn (fun θ : ℝ ↦ (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) *
        f (circleMap (-(ω : ℂ)) ω θ)) (Set.Icc Real.pi (2 * Real.pi)) := by
      refine (Continuous.continuousOn (f := fun θ : ℝ ↦
          I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) (by fun_prop)).mul
        (hf.comp ?_ fun (θ : ℝ) _ ↦ ?_)
      · exact (continuous_circleMap (-(ω : ℂ)) ω).continuousOn
      · exact circleMap_mem_sphere (-(ω : ℂ)) hω.le θ
    refine (hc.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])).congr fun θ _ ↦ ?_
    rw [smul_eq_mul, deriv_circleMap]
    simp only [circleMap, zero_add]
    ring
  rw [gammaIntegral_apply, (gammaTheta_apply (2 * ω) ω).symm.trans hθ, hr]
  simp only [mul_zero, integral_same, add_zero, sub_zero]
  have hI1 : (∫ θ in (0 : ℝ)..Real.pi,
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper (2 * ω) ω θ)) =
      ∫ θ in (0 : ℝ)..Real.pi,
        deriv (circleMap (-(ω : ℂ)) ω) θ • f (circleMap (-(ω : ℂ)) ω θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hU_eq, smul_eq_mul, deriv_circleMap]
    simp only [circleMap, zero_add]
    ring
  have hI2 : (∫ θ in Real.pi..(2 * Real.pi),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower (2 * ω) ω θ)) =
      ∫ θ in Real.pi..(2 * Real.pi),
        deriv (circleMap (-(ω : ℂ)) ω) θ • f (circleMap (-(ω : ℂ)) ω θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hL_eq, smul_eq_mul, deriv_circleMap]
    simp only [circleMap, zero_add]
    ring
  rw [hI1, hI2, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  rfl

private lemma gammaKernel_critical_zero_eval {ω : ℝ} (hω : 0 < ω) (m p : ℕ) (hp : p ≤ 1) :
    gammaKernel (2 * ω) ω m p 0 = if m = 0 ∧ p = 1 then 1 else 0 := by
  have hcP : Continuous (charPolyC (2 * ω) ω) := by
    have heq : charPolyC (2 * ω) ω = fun z : ℂ ↦
        z ^ 2 + ((2 * ω : ℝ) : ℂ) * z + ((ω ^ 2 : ℝ) : ℂ) := by
      ext z; rw [charPolyC_apply]; push_cast; ring
    rw [heq]; fun_prop
  have hc : ContinuousOn (fun z : ℂ ↦
      z ^ p * Complex.exp ((0 : ℂ) * z) * resolventPhi (2 * ω) ω z ^ m / charPolyC (2 * ω) ω z)
      (Metric.sphere (-(ω : ℂ)) ω) := by
    have hPne : ∀ z ∈ Metric.sphere (-(ω : ℂ)) ω, charPolyC (2 * ω) ω z ≠ 0 := by
      intro z hz
      have hdist : ‖z - (-(ω : ℂ))‖ = ω := by simpa [mem_sphere_iff_norm] using hz
      have hPeq : charPolyC (2 * ω) ω z = (z - (-(ω : ℂ))) ^ 2 := by
        rw [charPolyC_apply]; push_cast; ring
      rw [hPeq]
      exact pow_ne_zero 2 (norm_pos_iff.mp (hdist.symm ▸ hω))
    simp_rw [resolventPhi_eq_div_charPolyC]
    refine ContinuousOn.div ?_ hcP.continuousOn hPne
    refine ContinuousOn.mul (ContinuousOn.mul (continuous_pow p).continuousOn
        (Continuous.continuousOn (f := fun z : ℂ ↦ Complex.exp ((0 : ℂ) * z)) (by fun_prop))) ?_
    exact ContinuousOn.pow (ContinuousOn.div continuousOn_const hcP.continuousOn hPne) m
  rw [gammaKernel_apply, Complex.ofReal_zero, gammaIntegral_critical_eq_circleIntegral hω hc]
  have hcirc : (∮ z in C((-(ω : ℂ)), ω),
      z ^ p * Complex.exp ((0 : ℂ) * z) * resolventPhi (2 * ω) ω z ^ m / charPolyC (2 * ω) ω z) =
      (ω ^ 2 : ℂ) ^ m * ∮ z in C((-(ω : ℂ)), ω),
        z ^ p * (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 2)) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hω.le fun z _ ↦ ?_
    have hPeq : charPolyC (2 * ω) ω z = (z - (-(ω : ℂ))) ^ 2 := by
      rw [charPolyC_apply]; push_cast; ring
    rw [zero_mul, Complex.exp_zero, mul_one, resolventPhi_eq_div_charPolyC, hPeq, div_pow,
      show -(2 * (m : ℤ) + 2) = -((2 * m + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← pow_mul (z - (-(ω : ℂ))), pow_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hcirc]
  interval_cases p
  · have hzero : (∮ z in C((-(ω : ℂ)), ω),
        z ^ 0 * (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 2))) = 0 := by
      simp only [pow_zero, one_mul]
      exact circleIntegral.integral_sub_zpow_of_ne (by omega) _ _ _
    rw [hzero, mul_zero, mul_zero]; simp
  · have hcongr : (∮ z in C((-(ω : ℂ)), ω),
        z ^ 1 * (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 2))) =
        (∮ z in C((-(ω : ℂ)), ω), (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 1))) -
        (ω : ℂ) * (∮ z in C((-(ω : ℂ)), ω), (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 2))) := by
      have hi1 : CircleIntegrable (fun z : ℂ ↦ (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 1)))
          (-(ω : ℂ)) ω :=
        (circleIntegrable_sub_zpow_iff (c := -(ω : ℂ)) (w := -(ω : ℂ)) (R := ω)
          (n := -(2 * (m : ℤ) + 1))).mpr (by
            right; simp [abs_of_pos hω, hω.ne])
      have hi2 : CircleIntegrable (fun z : ℂ ↦ (ω : ℂ) * (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 2)))
          (-(ω : ℂ)) ω :=
        ((circleIntegrable_sub_zpow_iff (c := -(ω : ℂ)) (w := -(ω : ℂ)) (R := ω)
          (n := -(2 * (m : ℤ) + 2))).mpr (by
            right; simp [abs_of_pos hω, hω.ne])).const_mul _
      rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub hi1 hi2]
      refine circleIntegral.integral_congr hω.le fun z hz ↦ ?_
      have hdist : ‖z - (-(ω : ℂ))‖ = ω := by simpa [mem_sphere_iff_norm] using hz
      have hne : z - (-(ω : ℂ)) ≠ 0 := norm_pos_iff.mp (hdist.symm ▸ hω)
      have hzpow : (z - (-(ω : ℂ))) * (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 2)) =
          (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 1)) := by
        rw [← zpow_one_add₀ hne]
        congr 1
      calc z ^ 1 * (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 2))
          = ((z - (-(ω : ℂ))) - (ω : ℂ)) * (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 2)) := by ring
        _ = _ := by rw [sub_mul, hzpow]
    have h2 : (∮ z in C((-(ω : ℂ)), ω), (z - (-(ω : ℂ))) ^ (-(2 * (m : ℤ) + 2))) = 0 :=
      circleIntegral.integral_sub_zpow_of_ne (by omega) _ _ _
    cases m with
    | zero =>
      have h1 : (∮ z in C((-(ω : ℂ)), ω), (z - (-(ω : ℂ))) ^ (-(2 * ((0 : ℕ) : ℤ) + 1))) =
          2 * Real.pi * I := by
        have := circleIntegral.integral_sub_center_inv (-(ω : ℂ)) hω.ne'
        simpa [zpow_neg_one] using this
      rw [hcongr, h1, h2]
      have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      rw [mul_zero, sub_zero, pow_zero, one_mul, one_div_mul_cancel h2pi]
      simp
    | succ m' =>
      have h1 : (∮ z in C((-(ω : ℂ)), ω), (z - (-(ω : ℂ))) ^ (-(2 * ((m' + 1 : ℕ) : ℤ) + 1))) =
          0 :=
        circleIntegral.integral_sub_zpow_of_ne (by omega) _ _ _
      rw [hcongr, h1, h2]
      simp

private lemma gammaIntegral_polePlus_inv {α ω : ℝ} (hα0 : 0 < α) (hα : α < 2 * ω) :
    gammaIntegral α ω (fun z ↦ (z - zPolePlus α ω)⁻¹) = 2 * Real.pi * I := by
  have hω : 0 < ω := by linarith
  let r := underdampedTau α ω
  let θ₁ := gammaTheta α ω
  have hr_pos : 0 < r := underdampedTau_pos hα0.le hα
  have hU_eq : ∀ θ : ℝ, (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) *
      (zUpper α ω θ - zPolePlus α ω)⁻¹ = I := by
    intro θ
    have hdiff : zUpper α ω θ - zPolePlus α ω = (ω : ℂ) * Complex.exp (I * (θ : ℂ)) := by
      rw [zUpper_apply, zPolePlus_apply]; ring
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hexp : Complex.exp (I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [hdiff]
    field_simp [hωc, hexp]
  have hU : (∫ θ in θ₁..(Real.pi + θ₁),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * (zUpper α ω θ - zPolePlus α ω)⁻¹) =
      (Real.pi : ℂ) * I := by
    simp_rw [hU_eq]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  have hL_slit : ∀ θ ∈ Set.Icc (Real.pi - θ₁) (2 * Real.pi - θ₁),
      zLower α ω θ - zPolePlus α ω ∈ Complex.slitPlane := by
    intro θ hθ
    rw [Complex.mem_slitPlane_iff]
    right
    have him : (zLower α ω θ - zPolePlus α ω).im = ω * Real.sin θ - 2 * r := by
      have hexp : Complex.exp (I * (θ : ℂ)) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
        rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [zLower_apply, zPolePlus_apply, hexp]
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hsin_le : Real.sin θ ≤ r / ω := by
      have hθ_nn : 0 ≤ θ₁ := gammaTheta_nonneg hω
      have hθ_lt : θ₁ < Real.pi / 2 := gammaTheta_lt_pi_div_two hα0 hω hα.le
      rcases le_or_gt θ Real.pi with hle | hgt
      · have hsub1 : -(Real.pi / 2) ≤ Real.pi - θ := by linarith
        have hsub2 : Real.pi - θ ≤ θ₁ := by linarith [hθ.1]
        have hs := Real.sin_le_sin_of_le_of_le_pi_div_two hsub1 hθ_lt.le hsub2
        rwa [Real.sin_pi_sub, sin_gammaTheta hα0 hω hα.le] at hs
      · have hsn' : Real.sin θ ≤ 0 := by
          have : Real.sin θ = -Real.sin (θ - Real.pi) := by
            conv_lhs => rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          have hs0 : 0 ≤ Real.sin (θ - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2, hθ_nn])
          linarith
        exact le_trans hsn' (div_nonneg hr_pos.le hω.le)
    have hmul : ω * Real.sin θ ≤ r := by
      calc ω * Real.sin θ ≤ ω * (r / ω) := mul_le_mul_of_nonneg_left hsin_le hω.le
        _ = r := by field_simp [hω.ne']
    linarith
  have hV_slit : ∀ y ∈ Set.Icc (-2 * r) (2 * r), zVert y - zPolePlus α ω ∈ Complex.slitPlane := by
    intro y _
    rw [Complex.mem_slitPlane_iff]
    left
    simp [zVert_apply, zPolePlus_apply]
    linarith
  have hL : (∫ θ in (Real.pi - θ₁)..(2 * Real.pi - θ₁),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * (zLower α ω θ - zPolePlus α ω)⁻¹) =
      Complex.log (zVert (-2 * r) - zPolePlus α ω) - Complex.log (-(α : ℂ) - zPolePlus α ω) := by
    have hd : ∀ θ ∈ uIcc (Real.pi - θ₁) (2 * Real.pi - θ₁),
        HasDerivAt (fun x ↦ Complex.log (zLower α ω x - zPolePlus α ω))
          ((I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * (zLower α ω θ - zPolePlus α ω)⁻¹) θ := by
      intro θ hθ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hz : HasDerivAt (fun x ↦ zLower α ω x - zPolePlus α ω)
          (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) θ := by
        have hlin : HasDerivAt (fun x : ℝ ↦ I * (x : ℂ)) I θ := by
          simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul I
        have hc := ((hlin.cexp.const_mul (ω : ℂ)).const_add
          (((-(α / 2) : ℝ) : ℂ) - I * (r : ℂ))).sub_const (zPolePlus α ω)
        convert hc using 1
        · ext x; rw [zLower_apply]
        · ring
      have hlog :=
        ((Complex.hasDerivAt_log (hL_slit θ hθ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ
          hz
      exact hlog.congr_deriv (by simp)
    have hi : IntervalIntegrable (fun θ : ℝ ↦
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * (zLower α ω θ - zPolePlus α ω)⁻¹)
        volume (Real.pi - θ₁) (2 * Real.pi - θ₁) := by
      have hc : ContinuousOn (fun θ : ℝ ↦
          (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * (zLower α ω θ - zPolePlus α ω)⁻¹)
          (Set.Icc (Real.pi - θ₁) (2 * Real.pi - θ₁)) :=
        (Continuous.continuousOn (f := fun θ : ℝ ↦
            I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) (by fun_prop)).mul
          ((Continuous.continuousOn (f := fun θ : ℝ ↦
              zLower α ω θ - zPolePlus α ω) (by fun_prop)).inv₀ fun θ hθ ↦
            Complex.slitPlane_ne_zero (hL_slit θ hθ))
      exact hc.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
      show Real.pi - θ₁ = Real.pi - Real.arcsin (underdampedTau α ω / ω) by
        rw [← gammaTheta_apply],
      show 2 * Real.pi - θ₁ = 2 * Real.pi - Real.arcsin (underdampedTau α ω / ω) by
        rw [← gammaTheta_apply],
      zLower_end hα0 hω hα.le, zLower_start hα0 hω hα.le]
  have hV : (∫ y in (-2 * r)..(2 * r), I * (zVert y - zPolePlus α ω)⁻¹) =
      Complex.log (zVert (2 * r) - zPolePlus α ω) -
        Complex.log (zVert (-2 * r) - zPolePlus α ω) := by
    have hd : ∀ y ∈ uIcc (-2 * r) (2 * r),
        HasDerivAt (fun x ↦ Complex.log (zVert x - zPolePlus α ω))
          (I * (zVert y - zPolePlus α ω)⁻¹) y := by
      intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      have hz : HasDerivAt (fun x ↦ zVert x - zPolePlus α ω) I y := by
        simpa [zVert_def] using (((hasDerivAt_id y).ofReal_comp).const_mul I).sub_const
          (zPolePlus α ω)
      have hlog :=
        ((Complex.hasDerivAt_log (hV_slit y hy)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y
          hz
      exact hlog.congr_deriv (by simp)
    have hi : IntervalIntegrable (fun y : ℝ ↦ I * (zVert y - zPolePlus α ω)⁻¹)
        volume (-2 * r) (2 * r) := by
      have hc : ContinuousOn (fun y : ℝ ↦ I * (zVert y - zPolePlus α ω)⁻¹)
          (Set.Icc (-2 * r) (2 * r)) :=
        continuousOn_const.mul
          ((Continuous.continuousOn (f := fun y : ℝ ↦
              zVert y - zPolePlus α ω) (by fun_prop)).inv₀ fun y hy ↦
            Complex.slitPlane_ne_zero (hV_slit y hy))
      exact hc.intervalIntegrable_of_Icc (by linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  let w : ℂ := ((α / 2 : ℝ) : ℂ) + I * (r : ℂ)
  have hw_top : zVert (2 * r) - zPolePlus α ω = w := by
    simp [zVert_apply, zPolePlus_apply, w]; ring
  have hw_bot : -(α : ℂ) - zPolePlus α ω = -w := by
    simp [zPolePlus_apply, w]; ring
  have hw_im : 0 < w.im := by simp [w, hr_pos]
  have hw_norm : ‖-w‖ = ‖w‖ := norm_neg w
  have hlog_diff : Complex.log w - Complex.log (-w) = (Real.pi : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.log_re, hw_norm]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw_im]
  rw [gammaIntegral_apply, ← gammaTheta_apply]
  change _ + _ + _ = _
  rw [hU, hL, hV]
  calc (Real.pi : ℂ) * I + (Complex.log (zVert (-2 * r) - zPolePlus α ω) -
          Complex.log (-(α : ℂ) - zPolePlus α ω)) +
          (Complex.log (zVert (2 * r) - zPolePlus α ω) -
            Complex.log (zVert (-2 * r) - zPolePlus α ω))
      = (Real.pi : ℂ) * I + (Complex.log w - Complex.log (-w)) := by
        rw [hw_top, hw_bot]; ring
    _ = 2 * Real.pi * I := by rw [hlog_diff]; ring

private lemma pole_ne_zero_on_contour {α ω : ℝ} (hα0 : 0 < α) (hα : α < 2 * ω) :
    (∀ θ ∈ Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω),
      zUpper α ω θ ≠ zPolePlus α ω ∧ zUpper α ω θ ≠ zPoleMinus α ω) ∧
    (∀ θ ∈ Set.Icc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω),
      zLower α ω θ ≠ zPolePlus α ω ∧ zLower α ω θ ≠ zPoleMinus α ω) ∧
    (∀ y ∈ Set.Icc (-2 * underdampedTau α ω) (2 * underdampedTau α ω),
      zVert y ≠ zPolePlus α ω ∧ zVert y ≠ zPoleMinus α ω) := by
  have hω : 0 < ω := by linarith
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, fun y _ ↦ ?_⟩
  · rw [gammaTheta_apply] at hθ
    have hP := charPolyC_zUpper_ne_zero hα0 hω hα.le hθ
    rw [charPolyC_eq_mul_poles hα0.le hω.le hα.le] at hP
    exact ⟨sub_ne_zero.mp (mul_ne_zero_iff.mp hP).1, sub_ne_zero.mp (mul_ne_zero_iff.mp hP).2⟩
  · rw [gammaTheta_apply] at hθ
    have hP := charPolyC_zLower_ne_zero hα0 hω hα.le hθ
    rw [charPolyC_eq_mul_poles hα0.le hω.le hα.le] at hP
    exact ⟨sub_ne_zero.mp (mul_ne_zero_iff.mp hP).1, sub_ne_zero.mp (mul_ne_zero_iff.mp hP).2⟩
  · have hP := charPolyC_zVert_ne_zero hα0 hω y
    rw [charPolyC_eq_mul_poles hα0.le hω.le hα.le] at hP
    exact ⟨sub_ne_zero.mp (mul_ne_zero_iff.mp hP).1, sub_ne_zero.mp (mul_ne_zero_iff.mp hP).2⟩

private lemma gammaCont_poles {α ω : ℝ} (hα0 : 0 < α) (hα : α < 2 * ω) (a b : ℕ) :
    GammaCont α ω (fun z ↦ (z - zPolePlus α ω)⁻¹ ^ a * (z - zPoleMinus α ω)⁻¹ ^ b) := by
  obtain ⟨hU, hL, hV⟩ := pole_ne_zero_on_contour hα0 hα
  refine GammaCont.mk ?_ ?_ ?_
  · exact ((ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ sub_ne_zero.mpr (hU θ hθ).1).pow a).mul
      ((ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ sub_ne_zero.mpr (hU θ hθ).2).pow b)
  · exact ((ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ sub_ne_zero.mpr (hL θ hθ).1).pow a).mul
      ((ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ sub_ne_zero.mpr (hL θ hθ).2).pow b)
  · exact ((ContinuousOn.inv₀ (by fun_prop) fun y hy ↦ sub_ne_zero.mpr (hV y hy).1).pow a).mul
      ((ContinuousOn.inv₀ (by fun_prop) fun y hy ↦ sub_ne_zero.mpr (hV y hy).2).pow b)

private lemma gammaIntegral_polePlus_inv_pow_add_two {α ω : ℝ} (hα0 : 0 < α) (hα : α < 2 * ω)
    (j : ℕ) :
    gammaIntegral α ω (fun z ↦ (z - zPolePlus α ω)⁻¹ ^ (j + 2)) = 0 := by
  have hω : 0 < ω := by linarith
  obtain ⟨hU, hL, hV⟩ := pole_ne_zero_on_contour hα0 hα
  have hc : GammaCont α ω (fun z ↦ (z - zPolePlus α ω)⁻¹ ^ (j + 2)) := by
    simpa using gammaCont_poles hα0 hα (j + 2) 0
  refine gammaIntegral_eq_zero_of_hasDerivAt hα0 hω hα.le
    (S := {z : ℂ | z ≠ zPolePlus α ω})
    (F := fun z ↦ -((j + 1 : ℕ) : ℂ)⁻¹ * (z - zPolePlus α ω)⁻¹ ^ (j + 1))
    (fun θ hθ ↦ (hU θ hθ).1) (fun θ hθ ↦ (hL θ hθ).1) (fun y hy ↦ (hV y hy).1)
    (fun z hz ↦ ?_) hc
  have hne : z - zPolePlus α ω ≠ 0 := sub_ne_zero.mpr hz
  have hlin : HasDerivAt (fun w : ℂ ↦ w - zPolePlus α ω) 1 z := (hasDerivAt_id z).sub_const _
  have hinv := (hlin.inv hne).pow (j + 1)
  have hmul := hinv.const_mul (-((j + 1 : ℕ) : ℂ)⁻¹)
  refine hmul.congr_deriv ?_
  have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [Nat.add_sub_cancel]
  calc -((j + 1 : ℕ) : ℂ)⁻¹ *
          (((j + 1 : ℕ) : ℂ) * (z - zPolePlus α ω)⁻¹ ^ j * (-1 / (z - zPolePlus α ω) ^ 2))
      = (-((j + 1 : ℕ) : ℂ)⁻¹ * ((j + 1 : ℕ) : ℂ)) *
          ((z - zPolePlus α ω)⁻¹ ^ j * (-1 * (z - zPolePlus α ω)⁻¹ ^ 2)) := by
        rw [div_eq_mul_inv, ← inv_pow]; ring
    _ = (z - zPolePlus α ω)⁻¹ ^ (j + 2) := by
        rw [neg_mul, inv_mul_cancel₀ hj, pow_add]; ring

private lemma gammaIntegral_poleMinus_inv {α ω : ℝ} (hα0 : 0 < α) (hα : α < 2 * ω) :
    gammaIntegral α ω (fun z ↦ (z - zPoleMinus α ω)⁻¹) = 2 * Real.pi * I := by
  have heq : (fun z ↦ (z - zPoleMinus α ω)⁻¹) =
      fun z ↦ starRingEnd ℂ ((starRingEnd ℂ z - zPolePlus α ω)⁻¹) := by
    ext z
    simp only [map_inv₀, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply, zPolePlus_apply,
      zPoleMinus_apply, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hc := congrArg (starRingEnd ℂ) (gammaIntegral_polePlus_inv hα0 hα)
  rw [conj_gammaIntegral, ← heq] at hc
  have hrhs : starRingEnd ℂ (2 * (Real.pi : ℂ) * I) = -(2 * Real.pi * I) := by
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  rw [hrhs] at hc
  linear_combination -hc

private lemma gammaIntegral_poleMinus_inv_pow_add_two {α ω : ℝ} (hα0 : 0 < α) (hα : α < 2 * ω)
    (j : ℕ) :
    gammaIntegral α ω (fun z ↦ (z - zPoleMinus α ω)⁻¹ ^ (j + 2)) = 0 := by
  have heq : (fun z ↦ (z - zPoleMinus α ω)⁻¹ ^ (j + 2)) =
      fun z ↦ starRingEnd ℂ ((starRingEnd ℂ z - zPolePlus α ω)⁻¹ ^ (j + 2)) := by
    ext z
    simp only [map_pow, map_inv₀, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply,
      zPolePlus_apply, zPoleMinus_apply, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hc := congrArg (starRingEnd ℂ) (gammaIntegral_polePlus_inv_pow_add_two hα0 hα j)
  rw [conj_gammaIntegral, ← heq, map_zero] at hc
  linear_combination -hc

private lemma gammaIntegral_poles_inv_pow_eq_zero {α ω : ℝ} (hα0 : 0 < α) (hα : α < 2 * ω)
    (n : ℕ) :
    ∀ a b : ℕ, a + b = n → 2 ≤ n →
      gammaIntegral α ω (fun z ↦ (z - zPolePlus α ω)⁻¹ ^ a * (z - zPoleMinus α ω)⁻¹ ^ b) = 0 := by
  have hr_pos : 0 < underdampedTau α ω := underdampedTau_pos hα0.le hα
  have hzd : zPolePlus α ω - zPoleMinus α ω ≠ 0 := by
    have hdiff : zPolePlus α ω - zPoleMinus α ω = 2 * I * (underdampedTau α ω : ℂ) := by
      simp [zPolePlus_apply, zPoleMinus_apply]; ring
    rw [hdiff]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  obtain ⟨hU, hL, hV⟩ := pole_ne_zero_on_contour hα0 hα
  induction n with
  | zero => intro a b _ hn; omega
  | succ m ih =>
    intro a b hab hm
    cases a with
    | zero =>
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ b)
      simp_rw [hj]
      simpa using gammaIntegral_poleMinus_inv_pow_add_two hα0 hα j
    | succ a' =>
      cases b with
      | zero =>
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ a' + 1)
        simp_rw [hj]
        simpa using gammaIntegral_polePlus_inv_pow_add_two hα0 hα j
      | succ b' =>
        have hpf : ∀ {z : ℂ}, z ≠ zPolePlus α ω → z ≠ zPoleMinus α ω →
            (z - zPolePlus α ω)⁻¹ ^ (a' + 1) * (z - zPoleMinus α ω)⁻¹ ^ (b' + 1) =
              (zPolePlus α ω - zPoleMinus α ω)⁻¹ *
                ((z - zPolePlus α ω)⁻¹ ^ (a' + 1) * (z - zPoleMinus α ω)⁻¹ ^ b' -
                  (z - zPolePlus α ω)⁻¹ ^ a' * (z - zPoleMinus α ω)⁻¹ ^ (b' + 1)) := by
          intro z hz1 hz2
          have h1 : z - zPolePlus α ω ≠ 0 := sub_ne_zero.mpr hz1
          have h2 : z - zPoleMinus α ω ≠ 0 := sub_ne_zero.mpr hz2
          rw [pow_succ, pow_succ]
          field_simp [h1, h2, hzd]
          ring
        rw [gammaIntegral_congr
            (g := fun z ↦ (zPolePlus α ω - zPoleMinus α ω)⁻¹ *
                ((z - zPolePlus α ω)⁻¹ ^ (a' + 1) * (z - zPoleMinus α ω)⁻¹ ^ b' -
                  (z - zPolePlus α ω)⁻¹ ^ a' * (z - zPoleMinus α ω)⁻¹ ^ (b' + 1)))
            (fun θ hθ ↦ hpf (hU θ hθ).1 (hU θ hθ).2)
            (fun θ hθ ↦ hpf (hL θ hθ).1 (hL θ hθ).2)
            (fun y hy ↦ hpf (hV y hy).1 (hV y hy).2),
          gammaIntegral_const_mul, gammaIntegral_sub (gammaCont_poles hα0 hα (a' + 1) b')
            (gammaCont_poles hα0 hα a' (b' + 1))]
        rcases le_or_gt 2 m with hm2 | hm2
        · rw [ih (a' + 1) b' (by omega) hm2, ih a' (b' + 1) (by omega) hm2, sub_self, mul_zero]
        · have ha0 : a' = 0 := by omega
          have hb0 : b' = 0 := by omega
          subst ha0; subst hb0
          simp only [zero_add, pow_one, pow_zero, mul_one, one_mul]
          rw [gammaIntegral_polePlus_inv hα0 hα, gammaIntegral_poleMinus_inv hα0 hα, sub_self,
            mul_zero]

/-- Initial value `gammaKernel α ω 0 0 0 = 0` for `0 < α ≤ 2ω`. -/
theorem gammaKernel_zero_zero_zero {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    gammaKernel α ω 0 0 0 = 0 := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · simpa using gammaKernel_critical_zero_eval hω 0 0 (by omega)
  · rw [gammaKernel_apply]
    have hcongr : gammaIntegral α ω (fun z ↦
        z ^ 0 * Complex.exp ((0 : ℝ) * z) * resolventPhi α ω z ^ 0 / charPolyC α ω z) =
        gammaIntegral α ω (fun z ↦ (z - zPolePlus α ω)⁻¹ ^ 1 * (z - zPoleMinus α ω)⁻¹ ^ 1) := by
      refine gammaIntegral_congr
        (g := fun z ↦ (z - zPolePlus α ω)⁻¹ ^ 1 * (z - zPoleMinus α ω)⁻¹ ^ 1)
        (fun θ _ ↦ ?_) (fun θ _ ↦ ?_) (fun y _ ↦ ?_) <;>
      · simp only [pow_zero, pow_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [charPolyC_eq_mul_poles hα0.le hω.le hα, one_div, mul_inv]
    rw [hcongr, gammaIntegral_poles_inv_pow_eq_zero hα0 hlt 2 1 1 rfl le_rfl, mul_zero]

/-- Initial value `gammaKernel α ω (m + 1) 0 0 = 0` for `0 < α ≤ 2ω`. -/
theorem gammaKernel_succ_zero_zero {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (m : ℕ) :
    gammaKernel α ω (m + 1) 0 0 = 0 := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · simpa using gammaKernel_critical_zero_eval hω (m + 1) 0 (by omega)
  · rw [gammaKernel_apply]
    have hcongr : gammaIntegral α ω (fun z ↦
        z ^ 0 * Complex.exp ((0 : ℝ) * z) * resolventPhi α ω z ^ (m + 1) / charPolyC α ω z) =
        (ω ^ 2 : ℂ) ^ (m + 1) * gammaIntegral α ω (fun z ↦
          (z - zPolePlus α ω)⁻¹ ^ (m + 2) * (z - zPoleMinus α ω)⁻¹ ^ (m + 2)) := by
      rw [← gammaIntegral_const_mul]
      refine gammaIntegral_congr
        (g := fun z ↦ (ω ^ 2 : ℂ) ^ (m + 1) *
          ((z - zPolePlus α ω)⁻¹ ^ (m + 2) * (z - zPoleMinus α ω)⁻¹ ^ (m + 2)))
        (fun θ _ ↦ ?_) (fun θ _ ↦ ?_) (fun y _ ↦ ?_) <;>
      · simp only [pow_zero, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        rw [resolventPhi_eq_div_charPolyC, charPolyC_eq_mul_poles hα0.le hω.le hα]
        simp only [div_eq_mul_inv, mul_inv, mul_pow, pow_succ]
        ring
    rw [hcongr, gammaIntegral_poles_inv_pow_eq_zero hα0 hlt (2 * m + 4) (m + 2) (m + 2) (by omega)
      (by omega), mul_zero, mul_zero]

/-- Initial value `gammaKernel α ω 0 1 0 = 1` for `0 < α ≤ 2ω`. -/
theorem gammaKernel_zero_one_zero {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    gammaKernel α ω 0 1 0 = 1 := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · simpa using gammaKernel_critical_zero_eval hω 0 1 (by omega)
  · obtain ⟨hU, hL, hV⟩ := pole_ne_zero_on_contour hα0 hlt
    have hpf : ∀ {z : ℂ}, z ≠ zPolePlus α ω →
        z ^ 1 * Complex.exp (((0 : ℝ) : ℂ) * z) * resolventPhi α ω z ^ 0 / charPolyC α ω z =
          (z - zPoleMinus α ω)⁻¹ +
            zPolePlus α ω * ((z - zPolePlus α ω)⁻¹ ^ 1 * (z - zPoleMinus α ω)⁻¹ ^ 1) := by
      intro z hz
      have h1 : z - zPolePlus α ω ≠ 0 := sub_ne_zero.mpr hz
      simp only [pow_one, pow_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [charPolyC_eq_mul_poles hα0.le hω.le hα]
      field_simp [h1]
      ring
    have hc1 : GammaCont α ω (fun z ↦ (z - zPoleMinus α ω)⁻¹) := by
      simpa using gammaCont_poles hα0 hlt 0 1
    have hc2 : GammaCont α ω
        (fun z ↦ zPolePlus α ω * ((z - zPolePlus α ω)⁻¹ ^ 1 * (z - zPoleMinus α ω)⁻¹ ^ 1)) :=
      (gammaCont_poles hα0 hlt 1 1).const_mul (zPolePlus α ω)
    rw [gammaKernel_apply,
      gammaIntegral_congr (g := fun z ↦ (z - zPoleMinus α ω)⁻¹ +
          zPolePlus α ω * ((z - zPolePlus α ω)⁻¹ ^ 1 * (z - zPoleMinus α ω)⁻¹ ^ 1))
        (fun θ hθ ↦ hpf (hU θ hθ).1) (fun θ hθ ↦ hpf (hL θ hθ).1)
        (fun y hy ↦ hpf (hV y hy).1),
      gammaIntegral_add hc1 hc2, gammaIntegral_const_mul,
      gammaIntegral_poles_inv_pow_eq_zero hα0 hlt 2 1 1 rfl le_rfl,
      gammaIntegral_poleMinus_inv hα0 hlt]
    have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    rw [mul_zero, add_zero, one_div_mul_cancel h2pi]

/-- Initial value `gammaKernel α ω (m + 1) 1 0 = 0` for `0 < α ≤ 2ω`. -/
theorem gammaKernel_succ_one_zero {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (m : ℕ) :
    gammaKernel α ω (m + 1) 1 0 = 0 := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · simpa using gammaKernel_critical_zero_eval hω (m + 1) 1 (by omega)
  · obtain ⟨hU, hL, hV⟩ := pole_ne_zero_on_contour hα0 hlt
    have hpf : ∀ {z : ℂ}, z ≠ zPolePlus α ω → z ≠ zPoleMinus α ω →
        z ^ 1 * Complex.exp (((0 : ℝ) : ℂ) * z) * resolventPhi α ω z ^ (m + 1) /
          charPolyC α ω z =
          (ω ^ 2 : ℂ) ^ (m + 1) *
            ((z - zPolePlus α ω)⁻¹ ^ (m + 1) * (z - zPoleMinus α ω)⁻¹ ^ (m + 2) +
              zPolePlus α ω *
                ((z - zPolePlus α ω)⁻¹ ^ (m + 2) * (z - zPoleMinus α ω)⁻¹ ^ (m + 2))) := by
      intro z hz1 _
      have h1 : z - zPolePlus α ω ≠ 0 := sub_ne_zero.mpr hz1
      have hz_id : z * (z - zPolePlus α ω)⁻¹ = 1 + zPolePlus α ω * (z - zPolePlus α ω)⁻¹ := by
        field_simp [h1]; ring
      simp only [pow_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [resolventPhi_eq_div_charPolyC, charPolyC_eq_mul_poles hα0.le hω.le hα]
      simp only [div_eq_mul_inv, mul_inv, mul_pow]
      calc z * ((ω ^ 2 : ℂ) ^ (m + 1) * ((z - zPolePlus α ω)⁻¹ ^ (m + 1) *
              (z - zPoleMinus α ω)⁻¹ ^ (m + 1))) *
            ((z - zPolePlus α ω)⁻¹ * (z - zPoleMinus α ω)⁻¹)
          = (z * (z - zPolePlus α ω)⁻¹) * ((ω ^ 2 : ℂ) ^ (m + 1) *
              ((z - zPolePlus α ω)⁻¹ ^ (m + 1) *
                ((z - zPoleMinus α ω)⁻¹ ^ (m + 1) * (z - zPoleMinus α ω)⁻¹))) := by ring
        _ = (1 + zPolePlus α ω * (z - zPolePlus α ω)⁻¹) * ((ω ^ 2 : ℂ) ^ (m + 1) *
              ((z - zPolePlus α ω)⁻¹ ^ (m + 1) *
                ((z - zPoleMinus α ω)⁻¹ ^ (m + 1) * (z - zPoleMinus α ω)⁻¹))) := by
            rw [hz_id]
        _ = _ := by rw [pow_succ _ (m + 1), pow_succ _ (m + 1)]; ring
    have hc1 := gammaCont_poles hα0 hlt (m + 1) (m + 2)
    have hc2 : GammaCont α ω (fun z ↦ zPolePlus α ω *
        ((z - zPolePlus α ω)⁻¹ ^ (m + 2) * (z - zPoleMinus α ω)⁻¹ ^ (m + 2))) :=
      (gammaCont_poles hα0 hlt (m + 2) (m + 2)).const_mul (zPolePlus α ω)
    rw [gammaKernel_apply,
      gammaIntegral_congr (g := fun z ↦ (ω ^ 2 : ℂ) ^ (m + 1) *
          ((z - zPolePlus α ω)⁻¹ ^ (m + 1) * (z - zPoleMinus α ω)⁻¹ ^ (m + 2) +
            zPolePlus α ω *
              ((z - zPolePlus α ω)⁻¹ ^ (m + 2) * (z - zPoleMinus α ω)⁻¹ ^ (m + 2))))
        (fun θ hθ ↦ hpf (hU θ hθ).1 (hU θ hθ).2) (fun θ hθ ↦ hpf (hL θ hθ).1 (hL θ hθ).2)
        (fun y hy ↦ hpf (hV y hy).1 (hV y hy).2),
      gammaIntegral_const_mul, gammaIntegral_add hc1 hc2, gammaIntegral_const_mul,
      gammaIntegral_poles_inv_pow_eq_zero hα0 hlt (2 * m + 3) (m + 1) (m + 2) (by omega)
        (by omega),
      gammaIntegral_poles_inv_pow_eq_zero hα0 hlt (2 * m + 4) (m + 2) (m + 2) (by omega)
        (by omega)]
    simp

/-! ### Parametric Differentiation and ODE Hierarchy for `gammaKernel` -/

private lemma hasDerivAt_intervalIntegral_exp_mul {a b : ℝ} (hab : a ≤ b)
    {γ γ' g : ℝ → ℂ} (hγ : ContinuousOn γ (Set.Icc a b)) (hγ' : ContinuousOn γ' (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ θ in a..b, γ' θ * (Complex.exp ((t : ℂ) * γ θ) * g θ))
      (∫ θ in a..b, γ' θ * (γ θ * Complex.exp ((t₀ : ℂ) * γ θ) * g θ)) t₀ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  let F : ℝ → ℝ → ℂ := fun t θ ↦ γ' θ * (Complex.exp ((t : ℂ) * γ θ) * g θ)
  let F' : ℝ → ℝ → ℂ := fun t θ ↦ γ' θ * (γ θ * Complex.exp ((t : ℂ) * γ θ) * g θ)
  have heq : (fun t : ℝ ↦ ∫ θ in a..b, γ' θ * (Complex.exp ((t : ℂ) * γ θ) * g θ)) =
      fun t ↦ ∫ θ, F t θ ∂μ := by
    ext t; simp [F, μ, intervalIntegral.integral_of_le hab]
  rw [heq, intervalIntegral.integral_of_le hab]
  obtain ⟨Mγ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hγ'.mul hγ).mul hg)
  let M : ℝ := max 0 M₀ * Real.exp ((|t₀| + 1) * max 0 Mγ)
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μ := by
    intro t
    have hc : ContinuousOn (F t) (Set.Icc a b) :=
      hγ'.mul ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hγ)).mul hg)
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ := by
    have hc : ContinuousOn (F' t₀) (Set.Icc a b) :=
      hγ'.mul ((hγ.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hγ))).mul hg)
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  have hF_int : Integrable (F t₀) μ :=
    ((hγ'.mul ((Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hγ)).mul hg)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖F' t θ‖ ≤ M := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ t ht ↦ ?_
    have hθ_icc : θ ∈ Set.Icc a b := Ioc_subset_Icc_self hθ
    have ht_abs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    have hnorm0 : ‖γ' θ * γ θ * g θ‖ ≤ max 0 M₀ :=
      le_trans (hM₀ θ hθ_icc) (le_max_right _ _)
    have hexp : ‖Complex.exp ((t : ℂ) * γ θ)‖ ≤ Real.exp ((|t₀| + 1) * max 0 Mγ) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc ((t : ℂ) * γ θ).re ≤ ‖(t : ℂ) * γ θ‖ := Complex.re_le_norm _
        _ = |t| * ‖γ θ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (|t₀| + 1) * max 0 Mγ :=
            mul_le_mul ht_abs (le_trans (hMγ θ hθ_icc) (le_max_right _ _))
              (norm_nonneg _) (by positivity)
    have hrew : F' t θ = (γ' θ * γ θ * g θ) * Complex.exp ((t : ℂ) * γ θ) := by
      dsimp only [F']; ring
    rw [hrew, norm_mul]
    exact mul_le_mul hnorm0 hexp (norm_nonneg _) (le_max_left _ _)
  have hM_int : Integrable (fun _ : ℝ ↦ M) μ :=
    (continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hderiv : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (fun x ↦ F x θ) (F' t θ) t := by
    refine Filter.Eventually.of_forall fun θ t _ ↦ ?_
    have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * γ θ) (γ θ) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (γ θ)
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * γ θ))
        (γ θ * Complex.exp ((t : ℂ) * γ θ)) t :=
      (((Complex.hasDerivAt_exp ((t : ℂ) * γ θ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        t hlin).congr_deriv (by simp [mul_comm])
    have hmul := (hexp.mul_const (g θ)).const_mul (γ' θ)
    exact hmul.congr_deriv rfl
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound hM_int hderiv).2

/-- Time derivative of `gammaKernel`:
`(d/dt) gammaKernel α ω m p t = gammaKernel α ω m (p + 1) t`. -/
theorem hasDerivAt_gammaKernel {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (m p : ℕ) (t₀ : ℝ) :
    HasDerivAt (gammaKernel α ω m p) (gammaKernel α ω m (p + 1) t₀) t₀ := by
  let h : ℂ → ℂ := fun z ↦ z ^ p * resolventPhi α ω z ^ m / charPolyC α ω z
  have hh_cont : GammaCont α ω h := by
    have hc := gammaCont_kernel hα0 hω hα m p 0
    refine GammaCont.mk (hc.upper.congr fun θ _ ↦ ?_) (hc.lower.congr fun θ _ ↦ ?_)
      (hc.vert.congr fun y _ ↦ ?_) <;>
    · simp [h]
  have hdU := hasDerivAt_intervalIntegral_exp_mul
    (γ := zUpper α ω) (γ' := fun θ : ℝ ↦ I * (ω : ℂ) * Complex.exp (I * (θ : ℂ)))
    (g := fun θ : ℝ ↦ h (zUpper α ω θ))
    (by linarith [Real.pi_pos] : gammaTheta α ω ≤ Real.pi + gammaTheta α ω)
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    hh_cont.upper t₀
  have hdL := hasDerivAt_intervalIntegral_exp_mul
    (γ := zLower α ω) (γ' := fun θ : ℝ ↦ I * (ω : ℂ) * Complex.exp (I * (θ : ℂ)))
    (g := fun θ : ℝ ↦ h (zLower α ω θ))
    (by linarith [Real.pi_pos] : Real.pi - gammaTheta α ω ≤ 2 * Real.pi - gammaTheta α ω)
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    hh_cont.lower t₀
  have hdV := hasDerivAt_intervalIntegral_exp_mul
    (γ := zVert) (γ' := fun _ : ℝ ↦ I) (g := fun y : ℝ ↦ h (zVert y))
    (by linarith [underdampedTau_nonneg α ω] : -2 * underdampedTau α ω ≤ 2 * underdampedTau α ω)
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) hh_cont.vert t₀
  have htot := ((hdU.add hdL).add hdV).const_mul (1 / (2 * (Real.pi : ℂ) * I))
  have hfn_eq : (fun t : ℝ ↦
      (1 / (2 * (Real.pi : ℂ) * I)) *
        ((∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω),
            (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) *
              (Complex.exp ((t : ℂ) * zUpper α ω θ) * h (zUpper α ω θ))) +
          (∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω),
            (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) *
              (Complex.exp ((t : ℂ) * zLower α ω θ) * h (zLower α ω θ))) +
          (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω),
            I * (Complex.exp ((t : ℂ) * zVert y) * h (zVert y))))) =
      gammaKernel α ω m p := by
    ext t
    rw [gammaKernel_apply, gammaIntegral_apply, ← gammaTheta_apply]
    congr 1; congr 1
    · congr 1
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_; dsimp only [h]; ring
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_; dsimp only [h]; ring
    · refine intervalIntegral.integral_congr fun y _ ↦ ?_; dsimp only [h]; ring
  have hderiv_eq : (1 / (2 * (Real.pi : ℂ) * I)) *
      ((∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω),
          (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) *
            (zUpper α ω θ * Complex.exp ((t₀ : ℂ) * zUpper α ω θ) * h (zUpper α ω θ))) +
        (∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω),
          (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) *
            (zLower α ω θ * Complex.exp ((t₀ : ℂ) * zLower α ω θ) * h (zLower α ω θ))) +
        (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω),
          I * (zVert y * Complex.exp ((t₀ : ℂ) * zVert y) * h (zVert y)))) =
      gammaKernel α ω m (p + 1) t₀ := by
    rw [gammaKernel_apply, gammaIntegral_apply, ← gammaTheta_apply]
    congr 1; congr 1
    · congr 1
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp only [h]; rw [pow_succ]; ring
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp only [h]; rw [pow_succ]; ring
    · refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [h]; rw [pow_succ]; ring
  exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
    (congrFun hfn_eq t).symm)).congr_deriv hderiv_eq

/-- Time continuity of the restricted-contour kernel `gammaKernel α ω m p`. -/
theorem continuous_gammaKernel {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (m p : ℕ) :
    Continuous (gammaKernel α ω m p) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_gammaKernel hα0 hω hα m p t).continuousAt

/-- Homogeneous second-order ODE satisfied by `gammaKernel α ω 0 p`. -/
theorem gammaKernel_ode_zero {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (p : ℕ) (t : ℝ) :
    gammaKernel α ω 0 (p + 2) t + (α : ℂ) * gammaKernel α ω 0 (p + 1) t +
        (ω ^ 2 : ℂ) * gammaKernel α ω 0 p t = 0 := by
  have hc2 := gammaCont_kernel hα0 hω hα 0 (p + 2) t
  have hc1 := gammaCont_kernel hα0 hω hα 0 (p + 1) t
  have hc0 := gammaCont_kernel hα0 hω hα 0 p t
  have hc1' := hc1.const_mul (α : ℂ)
  have hc0' := hc0.const_mul (ω ^ 2 : ℂ)
  have hsum : gammaKernel α ω 0 (p + 2) t + (α : ℂ) * gammaKernel α ω 0 (p + 1) t +
      (ω ^ 2 : ℂ) * gammaKernel α ω 0 p t =
      (1 / (2 * Real.pi * I)) *
        gammaIntegral α ω (fun z ↦ z ^ p * Complex.exp ((t : ℂ) * z)) := by
    simp only [gammaKernel_apply]
    rw [mul_left_comm (α : ℂ), mul_left_comm (ω ^ 2 : ℂ), ← mul_add, ← mul_add]
    congr 1
    rw [← gammaIntegral_const_mul, ← gammaIntegral_const_mul, ← gammaIntegral_add hc2 hc1',
      ← gammaIntegral_add (hc2.add hc1') hc0']
    refine gammaIntegral_congr
      (g := fun z ↦ z ^ p * Complex.exp ((t : ℂ) * z))
      (fun θ hθ ↦ ?_) (fun θ hθ ↦ ?_) (fun y _ ↦ ?_)
    · rw [gammaTheta_apply] at hθ
      have hP := charPolyC_zUpper_ne_zero hα0 hω hα hθ
      simp only [pow_zero, mul_one]
      field_simp [hP]; rw [charPolyC_apply]; ring
    · rw [gammaTheta_apply] at hθ
      have hP := charPolyC_zLower_ne_zero hα0 hω hα hθ
      simp only [pow_zero, mul_one]
      field_simp [hP]; rw [charPolyC_apply]; ring
    · have hP := charPolyC_zVert_ne_zero hα0 hω y
      simp only [pow_zero, mul_one]
      field_simp [hP]; rw [charPolyC_apply]; ring
  rw [hsum, gammaIntegral_pow_mul_exp_eq_zero hα0 hω hα p t, mul_zero]

/-- Inhomogeneous recurrence ODE satisfied by `gammaKernel α ω (m + 1) p`. -/
theorem gammaKernel_ode_succ {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (m p : ℕ) (t : ℝ) :
    gammaKernel α ω (m + 1) (p + 2) t + (α : ℂ) * gammaKernel α ω (m + 1) (p + 1) t +
        (ω ^ 2 : ℂ) * gammaKernel α ω (m + 1) p t =
      (ω ^ 2 : ℂ) * gammaKernel α ω m p t := by
  have hc2 := gammaCont_kernel hα0 hω hα (m + 1) (p + 2) t
  have hc1 := gammaCont_kernel hα0 hω hα (m + 1) (p + 1) t
  have hc0 := gammaCont_kernel hα0 hω hα (m + 1) p t
  have hc1' := hc1.const_mul (α : ℂ)
  have hc0' := hc0.const_mul (ω ^ 2 : ℂ)
  simp only [gammaKernel_apply]
  rw [mul_left_comm (α : ℂ), mul_left_comm (ω ^ 2 : ℂ),
    mul_left_comm (ω ^ 2 : ℂ) (1 / (2 * (Real.pi : ℂ) * I)), ← mul_add, ← mul_add]
  congr 1
  rw [← gammaIntegral_const_mul, ← gammaIntegral_const_mul, ← gammaIntegral_add hc2 hc1',
    ← gammaIntegral_add (hc2.add hc1') hc0', ← gammaIntegral_const_mul]
  have hpt : ∀ {z : ℂ}, charPolyC α ω z ≠ 0 →
      z ^ (p + 2) * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ (m + 1) / charPolyC α ω z +
          (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ (m + 1) /
            charPolyC α ω z) +
          (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ (m + 1) /
            charPolyC α ω z) =
        (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ m /
          charPolyC α ω z) := by
    intro z hP
    have hfac : z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = charPolyC α ω z := by
      rw [charPolyC_apply]
    calc z ^ (p + 2) * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ (m + 1) / charPolyC α ω z +
            (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ (m + 1) /
              charPolyC α ω z) +
            (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ (m + 1) /
              charPolyC α ω z)
        = (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) *
            (z ^ p * Complex.exp ((t : ℂ) * z) * (resolventPhi α ω z ^ m * resolventPhi α ω z) /
              charPolyC α ω z) := by rw [pow_succ _ m]; ring
      _ = charPolyC α ω z *
            (z ^ p * Complex.exp ((t : ℂ) * z) *
              (resolventPhi α ω z ^ m * ((ω ^ 2 : ℂ) / charPolyC α ω z)) /
              charPolyC α ω z) := by
          rw [hfac, resolventPhi_eq_div_charPolyC]
      _ = _ := by field_simp [hP]
  refine gammaIntegral_congr
    (g := fun z ↦ (ω ^ 2 : ℂ) *
      (z ^ p * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ m / charPolyC α ω z))
    (fun θ hθ ↦ ?_) (fun θ hθ ↦ ?_) (fun y _ ↦ ?_)
  · rw [gammaTheta_apply] at hθ
    exact hpt (charPolyC_zUpper_ne_zero hα0 hω hα hθ)
  · rw [gammaTheta_apply] at hθ
    exact hpt (charPolyC_zLower_ne_zero hα0 hω hα hθ)
  · exact hpt (charPolyC_zVert_ne_zero hα0 hω y)

private lemma gammaKernel_zero_two_zero {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    gammaKernel α ω 0 2 0 = -(α : ℂ) := by
  have h := gammaKernel_ode_zero hα0 hω hα 0 0
  rw [gammaKernel_zero_one_zero hα0 hω hα, gammaKernel_zero_zero_zero hα0 hω hα] at h
  linear_combination h

private lemma gammaKernel_succ_two_zero {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (m : ℕ) :
    gammaKernel α ω (m + 1) 2 0 = 0 := by
  have h := gammaKernel_ode_succ hα0 hω hα m 0 0
  rw [gammaKernel_succ_one_zero hα0 hω hα m, gammaKernel_succ_zero_zero hα0 hω hα m] at h
  cases m with
  | zero =>
    rw [gammaKernel_zero_zero_zero hα0 hω hα] at h
    linear_combination h
  | succ m' =>
    rw [gammaKernel_succ_zero_zero hα0 hω hα m'] at h
    linear_combination h

private lemma hasDerivWithinAt_complex_conv_Ici {K K' f : ℝ → ℂ}
    (hK : ∀ u, HasDerivAt K (K' u) u) (hK' : Continuous K')
    (hf : ContinuousOn f (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, K (x - s) * f s)
      (K 0 * f t + ∫ s in (0 : ℝ)..t, K' (t - s) * f s) (Set.Ici 0) t := by
  have hK_cont : Continuous K := continuous_iff_continuousAt.mpr fun u ↦ (hK u).continuousAt
  let H1 : ℝ → ℂ := fun x ↦ ∫ s in (0 : ℝ)..t, K (x - s) * f s
  let H2 : ℝ → ℂ := fun x ↦ ∫ s in t..x, K (x - s) * f s
  have hsum_eq : EqOn (fun x ↦ ∫ s in (0 : ℝ)..x, K (x - s) * f s)
      (fun x ↦ H1 x + H2 x) (Set.Ici 0) := by
    intro x hx
    have hint1 : IntervalIntegrable (fun s ↦ K (x - s) * f s) volume 0 t :=
      (((hK_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul hf).mono
        (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ K (x - s) * f s) volume t x :=
      (((hK_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul hf).mono fun s hs ↦ by
        rcases le_total t x with htx | hxt
        · rw [uIcc_of_le htx] at hs; exact le_trans ht hs.1
        · rw [uIcc_of_ge hxt] at hs; exact le_trans hx hs.1).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hH1_deriv : HasDerivWithinAt H1 (∫ s in (0 : ℝ)..t, K' (t - s) * f s) (Set.Ici 0) t := by
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
    have hH1_eq : H1 = fun x ↦ ∫ s, (K (x - s) * f s) ∂μ := by
      ext x; simp [H1, μ, intervalIntegral.integral_of_le ht]
    rw [hH1_eq, intervalIntegral.integral_of_le ht]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := t + 1)).exists_bound_of_continuousOn
      hK'.continuousOn
    have hf_int : IntegrableOn f (Set.Icc 0 t) volume :=
      (hf.mono Icc_subset_Ici_self).integrableOn_Icc
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := μ)
      (F := fun x s ↦ K (x - s) * f s) (F' := fun x s ↦ K' (x - s) * f s) (x₀ := t)
      (s := Metric.ball t 1) (bound := fun s ↦ M * ‖f s‖) (Metric.ball_mem_nhds t zero_lt_one)
      (Filter.Eventually.of_forall fun x ↦
        ((((hK_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
          (hf.mono Icc_subset_Ici_self)).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self).aestronglyMeasurable)
      ((((hK_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
        (hf.mono Icc_subset_Ici_self)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      ((((hK'.comp (continuous_const.sub continuous_id)).continuousOn.mul
        (hf.mono Icc_subset_Ici_self)).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable
      (by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs x hx ↦ ?_
        have hd : -1 < x - t ∧ x - t < 1 := abs_lt.mp (by simpa [Real.dist_eq] using hx)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (hM (x - s) ⟨by linarith [hs.2, hd.1], by linarith [hs.1, hd.2]⟩) (norm_nonneg _))
      ((hf_int.norm.const_mul M).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by
        refine Filter.Eventually.of_forall fun s x _ ↦ ?_
        have hsub : HasDerivAt (fun y : ℝ ↦ y - s) 1 x := (hasDerivAt_id x).sub_const s
        have hc : HasDerivAt (fun y : ℝ ↦ K (y - s)) (K' (x - s)) x :=
          ((hK (x - s)).hasFDerivAt.comp_hasDerivAt x hsub).congr_deriv (one_smul ℝ _)
        exact hc.mul_const (f s))
    exact hparam.2.hasDerivWithinAt
  have hH2_deriv : HasDerivWithinAt H2 (K 0 * f t) (Set.Ici 0) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont_prod : ContinuousWithinAt (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * f p.2)
        (univ ×ˢ Set.Ici 0) (t, t) :=
      ((hK_cont.comp (continuous_fst.sub continuous_snd)).continuousAt.continuousWithinAt).mul
        ((hf t ht).comp continuous_snd.continuousWithinAt fun _ hp ↦ hp.2)
    rw [Metric.continuousWithinAt_iff] at hcont_prod
    obtain ⟨δ, hδ, hδ_bound⟩ := hcont_prod (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    have hx0 : 0 ≤ x := hx.1
    have hxne : x ≠ t := hx.2
    have hint : IntervalIntegrable (fun s ↦ K (x - s) * f s) volume t x :=
      (((hK_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul hf).mono fun s hs ↦ by
        rcases le_total t x with htx | hxt
        · rw [uIcc_of_le htx] at hs; exact le_trans ht hs.1
        · rw [uIcc_of_ge hxt] at hs; exact le_trans hx0 hs.1).intervalIntegrable
    have hslope : slope H2 t x - K 0 * f t =
        (x - t)⁻¹ • ∫ s in t..x, (K (x - s) * f s - K 0 * f t) := by
      have hH2_t : H2 t = 0 := by simp [H2]
      rw [slope_def_module, hH2_t, sub_zero]
      dsimp only [H2]
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const, smul_sub, inv_smul_smul₀ (sub_ne_zero.mpr hxne)]
    rw [dist_eq_norm, hslope, norm_smul, Real.norm_eq_abs, abs_inv]
    have hbound : ‖∫ s in t..x, (K (x - s) * f s - K 0 * f t)‖ ≤ (ε / 2) * |x - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs0 : s ∈ Set.Ici (0 : ℝ) := by
        rcases le_total t x with htx | hxt
        · rw [uIoc_of_le htx] at hs; exact le_trans ht hs.1.le
        · rw [uIoc_of_ge hxt] at hs; exact le_trans hx0 hs.1.le
      have hp_dist : dist (x, s) (t, t) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hdist, ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        rcases le_total t x with htx | hxt
        · rw [uIoc_of_le htx] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          rw [abs_of_nonneg (sub_nonneg.mpr htx)] at hdist
          linarith [hs.2]
        · rw [uIoc_of_ge hxt] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hxt)] at hdist
          linarith [hs.1]
      have hval := hδ_bound ⟨trivial, hs0⟩ hp_dist
      rw [dist_eq_norm, sub_self] at hval
      exact hval.le
    have habs_pos : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr hxne)
    calc |x - t|⁻¹ * ‖∫ s in t..x, (K (x - s) * f s - K 0 * f t)‖
        ≤ |x - t|⁻¹ * ((ε / 2) * |x - t|) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr habs_pos.le)
      _ = ε / 2 := by field_simp [habs_pos.ne']
      _ < ε := half_lt_self hε
  simpa [add_comm] using (hH1_deriv.add hH2_deriv).congr hsum_eq (hsum_eq ht)

private noncomputable def gammaMode (α ω : ℝ) (j : ℕ) (q₀ v₀ : ℝ) (t : ℝ) : ℂ :=
  ((α : ℂ) * gammaKernel α ω j 0 t + gammaKernel α ω j 1 t) * (q₀ : ℂ) +
    gammaKernel α ω j 0 t * (v₀ : ℂ)

private noncomputable def gammaModeDeriv (α ω : ℝ) (j : ℕ) (q₀ v₀ : ℝ) (t : ℝ) : ℂ :=
  ((α : ℂ) * gammaKernel α ω j 1 t + gammaKernel α ω j 2 t) * (q₀ : ℂ) +
    gammaKernel α ω j 1 t * (v₀ : ℂ)

private lemma hasDerivAt_gammaMode {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (j : ℕ) (q₀ v₀ : ℝ) (t : ℝ) :
    HasDerivAt (gammaMode α ω j q₀ v₀) (gammaModeDeriv α ω j q₀ v₀ t) t := by
  dsimp only [gammaMode, gammaModeDeriv]
  exact (((hasDerivAt_gammaKernel hα0 hω hα j 0 t).const_mul (α : ℂ) |>.add
    (hasDerivAt_gammaKernel hα0 hω hα j 1 t)).mul_const (q₀ : ℂ)).add
    ((hasDerivAt_gammaKernel hα0 hω hα j 0 t).mul_const (v₀ : ℂ))

private lemma hasDerivAt_gammaModeDeriv_zero {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω)
    (hα : α ≤ 2 * ω) (q₀ v₀ : ℝ) (t : ℝ) :
    HasDerivAt (gammaModeDeriv α ω 0 q₀ v₀)
      (-(α : ℂ) * gammaModeDeriv α ω 0 q₀ v₀ t -
        (ω ^ 2 : ℂ) * gammaMode α ω 0 q₀ v₀ t) t := by
  have hd : HasDerivAt (gammaModeDeriv α ω 0 q₀ v₀)
      (((α : ℂ) * gammaKernel α ω 0 2 t + gammaKernel α ω 0 3 t) * (q₀ : ℂ) +
        gammaKernel α ω 0 2 t * (v₀ : ℂ)) t :=
    (((hasDerivAt_gammaKernel hα0 hω hα 0 1 t).const_mul (α : ℂ) |>.add
      (hasDerivAt_gammaKernel hα0 hω hα 0 2 t)).mul_const (q₀ : ℂ)).add
      ((hasDerivAt_gammaKernel hα0 hω hα 0 1 t).mul_const (v₀ : ℂ))
  convert hd using 1
  dsimp only [gammaMode, gammaModeDeriv]
  have h0 := gammaKernel_ode_zero hα0 hω hα 0 t
  have h1 := gammaKernel_ode_zero hα0 hω hα 1 t
  linear_combination -(q₀ : ℂ) * h1 - ((α : ℂ) * (q₀ : ℂ) + (v₀ : ℂ)) * h0

private lemma hasDerivAt_gammaModeDeriv_succ {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω)
    (hα : α ≤ 2 * ω) (m : ℕ) (q₀ v₀ : ℝ) (t : ℝ) :
    HasDerivAt (gammaModeDeriv α ω (m + 1) q₀ v₀)
      ((ω ^ 2 : ℂ) * gammaMode α ω m q₀ v₀ t -
        (α : ℂ) * gammaModeDeriv α ω (m + 1) q₀ v₀ t -
        (ω ^ 2 : ℂ) * gammaMode α ω (m + 1) q₀ v₀ t) t := by
  have hd : HasDerivAt (gammaModeDeriv α ω (m + 1) q₀ v₀)
      (((α : ℂ) * gammaKernel α ω (m + 1) 2 t + gammaKernel α ω (m + 1) 3 t) * (q₀ : ℂ) +
        gammaKernel α ω (m + 1) 2 t * (v₀ : ℂ)) t :=
    (((hasDerivAt_gammaKernel hα0 hω hα (m + 1) 1 t).const_mul (α : ℂ) |>.add
      (hasDerivAt_gammaKernel hα0 hω hα (m + 1) 2 t)).mul_const (q₀ : ℂ)).add
      ((hasDerivAt_gammaKernel hα0 hω hα (m + 1) 1 t).mul_const (v₀ : ℂ))
  convert hd using 1
  dsimp only [gammaMode, gammaModeDeriv]
  have h0 := gammaKernel_ode_succ hα0 hω hα m 0 t
  have h1 := gammaKernel_ode_succ hα0 hω hα m 1 t
  linear_combination -(q₀ : ℂ) * h1 - ((α : ℂ) * (q₀ : ℂ) + (v₀ : ℂ)) * h0

/-- Exact restricted-contour representation `q_k(t) = gammaLinearTerm ... + gammaForcingTerm ...`
for any auxiliary solution `q` with `0 < α ≤ 2ω`, `0 < ω`, and continuous leader `q 0` on `[0, ∞)`.
-/
theorem isAuxiliarySolution_eq_gammaContour {α ω : ℝ} {q : ℕ → ℝ → ℝ}
    (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hq : IsAuxiliarySolution α ω q) (hq₀ : ContinuousOn (q 0) (Set.Ici 0))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ((q k t : ℝ) : ℂ) =
      gammaLinearTerm α ω (fun m ↦ q m 0) (fun m ↦ derivWithin (q m) (Set.Ici 0) 0) k t +
        gammaForcingTerm α ω (q 0) k t := by
  let qInit : ℕ → ℝ := fun m ↦ q m 0
  let vInit : ℕ → ℝ := fun m ↦ derivWithin (q m) (Set.Ici 0) 0
  let W : ℕ → ℝ → ℂ := fun m s ↦
    if m = 0 then (q 0 s : ℂ)
    else gammaLinearTerm α ω qInit vInit m s + gammaForcingTerm α ω (q 0) m s
  let W' : ℕ → ℝ → ℂ := fun m s ↦
    (∑ j ∈ Finset.range m, gammaModeDeriv α ω j (qInit (m - j)) (vInit (m - j)) s) +
      (ω ^ 2 : ℂ) * ∫ u in (0 : ℝ)..s, gammaKernel α ω (m - 1) 1 (s - u) * (q 0 u : ℂ)
  have hq0_C : ContinuousOn (fun u : ℝ ↦ (q 0 u : ℂ)) (Set.Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn hq₀
  have hW_ode : ∀ m, 1 ≤ m →
      W m 0 = (qInit m : ℂ) ∧ W' m 0 = (vInit m : ℂ) ∧
      ∀ s, 0 ≤ s →
        HasDerivWithinAt (W m) (W' m s) (Set.Ici 0) s ∧
        HasDerivWithinAt (W' m)
          ((ω ^ 2 : ℂ) * W (m - 1) s - (α : ℂ) * W' m s - (ω ^ 2 : ℂ) * W m s)
          (Set.Ici 0) s := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hW_eq : EqOn (W m) (fun s ↦
        (∑ j ∈ Finset.range m, gammaMode α ω j (qInit (m - j)) (vInit (m - j)) s) +
          (ω ^ 2 : ℂ) *
            ∫ u in (0 : ℝ)..s, gammaKernel α ω (m - 1) 0 (s - u) * (q 0 u : ℂ)) (Set.Ici 0) := by
      intro s _
      simp only [W, hm0, ↓reduceIte, gammaLinearTerm_apply, gammaForcingTerm_apply, gammaMode]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hK00 : ∀ m', gammaKernel α ω m' 0 0 = 0 := fun m' ↦ by
      cases m' with
      | zero => exact gammaKernel_zero_zero_zero hα0 hω hα
      | succ m'' => exact gammaKernel_succ_zero_zero hα0 hω hα m''
    have hWm0 : W (n + 1) 0 = (qInit (n + 1) : ℂ) := by
      rw [hW_eq self_mem_Ici]
      simp only [integral_same, mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, gammaMode, hK00, gammaKernel_zero_one_zero hα0 hω hα,
        gammaKernel_succ_one_zero hα0 hω hα]
      have htail : ∑ i ∈ Finset.range n,
          (((α : ℂ) * 0 + 0) * (qInit (n + 1 - (i + 1)) : ℂ) +
            0 * (vInit (n + 1 - (i + 1)) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by ring
      rw [htail]; ring
    have hW'm0 : W' (n + 1) 0 = (vInit (n + 1) : ℂ) := by
      dsimp only [W']
      simp only [integral_same, mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, gammaModeDeriv, gammaKernel_zero_one_zero hα0 hω hα,
        gammaKernel_zero_two_zero hα0 hω hα, gammaKernel_succ_one_zero hα0 hω hα,
        gammaKernel_succ_two_zero hα0 hω hα]
      have htail : ∑ i ∈ Finset.range n,
          (((α : ℂ) * 0 + 0) * (qInit (n + 1 - (i + 1)) : ℂ) +
            0 * (vInit (n + 1 - (i + 1)) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by ring
      rw [htail]; ring
    refine ⟨hWm0, hW'm0, fun s hs ↦ ⟨?_, ?_⟩⟩
    · have hlin_d : HasDerivWithinAt
          (fun x ↦ ∑ j ∈ Finset.range (n + 1),
            gammaMode α ω j (qInit (n + 1 - j)) (vInit (n + 1 - j)) x)
          (∑ j ∈ Finset.range (n + 1),
            gammaModeDeriv α ω j (qInit (n + 1 - j)) (vInit (n + 1 - j)) s) (Set.Ici 0) s :=
        HasDerivWithinAt.fun_sum fun j _ ↦
          (hasDerivAt_gammaMode hα0 hω hα j _ _ s).hasDerivWithinAt
      have hconv_d := (hasDerivWithinAt_complex_conv_Ici
        (fun u ↦ hasDerivAt_gammaKernel hα0 hω hα n 0 u)
        (continuous_gammaKernel hα0 hω hα n 1) hq0_C hs).const_mul (ω ^ 2 : ℂ)
      rw [hK00 n, zero_mul, zero_add] at hconv_d
      exact (hlin_d.add hconv_d).congr hW_eq (hW_eq hs)
    · cases n with
      | zero =>
        dsimp only [W']
        simp only [Nat.sub_self, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
        have hlin2 := (hasDerivAt_gammaModeDeriv_zero hα0 hω hα
          (qInit 1) (vInit 1) s).hasDerivWithinAt (s := Set.Ici 0)
        have hconv2 := (hasDerivWithinAt_complex_conv_Ici
          (fun u ↦ hasDerivAt_gammaKernel hα0 hω hα 0 1 u)
          (continuous_gammaKernel hα0 hω hα 0 2) hq0_C hs).const_mul (ω ^ 2 : ℂ)
        rw [gammaKernel_zero_one_zero hα0 hω hα, one_mul] at hconv2
        convert hlin2.add hconv2 using 1
        simp only [W, ↓reduceIte]
        have hW1 := hW_eq hs
        simp only [W, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self] at hW1
        rw [hW1]
        have hode_int : (∫ u in (0 : ℝ)..s, gammaKernel α ω 0 2 (s - u) * (q 0 u : ℂ)) +
            (α : ℂ) * (∫ u in (0 : ℝ)..s, gammaKernel α ω 0 1 (s - u) * (q 0 u : ℂ)) +
            (ω ^ 2 : ℂ) * (∫ u in (0 : ℝ)..s, gammaKernel α ω 0 0 (s - u) * (q 0 u : ℂ)) =
            0 := by
          have hi : ∀ p, IntervalIntegrable
              (fun u ↦ gammaKernel α ω 0 p (s - u) * (q 0 u : ℂ)) volume 0 s := fun p ↦
            ((((continuous_gammaKernel hα0 hω hα 0 p).comp
              (continuous_const.sub continuous_id)).continuousOn.mul hq0_C).mono
              (by rw [uIcc_of_le hs]; exact fun u hu ↦ hu.1)).intervalIntegrable
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hi 2) ((hi 1).const_mul _),
            ← intervalIntegral.integral_add ((hi 2).add ((hi 1).const_mul _)) ((hi 0).const_mul _)]
          have hz : (∫ u in (0 : ℝ)..s, gammaKernel α ω 0 2 (s - u) * (q 0 u : ℂ) +
                (α : ℂ) * (gammaKernel α ω 0 1 (s - u) * (q 0 u : ℂ)) +
                (ω ^ 2 : ℂ) * (gammaKernel α ω 0 0 (s - u) * (q 0 u : ℂ))) =
              ∫ _ in (0 : ℝ)..s, (0 : ℂ) := by
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            have h0 := gammaKernel_ode_zero hα0 hω hα 0 (s - u)
            linear_combination (q 0 u : ℂ) * h0
          rw [hz, intervalIntegral.integral_zero]
        linear_combination -(ω ^ 2 : ℂ) * hode_int
      | succ p =>
        have hW_prev : W (p + 1) s =
            (∑ j ∈ Finset.range (p + 1),
              gammaMode α ω j (qInit (p + 1 - j)) (vInit (p + 1 - j)) s) +
              (ω ^ 2 : ℂ) *
                ∫ u in (0 : ℝ)..s, gammaKernel α ω p 0 (s - u) * (q 0 u : ℂ) := by
          simp only [W, Nat.succ_ne_zero, ↓reduceIte, gammaLinearTerm_apply, gammaForcingTerm_apply,
            gammaMode, Nat.add_sub_cancel]
        have hW'_split : W' (p + 2) = fun x ↦
            gammaModeDeriv α ω 0 (qInit (p + 2)) (vInit (p + 2)) x +
              (∑ i ∈ Finset.range (p + 1),
                gammaModeDeriv α ω (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) x) +
              (ω ^ 2 : ℂ) *
                ∫ u in (0 : ℝ)..x, gammaKernel α ω (p + 1) 1 (x - u) * (q 0 u : ℂ) := by
          ext x
          dsimp only [W']
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
        rw [hW'_split]
        have hd0 := (hasDerivAt_gammaModeDeriv_zero hα0 hω hα
          (qInit (p + 2)) (vInit (p + 2)) s).hasDerivWithinAt (s := Set.Ici 0)
        have hd_sum : HasDerivWithinAt
            (fun x ↦ ∑ i ∈ Finset.range (p + 1),
              gammaModeDeriv α ω (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) x)
            (∑ i ∈ Finset.range (p + 1),
              ((ω ^ 2 : ℂ) * gammaMode α ω i (qInit (p + 1 - i)) (vInit (p + 1 - i)) s -
                (α : ℂ) *
                  gammaModeDeriv α ω (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s -
                (ω ^ 2 : ℂ) *
                  gammaMode α ω (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s))
            (Set.Ici 0) s :=
          HasDerivWithinAt.fun_sum fun i _ ↦
            (hasDerivAt_gammaModeDeriv_succ hα0 hω hα i _ _ s).hasDerivWithinAt
        have hconv2 := (hasDerivWithinAt_complex_conv_Ici
          (fun u ↦ hasDerivAt_gammaKernel hα0 hω hα (p + 1) 1 u)
          (continuous_gammaKernel hα0 hω hα (p + 1) 2) hq0_C hs).const_mul (ω ^ 2 : ℂ)
        rw [gammaKernel_succ_one_zero hα0 hω hα p, zero_mul, zero_add] at hconv2
        convert (hd0.add hd_sum).add hconv2 using 1
        have hp_sub : (p + 1).succ - 1 = p + 1 := rfl
        have hp_eq : (p + 1).succ = p + 2 := rfl
        rw [hp_sub, hW_prev, hW_eq hs, hp_eq]
        dsimp only
        have hW_sum_split : (∑ j ∈ Finset.range (p + 2),
            gammaMode α ω j (qInit (p + 2 - j)) (vInit (p + 2 - j)) s) =
            gammaMode α ω 0 (qInit (p + 2)) (vInit (p + 2)) s +
              ∑ i ∈ Finset.range (p + 1),
                gammaMode α ω (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s := by
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
        rw [hW_sum_split]
        have hode_int : (∫ u in (0 : ℝ)..s, gammaKernel α ω (p + 1) 2 (s - u) * (q 0 u : ℂ)) +
            (α : ℂ) * (∫ u in (0 : ℝ)..s, gammaKernel α ω (p + 1) 1 (s - u) * (q 0 u : ℂ)) +
            (ω ^ 2 : ℂ) *
              (∫ u in (0 : ℝ)..s, gammaKernel α ω (p + 1) 0 (s - u) * (q 0 u : ℂ)) =
            (ω ^ 2 : ℂ) * ∫ u in (0 : ℝ)..s, gammaKernel α ω p 0 (s - u) * (q 0 u : ℂ) := by
          have hi : ∀ q', IntervalIntegrable
              (fun u ↦ gammaKernel α ω (p + 1) q' (s - u) * (q 0 u : ℂ)) volume 0 s := fun q' ↦
            ((((continuous_gammaKernel hα0 hω hα (p + 1) q').comp
              (continuous_const.sub continuous_id)).continuousOn.mul hq0_C).mono
              (by rw [uIcc_of_le hs]; exact fun u hu ↦ hu.1)).intervalIntegrable
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hi 2) ((hi 1).const_mul _),
            ← intervalIntegral.integral_add ((hi 2).add ((hi 1).const_mul _)) ((hi 0).const_mul _)]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          have hsucc := gammaKernel_ode_succ hα0 hω hα p 0 (s - u)
          linear_combination (q 0 u : ℂ) * hsucc
        have hsum_alg : (∑ i ∈ Finset.range (p + 1),
              ((ω ^ 2 : ℂ) * gammaMode α ω i (qInit (p + 1 - i)) (vInit (p + 1 - i)) s -
                (α : ℂ) *
                  gammaModeDeriv α ω (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s -
                (ω ^ 2 : ℂ) *
                  gammaMode α ω (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s)) =
            (ω ^ 2 : ℂ) * (∑ i ∈ Finset.range (p + 1),
                gammaMode α ω i (qInit (p + 1 - i)) (vInit (p + 1 - i)) s) -
              (α : ℂ) * (∑ i ∈ Finset.range (p + 1),
                gammaModeDeriv α ω (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s) -
              (ω ^ 2 : ℂ) * (∑ i ∈ Finset.range (p + 1),
                gammaMode α ω (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [hsum_alg]
        simp only [show p + 2 - 1 = p + 1 by omega]
        linear_combination -(ω ^ 2 : ℂ) * hode_int
  let Wre : ℕ → ℝ → ℝ := fun m s ↦ (W m s).re
  let Wim : ℕ → ℝ → ℝ := fun m s ↦ (W m s).im
  have hWre_aux : IsAuxiliarySolution α ω Wre := by
    refine isAuxiliarySolution_def.mpr fun m hm ↦ isSecondOrderSol_def.mpr fun s hs ↦ ?_
    have hd_re : EqOn (derivWithin (Wre m) (Set.Ici 0)) (fun r ↦ (W' m r).re) (Set.Ici 0) :=
      fun r hr ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r
        ((hW_ode m hm).2.2 r hr).1).derivWithin (uniqueDiffOn_Ici 0 r hr)
    refine ⟨?_, ?_⟩
    · rw [hd_re hs]; exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s
        ((hW_ode m hm).2.2 s hs).1
    · have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s ((hW_ode m hm).2.2 s hs).2
      rw [Complex.reCLM_apply] at h2
      have hre_val : ((ω ^ 2 : ℂ) * W (m - 1) s - (α : ℂ) * W' m s - (ω ^ 2 : ℂ) * W m s).re =
          ω ^ 2 * Wre (m - 1) s - α * derivWithin (Wre m) (Set.Ici 0) s - ω ^ 2 * Wre m s := by
        rw [hd_re hs]; dsimp only [Wre]; simp [sq]
      rw [hre_val] at h2
      exact h2.congr hd_re (hd_re hs)
  have hWim_aux : IsAuxiliarySolution α ω Wim := by
    refine isAuxiliarySolution_def.mpr fun m hm ↦ isSecondOrderSol_def.mpr fun s hs ↦ ?_
    have hd_im : EqOn (derivWithin (Wim m) (Set.Ici 0)) (fun r ↦ (W' m r).im) (Set.Ici 0) :=
      fun r hr ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt r
        ((hW_ode m hm).2.2 r hr).1).derivWithin (uniqueDiffOn_Ici 0 r hr)
    refine ⟨?_, ?_⟩
    · rw [hd_im hs]; exact Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s
        ((hW_ode m hm).2.2 s hs).1
    · have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s ((hW_ode m hm).2.2 s hs).2
      rw [Complex.imCLM_apply] at h2
      have him_val : ((ω ^ 2 : ℂ) * W (m - 1) s - (α : ℂ) * W' m s - (ω ^ 2 : ℂ) * W m s).im =
          ω ^ 2 * Wim (m - 1) s - α * derivWithin (Wim m) (Set.Ici 0) s - ω ^ 2 * Wim m s := by
        rw [hd_im hs]; dsimp only [Wim]; simp [sq]
      rw [him_val] at h2
      exact h2.congr hd_im (hd_im hs)
  have hzero_aux : IsAuxiliarySolution α ω (fun _ _ ↦ (0 : ℝ)) := by
    refine isAuxiliarySolution_def.mpr fun m _ ↦ isSecondOrderSol_def.mpr fun s hs ↦ ?_
    have hd0 : EqOn (derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0)) (fun _ ↦ 0) (Set.Ici 0) :=
      fun r hr ↦ (hasDerivWithinAt_const r (Set.Ici 0) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Ici 0 r hr)
    refine ⟨?_, ?_⟩
    · rw [hd0 hs]; exact hasDerivWithinAt_const s (Set.Ici 0) (0 : ℝ)
    · rw [hd0 hs]; simpa using (hasDerivWithinAt_const s (Set.Ici 0) (0 : ℝ)).congr hd0 (hd0 hs)
  have hre_eq : Wre k t = q k t := by
    refine auxiliarySolution_unique hWre_aux hq (fun s _ ↦ by simp [Wre, W]) (fun m hm ↦ ?_) k t ht
    have hd1 : HasDerivWithinAt (Wre m) (W' m 0).re (Set.Ici 0) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 ((hW_ode m hm).2.2 0 le_rfl).1
    refine ⟨?_, ?_⟩
    · simp [Wre, (hW_ode m hm).1, qInit]
    · rw [hd1.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici), (hW_ode m hm).2.1]
      simp [vInit]
  have him_eq : Wim k t = 0 := by
    refine auxiliarySolution_unique hWim_aux hzero_aux (fun s _ ↦ by simp [Wim, W])
      (fun m hm ↦ ?_) k t ht
    have hd1 : HasDerivWithinAt (Wim m) (W' m 0).im (Set.Ici 0) 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt 0 ((hW_ode m hm).2.2 0 le_rfl).1
    have hd0 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0) 0 = 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    refine ⟨?_, ?_⟩
    · simp [Wim, (hW_ode m hm).1]
    · rw [hd1.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici), (hW_ode m hm).2.1, hd0]
      simp
  have hk0 : k ≠ 0 := by omega
  have hW_val : W k t =
      gammaLinearTerm α ω qInit vInit k t + gammaForcingTerm α ω (q 0) k t := by
    simp [W, hk0]
  rw [← hW_val]
  exact Complex.ext (by simpa [Wre] using hre_eq.symm) (by simpa [Wim] using him_eq.symm)

end Papers.arxiv_1512_08185
