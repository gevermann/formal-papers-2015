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

public import Papers.arxiv_1503_01869.QuasiPeriodicOperator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Mean-Zero Potential from Quasi-Periodic Eigenvalue Asymptotics

Proves that if the quasi-periodic Sturm–Liouville operator `L_t(q)` with `q ∈ L¹(0, 1)` admits
a sequence of eigenvalues `kₙ²` with `kₙ → +∞` satisfying the unperturbed boundary-condition
quantization `exp(i kₙ) ∈ {exp(i t), exp(-i t)}`, then the mean value of the potential vanishes:
`∫ x in 0..1, q x = 0`.

Rather than citing external asymptotic formulas from the literature, the proof proceeds directly
from first principles using variation-of-constants amplitudes `(a, b)` for `IsQuasiPeriodicSLFun`
and the Riemann–Lebesgue lemma (`Real.tendsto_integral_exp_smul_cocompact`).

## Main declarations

* `Papers.arxiv_1503_01869.integral_potential_eq_zero_of_tendsto_eigenvalue`:
  mean-zero potential from any divergent sequence `kₙ → +∞` with `kₙ² ∈ σ_p(L_t(q))` and
  `exp(i kₙ) ∈ {exp(i t), exp(-i t)}`.
* `Papers.arxiv_1503_01869.integral_potential_eq_zero_sub_branch`:
  specialization to `kₙ = 2πn - t`.
* `Papers.arxiv_1503_01869.integral_potential_eq_zero_add_branch`:
  specialization to `kₙ = 2πn + t`.
* `Papers.arxiv_1503_01869.integral_potential_eq_zero_mixed_branch`:
  specialization to `kₙ ∈ {2πn - t, 2πn + t}` for all sufficiently large `n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1503.01869v1`):
* Vanishing mean Eq. (5) (Section 2, lines 165–168):
  `integral_potential_eq_zero_sub_branch` (derived from
  `integral_potential_eq_zero_of_tendsto_eigenvalue`).
* Remark 1 (Section 2, lines 176–178):
  `integral_potential_eq_zero_add_branch`, `integral_potential_eq_zero_mixed_branch`.
-/

public section

noncomputable section

namespace Papers.arxiv_1503_01869

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Real Topology

/-! ### Riemann–Lebesgue decay of oscillatory potential integrals -/

private lemma tendsto_norm_integral_exp_of_cocompact (q : ℝ → ℝ) {w : ℕ → ℝ}
    (hw : Tendsto w atTop (cocompact ℝ)) :
    Tendsto (fun n ↦
      ‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (↑(-2 * π * x * w n) * I)‖) atTop (𝓝 0) := by
  let f : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator fun x ↦ (q x : ℂ)
  have hrl := ((Real.tendsto_integral_exp_smul_cocompact f).comp hw).norm
  simp only [norm_zero, Function.comp_def] at hrl
  refine hrl.congr fun n ↦ ?_
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1
  ext x
  simp only [f, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [hx, indicator_of_mem]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · simp [hx]

private lemma tendsto_norm_integral_exp_neg (q : ℝ → ℝ) {k : ℕ → ℝ}
    (hk_top : Tendsto k atTop atTop) :
    Tendsto (fun n ↦
      ‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (-(2 * I * (k n : ℂ) * (x : ℂ)))‖) atTop (𝓝 0) := by
  have hw : Tendsto (fun n ↦ k n / π) atTop (cocompact ℝ) :=
    (hk_top.atTop_div_const Real.pi_pos).mono_right atTop_le_cocompact
  refine (tendsto_norm_integral_exp_of_cocompact q hw).congr fun n ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 2
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

private lemma tendsto_norm_integral_exp_pos (q : ℝ → ℝ) {k : ℕ → ℝ}
    (hk_top : Tendsto k atTop atTop) :
    Tendsto (fun n ↦
      ‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (2 * I * (k n : ℂ) * (x : ℂ))‖) atTop (𝓝 0) := by
  have hw : Tendsto (fun n ↦ -(k n / π)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (hk_top.atTop_div_const Real.pi_pos)).mono_right
      atBot_le_cocompact
  refine (tendsto_norm_integral_exp_of_cocompact q hw).congr fun n ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 2
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-! ### Variation-of-constants amplitudes -/

private def amp (y y' : ℝ → ℂ) (k x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (y x + (I * (k : ℂ))⁻¹ * y' x) * exp (-(I * (k : ℂ) * (x : ℂ)))

private def ampDeriv (q : ℝ → ℝ) (y : ℝ → ℂ) (k s : ℝ) : ℂ :=
  (q s : ℂ) / (2 * I * (k : ℂ)) * y s * exp (-(I * (k : ℂ) * (s : ℂ)))

private lemma val_eq_amp_add_amp_neg (y y' : ℝ → ℂ) (k x : ℝ) :
    y x = amp y y' k x * exp (I * (k : ℂ) * (x : ℂ)) +
      amp y y' (-k) x * exp (I * ((-k : ℝ) : ℂ) * (x : ℂ)) := by
  have h1 : amp y y' k x * exp (I * (k : ℂ) * (x : ℂ)) =
      (1 / 2 : ℂ) * (y x + (I * (k : ℂ))⁻¹ * y' x) := by
    simp only [amp, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have h2 : amp y y' (-k) x * exp (I * ((-k : ℝ) : ℂ) * (x : ℂ)) =
      (1 / 2 : ℂ) * (y x - (I * (k : ℂ))⁻¹ * y' x) := by
    simp only [amp, Complex.ofReal_neg, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one,
      mul_neg, inv_neg]
    ring
  rw [h1, h2]
  ring

private lemma val_mul_exp_neg_eq (y y' : ℝ → ℂ) (k x : ℝ) :
    y x * exp (-(I * (k : ℂ) * (x : ℂ))) =
      amp y y' k x + amp y y' (-k) x * exp (-(2 * I * (k : ℂ) * (x : ℂ))) := by
  have hexp1 : exp (I * (k : ℂ) * (x : ℂ)) * exp (-(I * (k : ℂ) * (x : ℂ))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hexp2 : exp (I * ((-k : ℝ) : ℂ) * (x : ℂ)) * exp (-(I * (k : ℂ) * (x : ℂ))) =
      exp (-(2 * I * (k : ℂ) * (x : ℂ))) := by
    rw [← exp_add, Complex.ofReal_neg]
    congr 1
    ring
  conv_lhs => rw [val_eq_amp_add_amp_neg y y' k x]
  rw [add_mul, mul_assoc (amp y y' k x), hexp1, mul_one, mul_assoc (amp y y' (-k) x), hexp2]

private lemma amp_one_eq {t : ℝ} {q : ℝ → ℝ} {y y' y'' f : ℝ → ℂ}
    (h : IsQuasiPeriodicSLFun t q y y' y'' f) (k : ℝ) :
    amp y y' k 1 = exp (I * (t : ℂ) - I * (k : ℂ)) * amp y y' k 0 := by
  simp only [amp, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, neg_zero, exp_zero,
    h.bc_val, h.bc_deriv, sub_eq_add_neg, exp_add]
  ring

private lemma ac_amp {t : ℝ} {q : ℝ → ℝ} {y y' y'' f : ℝ → ℂ}
    (h : IsQuasiPeriodicSLFun t q y y' y'' f) (k : ℝ) :
    AbsolutelyContinuousOnInterval (amp y y' k) 0 1 := by
  have h1 : AbsolutelyContinuousOnInterval (fun x ↦ y x + (I * (k : ℂ))⁻¹ * y' x) 0 1 :=
    h.absolutelyContinuousOnInterval_val.add
      (h.absolutelyContinuousOnInterval_deriv.const_smul (I * (k : ℂ))⁻¹)
  have h2 : AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ (1 / 2 : ℂ) * (y x + (I * (k : ℂ))⁻¹ * y' x)) 0 1 :=
    h1.const_smul (1 / 2 : ℂ)
  have hexp : ContDiff ℝ 1 (fun x : ℝ ↦ exp (-(I * (k : ℂ) * (x : ℂ)))) := by
    have hlin : ContDiff ℝ 1 (fun x : ℝ ↦ -(I * (k : ℂ) * (x : ℂ))) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).neg
    exact (Complex.contDiff_exp.restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)).comp hlin
  exact AbsolutelyContinuousOnInterval.smul (M := ℂ) h2
    (hexp.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := 1))

private lemma ae_hasDerivAt_amp {t : ℝ} {q : ℝ → ℝ} {y y' y'' f : ℝ → ℂ}
    (h : IsQuasiPeriodicSLFun t q y y' y'' f) {k : ℝ} (hk : k ≠ 0)
    (hf : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun x ↦ ((k ^ 2 : ℝ) : ℂ) * y x) :
    ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt (amp y y' k) (ampDeriv q y k x) x := by
  have heq : ∀ᵐ x, x ∈ Ioc (0 : ℝ) 1 →
      -y'' x + (q x : ℂ) * y x = ((k ^ 2 : ℝ) : ℂ) * y x := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h.eq_ae, hf] with x hx1 hx2
    exact hx1.trans hx2
  filter_upwards [h.ae_hasDerivAt_val, h.ae_hasDerivAt_deriv, heq] with x hyx hy'x hxde hxmem
  rw [uIoc_of_le zero_le_one] at hxmem
  have hdy := hyx (by rwa [uIoc_of_le zero_le_one])
  have hdy' := hy'x (by rwa [uIoc_of_le zero_le_one])
  have hde := hxde hxmem
  have hexp : HasDerivAt (fun z : ℝ ↦ exp (-(I * (k : ℂ) * (z : ℂ))))
      (-(I * (k : ℂ)) * exp (-(I * (k : ℂ) * (x : ℂ)))) x := by
    have hlin : HasDerivAt (fun z : ℝ ↦ -(I * (k : ℂ) * (z : ℂ))) (-(I * (k : ℂ))) x := by
      simpa [neg_mul] using ((hasDerivAt_id x).ofReal_comp).const_mul (-(I * (k : ℂ)))
    simpa only [mul_comm] using hlin.cexp
  have hcomb : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℂ) * (y z + (I * (k : ℂ))⁻¹ * y' z))
      ((1 / 2 : ℂ) * (y' x + (I * (k : ℂ))⁻¹ * y'' x)) x :=
    (hdy.add (hdy'.const_mul (I * (k : ℂ))⁻¹)).const_mul (1 / 2 : ℂ)
  have hprod := hcomb.mul hexp
  have heq_fn : ((fun z : ℝ ↦ (1 / 2 : ℂ) * (y z + (I * (k : ℂ))⁻¹ * y' z)) *
      fun z : ℝ ↦ exp (-(I * (k : ℂ) * (z : ℂ)))) = amp y y' k := rfl
  rw [← heq_fn]
  refine hprod.congr_deriv ?_
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hy'' : y'' x = (q x : ℂ) * y x - (k : ℂ) ^ 2 * y x := by
    push_cast at hde
    linear_combination -hde
  simp only [ampDeriv]
  rw [hy'']
  field_simp [hkC, I_ne_zero]
  linear_combination -(k : ℂ) ^ 2 * y x * I_sq

private lemma amp_sub_norm_le {t : ℝ} {q : ℝ → ℝ} {y y' y'' f : ℝ → ℂ}
    (h : IsQuasiPeriodicSLFun t q y y' y'' f)
    (hq_abs : IntervalIntegrable (fun x ↦ |q x|) volume 0 1) {k M : ℝ} (hk : k ≠ 0)
    (hf : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun x ↦ ((k ^ 2 : ℝ) : ℂ) * y x)
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖y x‖ ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖amp y y' k x - amp y y' k 0‖ ≤ M * (∫ s in (0 : ℝ)..1, |q s|) / (2 * |k|) := by
  have hac : AbsolutelyContinuousOnInterval (amp y y' k) 0 1 := ac_amp h k
  have hder := ae_hasDerivAt_amp h hk hf
  have hint_g1 : IntervalIntegrable (ampDeriv q y k) volume 0 1 :=
    hac.intervalIntegrable_of_ae_hasDerivAt hder
  have hsub : uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2
  have hder_x : ∀ᵐ s, s ∈ uIoc (0 : ℝ) x → HasDerivAt (amp y y' k) (ampDeriv q y k s) s := by
    filter_upwards [hder] with s hs hsmem
    apply hs
    rw [uIoc_of_le hx.1] at hsmem
    rw [uIoc_of_le zero_le_one]
    exact ⟨hsmem.1, hsmem.2.trans hx.2⟩
  have hftc : ∫ s in (0 : ℝ)..x, ampDeriv q y k s = amp y y' k x - amp y y' k 0 :=
    (hac.mono hsub).integral_eq_sub_of_ae_hasDerivAt hder_x
  have hnorm_g : ∀ s ∈ Icc (0 : ℝ) 1, ‖ampDeriv q y k s‖ ≤ (M / (2 * |k|)) * |q s| := fun s hs ↦ by
    have hexp1 : ‖exp (-(I * (k : ℂ) * (s : ℂ)))‖ = 1 := by
      rw [show -(I * (k : ℂ) * (s : ℂ)) = ((-(k * s) : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hdenom : ‖(2 * I * (k : ℂ))‖ = 2 * |k| := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    simp only [ampDeriv, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hdenom, hexp1,
      mul_one]
    have hys : ‖y s‖ ≤ M := hM s hs
    have h2k : 0 < 2 * |k| := by positivity
    calc
      |q s| / (2 * |k|) * ‖y s‖ ≤ |q s| / (2 * |k|) * M := by gcongr
      _ = (M / (2 * |k|)) * |q s| := by ring
  have hint_bd : IntervalIntegrable (fun s ↦ (M / (2 * |k|)) * |q s|) volume 0 1 :=
    hq_abs.const_mul _
  calc
    ‖amp y y' k x - amp y y' k 0‖ = ‖∫ s in (0 : ℝ)..x, ampDeriv q y k s‖ := by rw [← hftc]
    _ ≤ ∫ s in (0 : ℝ)..x, ‖ampDeriv q y k s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ s in (0 : ℝ)..x, (M / (2 * |k|)) * |q s| :=
      intervalIntegral.integral_mono_on hx.1 (hint_g1.mono_set hsub).norm (hint_bd.mono_set hsub)
        fun s hs ↦ hnorm_g s ⟨hs.1, hs.2.trans hx.2⟩
    _ ≤ ∫ s in (0 : ℝ)..1, (M / (2 * |k|)) * |q s| := by
      refine intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 ?_ hint_bd
      filter_upwards with s
      have hM0 : 0 ≤ M := (norm_nonneg (y 0)).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
      positivity
    _ = M * (∫ s in (0 : ℝ)..1, |q s|) / (2 * |k|) := by
      rw [intervalIntegral.integral_const_mul]
      ring

private lemma amp_zero_mul_integral_le {t : ℝ} {q : ℝ → ℝ} {y y' y'' f : ℝ → ℂ}
    (h : IsQuasiPeriodicSLFun t q y y' y'' f)
    (hq_int : IntervalIntegrable q volume 0 1)
    (hq_abs : IntervalIntegrable (fun x ↦ |q x|) volume 0 1)
    {k R : ℝ} (hk : k ≠ 0)
    (hf : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun x ↦ ((k ^ 2 : ℝ) : ℂ) * y x)
    (hdiff_bd : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖amp y y' k x - amp y y' k 0‖ ≤ R * (∫ s in (0 : ℝ)..1, |q s|) / |k| ∧
      ‖amp y y' (-k) x - amp y y' (-k) 0‖ ≤ R * (∫ s in (0 : ℝ)..1, |q s|) / |k|) :
    ‖amp y y' k 0‖ * |∫ x in (0 : ℝ)..1, q x| ≤
      2 * |k| * ‖amp y y' k 1 - amp y y' k 0‖ +
      ‖amp y y' (-k) 0‖ *
        ‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (-(2 * I * (k : ℂ) * (x : ℂ)))‖ +
      2 * R * (∫ s in (0 : ℝ)..1, |q s|) ^ 2 / |k| := by
  have hftc : ∫ s in (0 : ℝ)..1, ampDeriv q y k s = amp y y' k 1 - amp y y' k 0 :=
    (ac_amp h k).integral_eq_sub_of_ae_hasDerivAt (ae_hasDerivAt_amp h hk hf)
  have hleft : 2 * I * (k : ℂ) * (amp y y' k 1 - amp y y' k 0) =
      ∫ s in (0 : ℝ)..1, (q s : ℂ) * y s * exp (-(I * (k : ℂ) * (s : ℂ))) := by
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    simp only [ampDeriv]
    field_simp [hkC, I_ne_zero]
  let t1 : ℝ → ℂ := fun s ↦ amp y y' k 0 * (q s : ℂ)
  let t2 : ℝ → ℂ := fun s ↦ amp y y' (-k) 0 * ((q s : ℂ) * exp (-(2 * I * (k : ℂ) * (s : ℂ))))
  let t3 : ℝ → ℂ := fun s ↦ (q s : ℂ) * ((amp y y' k s - amp y y' k 0) +
    (amp y y' (-k) s - amp y y' (-k) 0) * exp (-(2 * I * (k : ℂ) * (s : ℂ))))
  have hqC : IntervalIntegrable (fun s ↦ (q s : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Complex.ofRealCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hq_int)
  have ht1 : IntervalIntegrable t1 volume 0 1 := hqC.const_mul _
  have hexp_cont : Continuous fun s : ℝ ↦ exp (-(2 * I * (k : ℂ) * (s : ℂ))) := by fun_prop
  have ht2 : IntervalIntegrable t2 volume 0 1 :=
    (hqC.mul_continuousOn hexp_cont.continuousOn).const_mul _
  have ht3 : IntervalIntegrable t3 volume 0 1 := hqC.mul_continuousOn <|
    (((ac_amp h k).continuousOn.sub continuousOn_const).add
      (((ac_amp h (-k)).continuousOn.sub continuousOn_const).mul hexp_cont.continuousOn))
  have hsplit : ∫ s in (0 : ℝ)..1, (q s : ℂ) * y s * exp (-(I * (k : ℂ) * (s : ℂ))) =
      (∫ s in (0 : ℝ)..1, t1 s) + (∫ s in (0 : ℝ)..1, t2 s) + (∫ s in (0 : ℝ)..1, t3 s) := by
    rw [← intervalIntegral.integral_add ht1 ht2, ← intervalIntegral.integral_add (ht1.add ht2) ht3]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [t1, t2, t3]
    rw [mul_assoc (q s : ℂ) (y s), val_mul_exp_neg_eq y y' k s]
    ring
  have ht1_val : ∫ s in (0 : ℝ)..1, t1 s =
      amp y y' k 0 * ((∫ s in (0 : ℝ)..1, q s : ℝ) : ℂ) := by
    simp only [t1, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have ht2_val : ∫ s in (0 : ℝ)..1, t2 s =
      amp y y' (-k) 0 * ∫ s in (0 : ℝ)..1, (q s : ℂ) * exp (-(2 * I * (k : ℂ) * (s : ℂ))) := by
    simp only [t2, intervalIntegral.integral_const_mul]
  have heq_main : amp y y' k 0 * ((∫ s in (0 : ℝ)..1, q s : ℝ) : ℂ) =
      2 * I * (k : ℂ) * (amp y y' k 1 - amp y y' k 0) -
        (∫ s in (0 : ℝ)..1, t2 s) - (∫ s in (0 : ℝ)..1, t3 s) := by
    linear_combination -ht1_val - hleft - hsplit
  have ht3_norm : ‖∫ s in (0 : ℝ)..1, t3 s‖ ≤
      2 * R * (∫ s in (0 : ℝ)..1, |q s|) ^ 2 / |k| := by
    have hint_bd : IntervalIntegrable
        (fun s ↦ (2 * R * (∫ r in (0 : ℝ)..1, |q r|) / |k|) * |q s|) volume 0 1 :=
      hq_abs.const_mul _
    calc
      ‖∫ s in (0 : ℝ)..1, t3 s‖ ≤ ∫ s in (0 : ℝ)..1, ‖t3 s‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, (2 * R * (∫ r in (0 : ℝ)..1, |q r|) / |k|) * |q s| := by
        refine intervalIntegral.integral_mono_on zero_le_one ht3.norm hint_bd fun s hs ↦ ?_
        have hexp1 : ‖exp (-(2 * I * (k : ℂ) * (s : ℂ)))‖ = 1 := by
          rw [show -(2 * I * (k : ℂ) * (s : ℂ)) = ((-(2 * k * s) : ℝ) : ℂ) * I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hbd := hdiff_bd s hs
        have htri : ‖(amp y y' k s - amp y y' k 0) +
            (amp y y' (-k) s - amp y y' (-k) 0) * exp (-(2 * I * (k : ℂ) * (s : ℂ)))‖ ≤
            2 * R * (∫ r in (0 : ℝ)..1, |q r|) / |k| := by
          calc
            _ ≤ ‖amp y y' k s - amp y y' k 0‖ +
                ‖(amp y y' (-k) s - amp y y' (-k) 0) * exp (-(2 * I * (k : ℂ) * (s : ℂ)))‖ :=
              norm_add_le _ _
            _ = ‖amp y y' k s - amp y y' k 0‖ + ‖amp y y' (-k) s - amp y y' (-k) 0‖ := by
              rw [norm_mul, hexp1, mul_one]
            _ ≤ R * (∫ r in (0 : ℝ)..1, |q r|) / |k| +
                R * (∫ r in (0 : ℝ)..1, |q r|) / |k| := add_le_add hbd.1 hbd.2
            _ = 2 * R * (∫ r in (0 : ℝ)..1, |q r|) / |k| := by ring
        calc
          ‖t3 s‖ = |q s| * ‖(amp y y' k s - amp y y' k 0) +
              (amp y y' (-k) s - amp y y' (-k) 0) * exp (-(2 * I * (k : ℂ) * (s : ℂ)))‖ := by
            simp only [t3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |q s| * (2 * R * (∫ r in (0 : ℝ)..1, |q r|) / |k|) := by gcongr
          _ = (2 * R * (∫ r in (0 : ℝ)..1, |q r|) / |k|) * |q s| := by ring
      _ = 2 * R * (∫ s in (0 : ℝ)..1, |q s|) ^ 2 / |k| := by
        rw [intervalIntegral.integral_const_mul]; ring
  have hnorm_lhs : ‖amp y y' k 0 * ((∫ s in (0 : ℝ)..1, q s : ℝ) : ℂ)‖ =
      ‖amp y y' k 0‖ * |∫ s in (0 : ℝ)..1, q s| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_first : ‖2 * I * (k : ℂ) * (amp y y' k 1 - amp y y' k 0)‖ =
      2 * |k| * ‖amp y y' k 1 - amp y y' k 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  calc
    ‖amp y y' k 0‖ * |∫ x in (0 : ℝ)..1, q x| =
        ‖2 * I * (k : ℂ) * (amp y y' k 1 - amp y y' k 0) -
          (∫ s in (0 : ℝ)..1, t2 s) - (∫ s in (0 : ℝ)..1, t3 s)‖ := by
      rw [← hnorm_lhs, heq_main]
    _ ≤ (‖2 * I * (k : ℂ) * (amp y y' k 1 - amp y y' k 0)‖ + ‖∫ s in (0 : ℝ)..1, t2 s‖) +
        ‖∫ s in (0 : ℝ)..1, t3 s‖ := add_le_add (norm_sub_le _ _) le_rfl |>.trans' (norm_sub_le _ _)
    _ ≤ 2 * |k| * ‖amp y y' k 1 - amp y y' k 0‖ +
        ‖amp y y' (-k) 0‖ *
          ‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (-(2 * I * (k : ℂ) * (x : ℂ)))‖ +
        2 * R * (∫ s in (0 : ℝ)..1, |q s|) ^ 2 / |k| := by
      rw [hnorm_first, ht2_val, norm_mul]
      linarith [ht3_norm]

private lemma nonresonant_branch_bound {t : ℝ} {u₀ v₀ v₁ : ℂ}
    {k Q₁ R E Em Ep q₀ : ℝ} (hk_pos : 0 < k) (hR_pos : 0 < R) (hR_eq : R = ‖u₀‖ + ‖v₀‖)
    (hq0_nn : 0 ≤ q₀) (hE_nn : 0 ≤ E)
    (hE_le : E ≤ Em + Ep) (ht2 : exp (2 * I * (t : ℂ)) ≠ 1)
    (hct_bd : 2 * Q₁ ≤ ‖exp (2 * I * (t : ℂ)) - 1‖ * k)
    (hu_bd : ‖u₀‖ * q₀ ≤ ‖v₀‖ * E + 2 * R * Q₁ ^ 2 / k)
    (hv_eq : v₁ = exp (2 * I * (t : ℂ)) * v₀) (hv_diff : ‖v₁ - v₀‖ ≤ R * Q₁ / k) :
    q₀ ≤ 2 * (Em + Ep + 4 * Q₁ ^ 2 / k) := by
  have hct_pos : 0 < ‖exp (2 * I * (t : ℂ)) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht2)
  have hv_norm_diff : ‖v₁ - v₀‖ = ‖exp (2 * I * (t : ℂ)) - 1‖ * ‖v₀‖ := by
    rw [hv_eq, ← sub_one_mul, norm_mul]
  have hv_bd : ‖v₀‖ ≤ R / 2 := by
    have h1 : ‖exp (2 * I * (t : ℂ)) - 1‖ * ‖v₀‖ ≤ R * Q₁ / k := by
      rw [← hv_norm_diff]; exact hv_diff
    have h2 : R * Q₁ / k ≤ (‖exp (2 * I * (t : ℂ)) - 1‖ * R) / 2 := by
      rw [div_le_div_iff₀ hk_pos two_pos]; nlinarith
    exact le_of_mul_le_mul_left (by linarith) hct_pos
  have hu_ge : R / 2 ≤ ‖u₀‖ := by linarith
  have hv_le : ‖v₀‖ ≤ R := by have := norm_nonneg u₀; linarith
  have h3 : 2 * R * Q₁ ^ 2 / k ≤ 4 * R * Q₁ ^ 2 / k := by gcongr; linarith
  have hprod : R * (q₀ / 2) ≤ R * (Em + Ep + 4 * Q₁ ^ 2 / k) := by
    have h4 : (R / 2) * q₀ ≤ ‖u₀‖ * q₀ := mul_le_mul_of_nonneg_right hu_ge hq0_nn
    have h5 : ‖v₀‖ * E ≤ R * (Em + Ep) :=
      mul_le_mul hv_le hE_le hE_nn hR_pos.le
    have h6 : 4 * R * Q₁ ^ 2 / k = R * (4 * Q₁ ^ 2 / k) := by ring
    linarith
  linarith [le_of_mul_le_mul_left hprod hR_pos]

private lemma variation_of_constants_bound {t : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) {k : ℝ}
    (hk_pos : 0 < k)
    (hk_gt : 2 * (∫ x in (0 : ℝ)..1, |q x|) < k)
    (hk_ct : exp (2 * I * (t : ℂ)) ≠ 1 →
      2 * (∫ x in (0 : ℝ)..1, |q x|) ≤ ‖exp (2 * I * (t : ℂ)) - 1‖ * k)
    (hk_bc : exp (I * (k : ℂ)) = exp (I * (t : ℂ)) ∨
      exp (I * (k : ℂ)) = exp (-(I * (t : ℂ))))
    (hk_eig : ((k ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum) :
    |∫ x in (0 : ℝ)..1, q x| ≤
      2 * (‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (-(2 * I * (k : ℂ) * (x : ℂ)))‖ +
        ‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (2 * I * (k : ℂ) * (x : ℂ))‖ +
        4 * (∫ x in (0 : ℝ)..1, |q x|) ^ 2 / k) := by
  obtain ⟨u, hu0, hu_eig⟩ := (LinearPMap.mem_pointSpectrum_iff).mp hk_eig
  obtain ⟨y, y', y'', f, h, hy_eq, hf_eq⟩ := exists_isQuasiPeriodicSLFun u
  have hy_lp : MemLp y 2 (volume.restrict (Ioc (0 : ℝ) 1)) := h.memLp_val
  have hf_lp : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := h.memLp_rhs
  have hf_ae : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun x ↦ ((k ^ 2 : ℝ) : ℂ) * y x := by
    have h1 : hf_lp.toLp f = (hy_lp.const_smul ((k ^ 2 : ℝ) : ℂ)).toLp
        (((k ^ 2 : ℝ) : ℂ) • y) := by
      rw [hf_eq hf_lp, hu_eig, ← hy_eq hy_lp, MemLp.toLp_const_smul]
    filter_upwards [hf_lp.coeFn_toLp, (hy_lp.const_smul ((k ^ 2 : ℝ) : ℂ)).coeFn_toLp,
      Lp.ext_iff.mp h1] with x hfx hsm hx
    rw [← hfx, hx, hsm, Pi.smul_apply, smul_eq_mul]
  have hf_ae_neg : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun x ↦ (((-k) ^ 2 : ℝ) : ℂ) * y x := by
    simpa only [neg_sq] using hf_ae
  have hy_ne : ∃ x ∈ Icc (0 : ℝ) 1, y x ≠ 0 := by
    by_contra! hzero
    apply hu0
    rw [← hy_eq hy_lp]
    refine Lp.ext ?_
    filter_upwards [hy_lp.coeFn_toLp, ae_restrict_mem measurableSet_Ioc,
      Lp.coeFn_zero ℂ 2 (volume.restrict (Ioc (0 : ℝ) 1))] with x hxy hxmem hz0
    rw [hxy, hz0, Pi.zero_apply]
    exact hzero x (Ioc_subset_Icc_self hxmem)
  obtain ⟨x₁, hx₁, hyx₁⟩ := hy_ne
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) h.continuousOn_val.norm
  let M : ℝ := ‖y x₀‖
  have hM_le : ∀ x ∈ Icc (0 : ℝ) 1, ‖y x‖ ≤ M := fun x hx ↦ hmax hx
  have hM_pos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hyx₁) (hM_le x₁ hx₁)
  have hq_int : IntervalIntegrable q volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hq
  have hq_abs : IntervalIntegrable (fun x ↦ |q x|) volume 0 1 := hq_int.abs
  let Q1 : ℝ := ∫ x in (0 : ℝ)..1, |q x|
  have hQ1_nn : 0 ≤ Q1 := intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ abs_nonneg (q x)
  let R : ℝ := ‖amp y y' k 0‖ + ‖amp y y' (-k) 0‖
  have habs_k : |k| = k := abs_of_pos hk_pos
  have habs_neg_k : |-k| = k := by rw [abs_neg, habs_k]
  have hMa : ‖amp y y' k x₀ - amp y y' k 0‖ ≤ M * Q1 / (2 * k) := by
    simpa only [habs_k] using amp_sub_norm_le h hq_abs hk_pos.ne' hf_ae hM_le hx₀
  have hMb : ‖amp y y' (-k) x₀ - amp y y' (-k) 0‖ ≤ M * Q1 / (2 * k) := by
    simpa only [habs_neg_k] using
      amp_sub_norm_le h hq_abs (neg_ne_zero.mpr hk_pos.ne') hf_ae_neg hM_le hx₀
  have hM_bound : M ≤ R + M * Q1 / k := by
    have hexp1 : ‖exp (I * (k : ℂ) * (x₀ : ℂ))‖ = 1 := by
      rw [show I * (k : ℂ) * (x₀ : ℂ) = ((k * x₀ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hexp2 : ‖exp (I * ((-k : ℝ) : ℂ) * (x₀ : ℂ))‖ = 1 := by
      rw [show I * ((-k : ℝ) : ℂ) * (x₀ : ℂ) = ((-k * x₀ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    calc
      M = ‖amp y y' k x₀ * exp (I * (k : ℂ) * (x₀ : ℂ)) +
          amp y y' (-k) x₀ * exp (I * ((-k : ℝ) : ℂ) * (x₀ : ℂ))‖ := by
        rw [← val_eq_amp_add_amp_neg y y' k x₀]
      _ ≤ ‖amp y y' k x₀‖ + ‖amp y y' (-k) x₀‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, hexp1, hexp2, mul_one, mul_one]
      _ ≤ (‖amp y y' k 0‖ + ‖amp y y' k x₀ - amp y y' k 0‖) +
          (‖amp y y' (-k) 0‖ + ‖amp y y' (-k) x₀ - amp y y' (-k) 0‖) := by
        gcongr <;> exact norm_le_insert' _ _
      _ ≤ (‖amp y y' k 0‖ + M * Q1 / (2 * k)) + (‖amp y y' (-k) 0‖ + M * Q1 / (2 * k)) := by
        gcongr
      _ = R + M * Q1 / k := by ring
  have hM_le_2R : M ≤ 2 * R := by
    have hhalf : M * Q1 / k ≤ M / 2 := by rw [div_le_div_iff₀ hk_pos two_pos]; nlinarith
    linarith
  have hR_pos : 0 < R := by linarith
  have hdiff_bd : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖amp y y' k x - amp y y' k 0‖ ≤ R * Q1 / |k| ∧
      ‖amp y y' (-k) x - amp y y' (-k) 0‖ ≤ R * Q1 / |k| := fun x hx ↦ by
    have h1 := amp_sub_norm_le h hq_abs hk_pos.ne' hf_ae hM_le hx
    have h2 := amp_sub_norm_le h hq_abs (neg_ne_zero.mpr hk_pos.ne') hf_ae_neg hM_le hx
    have hMR : M * Q1 / (2 * k) ≤ R * Q1 / k := by
      rw [show M * Q1 / (2 * k) = (M / 2) * Q1 / k by ring]
      gcongr; linarith
    rw [habs_k]
    exact ⟨h1.trans (by simpa [habs_k] using hMR), h2.trans (by simpa [habs_neg_k] using hMR)⟩
  have hdiff_neg_bd : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖amp y y' (-k) x - amp y y' (-k) 0‖ ≤ R * Q1 / |-k| ∧
      ‖amp y y' (- -k) x - amp y y' (- -k) 0‖ ≤ R * Q1 / |-k| := fun x hx ↦ by
    have hbd := hdiff_bd x hx
    rw [habs_neg_k, neg_neg]
    rw [habs_k] at hbd
    exact ⟨hbd.2, hbd.1⟩
  have hbound_pos := amp_zero_mul_integral_le h hq_int hq_abs hk_pos.ne' hf_ae hdiff_bd
  have hbound_neg := amp_zero_mul_integral_le h hq_int hq_abs (neg_ne_zero.mpr hk_pos.ne')
    hf_ae_neg hdiff_neg_bd
  simp only [neg_neg, habs_k, habs_neg_k] at hbound_pos hbound_neg
  have hexp_neg_rw : (fun x : ℝ ↦ (q x : ℂ) * exp (-(2 * I * ((-k : ℝ) : ℂ) * (x : ℂ)))) =
      (fun x : ℝ ↦ (q x : ℂ) * exp (2 * I * (k : ℂ) * (x : ℂ))) := by
    ext x; congr 2; push_cast; ring
  rw [hexp_neg_rw] at hbound_neg
  let Em : ℝ := ‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (-(2 * I * (k : ℂ) * (x : ℂ)))‖
  let Ep : ℝ := ‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (2 * I * (k : ℂ) * (x : ℂ))‖
  let q0 : ℝ := |∫ x in (0 : ℝ)..1, q x|
  have ha1 : amp y y' k 1 = exp (I * (t : ℂ) - I * (k : ℂ)) * amp y y' k 0 := amp_one_eq h k
  have hb1 : amp y y' (-k) 1 = exp (I * (t : ℂ) + I * (k : ℂ)) * amp y y' (-k) 0 := by
    rw [amp_one_eq h (-k)]
    congr 2; push_cast; ring
  have hbc_cases : (amp y y' k 1 = amp y y' k 0 ∧
      amp y y' (-k) 1 = exp (2 * I * (t : ℂ)) * amp y y' (-k) 0) ∨
      (amp y y' (-k) 1 = amp y y' (-k) 0 ∧
      amp y y' k 1 = exp (2 * I * (t : ℂ)) * amp y y' k 0) := by
    rcases hk_bc with hbc | hbc
    · left
      have h1 : exp (I * (t : ℂ) - I * (k : ℂ)) = 1 := by
        rw [sub_eq_add_neg, exp_add, ← hbc, ← exp_add, add_neg_cancel, exp_zero]
      have h2 : exp (I * (t : ℂ) + I * (k : ℂ)) = exp (2 * I * (t : ℂ)) := by
        rw [exp_add, hbc, ← exp_add]; congr 1; ring
      exact ⟨by rw [ha1, h1, one_mul], by rw [hb1, h2]⟩
    · right
      have h1 : exp (I * (t : ℂ) + I * (k : ℂ)) = 1 := by
        rw [exp_add, hbc, ← exp_add, add_neg_cancel, exp_zero]
      have h2 : exp (I * (t : ℂ) - I * (k : ℂ)) = exp (2 * I * (t : ℂ)) := by
        rw [sub_eq_add_neg, exp_add, exp_neg, hbc, exp_neg, inv_inv, ← exp_add]; congr 1; ring
      exact ⟨by rw [hb1, h1, one_mul], by rw [ha1, h2]⟩
  by_cases ht2 : exp (2 * I * (t : ℂ)) = 1
  · have ha1_eq : amp y y' k 1 = amp y y' k 0 := by
      rcases hbc_cases with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · rw [h2, ht2, one_mul]
    have hb1_eq : amp y y' (-k) 1 = amp y y' (-k) 0 := by
      rcases hbc_cases with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [h2, ht2, one_mul]
      · exact h1
    rw [ha1_eq, sub_self, norm_zero, mul_zero, zero_add] at hbound_pos
    rw [hb1_eq, sub_self, norm_zero, mul_zero, zero_add] at hbound_neg
    have hsum : R * q0 ≤ R * (Em + Ep + 4 * Q1 ^ 2 / k) := by
      have ha_le : ‖amp y y' (-k) 0‖ ≤ R := le_add_of_nonneg_left (norm_nonneg _)
      have hb_le : ‖amp y y' k 0‖ ≤ R := le_add_of_nonneg_right (norm_nonneg _)
      calc
        R * q0 = ‖amp y y' k 0‖ * q0 + ‖amp y y' (-k) 0‖ * q0 := by simp only [R]; ring
        _ ≤ (‖amp y y' (-k) 0‖ * Em + 2 * R * Q1 ^ 2 / k) +
            (‖amp y y' k 0‖ * Ep + 2 * R * Q1 ^ 2 / k) := add_le_add hbound_pos hbound_neg
        _ ≤ (R * Em + 2 * R * Q1 ^ 2 / k) + (R * Ep + 2 * R * Q1 ^ 2 / k) := by gcongr
        _ = R * (Em + Ep + 4 * Q1 ^ 2 / k) := by ring
    have hsingle := le_of_mul_le_mul_left hsum hR_pos
    have hrhs_nn : 0 ≤ Em + Ep + 4 * Q1 ^ 2 / k := by positivity
    linarith
  · rcases hbc_cases with ⟨ha1_eq, hb1_eq⟩ | ⟨hb1_eq, ha1_eq⟩
    · rw [ha1_eq, sub_self, norm_zero, mul_zero, zero_add] at hbound_pos
      exact nonresonant_branch_bound hk_pos hR_pos rfl (abs_nonneg _) (norm_nonneg _)
        (le_add_of_nonneg_right (norm_nonneg _)) ht2 (hk_ct ht2) hbound_pos hb1_eq
        ((hdiff_bd 1 (right_mem_Icc.mpr zero_le_one)).2.trans (by rw [habs_k]))
    · rw [hb1_eq, sub_self, norm_zero, mul_zero, zero_add] at hbound_neg
      exact nonresonant_branch_bound hk_pos hR_pos (add_comm _ _) (abs_nonneg _) (norm_nonneg _)
        (le_add_of_nonneg_left (norm_nonneg _)) ht2 (hk_ct ht2) hbound_neg ha1_eq
        ((hdiff_bd 1 (right_mem_Icc.mpr zero_le_one)).1.trans (by rw [habs_k]))

/-! ### Main theorems -/

/-- If `q ∈ L¹(0, 1)` and `L_t(q)` admits a sequence of eigenvalues `kₙ²` with `kₙ → +∞`
satisfying the quantization condition `exp(i kₙ) ∈ {exp(i t), exp(-i t)}`, then
`∫ x in 0..1, q x = 0`. -/
theorem integral_potential_eq_zero_of_tendsto_eigenvalue
    {t : ℝ} {q : ℝ → ℝ} (hq : IntegrableOn q (Ioc (0 : ℝ) 1))
    {k : ℕ → ℝ} (hk_top : Tendsto k atTop atTop)
    (hk_bc : ∀ᶠ n in atTop,
      exp (I * (k n : ℂ)) = exp (I * (t : ℂ)) ∨
      exp (I * (k n : ℂ)) = exp (-(I * (t : ℂ))))
    (hk_eig : ∀ᶠ n in atTop,
      (((k n) ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum) :
    ∫ x in (0 : ℝ)..1, q x = 0 := by
  let Q1 : ℝ := ∫ x in (0 : ℝ)..1, |q x|
  have hk_pos : ∀ᶠ n in atTop, 0 < k n := hk_top.eventually_gt_atTop 0
  have hk_gt : ∀ᶠ n in atTop, 2 * Q1 < k n := hk_top.eventually_gt_atTop (2 * Q1)
  have hk_ct : ∀ᶠ n in atTop, exp (2 * I * (t : ℂ)) ≠ 1 →
      2 * Q1 ≤ ‖exp (2 * I * (t : ℂ)) - 1‖ * k n := by
    by_cases ht2 : exp (2 * I * (t : ℂ)) = 1
    · exact Eventually.of_forall fun _ hne ↦ False.elim (hne ht2)
    · have hct_pos : 0 < ‖exp (2 * I * (t : ℂ)) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht2)
      filter_upwards [(hk_top.const_mul_atTop hct_pos).eventually_ge_atTop (2 * Q1)] with n hn _
      exact hn
  have hbound : ∀ᶠ n in atTop, |∫ x in (0 : ℝ)..1, q x| ≤
      2 * (‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (-(2 * I * (k n : ℂ) * (x : ℂ)))‖ +
        ‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (2 * I * (k n : ℂ) * (x : ℂ))‖ +
        4 * Q1 ^ 2 / k n) := by
    filter_upwards [hk_pos, hk_gt, hk_ct, hk_bc, hk_eig] with n h1 h2 h3 h4 h5
    exact variation_of_constants_bound hq h1 h2 h3 h4 h5
  have hlim_div : Tendsto (fun n ↦ 4 * Q1 ^ 2 / k n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hk_top
  have hlim_rhs : Tendsto (fun n ↦
      2 * (‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (-(2 * I * (k n : ℂ) * (x : ℂ)))‖ +
        ‖∫ x in (0 : ℝ)..1, (q x : ℂ) * exp (2 * I * (k n : ℂ) * (x : ℂ))‖ +
        4 * Q1 ^ 2 / k n)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (((tendsto_norm_integral_exp_neg q hk_top).add
        (tendsto_norm_integral_exp_pos q hk_top)).add hlim_div).const_mul 2
  have hle0 : |∫ x in (0 : ℝ)..1, q x| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    hlim_rhs hbound
  exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))

/-- If `q ∈ L¹(0, 1)` and `(2πn - t)² ∈ σ_p(L_t(q))` for all sufficiently large `n : ℕ`, then
`∫ x in 0..1, q x = 0`. -/
theorem integral_potential_eq_zero_sub_branch
    {t : ℝ} {q : ℝ → ℝ} (hq : IntegrableOn q (Ioc (0 : ℝ) 1))
    (hk_eig : ∀ᶠ n : ℕ in atTop,
      (((2 * π * (n : ℝ) - t) ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum) :
    ∫ x in (0 : ℝ)..1, q x = 0 := by
  let k : ℕ → ℝ := fun n ↦ 2 * π * (n : ℝ) - t
  have hk_top : Tendsto k atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * π)).atTop_add
      tendsto_const_nhds
  have hk_bc : ∀ᶠ n in atTop,
      exp (I * (k n : ℂ)) = exp (I * (t : ℂ)) ∨
      exp (I * (k n : ℂ)) = exp (-(I * (t : ℂ))) := by
    refine Eventually.of_forall fun n ↦ Or.inr ?_
    rw [show I * (k n : ℂ) = (n : ℂ) * (2 * π * I) + -(I * (t : ℂ)) by
      simp only [k]; push_cast; ring]
    rw [exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  exact integral_potential_eq_zero_of_tendsto_eigenvalue hq hk_top hk_bc hk_eig

/-- If `q ∈ L¹(0, 1)` and `(2πn + t)² ∈ σ_p(L_t(q))` for all sufficiently large `n : ℕ`, then
`∫ x in 0..1, q x = 0`. -/
theorem integral_potential_eq_zero_add_branch
    {t : ℝ} {q : ℝ → ℝ} (hq : IntegrableOn q (Ioc (0 : ℝ) 1))
    (hk_eig : ∀ᶠ n : ℕ in atTop,
      (((2 * π * (n : ℝ) + t) ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum) :
    ∫ x in (0 : ℝ)..1, q x = 0 := by
  let k : ℕ → ℝ := fun n ↦ 2 * π * (n : ℝ) + t
  have hk_top : Tendsto k atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * π)).atTop_add
      tendsto_const_nhds
  have hk_bc : ∀ᶠ n in atTop,
      exp (I * (k n : ℂ)) = exp (I * (t : ℂ)) ∨
      exp (I * (k n : ℂ)) = exp (-(I * (t : ℂ))) := by
    refine Eventually.of_forall fun n ↦ Or.inl ?_
    rw [show I * (k n : ℂ) = (n : ℂ) * (2 * π * I) + I * (t : ℂ) by
      simp only [k]; push_cast; ring]
    rw [exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  exact integral_potential_eq_zero_of_tendsto_eigenvalue hq hk_top hk_bc hk_eig

/-- If `q ∈ L¹(0, 1)` and for all sufficiently large `n : ℕ` at least one of `(2πn - t)²` or
`(2πn + t)²` lies in `σ_p(L_t(q))`, then `∫ x in 0..1, q x = 0`. -/
theorem integral_potential_eq_zero_mixed_branch
    {t : ℝ} {q : ℝ → ℝ} (hq : IntegrableOn q (Ioc (0 : ℝ) 1))
    (hk_eig : ∀ᶠ n : ℕ in atTop, ∃ s : Bool,
      let m : ℝ := if s then 2 * π * (n : ℝ) - t else 2 * π * (n : ℝ) + t
      ((m ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum) :
    ∫ x in (0 : ℝ)..1, q x = 0 := by
  classical
  let P (n : ℕ) (b : Bool) : Prop :=
    let m : ℝ := if b then 2 * π * (n : ℝ) - t else 2 * π * (n : ℝ) + t
    ((m ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum
  let s : ℕ → Bool := fun n ↦ if h : ∃ b : Bool, P n b then h.choose else false
  let k : ℕ → ℝ := fun n ↦ if s n then 2 * π * (n : ℝ) - t else 2 * π * (n : ℝ) + t
  have hk_top : Tendsto k atTop atTop := by
    have hlow : Tendsto (fun n : ℕ ↦ 2 * π * (n : ℝ) - |t|) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * π)).atTop_add
        tendsto_const_nhds
    refine tendsto_atTop_mono (fun n ↦ ?_) hlow
    dsimp only [k]
    rcases Bool.dichotomy (s n) with hs | hs <;> rw [hs]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [neg_abs_le t]
    · simp only [↓reduceIte]
      linarith [le_abs_self t]
  have hk_bc : ∀ᶠ n in atTop,
      exp (I * (k n : ℂ)) = exp (I * (t : ℂ)) ∨
      exp (I * (k n : ℂ)) = exp (-(I * (t : ℂ))) := by
    refine Eventually.of_forall fun n ↦ ?_
    dsimp only [k]
    rcases Bool.dichotomy (s n) with hs | hs <;> rw [hs]
    · left
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show I * ((2 * π * (n : ℝ) + t : ℝ) : ℂ) = (n : ℂ) * (2 * π * I) + I * (t : ℂ) by
        push_cast; ring]
      rw [exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
    · right
      simp only [↓reduceIte]
      rw [show I * ((2 * π * (n : ℝ) - t : ℝ) : ℂ) = (n : ℂ) * (2 * π * I) + -(I * (t : ℂ)) by
        push_cast; ring]
      rw [exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  have hk_eig' : ∀ᶠ n in atTop,
      (((k n) ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum := by
    filter_upwards [hk_eig] with n hn
    have hn' : ∃ b : Bool, P n b := hn
    have hs : s n = hn'.choose := by
      simp only [s, hn', ↓reduceDIte]
    dsimp only [k]
    rw [hs]
    exact hn'.choose_spec
  exact integral_potential_eq_zero_of_tendsto_eigenvalue hq hk_top hk_bc hk_eig'

end Papers.arxiv_1503_01869
