module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Prendiville,
"Four variants of the Fourier-analytic transference principle",
arXiv:1509.09200 (v1), https://arxiv.org/abs/1509.09200.
Original paper copyright (c) 2015 Sean Prendiville, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_1509_09200.WeierstrassUpper

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharpness Lower Bounds and Refutations for Positive-Part Polynomial Approximation

Bernstein-type degree lower bound and $\ell^1$ coefficient-norm lower bound via frequency-shifted
Fejér kernels for uniform polynomial approximation of `posPart` on $[-1, 1]$, refuting the
$\varepsilon^{-2/3}$ degree and height claims in Appendix D (`\label{Weier}`) of Sean Prendiville,
*Four variants of the Fourier-analytic transference principle* (`arXiv:1509.09200v1`), strictly
inside `namespace Papers.arxiv_1509_09200`.

## Main declarations

- `Papers.arxiv_1509_09200.one_div_le_natDegree_add_one_of_approx_posPart`: Bernstein-type
  degree lower bound $(64 \pi \varepsilon)^{-1} \le \deg P + 1$ for any polynomial $P$ uniformly
  approximating `posPart` within $\varepsilon > 0$ on $[-1, 1]$.
- `Papers.arxiv_1509_09200.not_exists_posPart_approx_two_thirds`: refutation of uniform
  approximation of `posPart` on $[-1, 1]$ with degree bounded by $C \varepsilon^{-2/3}$.
- `Papers.arxiv_1509_09200.not_exists_l1CoeffNorm_posPart_approx_two_thirds`: refutation of
  uniform approximation of `posPart` on $[-1, 1]$ with $\ell^1$ coefficient norm bounded by
  $\exp(C \varepsilon^{-2/3})$, even without restricting the polynomial degree.

## Source correspondence

- `BoundedApproximation.tex` (`arXiv:1509.09200v1`), Appendix D
  (`\label{Weier}`, lines 1199--1235): sharpness lower bound and refutations of the stated
  $\varepsilon^{-2/3}$ degree and height bounds.
-/

public section

namespace Papers.arxiv_1509_09200

open Polynomial

private lemma four_mul_sq_sub_one_ne_zero' (n : ℤ) : (4 * (n : ℝ) ^ 2 - 1 : ℝ) ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by nlinarith [sq_abs n] : (1 : ℤ) ≤ n ^ 2)
    linarith

private lemma integral_fourier_neg_mul_abs_sin' (n : ℤ) :
    ∫ t in (0 : ℝ)..1, @fourier 1 (-n) t * ((|Real.sin (Real.pi * t)| : ℝ) : ℂ) =
      (-2 : ℂ) / (Real.pi * (4 * (n : ℂ) ^ 2 - 1)) := by
  have hcongr : ∫ t in (0 : ℝ)..1, @fourier 1 (-n) t * ((|Real.sin (Real.pi * t)| : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..1, @fourier 1 (-n) t * (Real.sin (Real.pi * t) : ℂ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
        ⟨mul_nonneg Real.pi_pos.le ht.1, by nlinarith [ht.2, Real.pi_pos]⟩)]
  rw [hcongr]
  let F (t : ℝ) : ℂ :=
    @fourier 1 (-n) t * (Real.cos (Real.pi * t) + 2 * Complex.I * n * Real.sin (Real.pi * t)) /
      (Real.pi * (4 * (n : ℂ) ^ 2 - 1))
  have hdenom : (Real.pi * (4 * (n : ℂ) ^ 2 - 1) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by exact_mod_cast four_mul_sq_sub_one_ne_zero' n)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (@fourier 1 (-n) t * (Real.sin (Real.pi * t) : ℂ)) t := fun t _ ↦ by
    have hf := hasDerivAt_fourier_neg (1 : ℝ) n t
    simp only [Complex.ofReal_one, div_one] at hf
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have htrig := hlin.cos.ofReal_comp.add (hlin.sin.ofReal_comp.const_mul (2 * Complex.I * n))
    refine ((hf.mul htrig).div_const (Real.pi * (4 * (n : ℂ) ^ 2 - 1))).congr_deriv ?_
    rw [div_eq_iff hdenom]; simp only [Pi.add_apply, Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (@fourier 1 (-n) t) * (Real.pi : ℂ) * (Real.sin (Real.pi * t) : ℂ) *
      (-4 * (n : ℂ) ^ 2) * Complex.I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp only [F]
  have hf1 : @fourier 1 (-n) (1 : ℝ) = 1 := by rw [AddCircle.coe_period, fourier_eval_zero]
  have hf0 : @fourier 1 (-n) (0 : ℝ) = 1 := by rw [QuotientAddGroup.mk_zero, fourier_eval_zero]
  rw [hf1, hf0, mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero]; ring

private lemma integral_fourier_one (n : ℤ) :
    ∫ t in (0 : ℝ)..1, @fourier 1 n t = if n = 0 then 1 else 0 := by
  let instFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h1 := fourierCoeff_eq_intervalIntegral (T := 1) (fun _ ↦ (1 : ℂ)) (-n) 0
  have h2 := congr_fun (fourierCoeff_const (T := 1) (1 : ℂ)) (-n)
  simp only [neg_neg, div_one, one_smul, zero_add, smul_eq_mul, mul_one] at h1
  rw [← h1, h2]; simp [Pi.single_apply]

private noncomputable def fejerKernel (d : ℕ) (t : ℝ) : ℝ :=
  (1 / (d + 1 : ℝ)) * ‖∑ r ∈ Finset.range (d + 1), @fourier 1 r t‖ ^ 2

private lemma fejerKernel_nonneg (d : ℕ) (t : ℝ) : 0 ≤ fejerKernel d t := by
  dsimp only [fejerKernel]; positivity

private lemma fejerKernel_ofReal (d : ℕ) (t : ℝ) : (fejerKernel d t : ℂ) = (1 / (d + 1 : ℂ)) *
    ∑ r ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d + 1), @fourier 1 ((r : ℤ) - s) t := by
  dsimp only [fejerKernel]
  rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul_sum]
  push_cast; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]

private lemma integral_fejerKernel (d : ℕ) : ∫ t in (0 : ℝ)..1, fejerKernel d t = 1 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_one]; simp_rw [fejerKernel_ofReal]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hinner : ∀ r ∈ Finset.range (d + 1),
      (∫ t in (0 : ℝ)..1, ∑ s ∈ Finset.range (d + 1), @fourier 1 ((r : ℤ) - s) t) = 1 := by
    intro r hr
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp_rw [integral_fourier_one, show ∀ s : ℕ, ((r : ℤ) - s = 0) ↔ s = r by intro s; omega]
    simp [hr]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hd : (d + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  push_cast; exact one_div_mul_cancel hd

private noncomputable def shiftedFejer (d : ℕ) (t : ℝ) : ℝ :=
  2 * Real.cos (2 * Real.pi * (2 * d + 1) * t) * fejerKernel d t

private lemma shiftedFejer_continuous (d : ℕ) : Continuous (shiftedFejer d) := by
  unfold shiftedFejer fejerKernel; fun_prop

private lemma integral_abs_shiftedFejer_le (d : ℕ) : ∫ t in (0 : ℝ)..1, |shiftedFejer d t| ≤ 2 := by
  have hle (t : ℝ) : |shiftedFejer d t| ≤ 2 * fejerKernel d t := by
    dsimp only [shiftedFejer]
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (fejerKernel_nonneg d t)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right zero_le_two (Real.abs_cos_le_one _)) (fejerKernel_nonneg d t)
  have hint2 : IntervalIntegrable (fun t ↦ 2 * fejerKernel d t) MeasureTheory.volume 0 1 := by
    unfold fejerKernel; exact Continuous.intervalIntegrable (by fun_prop) 0 1
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((shiftedFejer_continuous d).abs.intervalIntegrable 0 1) hint2 fun t _ ↦ hle t).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_fejerKernel, mul_one]

private lemma two_cos_ofReal_eq_fourier_add (n : ℤ) (t : ℝ) :
    (2 * Real.cos (2 * Real.pi * n * t) : ℂ) = @fourier 1 n t + @fourier 1 (-n) t := by
  rw [fourier_neg, fourier_coe_apply]; simp only [Complex.ofReal_one, div_one]
  rw [show 2 * ↑Real.pi * Complex.I * ↑n * ↑t = ((2 * Real.pi * n * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.add_conj, Complex.exp_ofReal_mul_I_re]
  push_cast; rfl

private lemma shiftedFejer_ofReal (d : ℕ) (t : ℝ) : (shiftedFejer d t : ℂ) = (1 / (d + 1 : ℂ)) *
    ∑ r ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d + 1),
      (@fourier 1 ((2 * (d : ℤ) + 1) + r - s) t + @fourier 1 (-(2 * (d : ℤ) + 1) + r - s) t) := by
  dsimp only [shiftedFejer]; rw [Complex.ofReal_mul, fejerKernel_ofReal]
  have hcos : ((2 * Real.cos (2 * Real.pi * (2 * (d : ℝ) + 1) * t) : ℝ) : ℂ) =
      @fourier 1 (2 * (d : ℤ) + 1) t + @fourier 1 (-(2 * (d : ℤ) + 1)) t := by
    simpa using two_cos_ofReal_eq_fourier_add (2 * (d : ℤ) + 1) t
  rw [hcos, ← mul_assoc, mul_comm (_ + _), mul_assoc, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [add_mul, ← fourier_add, ← fourier_add,
    show (2 * (d : ℤ) + 1) + ((r : ℤ) - s) = (2 * (d : ℤ) + 1) + r - s by ring,
    show -(2 * (d : ℤ) + 1) + ((r : ℤ) - s) = -(2 * (d : ℤ) + 1) + r - s by ring]

private lemma integral_shiftedFejer_mul (d : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ t in (0 : ℝ)..1, (shiftedFejer d t : ℂ) * f t = (1 / (d + 1 : ℂ)) *
      ∑ r ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d + 1),
        ((∫ t in (0 : ℝ)..1, @fourier 1 ((2 * (d : ℤ) + 1) + r - s) t * f t) +
          ∫ t in (0 : ℝ)..1, @fourier 1 (-(2 * (d : ℤ) + 1) + r - s) t * f t) := by
  simp_rw [show ∀ t : ℝ, (shiftedFejer d t : ℂ) * f t =
      (1 / (d + 1 : ℂ)) * ∑ r ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d + 1),
        (@fourier 1 ((2 * (d : ℤ) + 1) + r - s) t * f t +
          @fourier 1 (-(2 * (d : ℤ) + 1) + r - s) t * f t) from fun t ↦ by
    rw [shiftedFejer_ofReal, mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ add_mul _ _ _]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum
    (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  exact Finset.sum_congr rfl fun s _ ↦ intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)

private lemma integral_fourier_mul_shiftedFejer_eq_zero (d : ℕ) {k : ℤ} (hk : k.natAbs ≤ d) :
    ∫ t in (0 : ℝ)..1, @fourier 1 k t * (shiftedFejer d t : ℂ) = 0 := by
  have hk_sign := Int.natAbs_eq k
  simp_rw [mul_comm (@fourier 1 k _)]
  rw [integral_shiftedFejer_mul d (by fun_prop)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦ ?_)
  rw [Finset.mem_range] at hr hs; simp_rw [← fourier_add]
  have hne1 : (2 * (d : ℤ) + 1) + r - s + k ≠ 0 := by omega
  have hne2 : -(2 * (d : ℤ) + 1) + r - s + k ≠ 0 := by omega
  rw [integral_fourier_one, integral_fourier_one]; simp only [hne1, hne2, ↓reduceIte, add_zero]

private lemma sin_sq_ofReal_eq_fourier (t : ℝ) : ((Real.sin (Real.pi * t)) ^ 2 : ℂ) =
    (1 / 2 : ℂ) - (1 / 4 : ℂ) * @fourier 1 1 t - (1 / 4 : ℂ) * @fourier 1 (-1) t := by
  have h1 : @fourier 1 1 t + @fourier 1 (-1) t = (2 * Real.cos (2 * Real.pi * t) : ℂ) := by
    simpa using (two_cos_ofReal_eq_fourier_add 1 t).symm
  have h2 : Real.cos (2 * Real.pi * t) = 1 - 2 * (Real.sin (Real.pi * t)) ^ 2 := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  rw [show (1 / 2 : ℂ) - (1 / 4 : ℂ) * @fourier 1 1 t - (1 / 4 : ℂ) * @fourier 1 (-1) t =
    (1 / 2 : ℂ) - (1 / 4 : ℂ) * (@fourier 1 1 t + @fourier 1 (-1) t) by ring, h1, h2]
  push_cast; ring

private lemma integral_sin_even_pow_mul_fourier_shiftedFejer_eq_zero (d : ℕ) :
    ∀ (m : ℕ) {k : ℤ}, k.natAbs + m ≤ d → ∫ t in (0 : ℝ)..1,
      ((Real.sin (Real.pi * t)) ^ (2 * m) : ℂ) * @fourier 1 k t * (shiftedFejer d t : ℂ) = 0
  | 0, k, hk => by
    simp only [mul_zero, pow_zero, one_mul]
    exact integral_fourier_mul_shiftedFejer_eq_zero d (by omega)
  | m + 1, k, hk => by
    have hk_sign := Int.natAbs_eq k
    have hk1_sign := Int.natAbs_eq (k + 1)
    have hk2_sign := Int.natAbs_eq (k - 1)
    let term (j : ℤ) (t : ℝ) : ℂ :=
      ((Real.sin (Real.pi * t)) ^ (2 * m) : ℂ) * @fourier 1 j t * (shiftedFejer d t : ℂ)
    have hcont (j : ℤ) : IntervalIntegrable (term j) MeasureTheory.volume 0 1 := by
      have hsf : Continuous (fun t : ℝ ↦ (shiftedFejer d t : ℂ)) :=
        Complex.continuous_ofReal.comp (shiftedFejer_continuous d)
      dsimp only [term]; exact Continuous.intervalIntegrable (by fun_prop) 0 1
    simp_rw [show ∀ t : ℝ, ((Real.sin (Real.pi * t)) ^ (2 * (m + 1)) : ℂ) * @fourier 1 k t *
        (shiftedFejer d t : ℂ) = (1 / 2 : ℂ) * term k t - (1 / 4 : ℂ) * term (k + 1) t -
          (1 / 4 : ℂ) * term (k - 1) t from fun t ↦ by
      have hf2 : @fourier 1 (k - 1) t = @fourier 1 k t * @fourier 1 (-1) t := by
        rw [sub_eq_add_neg, fourier_add]
      dsimp only [term]
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, sin_sq_ofReal_eq_fourier, fourier_add,
        hf2]; ring]
    rw [intervalIntegral.integral_sub (((hcont k).const_mul _).sub ((hcont (k + 1)).const_mul _))
        ((hcont (k - 1)).const_mul _),
      intervalIntegral.integral_sub ((hcont k).const_mul _) ((hcont (k + 1)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    dsimp only [term]
    rw [integral_sin_even_pow_mul_fourier_shiftedFejer_eq_zero d m (by omega),
      integral_sin_even_pow_mul_fourier_shiftedFejer_eq_zero d m (by omega),
      integral_sin_even_pow_mul_fourier_shiftedFejer_eq_zero d m (by omega)]; simp

private lemma integral_sin_even_pow_mul_shiftedFejer_eq_zero {d m : ℕ} (hm : m ≤ d) :
    ∫ t in (0 : ℝ)..1, (Real.sin (Real.pi * t)) ^ (2 * m) * shiftedFejer d t = 0 := by
  apply Complex.ofReal_injective; rw [← intervalIntegral.integral_ofReal, Complex.ofReal_zero]
  simpa [fourier_zero] using
    integral_sin_even_pow_mul_fourier_shiftedFejer_eq_zero d m (k := 0) (by simpa using hm)

private lemma integral_even_poly_sin_mul_shiftedFejer_eq_zero {d : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ 2 * d + 1) : ∫ t in (0 : ℝ)..1,
      (P.eval (Real.sin (Real.pi * t)) + P.eval (-Real.sin (Real.pi * t))) *
        shiftedFejer d t = 0 := by
  simp_rw [show ∀ t : ℝ, (P.eval (Real.sin (Real.pi * t)) + P.eval (-Real.sin (Real.pi * t))) *
      shiftedFejer d t = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j *
        (((Real.sin (Real.pi * t)) ^ j + (-Real.sin (Real.pi * t)) ^ j) * shiftedFejer d t)
    from fun t ↦ by
      rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hsf := shiftedFejer_continuous d
  rw [intervalIntegral.integral_finsetSum
    (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; rw [intervalIntegral.integral_const_mul]
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · simp_rw [show ∀ t : ℝ, ((Real.sin (Real.pi * t)) ^ (2 * m) +
        (-Real.sin (Real.pi * t)) ^ (2 * m)) * shiftedFejer d t =
      2 * ((Real.sin (Real.pi * t)) ^ (2 * m) * shiftedFejer d t) from fun t ↦ by
      rw [(even_two_mul m).neg_pow]; ring]
    rw [intervalIntegral.integral_const_mul,
      integral_sin_even_pow_mul_shiftedFejer_eq_zero (by omega), mul_zero, mul_zero]
  · simp_rw [show ∀ t : ℝ, ((Real.sin (Real.pi * t)) ^ (2 * m + 1) +
        (-Real.sin (Real.pi * t)) ^ (2 * m + 1)) * shiftedFejer d t = 0 from fun t ↦ by
      rw [(odd_two_mul_add_one m).neg_pow]; ring, intervalIntegral.integral_zero, mul_zero]

private lemma le_neg_integral_abs_sin_mul_shiftedFejer (d : ℕ) :
    1 / (16 * Real.pi * (d + 1)) ≤
      -∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| * shiftedFejer d t := by
  let coeff (m : ℤ) : ℝ := 2 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))
  have heq : -∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| * shiftedFejer d t =
      (1 / (d + 1 : ℝ)) * ∑ r ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d + 1),
        (coeff (2 * (d : ℤ) + 1 + r - s) + coeff (-(2 * (d : ℤ) + 1) + r - s)) := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_neg, ← intervalIntegral.integral_ofReal]
    simp_rw [Complex.ofReal_mul, mul_comm ((|Real.sin (Real.pi * _)| : ℝ) : ℂ)]
    rw [integral_shiftedFejer_mul d (by fun_prop)]
    dsimp only [coeff]; push_cast; rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hi1 := integral_fourier_neg_mul_abs_sin' (-((2 * (d : ℤ) + 1) + r - s))
    have hi2 := integral_fourier_neg_mul_abs_sin' (-(-(2 * (d : ℤ) + 1) + r - s))
    simp only [neg_neg] at hi1 hi2; rw [hi1, hi2]; push_cast; ring
  rw [heq]
  have hbound (m : ℤ) (hm1 : 1 ≤ m.natAbs) (hm2 : m.natAbs ≤ 3 * d + 1) :
      1 / (32 * Real.pi * (d + 1 : ℝ) ^ 2) ≤ coeff m := by
    dsimp only [coeff]
    have hm_sq1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ m.natAbs := by exact_mod_cast hm1
      exact_mod_cast (by rw [← Int.natAbs_sq]; nlinarith : (1 : ℤ) ≤ m ^ 2)
    have hm_sq2 : (m : ℝ) ^ 2 ≤ (3 * (d : ℝ) + 1) ^ 2 := by
      have hcast : (m.natAbs : ℤ) ≤ 3 * (d : ℤ) + 1 := by exact_mod_cast hm2
      exact_mod_cast (by rw [← Int.natAbs_sq]; nlinarith : m ^ 2 ≤ (3 * (d : ℤ) + 1) ^ 2)
    have hden_pos : 0 < Real.pi * (4 * (m : ℝ) ^ 2 - 1) := mul_pos Real.pi_pos (by linarith)
    have hpoly : 4 * (m : ℝ) ^ 2 - 1 ≤ 64 * (d + 1 : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    rw [show (1 : ℝ) / (32 * Real.pi * (d + 1 : ℝ) ^ 2) =
      2 / (64 * Real.pi * (d + 1 : ℝ) ^ 2) by field_simp [Real.pi_ne_zero]; ring]
    exact div_le_div_of_nonneg_left zero_le_two hden_pos (by nlinarith [Real.pi_pos])
  have hterm : ∀ r ∈ Finset.range (d + 1), ∀ s ∈ Finset.range (d + 1),
      1 / (16 * Real.pi * (d + 1 : ℝ) ^ 2) ≤
        coeff (2 * (d : ℤ) + 1 + r - s) + coeff (-(2 * (d : ℤ) + 1) + r - s) := by
    intro r hr s hs; rw [Finset.mem_range] at hr hs
    have h1_sign := Int.natAbs_eq (2 * (d : ℤ) + 1 + r - s)
    have h2_sign := Int.natAbs_eq (-(2 * (d : ℤ) + 1) + r - s)
    rw [show (1 : ℝ) / (16 * Real.pi * (d + 1 : ℝ) ^ 2) =
      1 / (32 * Real.pi * (d + 1 : ℝ) ^ 2) + 1 / (32 * Real.pi * (d + 1 : ℝ) ^ 2) by
      field_simp [Real.pi_ne_zero]; ring]
    exact add_le_add (hbound _ (by omega) (by omega)) (hbound _ (by omega) (by omega))
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum
    fun s hs ↦ hterm r hr s hs) (by positivity : (0 : ℝ) ≤ 1 / (d + 1))).trans_eq' ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
  field_simp [Real.pi_ne_zero]

private lemma abs_integral_mul_shiftedFejer_le (d : ℕ) {K : ℝ} (hK : 0 ≤ K)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ t : ℝ, |g t| ≤ K) :
    |∫ t in (0 : ℝ)..1, g t * shiftedFejer d t| ≤ 2 * K := by
  have hsf := shiftedFejer_continuous d
  have hpt (t : ℝ) : |g t * shiftedFejer d t| ≤ K * |shiftedFejer d t| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one ((hg.mul hsf).abs.intervalIntegrable 0 1)
      ((hsf.abs.const_mul K).intervalIntegrable 0 1) fun t _ ↦ hpt t).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_abs_shiftedFejer_le d) hK).trans_eq (by ring)

private lemma integral_approx_err_mul_shiftedFejer_le (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {P : Polynomial ℝ} (hP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x - posPart x| ≤ ε)
    {y : ℝ → ℝ} (hy_cont : Continuous y) (hy_mem : ∀ t : ℝ, |y t| ≤ 1) :
    ∫ t in (0 : ℝ)..1, (P.eval (y t) + P.eval (-y t) - |y t|) * shiftedFejer d t ≤ 4 * ε := by
  have hg : Continuous (fun t ↦ P.eval (y t) + P.eval (-y t) - |y t|) :=
    ((P.continuous.comp hy_cont).add (P.continuous.comp hy_cont.neg)).sub hy_cont.abs
  have hb (t : ℝ) : |P.eval (y t) + P.eval (-y t) - (|y t|)| ≤ 2 * ε := by
    rw [show P.eval (y t) + P.eval (-y t) - |y t| =
      (P.eval (y t) - posPart (y t)) + (P.eval (-y t) - posPart (-y t)) by
      rw [← posPart_add_posPart_neg (y t)]; ring]
    have hx : y t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hy_mem t)
    have hnx : -y t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith [(abs_add_le _ _).trans (add_le_add (hP _ hx) (hP _ hnx))]
  exact (le_abs_self _).trans ((abs_integral_mul_shiftedFejer_le d (by positivity) hg hb).trans_eq
    (by ring))

/-- Any real polynomial $P$ satisfying $|P(x) - x_+| \le \varepsilon$ on $[-1, 1]$ for
$\varepsilon > 0$ has degree satisfying $(64 \pi \varepsilon)^{-1} \le \deg P + 1$. -/
theorem one_div_le_natDegree_add_one_of_approx_posPart {ε : ℝ} (hε : 0 < ε) {P : Polynomial ℝ}
    (hP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x - posPart x| ≤ ε) :
    1 / (64 * Real.pi * ε) ≤ (P.natDegree : ℝ) + 1 := by
  let d := P.natDegree
  have horth : ∫ t in (0 : ℝ)..1, (P.eval (Real.sin (Real.pi * t)) +
      P.eval (-Real.sin (Real.pi * t))) * shiftedFejer d t = 0 :=
    integral_even_poly_sin_mul_shiftedFejer_eq_zero (by omega)
  have heq : -∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| * shiftedFejer d t =
      ∫ t in (0 : ℝ)..1, (P.eval (Real.sin (Real.pi * t)) + P.eval (-Real.sin (Real.pi * t)) -
        |Real.sin (Real.pi * t)|) * shiftedFejer d t := by
    have hsf := shiftedFejer_continuous d
    have h1 : IntervalIntegrable (fun t ↦ (P.eval (Real.sin (Real.pi * t)) +
        P.eval (-Real.sin (Real.pi * t))) * shiftedFejer d t) MeasureTheory.volume 0 1 :=
      (((P.continuous.comp (by fun_prop)).add (P.continuous.comp (by fun_prop))).mul
        hsf).intervalIntegrable 0 1
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub h1 (Continuous.intervalIntegrable (by fun_prop) 0 1),
      horth, zero_sub]
  have hcomb : 1 / (16 * Real.pi * (d + 1 : ℝ)) ≤ 4 * ε :=
    (le_neg_integral_abs_sin_mul_shiftedFejer d).trans <| heq.trans_le <|
      integral_approx_err_mul_shiftedFejer_le d hε.le hP (by fun_prop) fun _ ↦ Real.abs_sin_le_one _
  rw [div_le_iff₀ (by positivity)] at hcomb
  rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) Real.pi_pos) hε)]
  dsimp only [d] at hcomb; nlinarith

private lemma rpow_inv_cube_neg_two_thirds {u : ℝ} (hu : 1 < u) :
    (u ^ 3)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 ∧ ((u ^ 3)⁻¹) ^ (-(2 / 3 : ℝ)) = u ^ 2 := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  refine ⟨⟨by positivity, inv_lt_one_of_one_lt₀ (by nlinarith [sq_nonneg (u - 1)])⟩, ?_⟩
  rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
    ← Real.rpow_natCast u 3, ← Real.rpow_mul hu0.le]; norm_num

/-- No constant $C > 0$ allows uniform polynomial approximation of `posPart` on $[-1, 1]$ within
$\varepsilon \in (0, 1)$ by polynomials of degree at most $C \varepsilon^{-2/3}$ and height at most
$\exp(C \varepsilon^{-2/3})$. -/
theorem not_exists_posPart_approx_two_thirds :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ P : Polynomial ℝ,
      (P.natDegree : ℝ) ≤ C * ε ^ (-(2 / 3 : ℝ)) ∧
      polyHeight P ≤ Real.exp (C * ε ^ (-(2 / 3 : ℝ))) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x - posPart x| ≤ ε := by
  rintro ⟨C, _, hall⟩
  let u : ℝ := max 2 (64 * Real.pi * (C + 1) + 1)
  have hu : 1 < u := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hu_gt : 64 * Real.pi * (C + 1) < u := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  obtain ⟨hε_mem, hrpow⟩ := rpow_inv_cube_neg_two_thirds hu
  obtain ⟨P, hdeg, _, hP⟩ := hall (u ^ 3)⁻¹ hε_mem
  have hlb := one_div_le_natDegree_add_one_of_approx_posPart hε_mem.1 hP
  rw [hrpow] at hdeg
  rw [show 1 / (64 * Real.pi * (u ^ 3)⁻¹) = u ^ 3 / (64 * Real.pi) by
    field_simp [Real.pi_ne_zero], div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)] at hlb
  nlinarith [Real.pi_pos, sq_nonneg (u - 1)]

private noncomputable def truncPoly (N : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ P.support with i ≤ N, monomial i (P.coeff i)

private lemma truncPoly_natDegree_le (N : ℕ) (P : Polynomial ℝ) :
    (truncPoly N P).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi ↦
    (natDegree_monomial_le _).trans (Finset.mem_filter.mp hi).2

private lemma abs_eval_sub_truncPoly_le (N : ℕ) (P : Polynomial ℝ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |P.eval x - (truncPoly N P).eval x| ≤ (1 / 2 : ℝ) ^ (N + 1) * l1CoeffNorm P := by
  classical
  have hdiff : P - truncPoly N P = ∑ i ∈ P.support with ¬ i ≤ N, monomial i (P.coeff i) := by
    nth_rw 1 [P.as_sum_support]; dsimp only [truncPoly]
    rw [← Finset.sum_filter_add_sum_filter_not P.support (· ≤ N), add_sub_cancel_left]
  rw [← eval_sub, hdiff, ← coe_evalRingHom, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ i ∈ P.support with ¬ i ≤ N, |(evalRingHom x) (monomial i (P.coeff i))|)
      ≤ ∑ i ∈ P.support with ¬ i ≤ N, (1 / 2 : ℝ) ^ (N + 1) * |P.coeff i| :=
      Finset.sum_le_sum fun i hi ↦ by
        have hiN : N + 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2)
        rw [coe_evalRingHom, eval_monomial, abs_mul, abs_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg x) hx i).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hiN)) (abs_nonneg _)
    _ ≤ ∑ i ∈ P.support, (1 / 2 : ℝ) ^ (N + 1) * |P.coeff i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = (1 / 2 : ℝ) ^ (N + 1) * l1CoeffNorm P := by rw [← Finset.mul_sum, l1CoeffNorm_def]

private lemma one_div_le_add_l1CoeffNorm_of_approx_posPart (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {P : Polynomial ℝ} (hP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x - posPart x| ≤ ε) :
    1 / (32 * Real.pi * (d + 1)) ≤ 4 * ε + (1 / 2 : ℝ) ^ (2 * d) * l1CoeffNorm P := by
  let T := truncPoly (2 * d + 1) P
  let Q : Polynomial ℝ := T.comp (Polynomial.C (1 / 2 : ℝ) * X)
  have hQdeg : Q.natDegree ≤ 2 * d + 1 := natDegree_comp_le.trans <| by
    have hlin : (Polynomial.C (1 / 2 : ℝ) * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    nlinarith [truncPoly_natDegree_le (2 * d + 1) P]
  have horthQ := integral_even_poly_sin_mul_shiftedFejer_eq_zero hQdeg
  let xFun (t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sin (Real.pi * t)
  have hx_half (t : ℝ) : |xFun t| ≤ 1 / 2 := by
    dsimp only [xFun]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [Real.abs_sin_le_one (Real.pi * t)]
  simp_rw [show ∀ t : ℝ, Q.eval (Real.sin (Real.pi * t)) + Q.eval (-Real.sin (Real.pi * t)) =
      T.eval (xFun t) + T.eval (-xFun t) from fun t ↦ by
    dsimp only [Q, xFun]; simp only [eval_comp, eval_mul, eval_C, eval_X]
    congr 1; congr 1; ring] at horthQ
  let gRem (t : ℝ) : ℝ := (P.eval (xFun t) - T.eval (xFun t)) +
    (P.eval (-xFun t) - T.eval (-xFun t))
  let gErr (t : ℝ) : ℝ := P.eval (xFun t) + P.eval (-xFun t) - |xFun t|
  have hx_cont : Continuous xFun := by dsimp only [xFun]; fun_prop
  have hsf := shiftedFejer_continuous d
  have hgRem_cont : Continuous gRem := ((P.continuous.comp hx_cont).sub
    (T.continuous.comp hx_cont)).add ((P.continuous.comp hx_cont.neg).sub
      (T.continuous.comp hx_cont.neg))
  have hgErr_cont : Continuous gErr :=
    ((P.continuous.comp hx_cont).add (P.continuous.comp hx_cont.neg)).sub hx_cont.abs
  have hq_int : IntervalIntegrable
      (fun t ↦ (T.eval (xFun t) + T.eval (-xFun t)) * shiftedFejer d t) MeasureTheory.volume 0 1 :=
    (((T.continuous.comp hx_cont).add (T.continuous.comp hx_cont.neg)).mul
      hsf).intervalIntegrable 0 1
  have he_int : IntervalIntegrable (fun t ↦ gErr t * shiftedFejer d t) MeasureTheory.volume 0 1 :=
    (hgErr_cont.mul hsf).intervalIntegrable 0 1
  have hr_int : IntervalIntegrable (fun t ↦ gRem t * shiftedFejer d t) MeasureTheory.volume 0 1 :=
    (hgRem_cont.mul hsf).intervalIntegrable 0 1
  have hdecomp : -(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| * shiftedFejer d t =
      (∫ t in (0 : ℝ)..1, gErr t * shiftedFejer d t) -
        ∫ t in (0 : ℝ)..1, gRem t * shiftedFejer d t := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [show ∀ t : ℝ, -(1 / 2 : ℝ) * (|Real.sin (Real.pi * t)| * shiftedFejer d t) =
        gErr t * shiftedFejer d t - gRem t * shiftedFejer d t -
          (T.eval (xFun t) + T.eval (-xFun t)) * shiftedFejer d t from fun t ↦ by
      dsimp only [gErr, gRem, xFun]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring]
    rw [intervalIntegral.integral_sub (he_int.sub hr_int) hq_int, horthQ, sub_zero,
      intervalIntegral.integral_sub he_int hr_int]
  have herr_ub := integral_approx_err_mul_shiftedFejer_le d hε hP hx_cont
    fun t ↦ (hx_half t).trans (by norm_num)
  have hrem_ub : -∫ t in (0 : ℝ)..1, gRem t * shiftedFejer d t ≤
      (1 / 2 : ℝ) ^ (2 * d) * l1CoeffNorm P := by
    have hb (t : ℝ) : |gRem t| ≤ (1 / 2 : ℝ) ^ (2 * d + 1) * l1CoeffNorm P :=
      (abs_add_le _ _).trans <| (add_le_add (abs_eval_sub_truncPoly_le (2 * d + 1) P (hx_half t))
        (abs_eval_sub_truncPoly_le (2 * d + 1) P (by rw [abs_neg]; exact hx_half t))).trans_eq
        (by rw [pow_succ (1 / 2 : ℝ) (2 * d + 1)]; ring)
    exact (neg_le_abs _).trans <|
      (abs_integral_mul_shiftedFejer_le d (mul_nonneg (by positivity) (l1CoeffNorm_nonneg P))
        hgRem_cont hb).trans_eq (by rw [pow_succ (1 / 2 : ℝ) (2 * d)]; ring)
  have h := mul_le_mul_of_nonneg_left (le_neg_integral_abs_sin_mul_shiftedFejer d)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  have hsimp : (1 / 2 : ℝ) * (1 / (16 * Real.pi * (d + 1))) = 1 / (32 * Real.pi * (d + 1)) := by
    field_simp [Real.pi_ne_zero]; ring
  linarith

/-- No constant $C > 0$ allows uniform polynomial approximation of `posPart` on $[-1, 1]$ within
$\varepsilon \in (0, 1)$ by polynomials of $\ell^1$ coefficient norm at most
$\exp(C \varepsilon^{-2/3})$, even without any restriction on polynomial degree. -/
theorem not_exists_l1CoeffNorm_posPart_approx_two_thirds :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ P : Polynomial ℝ,
      l1CoeffNorm P ≤ Real.exp (C * ε ^ (-(2 / 3 : ℝ))) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x - posPart x| ≤ ε := by
  rintro ⟨B, _, hall⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k : ℕ := max 30 ⌈2048 * (B + 10 * Real.log 2 + 1) / Real.log 2⌉₊
  have hk_real : (30 : ℝ) ≤ k := by exact_mod_cast le_max_left 30 _
  have hk_bound : 2048 * (B + 10 * Real.log 2 + 1) / Real.log 2 ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 30 _)
  obtain ⟨hε_mem, hrpow⟩ := rpow_inv_cube_neg_two_thirds (by linarith : (1 : ℝ) < k)
  let ε : ℝ := ((k : ℝ) ^ 3)⁻¹
  obtain ⟨P, hl1, hP⟩ := hall ε hε_mem; rw [hrpow] at hl1
  let d : ℕ := ⌊(k : ℝ) ^ 3 / (512 * Real.pi)⌋₊
  have hd_gt : (k : ℝ) ^ 3 / 2048 < (d : ℝ) + 1 := (div_lt_div_of_pos_left (by positivity)
    (by positivity) (by linarith [Real.pi_lt_four])).trans (Nat.lt_floor_add_one _)
  have hd12 : 12 ≤ d := by
    have hk3 : (27000 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
    have hnat : 12 < d + 1 := by exact_mod_cast (by linarith : (12 : ℝ) < (d : ℝ) + 1)
    omega
  have hd_le : (d : ℝ) + 1 ≤ (k : ℝ) ^ 3 / (256 * Real.pi) := by
    have hfl : (d : ℝ) ≤ (k : ℝ) ^ 3 / (512 * Real.pi) := Nat.floor_le (by positivity)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have htwo : 2 * ((k : ℝ) ^ 3 / (512 * Real.pi)) = (k : ℝ) ^ 3 / (256 * Real.pi) := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hmain := one_div_le_add_l1CoeffNorm_of_approx_posPart d hε_mem.1.le hP
  have h8ε : 8 * ε ≤ 1 / (32 * Real.pi * (d + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hd_le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) Real.pi_pos.le)
    rw [show 32 * Real.pi * ((k : ℝ) ^ 3 / (256 * Real.pi)) = (k : ℝ) ^ 3 / 8 by
      field_simp [Real.pi_ne_zero]; ring] at hmul
    have hk3_ne : (k : ℝ) ^ 3 ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq (by dsimp only [ε]; field_simp)
  have hpow2 : (2 : ℝ) ^ (d - 9) ≤ l1CoeffNorm P := by
    have hd1_le_2d : (d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by
      exact_mod_cast Nat.succ_le_of_lt d.lt_two_pow_self
    have h4ε_ge : (1 / 512 : ℝ) * (1 / 2 : ℝ) ^ d ≤ 4 * ε := by
      rw [show 4 * ε = 4 / (k : ℝ) ^ 3 by dsimp only [ε]; ring, le_div_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left (by linarith : (k : ℝ) ^ 3 ≤ 2048 * (2 : ℝ) ^ d)
        (by positivity)).trans_eq ?_
      rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ d), mul_assoc, ← mul_pow,
        mul_one_div_cancel two_ne_zero, one_pow, mul_one]; norm_num
    have hcomb : (1 / 512 : ℝ) * (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ (2 * d) * l1CoeffNorm P := by
      linarith
    rw [show (1 / 2 : ℝ) ^ (2 * d) = (1 / 512 : ℝ) * (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (d - 9) by
      rw [show 2 * d = d + 9 + (d - 9) by omega, pow_add, pow_add]; norm_num; ring,
      mul_assoc] at hcomb
    have hhalf := (le_mul_iff_one_le_right (by positivity)).mp hcomb
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 9))
    rwa [mul_one, ← mul_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, one_mul] at hmul
  have hexp_pow : (2 : ℝ) ^ (d - 9) = Real.exp (((d - 9 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
  have hlt_exp : B * (k : ℝ) ^ 2 < ((d - 9 : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have hk_mul : 2048 * (B + 10 * Real.log 2 + 1) ≤ (k : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2).mp hk_bound
    have hk2 : 1 ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk3_log : 2048 * (B + 10 * Real.log 2 + 1) * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * Real.log 2 :=
      (mul_le_mul_of_nonneg_right hk_mul (by positivity)).trans_eq (by ring)
    nlinarith [mul_lt_mul_of_pos_right (by linarith : (k : ℝ) ^ 3 < 2048 * ((d : ℝ) + 1)) hlog2]
  linarith [hpow2.trans hl1, hexp_pow, Real.exp_lt_exp.mpr hlt_exp]

end Papers.arxiv_1509_09200
