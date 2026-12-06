module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_1508_01731.OrderWeights

import Mathlib.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Closed-Form Additive Stieltjes Integrals of Four-Parameter Beta Laws

This module proves the algebraic discriminant factorizations, Euler's integral representation for
Gauss's hypergeometric function in `(c, a; b; z)` parameter order, the hypergeometric representation
and reduction at equal first and lower parameters, and the four closed-form negative-power
(`(1 - z * x) ^ (-d)`) expectations against `fourParamBetaMeasure` on `[a, b]`
(all declarations live in `namespace Papers.arxiv_1508_01731`).

## Main declarations

* `one_sub_mul_pos_of_Icc_subset`, `quad_discriminant_eq_mul_sub`,
  `two_sub_add_two_sqrt_eq_sq`: endpoint positivity on `[-c, c]` for `|z| < 1 / c`
  and quadratic discriminant factorizations.
* `ordinaryHypergeometric_euler_integral`, `ordinaryHypergeometric_euler_integral_Ioo`: Euler's
  integral representation of `ordinaryHypergeometric c a b z` on `0..1` and `Set.Ioo 0 1` for
  `0 < a < b` and `|z| < 1`.
* `ordinaryHypergeometric_self_left_eq_rpow`: evaluation
  `ordinaryHypergeometric r s r w = (1 - w) ^ (-s)` for `0 < r` and `|w| < 1`.
* `integral_rpow_neg_sub_fourParamBetaMeasure_eq_ordinaryHypergeometric`,
  `integral_rpow_neg_sub_fourParamBetaMeasure_sum`: Gauss hypergeometric
  representation and closed-form evaluation of the integral of `(1 - z * x) ^ (-r)` under
  `fourParamBetaMeasure s (r - s) a b`.
* `integral_rpow_neg_sub_fourParamBetaMeasure_add_half`: closed-form integral of
  `(1 - z * x) ^ (-r)` under `fourParamBetaMeasure (r + 1 / 2) (r + 1 / 2) a b`.
* `integral_rpow_neg_sub_fourParamBetaMeasure_sub_half`: closed-form integral of
  `(1 - z * x) ^ (-m)` under `fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b` for `1 / 2 < m`.
* `integral_rpow_neg_sub_fourParamBetaMeasure_add_half_sub_half`: closed-form
  integral of `(1 - z * x) ^ (-m)` under `fourParamBetaMeasure (m + 1 / 2) (m - 1 / 2) a b` for
  `1 / 2 < m`.

## Source correspondence

Rasool Roozegar, *Certain Family of Some Beta Distributions Arising from Distribution of Randomly
Weighted Average*, `arXiv:1508.01731v1` (`main.tex`):
* Section 1, lines 93–95, equation `(1.4)`:
  `ordinaryHypergeometric_euler_integral` and `ordinaryHypergeometric_euler_integral_Ioo`.
* Section 3, lines 199–201 (Theorem 3.2 proof):
  `integral_rpow_neg_sub_fourParamBetaMeasure_eq_ordinaryHypergeometric`,
  `ordinaryHypergeometric_self_left_eq_rpow`, and
  `integral_rpow_neg_sub_fourParamBetaMeasure_sum`.
* Section 3, lines 164–176 (Theorem 3.1 proof): `one_sub_mul_pos_of_Icc_subset`,
  `quad_discriminant_eq_mul_sub`, `two_sub_add_two_sqrt_eq_sq`, and
  `integral_rpow_neg_sub_fourParamBetaMeasure_add_half`.
* Section 4, lines 227–236 (Examples 4.1 and 4.2):
  `integral_rpow_neg_sub_fourParamBetaMeasure_sub_half` and
  `integral_rpow_neg_sub_fourParamBetaMeasure_add_half_sub_half`.

## Formalization notes

* In Example 4.2 (`arXiv:1508.01731v1`, Section 4, p. 6), the displayed additive Stieltjes
  transform writes the leading factor as `2 / √(1 - z a b + √(1 - z (a + b) + a b z ^ 2))`. The
  exact prefactor for `fourParamBetaMeasure (m + 1 / 2) (m - 1 / 2) a b` is
  `2 / (1 - b z + √(1 - z (a + b) + a b z ^ 2))` (for instance at `z = 0`, where the expectation of
  `1` equals `1`), formalized in `integral_rpow_neg_sub_fourParamBetaMeasure_add_half_sub_half`.
-/

public section

namespace Papers.arxiv_1508_01731

open MeasureTheory ProbabilityTheory Set

/-! ### Domain and quadratic discriminant helpers -/

/-- If `[a, b]` is nonempty (`a ≤ b`) and contained in `[-c, c]` with `0 < c`, then any `z` with
`|z| < 1 / c` satisfies `0 < 1 - a * z` and `0 < 1 - b * z`. -/
theorem one_sub_mul_pos_of_Icc_subset {a b c z : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hsub : Set.Icc a b ⊆ Set.Icc (-c) c) (hz : |z| < 1 / c) :
    0 < 1 - a * z ∧ 0 < 1 - b * z := by
  have hzc : c * |z| < 1 := by linarith [(lt_div_iff₀ hc).mp hz]
  have hbound : ∀ {x : ℝ}, x ∈ Set.Icc (-c) c → 0 < 1 - x * z := fun {x} hx ↦ by
    have hxz : x * z ≤ c * |z| :=
      (le_abs_self (x * z)).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.mpr hx) (abs_nonneg z))
    linarith
  exact ⟨hbound (hsub ⟨le_rfl, hab⟩), hbound (hsub ⟨hab, le_rfl⟩)⟩

/-- Factorization `1 - (a + b) * z + a * b * z ^ 2 = (1 - a * z) * (1 - b * z)`. -/
theorem quad_discriminant_eq_mul_sub (a b z : ℝ) :
    1 - (a + b) * z + a * b * z ^ 2 = (1 - a * z) * (1 - b * z) := by
  ring

/-- When `0 ≤ 1 - a * z` and `0 ≤ 1 - b * z`, the expression
`2 - (a + b) * z + 2 * √(1 - (a + b) * z + a * b * z ^ 2)` equals
`(√(1 - a * z) + √(1 - b * z)) ^ 2`. -/
theorem two_sub_add_two_sqrt_eq_sq {a b z : ℝ} (haz : 0 ≤ 1 - a * z) (hbz : 0 ≤ 1 - b * z) :
    2 - (a + b) * z + 2 * √(1 - (a + b) * z + a * b * z ^ 2) =
      (√(1 - a * z) + √(1 - b * z)) ^ 2 := by
  rw [quad_discriminant_eq_mul_sub, Real.sqrt_mul haz, add_sq, Real.sq_sqrt haz, Real.sq_sqrt hbz]
  ring

/-! ### Gauss hypergeometric reduction -/

section HypergeometricHelpers

open Filter Polynomial
open scoped Interval Nat

private lemma ascPochhammer_eval_ne_zero {c : ℝ} {n : ℕ} (hc : ∀ k < n, c + k ≠ 0) :
    (ascPochhammer ℝ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma neg_one_pow_mul_ringChoose_neg (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n) ((1 - y) ^ (-b)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma hasSum_ordinaryHypergeometric_real (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * x ^ n)
      (ordinaryHypergeometric a b c x) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c
  have hmem : x ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
      exact ENNReal.ofReal_lt_one.mpr hx)
  simpa only [ordinaryHypergeometric, ordinaryHypergeometricSeries_apply_eq', smul_eq_mul] using
    (ordinaryHypergeometricSeries ℝ a b c).hasSum hmem

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (b : ℝ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℝ n).eval b / (n ! : ℝ) * x ^ n‖) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ b 1 1
  have hmem : |x| ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ b 1 1).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_abs]
      exact ENNReal.ofReal_lt_one.mpr hx)
  refine ((ordinaryHypergeometricSeries ℝ b 1 1).summable_norm_apply hmem).congr fun n ↦ ?_
  have hn_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  simp only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
    Real.norm_eq_abs, abs_abs, ascPochhammer_eval_one, abs_inv, abs_div, abs_of_pos hn_pos]
  field_simp [hn_pos.ne']

private lemma hasSum_beta_power_series_real {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {c : ℕ → ℝ}
    (hc : Summable (fun n ↦ ‖c n‖)) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (t ^ n * (t ^ (a - 1) * (1 - t) ^ (q - 1))) * c n) (f t)) :
    HasSum (fun n : ℕ ↦ ProbabilityTheory.beta (a + n) q * c n) (∫ t in (0 : ℝ)..1, f t) := by
  let w : ℝ → ℝ := fun t ↦ t ^ (a - 1) * (1 - t) ^ (q - 1)
  have hw_int : IntervalIntegrable w volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hq ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  let F : ℕ → ℝ → ℝ := fun n t ↦ (t ^ n * w t) * c n
  let B : ℕ → ℝ → ℝ := fun n t ↦ ‖c n‖ * w t
  have h_ae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ι (0 : ℝ) 1)) := by
    rw [Set.uIoc_of_le zero_le_one]; exact hw_int.1.aestronglyMeasurable
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ι (0 : ℝ) 1)) := fun n ↦
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hw_meas).mul_const (c n)
  have h_bound : ∀ n, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖F n t‖ ≤ B n t := fun n ↦ by
    filter_upwards [h_ae] with t ht hmem
    obtain ⟨ht0, ht1⟩ := ht hmem
    have hw_nn : 0 ≤ w t := by dsimp only [w]; positivity
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0.le n) hw_nn), mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw_nn (pow_le_one₀ ht0.le ht1.le))
      (norm_nonneg _)
  have h_sum_B : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → Summable (fun n ↦ B n t) :=
    Eventually.of_forall fun t _ ↦ hc.mul_right (w t)
  have h_int_B : IntervalIntegrable (fun t ↦ ∑' n, B n t) volume 0 1 := by
    have heq : (fun t ↦ ∑' n, B n t) = fun t ↦ (∑' n, ‖c n‖) * w t := funext fun _ ↦ tsum_mul_right
    rw [heq]; exact hw_int.const_mul _
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → HasSum (fun n ↦ F n t) (f t) := by
    filter_upwards [h_ae] with t ht hmem using hf t (ht hmem)
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas h_bound h_sum_B
    h_int_B h_lim).congr_fun fun n ↦ ?_
  have hcongr : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      F n t = (t ^ (a + n - 1) * (1 - t) ^ (q - 1)) * c n := by
    filter_upwards [h_ae] with t ht hmem
    obtain ⟨ht0, _⟩ := ht hmem; dsimp only [F, w]
    rw [← mul_assoc, ← Real.rpow_natCast t n, ← Real.rpow_add ht0,
      show (n : ℝ) + (a - 1) = a + n - 1 by ring]
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_mul_const,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hq]

/-- Euler's integral representation of Gauss's hypergeometric function with the power-kernel
exponent in the first upper parameter: for `0 < a`, `a < b`, and `|z| < 1`,
`ordinaryHypergeometric c a b z = (Real.Gamma b / (Real.Gamma a * Real.Gamma (b - a))) *
∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - a - 1) * (1 - z * t) ^ (-c)`. -/
theorem ordinaryHypergeometric_euler_integral {a b z : ℝ} (c : ℝ) (ha : 0 < a) (hab : a < b)
    (hz : |z| < 1) :
    ordinaryHypergeometric c a b z =
      Real.Gamma b / (Real.Gamma a * Real.Gamma (b - a)) *
        ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - a - 1) * (1 - z * t) ^ (-c) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb_pos : 0 < b := ha.trans hab
  have hc_norm := summable_norm_ascPochhammer_div_factorial_mul_pow c hz
  have hbeta := hasSum_beta_power_series_real ha hba hc_norm
    (f := fun t ↦ t ^ (a - 1) * (1 - t) ^ (b - a - 1) * (1 - z * t) ^ (-c))
    fun t ⟨ht0, ht1⟩ ↦ by
      have hzt : |z * t| < 1 := by
        rw [abs_mul, abs_of_pos ht0]
        exact (mul_le_of_le_one_right (abs_nonneg z) ht1.le).trans_lt hz
      refine ((hasSum_one_sub_rpow_neg c hzt).mul_left
        (t ^ (a - 1) * (1 - t) ^ (b - a - 1))).congr_fun fun n ↦ ?_
      rw [mul_pow]; ring
  refine (hasSum_ordinaryHypergeometric_real c a b hz).unique
    ((hbeta.mul_left (Real.Gamma b / (Real.Gamma a * Real.Gamma (b - a)))).congr_fun fun n ↦ ?_)
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGba : Real.Gamma (b - a) ≠ 0 := (Real.Gamma_pos_of_pos hba).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb_pos).ne'
  have hGan : Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a :=
    (div_eq_iff hGa).mp
      (Real.Gamma_add_nat_div_Gamma_eq a fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hGbn : Real.Gamma (b + n) = (ascPochhammer ℝ n).eval b * Real.Gamma b :=
    (div_eq_iff hGb).mp
      (Real.Gamma_add_nat_div_Gamma_eq b fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpoch_b : (ascPochhammer ℝ n).eval b ≠ 0 :=
    ascPochhammer_eval_ne_zero fun k _ ↦ by positivity
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [ProbabilityTheory.beta, ordinaryHypergeometricCoefficient]
  rw [show a + (n : ℝ) + (b - a) = b + n by ring, hGan, hGbn]
  field_simp [hGa, hGba, hGb, hpoch_b, hn_ne]

/-- Euler's integral representation of Gauss's hypergeometric function over `Set.Ioo 0 1` with the
power-kernel exponent in the first upper parameter: for `0 < a`, `a < b`, and `|z| < 1`,
`ordinaryHypergeometric c a b z = (Real.Gamma b / (Real.Gamma a * Real.Gamma (b - a))) *
∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - a - 1) * (1 - z * t) ^ (-c)`. -/
theorem ordinaryHypergeometric_euler_integral_Ioo {a b z : ℝ} (c : ℝ) (ha : 0 < a) (hab : a < b)
    (hz : |z| < 1) :
    ordinaryHypergeometric c a b z =
      Real.Gamma b / (Real.Gamma a * Real.Gamma (b - a)) *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - a - 1) * (1 - z * t) ^ (-c) := by
  rw [ordinaryHypergeometric_euler_integral c ha hab hz,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- For `0 < r` and `|w| < 1`, Gauss's hypergeometric function with equal first upper and lower
parameters reduces to `(1 - w) ^ (-s)`. -/
theorem ordinaryHypergeometric_self_left_eq_rpow {r s w : ℝ} (hr : 0 < r) (hw : |w| < 1) :
    ordinaryHypergeometric r s r w = (1 - w) ^ (-s) := by
  refine (hasSum_ordinaryHypergeometric_real r s r hw).unique
    ((hasSum_one_sub_rpow_neg s hw).congr_fun fun n ↦ ?_)
  have hpoch_r : (ascPochhammer ℝ n).eval r ≠ 0 :=
    ascPochhammer_eval_ne_zero fun k _ ↦ by positivity
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [ordinaryHypergeometricCoefficient]
  field_simp [hpoch_r, hn_ne]

end HypergeometricHelpers

/-! ### Analytic change-of-variables helpers for four-parameter Beta integrals -/

section Helpers

private lemma convex_combo_pos {A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (1 - t) * A + t * B := by
  have hm : 0 < min A B := lt_min hA hB
  nlinarith [min_le_left A B, min_le_right A B, ht.1, ht.2]

private lemma rpow_div_eq_mul_neg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (p : ℝ) :
    (x / y) ^ p = x ^ p * y ^ (-p) := by
  rw [Real.div_rpow hx hy.le, div_eq_mul_inv, ← Real.rpow_neg hy.le]

private lemma self_mul_rpow {x : ℝ} (hx : 0 < x) (p : ℝ) : x * x ^ p = x ^ (1 + p) := by
  calc x * x ^ p = x ^ (1 : ℝ) * x ^ p := by rw [Real.rpow_one]
    _ = x ^ (1 + p) := (Real.rpow_add hx 1 p).symm

private lemma hasDerivAt_moebius (A B : ℝ) {t : ℝ} (hden : (1 - t) * A + t * B ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ B * x / ((1 - x) * A + x * B))
      (A * B / ((1 - t) * A + t * B) ^ 2) t := by
  have hnum : HasDerivAt (fun x : ℝ ↦ B * x) B t := by
    simpa using (hasDerivAt_id t).const_mul B
  have hbot : HasDerivAt (fun x : ℝ ↦ (1 - x) * A + x * B) (-A + B) t :=
    (((hasDerivAt_id t).const_sub 1).mul_const A |>.congr_deriv (by ring)).add
      ((hasDerivAt_id t).mul_const B |>.congr_deriv (by ring))
  exact (hnum.div hbot hden).congr_deriv (by ring)

private lemma continuousOn_moebius {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ContinuousOn (fun x : ℝ ↦ B * x / ((1 - x) * A + x * B)) (Set.Icc 0 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ (convex_combo_pos hA hB hx).ne'

private lemma integral_rpow_neg_sub_fourParamBetaMeasure_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a b z d : ℝ) :
    ∫ x : ℝ, (1 - z * x) ^ (-d) ∂fourParamBetaMeasure p q a b =
      (1 / beta p q) * ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (p - 1) * (1 - t) ^ (q - 1) * ((1 - t) * (1 - a * z) + t * (1 - b * z)) ^ (-d) := by
  rw [fourParamBetaMeasure_def,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hp hq]
  simp only [smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [show 1 - z * (a + (b - a) * t) = (1 - t) * (1 - a * z) + t * (1 - b * z) by ring]

/-- Möbius 1D substitution on `(0, 1)` evaluating Euler's Beta integral with linear power weight of
total degree `-(p + q)`. -/
private lemma setIntegral_Ioo_moebius {p q A B : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hA : 0 < A) (hB : 0 < B) :
    ∫ t in Set.Ioo (0 : ℝ) 1,
      t ^ (p - 1) * (1 - t) ^ (q - 1) * ((1 - t) * A + t * B) ^ (-(p + q)) =
      beta p q * A ^ (-q) * B ^ (-p) := by
  let φ : ℝ → ℝ := fun t ↦ B * t / ((1 - t) * A + t * B)
  let φ' : ℝ → ℝ := fun t ↦ A * B / ((1 - t) * A + t * B) ^ 2
  let g : ℝ → ℝ := fun u ↦ u ^ (p - 1) * (1 - u) ^ (q - 1)
  have hcov := integral_Icc_deriv_smul_of_deriv_nonneg (f := φ) (f' := φ') (g := g)
    (continuousOn_moebius hA hB)
    (fun t ht ↦ hasDerivAt_moebius A B (convex_combo_pos hA hB (Ioo_subset_Icc_self ht)).ne')
    (fun t _ ↦ by dsimp only [φ']; positivity) zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ, hB.ne']
  rw [hφ0, hφ1, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo] at hcov
  have hrhs : ∫ u in Set.Ioo (0 : ℝ) 1, g u = beta p q := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow hp hq
  have hlhs : ∫ t in Set.Ioo (0 : ℝ) 1, φ' t • g (φ t) =
      (A ^ q * B ^ p) * ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (p - 1) * (1 - t) ^ (q - 1) * ((1 - t) * A + t * B) ^ (-(p + q)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    set L : ℝ := (1 - t) * A + t * B
    have hL : 0 < L := convex_combo_pos hA hB (Ioo_subset_Icc_self ht)
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have h1φ : 1 - φ t = A * (1 - t) / L := by
      dsimp only [φ]; rw [one_sub_div hL.ne']; congr 1; dsimp only [L]; ring
    have hφ' : φ' t = A * B * L ^ (-2 : ℝ) := by
      dsimp only [φ']; rw [div_eq_mul_inv, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hL.le, Real.rpow_natCast]
    dsimp only [g]
    rw [smul_eq_mul, h1φ, hφ', show φ t = B * t / L from rfl,
      rpow_div_eq_mul_neg (by positivity) hL, rpow_div_eq_mul_neg (by positivity) hL,
      Real.mul_rpow hB.le ht0.le, Real.mul_rpow hA.le ht1.le]
    have hAq : A * A ^ (q - 1) = A ^ q := by rw [self_mul_rpow hA]; congr 1; ring
    have hBp : B * B ^ (p - 1) = B ^ p := by rw [self_mul_rpow hB]; congr 1; ring
    have hLp : L ^ (-2 : ℝ) * (L ^ (-(p - 1)) * L ^ (-(q - 1))) = L ^ (-(p + q)) := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]; congr 1; ring
    calc A * B * L ^ (-2 : ℝ) *
          (B ^ (p - 1) * t ^ (p - 1) * L ^ (-(p - 1)) *
            (A ^ (q - 1) * (1 - t) ^ (q - 1) * L ^ (-(q - 1))))
        = (A * A ^ (q - 1)) * (B * B ^ (p - 1)) *
            (t ^ (p - 1) * (1 - t) ^ (q - 1) *
              (L ^ (-2 : ℝ) * (L ^ (-(p - 1)) * L ^ (-(q - 1))))) := by ring
      _ = A ^ q * B ^ p * (t ^ (p - 1) * (1 - t) ^ (q - 1) * L ^ (-(p + q))) := by
          rw [hAq, hBp, hLp]
  rw [hlhs, hrhs] at hcov
  have hAB_cancel : (A ^ (-q) * B ^ (-p)) * (A ^ q * B ^ p) = 1 := by
    calc (A ^ (-q) * B ^ (-p)) * (A ^ q * B ^ p)
        = (A ^ (-q) * A ^ q) * (B ^ (-p) * B ^ p) := by ring
      _ = 1 := by simp [← Real.rpow_add hA, ← Real.rpow_add hB]
  calc ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (p - 1) * (1 - t) ^ (q - 1) * ((1 - t) * A + t * B) ^ (-(p + q))
      = (A ^ (-q) * B ^ (-p)) * ((A ^ q * B ^ p) * ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (p - 1) * (1 - t) ^ (q - 1) * ((1 - t) * A + t * B) ^ (-(p + q))) := by
        rw [← mul_assoc, hAB_cancel, one_mul]
    _ = beta p q * A ^ (-q) * B ^ (-p) := by rw [hcov]; ring

private def quadDenom (α β u : ℝ) : ℝ :=
  (α * u + β * (1 - u)) * (α * (1 - u) + β * u)

private lemma quadDenom_one_sub (α β u : ℝ) :
    quadDenom α β (1 - u) = quadDenom α β u := by
  simp only [quadDenom]; ring

private lemma quadFactor_left_pos {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < α * u + β * (1 - u) := by
  linarith [convex_combo_pos hβ hα hu]

private lemma quadFactor_right_pos {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < α * (1 - u) + β * u := by
  linarith [convex_combo_pos hα hβ hu]

private lemma quadDenom_pos {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < quadDenom α β u :=
  mul_pos (quadFactor_left_pos hα hβ hu) (quadFactor_right_pos hα hβ hu)

private lemma quadDenom_rpow {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) :
    quadDenom α β u ^ p = (α * u + β * (1 - u)) ^ p * (α * (1 - u) + β * u) ^ p :=
  Real.mul_rpow (quadFactor_left_pos hα hβ hu).le (quadFactor_right_pos hα hβ hu).le

private lemma four_div_two_sub_add_two_sqrt_rpow {a b z : ℝ} (haz : 0 < 1 - a * z)
    (hbz : 0 < 1 - b * z) (e : ℝ) :
    (4 / (2 - (a + b) * z + 2 * √(1 - (a + b) * z + a * b * z ^ 2))) ^ e =
      ((√(1 - a * z) + √(1 - b * z)) / 2) ^ (-(2 * e)) := by
  set α : ℝ := √(1 - a * z)
  set β : ℝ := √(1 - b * z)
  have hα : 0 < α := Real.sqrt_pos.mpr haz
  have hβ : 0 < β := Real.sqrt_pos.mpr hbz
  have hsum_pos : 0 < (α + β) / 2 := by positivity
  rw [two_sub_add_two_sqrt_eq_sq haz.le hbz.le,
    show (4 : ℝ) / (α + β) ^ 2 = (((α + β) / 2) ^ (2 : ℕ))⁻¹ by
      field_simp [(add_pos hα hβ).ne']; ring,
    Real.inv_rpow (by positivity), ← Real.rpow_natCast ((α + β) / 2) 2,
    ← Real.rpow_mul hsum_pos.le, ← Real.rpow_neg hsum_pos.le]
  norm_num

private lemma quadDenom_eq_folding (α β u : ℝ) :
    quadDenom α β u =
      (1 - (1 - 2 * u) ^ 2) * ((α + β) / 2) ^ 2 + (1 - 2 * u) ^ 2 * (α * β) := by
  simp only [quadDenom]; ring

private lemma continuousOn_quadDenom_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : ℝ) :
    ContinuousOn (fun u : ℝ ↦ quadDenom α β u ^ p) (Set.Icc 0 1) :=
  ContinuousOn.rpow_const (by unfold quadDenom; fun_prop) fun u hu ↦
    Or.inl (quadDenom_pos hα hβ hu).ne'

private lemma intervalIntegrable_sym_quadDenom {m α β : ℝ} (hm : 1 / 2 < m)
    (hα : 0 < α) (hβ : 0 < β) :
    IntervalIntegrable
      (fun u : ℝ ↦ u ^ ((m - 1 / 2) - 1) * (1 - u) ^ ((m - 1 / 2) - 1) * quadDenom α β u ^ (-m))
      volume 0 1 := by
  have hbase := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := m - 1 / 2) (b := m - 1 / 2)
    (by linarith) (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  refine hbase.mul_continuousOn ?_
  rw [uIcc_of_le zero_le_one]
  exact continuousOn_quadDenom_rpow hα hβ (-m)

/-- Quadratic folding substitution `w = (1 - 2 * u) ^ 2` on `(0, 1)` for `1 / 2 < m`. -/
private lemma setIntegral_Ioo_quad_folding {m α β : ℝ} (hm : 1 / 2 < m) (hα : 0 < α)
    (hβ : 0 < β) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (u * (1 - u)) ^ (m - 3 / 2) * quadDenom α β u ^ (-m) =
      (2 : ℝ) ^ (2 - 2 * m) * beta (1 / 2) (m - 1 / 2) *
        (α * β) ^ (-(1 / 2 : ℝ)) * ((α + β) / 2) ^ (1 - 2 * m) := by
  let S : ℝ → ℝ :=
    fun u ↦ u ^ ((m - 1 / 2) - 1) * (1 - u) ^ ((m - 1 / 2) - 1) * quadDenom α β u ^ (-m)
  have hS_sym : ∀ u : ℝ, S (1 - u) = S u := fun u ↦ by
    dsimp only [S]; rw [sub_sub_cancel, quadDenom_one_sub]; ring
  have hS_int : IntervalIntegrable S volume 0 1 := intervalIntegrable_sym_quadDenom hm hα hβ
  have hS_left : IntervalIntegrable S volume 0 (1 / 2) :=
    hS_int.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact
      Icc_subset_Icc_right (by norm_num))
  have hS_right : IntervalIntegrable S volume (1 / 2) 1 :=
    hS_int.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact
      Icc_subset_Icc_left (by norm_num))
  have hsplit : ∫ u in Set.Ioo (0 : ℝ) 1, (u * (1 - u)) ^ (m - 3 / 2) * quadDenom α β u ^ (-m) =
      2 * ∫ u in Set.Ioo (0 : ℝ) (1 / 2), (u * (1 - u)) ^ (m - 3 / 2) * quadDenom α β u ^ (-m) := by
    have hcongr : ∀ {s : Set ℝ}, s ⊆ Set.Ioo (0 : ℝ) 1 → MeasurableSet s →
        ∫ u in s, (u * (1 - u)) ^ (m - 3 / 2) * quadDenom α β u ^ (-m) = ∫ u in s, S u :=
      fun {s} hs hms ↦ setIntegral_congr_fun hms fun u hu ↦ by
        have hu' := hs hu
        dsimp only [S]
        rw [show (m - 1 / 2) - 1 = m - 3 / 2 by ring,
          Real.mul_rpow hu'.1.le (sub_pos.mpr hu'.2).le]
    rw [hcongr Subset.rfl measurableSet_Ioo,
      hcongr (Ioo_subset_Ioo_right (by norm_num)) measurableSet_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← intervalIntegral.integral_add_adjacent_intervals hS_left hS_right]
    have hrefl : ∫ u in (1 / 2 : ℝ)..1, S u = ∫ u in (0 : ℝ)..(1 / 2), S u := by
      calc ∫ u in (1 / 2 : ℝ)..1, S u
          = ∫ u in (1 / 2 : ℝ)..1, S (1 - u) := by simp_rw [hS_sym]
        _ = ∫ u in (1 - 1 : ℝ)..(1 - 1 / 2), S u := intervalIntegral.integral_comp_sub_left S 1
        _ = ∫ u in (0 : ℝ)..(1 / 2), S u := by norm_num
    rw [hrefl]; ring
  let w : ℝ → ℝ := fun u ↦ (1 - 2 * u) ^ 2
  let w' : ℝ → ℝ := fun u ↦ -4 * (1 - 2 * u)
  let g : ℝ → ℝ := fun v ↦ v ^ ((1 / 2 : ℝ) - 1) * (1 - v) ^ ((m - 1 / 2) - 1) *
    ((1 - v) * ((α + β) / 2) ^ 2 + v * (α * β)) ^ (-((1 / 2 : ℝ) + (m - 1 / 2)))
  have hw_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt w (w' u) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub 1
    exact (hlin.pow 2).congr_deriv (by dsimp only [w']; ring)
  have hcov := integral_Icc_deriv_smul_of_deriv_nonpos (f := w) (f' := w') (g := g)
    (by dsimp only [w]; fun_prop) hw_deriv
    (fun u hu ↦ by dsimp only [w']; linarith [hu.2]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hw0 : w 0 = 1 := by norm_num [w]
  have hwh : w (1 / 2) = 0 := by norm_num [w]
  rw [hw0, hwh, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo] at hcov
  have hrhs : ∫ v in Set.Ioo (0 : ℝ) 1, g v =
      beta (1 / 2) (m - 1 / 2) * (α * β) ^ (-(1 / 2 : ℝ)) * ((α + β) / 2) ^ (1 - 2 * m) := by
    have hm' := setIntegral_Ioo_moebius (p := 1 / 2) (q := m - 1 / 2)
      (A := ((α + β) / 2) ^ 2) (B := α * β) (by norm_num) (by linarith) (by positivity)
      (by positivity)
    dsimp only [g]
    rw [hm', ← Real.rpow_natCast ((α + β) / 2) 2, ← Real.rpow_mul (by positivity)]
    norm_num; ring_nf
  have hlhs : ∫ u in Set.Ioo (0 : ℝ) (1 / 2), w' u • g (w u) =
      -((2 : ℝ) ^ (2 * m - 1) *
        ∫ u in Set.Ioo (0 : ℝ) (1 / 2), (u * (1 - u)) ^ (m - 3 / 2) * quadDenom α β u ^ (-m)) := by
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h12u : 0 < 1 - 2 * u := by linarith [hu.2]
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hw_rpow : (w u) ^ ((1 / 2 : ℝ) - 1) = (1 - 2 * u)⁻¹ := by
      dsimp only [w]
      rw [← Real.rpow_natCast (1 - 2 * u) 2, ← Real.rpow_mul h12u.le]
      norm_num [Real.rpow_neg_one]
    have h1w : 1 - w u = 4 * (u * (1 - u)) := by dsimp only [w]; ring
    have h4pow : (4 : ℝ) * (4 : ℝ) ^ (m - 3 / 2) = (2 : ℝ) ^ (2 * m - 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos]
      congr 1; ring
    dsimp only [g, w']
    rw [smul_eq_mul, hw_rpow, h1w, show (m - 1 / 2) - 1 = m - 3 / 2 by ring,
      Real.mul_rpow (by norm_num) (mul_pos hu.1 h1u).le,
      show (1 / 2 : ℝ) + (m - 1 / 2) = m by ring, ← h1w, ← quadDenom_eq_folding]
    calc -4 * (1 - 2 * u) * ((1 - 2 * u)⁻¹ * (4 ^ (m - 3 / 2) * (u * (1 - u)) ^ (m - 3 / 2)) *
            quadDenom α β u ^ (-m))
        = -(((1 - 2 * u) * (1 - 2 * u)⁻¹) * (4 * 4 ^ (m - 3 / 2)) *
            ((u * (1 - u)) ^ (m - 3 / 2) * quadDenom α β u ^ (-m))) := by ring
      _ = -((2 : ℝ) ^ (2 * m - 1) * ((u * (1 - u)) ^ (m - 3 / 2) * quadDenom α β u ^ (-m))) := by
          rw [mul_inv_cancel₀ h12u.ne', one_mul, h4pow]
  rw [hlhs, hrhs, neg_inj] at hcov
  have h2cancel : (2 : ℝ) * ((2 : ℝ) ^ (-(2 * m - 1)) * (2 : ℝ) ^ (2 * m - 1)) = 2 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-(2 * m - 1)) = (2 : ℝ) ^ (2 - 2 * m) := by
    rw [self_mul_rpow two_pos]; congr 1; ring
  rw [hsplit]
  calc 2 * ∫ u in Set.Ioo (0 : ℝ) (1 / 2), (u * (1 - u)) ^ (m - 3 / 2) * quadDenom α β u ^ (-m)
      = (2 * (2 : ℝ) ^ (-(2 * m - 1))) * ((2 : ℝ) ^ (2 * m - 1) *
          ∫ u in Set.Ioo (0 : ℝ) (1 / 2),
            (u * (1 - u)) ^ (m - 3 / 2) * quadDenom α β u ^ (-m)) := by
        rw [← mul_assoc, mul_assoc (2 : ℝ) ((2 : ℝ) ^ (-(2 * m - 1))), h2cancel]
    _ = (2 : ℝ) ^ (2 - 2 * m) * beta (1 / 2) (m - 1 / 2) *
          (α * β) ^ (-(1 / 2 : ℝ)) * ((α + β) / 2) ^ (1 - 2 * m) := by
        rw [h2pow, hcov]; ring

/-- Symmetrization `u ↦ 1 - u` on `(0, 1)` against a symmetric Beta-quadratic kernel. -/
private lemma setIntegral_Ioo_linear_symmetrize {μ α β : ℝ} (hμ : 1 / 2 < μ)
    (hα : 0 < α) (hβ : 0 < β) (c₁ c₀ : ℝ) :
    ∫ u in Set.Ioo (0 : ℝ) 1,
      (u * (1 - u)) ^ (μ - 3 / 2) * (c₁ * u + c₀ * (1 - u)) * quadDenom α β u ^ (-μ) =
      ((c₁ + c₀) / 2) * ∫ u in Set.Ioo (0 : ℝ) 1,
        (u * (1 - u)) ^ (μ - 3 / 2) * quadDenom α β u ^ (-μ) := by
  let S : ℝ → ℝ :=
    fun u ↦ u ^ ((μ - 1 / 2) - 1) * (1 - u) ^ ((μ - 1 / 2) - 1) * quadDenom α β u ^ (-μ)
  let F : ℝ → ℝ := fun u ↦ S u * (c₁ * u + c₀ * (1 - u))
  have hS_sym : ∀ u : ℝ, S (1 - u) = S u := fun u ↦ by
    dsimp only [S]; rw [sub_sub_cancel, quadDenom_one_sub]; ring
  have hS_int : IntervalIntegrable S volume 0 1 := intervalIntegrable_sym_quadDenom hμ hα hβ
  have hF_int : IntervalIntegrable F volume 0 1 :=
    hS_int.mul_continuousOn (by fun_prop)
  have hF_refl_int : IntervalIntegrable (fun u ↦ F (1 - u)) volume 0 1 := by
    simpa using (hF_int.comp_sub_left 1).symm
  have hrefl : ∫ u in (0 : ℝ)..1, F (1 - u) = ∫ u in (0 : ℝ)..1, F u := by
    simp [intervalIntegral.integral_comp_sub_left F 1]
  have hsum : 2 * ∫ u in (0 : ℝ)..1, F u = (c₁ + c₀) * ∫ u in (0 : ℝ)..1, S u := by
    calc 2 * ∫ u in (0 : ℝ)..1, F u
        = (∫ u in (0 : ℝ)..1, F u) + ∫ u in (0 : ℝ)..1, F (1 - u) := by rw [hrefl]; ring
      _ = ∫ u in (0 : ℝ)..1, (F u + F (1 - u)) :=
          (intervalIntegral.integral_add hF_int hF_refl_int).symm
      _ = ∫ u in (0 : ℝ)..1, (c₁ + c₀) * S u := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          dsimp only [F]; rw [hS_sym, sub_sub_cancel]; ring
      _ = (c₁ + c₀) * ∫ u in (0 : ℝ)..1, S u := intervalIntegral.integral_const_mul _ _
  have hF_eq : ∫ u in Set.Ioo (0 : ℝ) 1,
      (u * (1 - u)) ^ (μ - 3 / 2) * (c₁ * u + c₀ * (1 - u)) * quadDenom α β u ^ (-μ) =
      ∫ u in (0 : ℝ)..1, F u := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    dsimp only [F, S]
    rw [show (μ - 1 / 2) - 1 = μ - 3 / 2 by ring,
      Real.mul_rpow hu.1.le (sub_pos.mpr hu.2).le]; ring
  have hS_eq : ∫ u in Set.Ioo (0 : ℝ) 1, (u * (1 - u)) ^ (μ - 3 / 2) * quadDenom α β u ^ (-μ) =
      ∫ u in (0 : ℝ)..1, S u := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    dsimp only [S]
    rw [show (μ - 1 / 2) - 1 = μ - 3 / 2 by ring,
      Real.mul_rpow hu.1.le (sub_pos.mpr hu.2).le]
  rw [hF_eq, hS_eq]; linarith

/-- Rescaled Möbius substitution `t = α * u / (α * u + β * (1 - u))` on `(0, 1)`. -/
private lemma setIntegral_Ioo_rescaled_moebius {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (p q d : ℝ) :
    ∫ t in Set.Ioo (0 : ℝ) 1,
      t ^ (p - 1) * (1 - t) ^ (q - 1) * ((1 - t) * α ^ 2 + t * β ^ 2) ^ (-d) =
      α ^ (p - d) * β ^ (q - d) * ∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ (p - 1) * (1 - u) ^ (q - 1) *
          (α * u + β * (1 - u)) ^ (d - p - q) * (α * (1 - u) + β * u) ^ (-d) := by
  let ψ : ℝ → ℝ := fun u ↦ α * u / ((1 - u) * β + u * α)
  let ψ' : ℝ → ℝ := fun u ↦ β * α / ((1 - u) * β + u * α) ^ 2
  let g : ℝ → ℝ := fun t ↦ t ^ (p - 1) * (1 - t) ^ (q - 1) * ((1 - t) * α ^ 2 + t * β ^ 2) ^ (-d)
  have hcov := integral_Icc_deriv_smul_of_deriv_nonneg (f := ψ) (f' := ψ') (g := g)
    (continuousOn_moebius hβ hα)
    (fun u hu ↦ hasDerivAt_moebius β α (convex_combo_pos hβ hα (Ioo_subset_Icc_self hu)).ne')
    (fun u _ ↦ by dsimp only [ψ']; positivity) zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = 1 := by simp [ψ, hα.ne']
  rw [hψ0, hψ1, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo] at hcov
  rw [← hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  set M₁ : ℝ := α * u + β * (1 - u)
  set M₂ : ℝ := α * (1 - u) + β * u
  have hM₁_eq : (1 - u) * β + u * α = M₁ := by dsimp only [M₁]; ring
  have hM₁ : 0 < M₁ := by rw [← hM₁_eq]; exact convex_combo_pos hβ hα (Ioo_subset_Icc_self hu)
  have hM₂ : 0 < M₂ := by
    have : (1 - u) * α + u * β = M₂ := by dsimp only [M₂]; ring
    rw [← this]; exact convex_combo_pos hα hβ (Ioo_subset_Icc_self hu)
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hψ_val : ψ u = α * u / M₁ := by dsimp only [ψ]; rw [hM₁_eq]
  have h1ψ_val : 1 - ψ u = β * (1 - u) / M₁ := by
    rw [hψ_val, one_sub_div hM₁.ne']; congr 1; dsimp only [M₁]; ring
  have hlin_val : (1 - ψ u) * α ^ 2 + ψ u * β ^ 2 = α * β * M₂ / M₁ := by
    rw [h1ψ_val, hψ_val]; field_simp [hM₁.ne']; dsimp only [M₂]; ring
  have hψ'_val : ψ' u = α * β * M₁ ^ (-2 : ℝ) := by
    dsimp only [ψ']; rw [hM₁_eq, div_eq_mul_inv, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hM₁.le, Real.rpow_natCast, mul_comm β α]
  dsimp only [g]
  rw [smul_eq_mul, hψ'_val, hlin_val, h1ψ_val, hψ_val,
    rpow_div_eq_mul_neg (by positivity) hM₁, rpow_div_eq_mul_neg (by positivity) hM₁,
    rpow_div_eq_mul_neg (by positivity) hM₁,
    Real.mul_rpow hα.le hu0.le, Real.mul_rpow hβ.le h1u.le,
    Real.mul_rpow (mul_pos hα hβ).le hM₂.le, Real.mul_rpow hα.le hβ.le, neg_neg]
  have hαp : α * (α ^ (p - 1) * α ^ (-d)) = α ^ (p - d) := by
    rw [← Real.rpow_add hα, self_mul_rpow hα]; congr 1; ring
  have hβp : β * (β ^ (q - 1) * β ^ (-d)) = β ^ (q - d) := by
    rw [← Real.rpow_add hβ, self_mul_rpow hβ]; congr 1; ring
  have hM₁p : M₁ ^ (-2 : ℝ) * (M₁ ^ (-(p - 1)) * (M₁ ^ (-(q - 1)) * M₁ ^ d)) =
      M₁ ^ (d - p - q) := by
    rw [← Real.rpow_add hM₁, ← Real.rpow_add hM₁, ← Real.rpow_add hM₁]; congr 1; ring
  calc α * β * M₁ ^ (-2 : ℝ) *
        (α ^ (p - 1) * u ^ (p - 1) * M₁ ^ (-(p - 1)) *
          (β ^ (q - 1) * (1 - u) ^ (q - 1) * M₁ ^ (-(q - 1))) *
          (α ^ (-d) * β ^ (-d) * M₂ ^ (-d) * M₁ ^ d))
      = (α * (α ^ (p - 1) * α ^ (-d))) * (β * (β ^ (q - 1) * β ^ (-d))) *
          (u ^ (p - 1) * (1 - u) ^ (q - 1) *
            (M₁ ^ (-2 : ℝ) * (M₁ ^ (-(p - 1)) * (M₁ ^ (-(q - 1)) * M₁ ^ d))) * M₂ ^ (-d)) := by
        ring
    _ = α ^ (p - d) * β ^ (q - d) *
          (u ^ (p - 1) * (1 - u) ^ (q - 1) * M₁ ^ (d - p - q) * M₂ ^ (-d)) := by
        rw [hαp, hβp, hM₁p]

end Helpers

/-! ### Closed-form four-parameter Beta expectations -/

/-- Gauss hypergeometric representation of the expectation of `(1 - z * x) ^ (-r)` under
`fourParamBetaMeasure s (r - s) a b` when `0 < s`, `s < r`, `0 < 1 - z * a`, and
`|z * (b - a) / (1 - z * a)| < 1`. -/
theorem integral_rpow_neg_sub_fourParamBetaMeasure_eq_ordinaryHypergeometric {s r a b z : ℝ}
    (hs : 0 < s) (hsr : s < r) (haz : 0 < 1 - z * a) (hw : |z * (b - a) / (1 - z * a)| < 1) :
    ∫ x : ℝ, (1 - z * x) ^ (-r) ∂fourParamBetaMeasure s (r - s) a b =
      (1 - z * a) ^ (-r) * ordinaryHypergeometric r s r (z * (b - a) / (1 - z * a)) := by
  set w : ℝ := z * (b - a) / (1 - z * a) with hw_def
  have hrs : 0 < r - s := sub_pos.mpr hsr
  have hbeta : 1 / beta s (r - s) = Real.Gamma r / (Real.Gamma s * Real.Gamma (r - s)) := by
    rw [beta, add_sub_cancel, one_div_div]
  have hint : ∫ t in Set.Ioo (0 : ℝ) 1,
      t ^ (s - 1) * (1 - t) ^ (r - s - 1) * ((1 - t) * (1 - a * z) + t * (1 - b * z)) ^ (-r) =
      (1 - z * a) ^ (-r) * ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (s - 1) * (1 - t) ^ (r - s - 1) * (1 - w * t) ^ (-r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hwt : |w * t| < 1 := by
      rw [abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_right (abs_nonneg w) ht.2.le).trans_lt hw
    have h1wt : 0 < 1 - w * t := by linarith [(abs_lt.mp hwt).2]
    have hlin : (1 - t) * (1 - a * z) + t * (1 - b * z) = (1 - z * a) * (1 - w * t) := by
      rw [hw_def, div_mul_eq_mul_div, one_sub_div haz.ne', mul_div_cancel₀ _ haz.ne']
      ring
    rw [hlin, Real.mul_rpow haz.le h1wt.le]; ring
  rw [integral_rpow_neg_sub_fourParamBetaMeasure_eq hs hrs a b z r, hint, hbeta,
    ordinaryHypergeometric_euler_integral_Ioo r hs hsr hw]
  ring

/-- Closed-form expectation of `(1 - z * x) ^ (-r)` under `fourParamBetaMeasure s (r - s) a b`
when `0 < s < r`, `0 < 1 - a * z`, and `0 < 1 - b * z`. -/
theorem integral_rpow_neg_sub_fourParamBetaMeasure_sum {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (a b : ℝ) {z : ℝ} (haz : 0 < 1 - a * z) (hbz : 0 < 1 - b * z) :
    ∫ x : ℝ, (1 - z * x) ^ (-r) ∂fourParamBetaMeasure s (r - s) a b =
      (1 - z * a) ^ (-(r - s)) * (1 - z * b) ^ (-s) := by
  have hrs : 0 < r - s := sub_pos.mpr hsr
  have hbeta : beta s (r - s) ≠ 0 := (beta_pos hs hrs).ne'
  rw [integral_rpow_neg_sub_fourParamBetaMeasure_eq hs hrs a b z r,
    show -r = -(s + (r - s)) by ring, setIntegral_Ioo_moebius hs hrs haz hbz,
    mul_comm a z, mul_comm b z]
  field_simp [hbeta]

/-- Closed-form expectation of `(1 - z * x) ^ (-r)` under
`fourParamBetaMeasure (r + 1 / 2) (r + 1 / 2) a b` when `0 < r`, `0 < 1 - a * z`, and
`0 < 1 - b * z`. -/
theorem integral_rpow_neg_sub_fourParamBetaMeasure_add_half {r : ℝ} (hr : 0 < r) (a b : ℝ)
    {z : ℝ} (haz : 0 < 1 - a * z) (hbz : 0 < 1 - b * z) :
    ∫ x : ℝ, (1 - z * x) ^ (-r) ∂fourParamBetaMeasure (r + 1 / 2) (r + 1 / 2) a b =
      (4 / (2 - (a + b) * z + 2 * √(1 - (a + b) * z + a * b * z ^ 2))) ^ r := by
  set α : ℝ := √(1 - a * z)
  set β : ℝ := √(1 - b * z)
  have hα : 0 < α := Real.sqrt_pos.mpr haz
  have hβ : 0 < β := Real.sqrt_pos.mpr hbz
  have hrp : 0 < r + 1 / 2 := by linarith
  have hbeta_ne : beta (r + 1 / 2) (r + 1 / 2) ≠ 0 := (beta_pos hrp hrp).ne'
  rw [integral_rpow_neg_sub_fourParamBetaMeasure_eq hrp hrp a b z r,
    show 1 - a * z = α ^ 2 from (Real.sq_sqrt haz.le).symm,
    show 1 - b * z = β ^ 2 from (Real.sq_sqrt hbz.le).symm,
    setIntegral_Ioo_rescaled_moebius hα hβ (r + 1 / 2) (r + 1 / 2) r]
  have hint : ∫ u in Set.Ioo (0 : ℝ) 1,
      u ^ (r + 1 / 2 - 1) * (1 - u) ^ (r + 1 / 2 - 1) *
        (α * u + β * (1 - u)) ^ (r - (r + 1 / 2) - (r + 1 / 2)) *
        (α * (1 - u) + β * u) ^ (-r) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (u * (1 - u)) ^ ((r + 1) - 3 / 2) * (β * u + α * (1 - u)) *
          quadDenom α β u ^ (-(r + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hM₂ : 0 < α * (1 - u) + β * u := quadFactor_right_pos hα hβ (Ioo_subset_Icc_self hu)
    have hM₂p : (α * (1 - u) + β * u) * (α * (1 - u) + β * u) ^ (-(r + 1)) =
        (α * (1 - u) + β * u) ^ (-r) := by
      rw [self_mul_rpow hM₂]; congr 1; ring
    rw [show r + 1 / 2 - 1 = (r + 1) - 3 / 2 by ring,
      show r - (r + 1 / 2) - (r + 1 / 2) = -(r + 1) by ring,
      ← Real.mul_rpow hu.1.le (sub_pos.mpr hu.2).le,
      quadDenom_rpow hα hβ (Ioo_subset_Icc_self hu), ← hM₂p]
    ring
  rw [hint, setIntegral_Ioo_linear_symmetrize (by linarith) hα hβ β α,
    setIntegral_Ioo_quad_folding (by linarith) hα hβ,
    show r + 1 - 1 / 2 = r + 1 / 2 by ring,
    beta_one_half_left_eq_two_rpow_mul_beta_self (r + 1 / 2),
    show 2 * (r + 1 / 2) - 1 = 2 * r by ring,
    show 2 - 2 * (r + 1) = -(2 * r) by ring,
    show 1 - 2 * (r + 1) = -1 - 2 * r by ring,
    show r + 1 / 2 - r = 1 / 2 by ring,
    ← Real.mul_rpow hα.le hβ.le,
    four_div_two_sub_add_two_sqrt_rpow haz hbz r]
  have hαβ : (α * β) ^ (1 / 2 : ℝ) * (α * β) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add (mul_pos hα hβ), add_neg_cancel, Real.rpow_zero]
  have h2r : (2 : ℝ) ^ (-(2 * r)) * (2 : ℝ) ^ (2 * r) = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  have hsum_pow : ((β + α) / 2) * ((α + β) / 2) ^ (-1 - 2 * r) = ((α + β) / 2) ^ (-(2 * r)) := by
    rw [add_comm β α, self_mul_rpow (by positivity)]; congr 1; ring
  calc 1 / beta (r + 1 / 2) (r + 1 / 2) *
        ((α * β) ^ (1 / 2 : ℝ) *
          ((β + α) / 2 *
            ((2 : ℝ) ^ (-(2 * r)) * ((2 : ℝ) ^ (2 * r) * beta (r + 1 / 2) (r + 1 / 2)) *
              (α * β) ^ (-(1 / 2 : ℝ)) * ((α + β) / 2) ^ (-1 - 2 * r))))
      = (1 / beta (r + 1 / 2) (r + 1 / 2) * beta (r + 1 / 2) (r + 1 / 2)) *
          ((α * β) ^ (1 / 2 : ℝ) * (α * β) ^ (-(1 / 2 : ℝ))) *
          ((2 : ℝ) ^ (-(2 * r)) * (2 : ℝ) ^ (2 * r)) *
          ((β + α) / 2 * ((α + β) / 2) ^ (-1 - 2 * r)) := by ring
    _ = ((α + β) / 2) ^ (-(2 * r)) := by
        rw [one_div_mul_cancel hbeta_ne, hαβ, h2r, hsum_pow]; ring

/-- Closed-form expectation of `(1 - z * x) ^ (-m)` under
`fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b` when `1 / 2 < m`, `0 < 1 - a * z`, and
`0 < 1 - b * z` (including `m = 1`, the arcsine distribution). -/
theorem integral_rpow_neg_sub_fourParamBetaMeasure_sub_half {m : ℝ} (hm : 1 / 2 < m) (a b : ℝ)
    {z : ℝ} (haz : 0 < 1 - a * z) (hbz : 0 < 1 - b * z) :
    ∫ x : ℝ, (1 - z * x) ^ (-m) ∂fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b =
      (1 / √(1 - z * (a + b) + a * b * z ^ 2)) *
        (4 / (2 - z * (a + b) + 2 * √(1 - z * (a + b) + a * b * z ^ 2))) ^ (m - 1) := by
  set α : ℝ := √(1 - a * z)
  set β : ℝ := √(1 - b * z)
  have hα : 0 < α := Real.sqrt_pos.mpr haz
  have hβ : 0 < β := Real.sqrt_pos.mpr hbz
  have hmp : 0 < m - 1 / 2 := by linarith
  have hbeta_ne : beta (m - 1 / 2) (m - 1 / 2) ≠ 0 := (beta_pos hmp hmp).ne'
  rw [integral_rpow_neg_sub_fourParamBetaMeasure_eq hmp hmp a b z m,
    show 1 - a * z = α ^ 2 from (Real.sq_sqrt haz.le).symm,
    show 1 - b * z = β ^ 2 from (Real.sq_sqrt hbz.le).symm,
    setIntegral_Ioo_rescaled_moebius hα hβ (m - 1 / 2) (m - 1 / 2) m]
  have hint : ∫ u in Set.Ioo (0 : ℝ) 1,
      u ^ (m - 1 / 2 - 1) * (1 - u) ^ (m - 1 / 2 - 1) *
        (α * u + β * (1 - u)) ^ (m - (m - 1 / 2) - (m - 1 / 2)) *
        (α * (1 - u) + β * u) ^ (-m) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (u * (1 - u)) ^ (m - 3 / 2) * (α * u + β * (1 - u)) * quadDenom α β u ^ (-m) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hM₁ : 0 < α * u + β * (1 - u) := quadFactor_left_pos hα hβ (Ioo_subset_Icc_self hu)
    have hM₁p : (α * u + β * (1 - u)) * (α * u + β * (1 - u)) ^ (-m) =
        (α * u + β * (1 - u)) ^ (1 - m) := by
      rw [self_mul_rpow hM₁, ← sub_eq_add_neg]
    rw [show m - 1 / 2 - 1 = m - 3 / 2 by ring,
      show m - (m - 1 / 2) - (m - 1 / 2) = 1 - m by ring,
      ← Real.mul_rpow hu.1.le (sub_pos.mpr hu.2).le,
      quadDenom_rpow hα hβ (Ioo_subset_Icc_self hu), ← hM₁p]
    ring
  rw [hint, setIntegral_Ioo_linear_symmetrize hm hα hβ α β,
    setIntegral_Ioo_quad_folding hm hα hβ,
    beta_one_half_left_eq_two_rpow_mul_beta_self (m - 1 / 2),
    show 2 * (m - 1 / 2) - 1 = 2 * m - 2 by ring,
    show m - 1 / 2 - m = -(1 / 2) by ring,
    ← Real.mul_rpow hα.le hβ.le,
    mul_comm z (a + b), four_div_two_sub_add_two_sqrt_rpow haz hbz (m - 1),
    show -(2 * (m - 1)) = 2 - 2 * m by ring,
    quad_discriminant_eq_mul_sub, Real.sqrt_mul haz.le]
  have hαβ : (α * β) ^ (-(1 / 2 : ℝ)) * (α * β) ^ (-(1 / 2 : ℝ)) = 1 / (α * β) := by
    rw [← Real.rpow_add (mul_pos hα hβ), show -(1 / 2 : ℝ) + -(1 / 2) = -1 by ring,
      Real.rpow_neg_one, one_div]
  have h2m : (2 : ℝ) ^ (2 - 2 * m) * (2 : ℝ) ^ (2 * m - 2) = 1 := by
    rw [← Real.rpow_add two_pos, show (2 - 2 * m) + (2 * m - 2) = 0 by ring, Real.rpow_zero]
  have hsum_pow : ((α + β) / 2) * ((α + β) / 2) ^ (1 - 2 * m) = ((α + β) / 2) ^ (2 - 2 * m) := by
    rw [self_mul_rpow (by positivity)]; congr 1; ring
  calc 1 / beta (m - 1 / 2) (m - 1 / 2) *
        ((α * β) ^ (-(1 / 2 : ℝ)) *
          ((α + β) / 2 *
            ((2 : ℝ) ^ (2 - 2 * m) * ((2 : ℝ) ^ (2 * m - 2) * beta (m - 1 / 2) (m - 1 / 2)) *
              (α * β) ^ (-(1 / 2 : ℝ)) * ((α + β) / 2) ^ (1 - 2 * m))))
      = (1 / beta (m - 1 / 2) (m - 1 / 2) * beta (m - 1 / 2) (m - 1 / 2)) *
          ((α * β) ^ (-(1 / 2 : ℝ)) * (α * β) ^ (-(1 / 2 : ℝ))) *
          ((2 : ℝ) ^ (2 - 2 * m) * (2 : ℝ) ^ (2 * m - 2)) *
          ((α + β) / 2 * ((α + β) / 2) ^ (1 - 2 * m)) := by ring
    _ = 1 / (α * β) * ((α + β) / 2) ^ (2 - 2 * m) := by
        rw [one_div_mul_cancel hbeta_ne, hαβ, h2m, hsum_pow]; ring

/-- Closed-form expectation of `(1 - z * x) ^ (-m)` under
`fourParamBetaMeasure (m + 1 / 2) (m - 1 / 2) a b` when `1 / 2 < m`, `0 < 1 - a * z`, and
`0 < 1 - b * z`. -/
theorem integral_rpow_neg_sub_fourParamBetaMeasure_add_half_sub_half {m : ℝ} (hm : 1 / 2 < m)
    (a b : ℝ) {z : ℝ} (haz : 0 < 1 - a * z) (hbz : 0 < 1 - b * z) :
    ∫ x : ℝ, (1 - z * x) ^ (-m) ∂fourParamBetaMeasure (m + 1 / 2) (m - 1 / 2) a b =
      (2 / (1 - b * z + √(1 - z * (a + b) + a * b * z ^ 2))) *
        (4 / (2 - z * (a + b) + 2 * √(1 - z * (a + b) + a * b * z ^ 2))) ^ (m - 1) := by
  set α : ℝ := √(1 - a * z)
  set β : ℝ := √(1 - b * z)
  have hα : 0 < α := Real.sqrt_pos.mpr haz
  have hβ : 0 < β := Real.sqrt_pos.mpr hbz
  have hmp_add : 0 < m + 1 / 2 := by linarith
  have hmp_sub : 0 < m - 1 / 2 := by linarith
  have hbeta_shift : beta (m + 1 / 2) (m - 1 / 2) = (1 / 2) * beta (m - 1 / 2) (m - 1 / 2) := by
    have hsum_ne : (m - 1 / 2) + (m - 1 / 2) ≠ 0 := (add_pos hmp_sub hmp_sub).ne'
    rw [show m + 1 / 2 = (m - 1 / 2) + 1 by ring, beta_add_one_left hmp_sub.ne' hsum_ne]
    congr 1; rw [div_eq_div_iff hsum_ne two_ne_zero]; ring
  rw [integral_rpow_neg_sub_fourParamBetaMeasure_eq hmp_add hmp_sub a b z m,
    show 1 - a * z = α ^ 2 from (Real.sq_sqrt haz.le).symm,
    show 1 - b * z = β ^ 2 from (Real.sq_sqrt hbz.le).symm,
    setIntegral_Ioo_rescaled_moebius hα hβ (m + 1 / 2) (m - 1 / 2) m]
  have hint : ∫ u in Set.Ioo (0 : ℝ) 1,
      u ^ (m + 1 / 2 - 1) * (1 - u) ^ (m - 1 / 2 - 1) *
        (α * u + β * (1 - u)) ^ (m - (m + 1 / 2) - (m - 1 / 2)) *
        (α * (1 - u) + β * u) ^ (-m) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (u * (1 - u)) ^ (m - 3 / 2) * (1 * u + 0 * (1 - u)) * quadDenom α β u ^ (-m) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_pow : u * u ^ (m - 3 / 2) = u ^ (m + 1 / 2 - 1) := by
      rw [self_mul_rpow hu.1]; congr 1; ring
    rw [show m - 1 / 2 - 1 = m - 3 / 2 by ring,
      show m - (m + 1 / 2) - (m - 1 / 2) = -m by ring,
      Real.mul_rpow hu.1.le (sub_pos.mpr hu.2).le,
      quadDenom_rpow hα hβ (Ioo_subset_Icc_self hu), ← hu_pow]
    ring
  rw [hint, setIntegral_Ioo_linear_symmetrize hm hα hβ 1 0,
    setIntegral_Ioo_quad_folding hm hα hβ, hbeta_shift,
    beta_one_half_left_eq_two_rpow_mul_beta_self (m - 1 / 2),
    show 2 * (m - 1 / 2) - 1 = 2 * m - 2 by ring,
    show m + 1 / 2 - m = 1 / 2 by ring,
    show m - 1 / 2 - m = -(1 / 2) by ring,
    Real.mul_rpow hα.le hβ.le,
    mul_comm z (a + b), four_div_two_sub_add_two_sqrt_rpow haz hbz (m - 1),
    show -(2 * (m - 1)) = 2 - 2 * m by ring,
    quad_discriminant_eq_mul_sub, Real.sqrt_mul haz.le]
  have hα_cancel : α ^ (1 / 2 : ℝ) * α ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero]
  have hβ_prod : β ^ (-(1 / 2 : ℝ)) * β ^ (-(1 / 2 : ℝ)) = β⁻¹ := by
    rw [← Real.rpow_add hβ, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by ring, Real.rpow_neg_one]
  have h2m : (2 : ℝ) ^ (2 - 2 * m) * (2 : ℝ) ^ (2 * m - 2) = 1 := by
    rw [← Real.rpow_add two_pos, show (2 - 2 * m) + (2 * m - 2) = 0 by ring, Real.rpow_zero]
  have hpref : 2 / (β ^ 2 + α * β) = β⁻¹ * ((α + β) / 2)⁻¹ := by
    field_simp [hβ.ne', (add_pos hα hβ).ne']; ring
  have hsum_step : ((α + β) / 2)⁻¹ * ((α + β) / 2) ^ (2 - 2 * m) =
      ((α + β) / 2) ^ (1 - 2 * m) := by
    rw [← Real.rpow_neg_one ((α + β) / 2), ← Real.rpow_add (by positivity)]; congr 1; ring
  have hbeta_pos : 0 < 1 / 2 * beta (m - 1 / 2) (m - 1 / 2) := by
    linarith [beta_pos hmp_sub hmp_sub]
  rw [hpref, mul_assoc β⁻¹, hsum_step]
  calc 1 / (1 / 2 * beta (m - 1 / 2) (m - 1 / 2)) *
        (α ^ (1 / 2 : ℝ) * β ^ (-(1 / 2 : ℝ)) *
          ((1 + 0) / 2 *
            ((2 : ℝ) ^ (2 - 2 * m) * ((2 : ℝ) ^ (2 * m - 2) * beta (m - 1 / 2) (m - 1 / 2)) *
              (α ^ (-(1 / 2 : ℝ)) * β ^ (-(1 / 2 : ℝ))) * ((α + β) / 2) ^ (1 - 2 * m))))
      = (1 / (1 / 2 * beta (m - 1 / 2) (m - 1 / 2)) * (1 / 2 * beta (m - 1 / 2) (m - 1 / 2))) *
          (α ^ (1 / 2 : ℝ) * α ^ (-(1 / 2 : ℝ))) *
          (β ^ (-(1 / 2 : ℝ)) * β ^ (-(1 / 2 : ℝ))) *
          ((2 : ℝ) ^ (2 - 2 * m) * (2 : ℝ) ^ (2 * m - 2)) *
          ((α + β) / 2) ^ (1 - 2 * m) := by ring
    _ = β⁻¹ * ((α + β) / 2) ^ (1 - 2 * m) := by
        rw [one_div_mul_cancel hbeta_pos.ne', hα_cancel, hβ_prod, h2m]; ring

end Papers.arxiv_1508_01731
