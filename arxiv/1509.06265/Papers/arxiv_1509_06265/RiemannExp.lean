module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarmen Keshishzadeh, Jan Friso Groote,
   "Exact Real Arithmetic with Perturbation Analysis and Proof of Correctness",
   arXiv:1509.06265v1, https://arxiv.org/abs/1509.06265. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1509_06265.Algebraic
public import Papers.arxiv_1509_06265.Defs
public import Papers.arxiv_1509_06265.UsefulFacts

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Riemann-Sum Approximation of the Exponential Function

This module formalizes the Riemann-sum inequalities for the exponential function (Eq. (28),
Eq. (30), Eq. (31)), the sharp repaired base and range-extended exponential
approximation theorems (Theorem 6.1, Theorem 6.2), and concrete standard-Lean-axioms
counterexamples refuting the unrepaired literal statements in `arXiv:1509.06265v1`.

## Main declarations

- `Papers.arxiv_1509_06265.exp_riemann_sum_bounds`: left and right Riemann sum bounds for
  `exp(x) - exp(-x)` (Eq. (28)).
- `Papers.arxiv_1509_06265.exp_riemann_bounds`: two-sided rational-power bounds for `exp(x)`
  (Eq. (30)).
- `Papers.arxiv_1509_06265.exp_riemann_error`: upper bound on the approximation error of
  `(N / (N - 2x))^(N / 2)` (Eq. (31)).
- `Papers.arxiv_1509_06265.thm_base_exp_pos`, `Papers.arxiv_1509_06265.thm_base_exp_neg`:
  sharp repaired Theorem 6.1 requiring `Even N`.
- `Papers.arxiv_1509_06265.thm_extend_exp_pos`, `Papers.arxiv_1509_06265.thm_extend_exp_neg`:
  sharp repaired Theorem 6.2 using `2 * (m / (2^k * n))` in the denominator (for all
  `N`, even or odd).
- `Papers.arxiv_1509_06265.counterexample_base_exp_odd_N`: refutation of literal Theorem 6.1
  when `N` is odd.
- `Papers.arxiv_1509_06265.counterexample_extend_exp_pos`,
  `Papers.arxiv_1509_06265.counterexample_extend_exp_neg`: refutations of literal
  Theorem 6.2 parts i and ii with unscaled `2 * (m / n)` in the denominator.

## Source correspondence

Corresponds to `arXiv:1509.06265v1`:
- `transcendental_func_riemann.tex:6-248` (Eq. (28), Eq. (30), Eq. (31),
  Theorem 6.1, Theorem 6.2)

## Formalization notes

Two repairable errors in `transcendental_func_riemann.tex` are documented with counterexamples and
repaired here:
1. Theorem 6.1 (`transcendental_func_riemann.tex:108-116`) omits `Even N`; for odd `N`, the
   expression `(N / (N - 2m/n))^(N/2)` can be irrational (witnessed by
   `counterexample_base_exp_odd_N`).
2. Theorem 6.2 (`transcendental_func_riemann.tex:219-231`) writes `N - 2m/n` (part i) and
   `N + 2m/n` (part ii) in the denominator instead of `N - 2m/(2^k n)` and `N + 2m/(2^k n)`
   (witnessed by `counterexample_extend_exp_pos` and `counterexample_extend_exp_neg`); no parity
   assumption on `N` is needed since `k ≥ 1` makes `N * 2^(k - 1)` an integer.
-/

public section

namespace Papers.arxiv_1509_06265

/-! ### Elementary helper inequalities -/

private lemma exp_sub_one_bounds (u : ℝ) :
    u ≤ Real.exp u - 1 ∧ Real.exp u - 1 ≤ u * Real.exp u := by
  constructor
  · linarith [Real.add_one_le_exp u]
  · have hneg : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
    have hmul : (-u + 1) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
      mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith

private lemma one_sub_mul_le_rpow {t r : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hr : 1 ≤ r) :
    1 - r * t ≤ (1 - t) ^ r := by
  let g : ℝ → ℝ := fun s ↦ (1 - s) ^ r + r * s
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (r * (1 - (1 - s) ^ (r - 1))) s := by
    intro s hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hbase : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) s :=
      (hasDerivAt_id' s).const_sub (1 : ℝ)
    have hrpow : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ r)
        (-1 * r * (1 - s) ^ (r - 1)) s := by
      convert hbase.rpow_const (Or.inl h1s.ne') using 1
    have hlin : HasDerivAt (fun y : ℝ ↦ r * y) r s := by
      simpa using (hasDerivAt_id' s).const_mul r
    convert hrpow.add hlin using 1
    ring
  have hcont : ContinuousOn g (Set.Icc 0 t) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨hc0, hct⟩, hc⟩ := exists_hasDerivAt_eq_slope g
    (fun s ↦ r * (1 - (1 - s) ^ (r - 1))) ht0 hcont
    (fun s hs ↦ hderiv s ⟨hs.1.le, hs.2.le⟩)
  have h1c_pos : 0 < 1 - c := by linarith
  have h1c_le : 1 - c ≤ 1 := by linarith
  have hpow_le : (1 - c) ^ (r - 1) ≤ 1 :=
    Real.rpow_le_one h1c_pos.le h1c_le (by linarith)
  have hderiv_nonneg : 0 ≤ r * (1 - (1 - c) ^ (r - 1)) :=
    mul_nonneg (by linarith) (by linarith)
  have hslope_nonneg : 0 ≤ (g t - g 0) / (t - 0) := hc ▸ hderiv_nonneg
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0, sub_zero] at hslope_nonneg
  have hgt : 1 ≤ g t := by
    have : 0 ≤ g t - 1 := (div_nonneg_iff.mp hslope_nonneg).resolve_right
      (by intro h; linarith) |>.1
    linarith
  linarith [show g t = (1 - t) ^ r + r * t from rfl]

/-! ### Exact-argument Riemann sum bounds (Eq. (28), Eq. (30)) -/

/-- Left and right Riemann sum bounds for `∫_{-x}^{x} e^t dt = e^x - e^{-x}` (Eq. (28)). -/
theorem exp_riemann_sum_bounds {x : ℝ} {N : ℕ} (hx : 0 < x) (hN : 0 < N) :
    (∑ i ∈ Finset.range N, (2 * x / N) * Real.exp (-x + (2 * x / N) * i)) ≤
      Real.exp x - Real.exp (-x) ∧
    Real.exp x - Real.exp (-x) ≤
      ∑ i ∈ Finset.Icc 1 N, (2 * x / N) * Real.exp (-x + (2 * x / N) * i) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  set u : ℝ := 2 * x / (N : ℝ)
  have hu : 0 < u := div_pos (by linarith) hNr
  have ⟨hlo, hhi⟩ := exp_sub_one_bounds u
  have hexp_gt : 1 < Real.exp u := by linarith [Real.add_one_le_exp u]
  have hden_pos : 0 < Real.exp u - 1 := by linarith
  have hNu : (N : ℝ) * u = 2 * x := by
    simp only [u]
    field_simp [hNr.ne']
  have hpow : (Real.exp u) ^ N = Real.exp (2 * x) := by
    rw [← Real.exp_nat_mul, hNu]
  have hgeom :
      ∑ i ∈ Finset.range N, (Real.exp u) ^ i = (Real.exp (2 * x) - 1) / (Real.exp u - 1) := by
    rw [geom_sum_eq (ne_of_gt hexp_gt), hpow]
  have hsum_left :
      ∑ i ∈ Finset.range N, u * Real.exp (-x + u * i) =
        u * Real.exp (-x) * ((Real.exp (2 * x) - 1) / (Real.exp u - 1)) := by
    rw [← hgeom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm u (i : ℝ), Real.exp_add, Real.exp_nat_mul]
    ring
  have hsum_right :
      ∑ i ∈ Finset.Icc 1 N, u * Real.exp (-x + u * i) =
        u * Real.exp (-x) * Real.exp u * ((Real.exp (2 * x) - 1) / (Real.exp u - 1)) := by
    have hshift :
        ∑ i ∈ Finset.Icc 1 N, u * Real.exp (-x + u * i) =
          ∑ i ∈ Finset.range N, u * Real.exp (-x + u * ((i + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        simp only [Finset.mem_range]
        omega
      · intro i hi j hj hij
        simp only [Finset.mem_Icc] at hi hj
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        have h1 : i - 1 + 1 = i := by omega
        rw [h1]
    rw [hshift, ← hgeom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp_eq : -x + u * ((i + 1 : ℕ) : ℝ) = -x + u + (i : ℝ) * u := by
      push_cast
      ring
    rw [hexp_eq, Real.exp_add, Real.exp_add, ← Real.exp_nat_mul]
    ring
  have hdiff : Real.exp x - Real.exp (-x) = Real.exp (-x) * (Real.exp (2 * x) - 1) := by
    rw [mul_sub, ← Real.exp_add, mul_one]
    congr 2
    ring
  have h2x_pos : 0 < Real.exp (2 * x) - 1 := by
    have : (1 : ℝ) < Real.exp (2 * x) := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hexp_neg_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  constructor
  · rw [hsum_left, hdiff]
    have hfrac : u / (Real.exp u - 1) ≤ 1 := (div_le_one hden_pos).mpr hlo
    have hrw : u * Real.exp (-x) * ((Real.exp (2 * x) - 1) / (Real.exp u - 1)) =
        (u / (Real.exp u - 1)) * (Real.exp (-x) * (Real.exp (2 * x) - 1)) := by
      field_simp [hden_pos.ne']
    rw [hrw]
    nlinarith [mul_pos hexp_neg_pos h2x_pos]
  · rw [hsum_right, hdiff]
    have hfrac : 1 ≤ u * Real.exp u / (Real.exp u - 1) := (one_le_div hden_pos).mpr hhi
    have hrw : u * Real.exp (-x) * Real.exp u * ((Real.exp (2 * x) - 1) / (Real.exp u - 1)) =
        (u * Real.exp u / (Real.exp u - 1)) * (Real.exp (-x) * (Real.exp (2 * x) - 1)) := by
      field_simp [hden_pos.ne']
    rw [hrw]
    nlinarith [mul_pos hexp_neg_pos h2x_pos]

/-- Two-sided Riemann-sum exponential bounds (Eq. (30)):
for `x > 0` and `N > 2x`, `(1 + 2x / N)^(N / 2) ≤ e^x ≤ (N / (N - 2x))^(N / 2)`. -/
theorem exp_riemann_bounds {x : ℝ} {N : ℕ} (hx : 0 < x) (hNx : 2 * x < (N : ℝ)) :
    (1 + 2 * x / N) ^ ((N : ℝ) / 2) ≤ Real.exp x ∧
    Real.exp x ≤ ((N : ℝ) / (N - 2 * x)) ^ ((N : ℝ) / 2) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by linarith
  have hden : 0 < (N : ℝ) - 2 * x := by linarith
  set u : ℝ := 2 * x / (N : ℝ)
  have hu : 0 < u := div_pos (by linarith) hNr
  have ⟨hlo, hhi⟩ := exp_sub_one_bounds u
  have hexp_rpow : (Real.exp u) ^ ((N : ℝ) / 2) = Real.exp x := by
    rw [← Real.exp_mul]
    congr 1
    simp only [u]
    field_simp [hNr.ne']
  constructor
  · have h1 : 1 + u ≤ Real.exp u := by linarith
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
    rwa [hexp_rpow] at hpow
  · have h2 : Real.exp u ≤ (N : ℝ) / ((N : ℝ) - 2 * x) := by
      have h1mu : (1 - u) * Real.exp u ≤ 1 := by linarith
      have h1mu_eq : 1 - u = ((N : ℝ) - 2 * x) / (N : ℝ) := by
        simp only [u]
        field_simp [hNr.ne']
      rw [h1mu_eq] at h1mu
      rw [le_div_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_right h1mu hNr.le
      have hcancel : ((N : ℝ) - 2 * x) / (N : ℝ) * Real.exp u * (N : ℝ) =
          Real.exp u * ((N : ℝ) - 2 * x) := by
        field_simp [hNr.ne']
      linarith
    have hpow := Real.rpow_le_rpow (Real.exp_pos u).le h2
      (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
    rwa [hexp_rpow] at hpow

/-- Error estimate for the upper Riemann-sum exponential approximation (Eq. (31)):
for `x > 0`, `2 ≤ N`, and `2x < N`,
`|(N / (N - 2x))^(N / 2) - e^x| ≤ (2x^2 / N) * (N / (N - 2x))^(N / 2)`. -/
theorem exp_riemann_error {x : ℝ} {N : ℕ} (hx : 0 < x) (hN2 : 2 ≤ N) (hNx : 2 * x < (N : ℝ)) :
    |((N : ℝ) / (N - 2 * x)) ^ ((N : ℝ) / 2) - Real.exp x| ≤
      (2 * x ^ 2 / N) * ((N : ℝ) / (N - 2 * x)) ^ ((N : ℝ) / 2) := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hden : 0 < (N : ℝ) - 2 * x := by linarith
  have ⟨hlo, hhi⟩ := exp_riemann_bounds hx hNx
  set A : ℝ := (N : ℝ) / ((N : ℝ) - 2 * x)
  set B : ℝ := 1 + 2 * x / (N : ℝ)
  set r : ℝ := (N : ℝ) / 2
  have hApos : 0 < A := div_pos hNpos hden
  have hBpos : 0 < B := by positivity
  have hr1 : 1 ≤ r := by simp only [r]; linarith
  have hAr_pos : 0 < A ^ r := Real.rpow_pos_of_pos hApos r
  rw [abs_of_nonneg (sub_nonneg.mpr hhi)]
  set t : ℝ := 4 * x ^ 2 / (N : ℝ) ^ 2
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    simp only [t]
    rw [div_lt_one (by positivity)]
    nlinarith
  have hBA : B / A = 1 - t := by
    simp only [A, B, t]
    field_simp [hNpos.ne', hden.ne']
    ring
  have hbern : 1 - r * t ≤ (1 - t) ^ r := one_sub_mul_le_rpow ht0 ht1 hr1
  have hrt : r * t = 2 * x ^ 2 / (N : ℝ) := by
    simp only [r, t]
    field_simp [hNpos.ne']
    ring
  have hfact : A ^ r - B ^ r = A ^ r * (1 - (1 - t) ^ r) := by
    rw [← hBA, Real.div_rpow hBpos.le hApos.le]
    field_simp [hAr_pos.ne']
  calc A ^ r - Real.exp x
      ≤ A ^ r - B ^ r := sub_le_sub_left hlo _
    _ = A ^ r * (1 - (1 - t) ^ r) := hfact
    _ ≤ A ^ r * (r * t) := by
        apply mul_le_mul_of_nonneg_left _ hAr_pos.le
        linarith
    _ = (2 * x ^ 2 / N) * A ^ r := by rw [hrt]; ring

/-! ### Base exponential theorem (Theorem 6.1) -/

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h := (exp_riemann_bounds (x := (1 : ℝ) / 2) (N := 4) (by norm_num) (by norm_num)).2
  have hexp_lt : Real.exp ((1 : ℝ) / 2) < 2 := by
    have h4 : ((4 : ℕ) : ℝ) / ((4 : ℕ) - 2 * ((1 : ℝ) / 2)) = 4 / 3 := by norm_num
    have he2 : ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) := by norm_num
    rw [h4, he2, Real.rpow_natCast] at h
    linarith [show ((4 : ℝ) / 3) ^ 2 < 2 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
  rwa [Real.log_exp] at hlog

private lemma exp_base_part1_bound {N p : ℕ} (hN : (2 : ℝ) ^ (((p : ℝ) + 11) / 3) < (N : ℝ)) :
    (8 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 4)) ^ ((N : ℝ) / 2) <
      1 / (2 : ℝ) ^ ((p : ℝ) - 2 * Real.logb 2 ((N : ℝ) / 2)) := by
  have hN_gt_12 : (12 : ℝ) < (N : ℝ) := by
    have h11 : ((11 : ℝ) / 3) ≤ ((p : ℝ) + 11) / 3 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      linarith
    have hpow_le : (2 : ℝ) ^ ((11 : ℝ) / 3) ≤ (2 : ℝ) ^ (((p : ℝ) + 11) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h11
    have h12_lt : (12 : ℝ) < (2 : ℝ) ^ ((11 : ℝ) / 3) := by
      by_contra hle
      push Not at hle
      have hcube := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 3)
      rw [← Real.rpow_mul (by norm_num),
        show ((11 : ℝ) / 3) * 3 = (11 : ℕ) by norm_num, Real.rpow_natCast,
        show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at hcube
      norm_num at hcube
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN4pos : (0 : ℝ) < (N : ℝ) - 4 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlhs_pos : 0 < (8 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 4)) ^ ((N : ℝ) / 2) := by
    positivity
  set E : ℝ := (p : ℝ) - 2 * Real.logb 2 ((N : ℝ) / 2)
  have hrhs_eq : 1 / (2 : ℝ) ^ E = (2 : ℝ) ^ (-E) := by
    rw [Real.rpow_neg (by norm_num), one_div]
  rw [hrhs_eq]
  -- Compare base-2 logarithms of both sides
  have hlog_lhs :
      Real.logb 2 ((8 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 4)) ^ ((N : ℝ) / 2)) =
        3 - Real.logb 2 (N : ℝ) +
          ((N : ℝ) / 2) * Real.logb 2 (1 + 4 / ((N : ℝ) - 4)) := by
    have hfrac : (N : ℝ) / ((N : ℝ) - 4) = 1 + 4 / ((N : ℝ) - 4) := by
      field_simp [hN4pos.ne']
      ring
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_div (by norm_num) hNpos.ne',
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity), hfrac]
    have hlog8 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      ring
    rw [hlog8]
  have hln_ub : Real.logb 2 (1 + 4 / ((N : ℝ) - 4)) < 8 / ((N : ℝ) - 4) := by
    have hy0 : 0 < 4 / ((N : ℝ) - 4) := by positivity
    have hprop := prop_ln_bounds hy0
    have h2 : (4 / ((N : ℝ) - 4)) / Real.log 2 < 8 / ((N : ℝ) - 4) := by
      have hhalf := half_lt_log_two
      rw [div_lt_iff₀ hlog2_pos]
      have hpos' : 0 < 8 / ((N : ℝ) - 4) := by positivity
      have h48 : 4 / ((N : ℝ) - 4) = 8 / ((N : ℝ) - 4) * (1 / 2) := by ring
      have hmul := mul_lt_mul_of_pos_left hhalf hpos'
      linarith
    exact hprop.trans_lt h2
  have hN_log : ((p : ℝ) + 11) / 3 < Real.logb 2 (N : ℝ) := by
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hN
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  have hlog_half : Real.logb 2 ((N : ℝ) / 2) = Real.logb 2 (N : ℝ) - 1 := by
    rw [Real.logb_div hNpos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have hterm : ((N : ℝ) / 2) * (8 / ((N : ℝ) - 4)) = 4 + 16 / ((N : ℝ) - 4) := by
    field_simp [hN4pos.ne']
    ring
  have h16 : 16 / ((N : ℝ) - 4) < 2 := by
    rw [div_lt_iff₀ hN4pos]
    linarith
  have hlog_lt :
      Real.logb 2 ((8 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 4)) ^ ((N : ℝ) / 2)) < -E := by
    rw [hlog_lhs]
    have hmul : ((N : ℝ) / 2) * Real.logb 2 (1 + 4 / ((N : ℝ) - 4)) <
        ((N : ℝ) / 2) * (8 / ((N : ℝ) - 4)) :=
      mul_lt_mul_of_pos_left hln_ub (by positivity)
    simp only [E]
    linarith
  have hrpow_lt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog_lt
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hlhs_pos] at hrpow_lt

/-- Theorem 6.1 (positive branch, repaired with `Even N`):
if `x` is represented by `(m, n, p)` with `0 < m / n < 1`, `N` is even with `2^((p + 11)/3) < N`,
and `2 * ⌈log₂(N / 2)⌉₊ + 3 ≤ p`, then `e^x` is represented at precision
`p - 2 * ⌈log₂(N / 2)⌉₊ - 3` by `(N / (N - 2m/n))^(N / 2)`. -/
theorem thm_base_exp_pos {x : ℝ} {m n : ℤ} {p N : ℕ}
    (hx : Represents x m n p)
    (hpos : 0 < (m : ℝ) / n) (hlt : (m : ℝ) / n < 1)
    (hN_even : Even N)
    (hN : (2 : ℝ) ^ (((p : ℝ) + 11) / 3) < (N : ℝ))
    (hp : 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 3 ≤ p) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = ((N : ℝ) / (N - 2 * ((m : ℝ) / n))) ^ (N / 2) ∧
      Represents (Real.exp x) m' n' (p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 3) := by
  set a : ℝ := (m : ℝ) / n
  set k : ℕ := N / 2
  set c : ℕ := Nat.ceil (Real.logb 2 ((N : ℝ) / 2))
  have hk_eq : (N : ℝ) / 2 = (k : ℝ) := by
    obtain ⟨j, rfl⟩ := hN_even
    have hj : (j + j) / 2 = j := by omega
    simp only [k, hj]
    push_cast
    ring
  have hN_gt_8 : (8 : ℝ) < (N : ℝ) := by
    have h3 : (3 : ℝ) < ((p : ℝ) + 11) / 3 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      linarith
    have hlt' : (2 : ℝ) ^ (3 : ℝ) < (2 : ℝ) ^ (((p : ℝ) + 11) / 3) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h3
    linarith [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
  have hN_ge_9 : 9 ≤ N := by
    have : (8 : ℕ) < N := by exact_mod_cast hN_gt_8
    omega
  have hk_ge_1 : 1 ≤ k := by omega
  have hN_ge_2 : 2 ≤ N := by omega
  have hx_pos : 0 < x := hx.pos_of_div_pos hpos
  have hx_lt_2 : x < 2 := by
    have hhi := (hx.relApprox.bounds_of_pos hpos).2
    have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    have hdiv : 1 / (2 : ℝ) ^ p ≤ 1 := div_le_one_of_le₀ h1p (by positivity)
    nlinarith
  have hNx : 2 * x < (N : ℝ) := by linarith
  have hNa_pos : 0 < (N : ℝ) - 2 * a := by linarith
  have hNx_pos : 0 < (N : ℝ) - 2 * x := by linarith
  have hN4_pos : 0 < (N : ℝ) - 4 := by linarith
  set q : ℝ := ((N : ℝ) / ((N : ℝ) - 2 * a)) ^ k
  set z : ℝ := ((N : ℝ) / ((N : ℝ) - 2 * x)) ^ k
  have hbase_gt_1 : 1 < (N : ℝ) / ((N : ℝ) - 2 * a) := by
    rw [one_lt_div hNa_pos]
    linarith
  have hq_gt_1 : 1 < q := one_lt_pow₀ hbase_gt_1 (by omega)
  have hq_pos : 0 < q := by linarith
  -- Part 1 (Eq. (34)): `|e^x - z| < |q| / 2^(p - 2c - 2)`
  have hpart1 : |Real.exp x - z| < |q| / (2 : ℝ) ^ (p - 2 * c - 2) := by
    have herr := exp_riemann_error hx_pos hN_ge_2 hNx
    rw [hk_eq, Real.rpow_natCast] at herr
    have hmono1 : 2 * x ^ 2 / (N : ℝ) ≤ 8 / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith
    have hmono2 : z ≤ ((N : ℝ) / ((N : ℝ) - 4)) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_left (by linarith) hN4_pos (by linarith)
    have hstep1 : |Real.exp x - z| ≤ (8 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 4)) ^ k := by
      rw [abs_sub_comm]
      calc |z - Real.exp x|
          ≤ (2 * x ^ 2 / (N : ℝ)) * z := herr
        _ ≤ (8 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 4)) ^ k :=
            mul_le_mul hmono1 hmono2 (by positivity) (by positivity)
    have hstep2 := exp_base_part1_bound hN
    conv_lhs at hstep2 => rw [hk_eq, Real.rpow_natCast]
    have hceil_le : ((p - 2 * c - 2 : ℕ) : ℝ) ≤ (p : ℝ) - 2 * Real.logb 2 ((N : ℝ) / 2) := by
      have hcast : ((p - 2 * c - 2 : ℕ) : ℝ) = (p : ℝ) - 2 * (c : ℝ) - 2 := by
        have hle : 2 * c + 2 ≤ p := by omega
        have hsub : p - 2 * c - 2 = p - (2 * c + 2) := by omega
        rw [hsub, Nat.cast_sub hle]
        push_cast
        ring
      have hlog_le : Real.logb 2 ((N : ℝ) / 2) ≤ (c : ℝ) := Nat.le_ceil _
      linarith
    have hpow_le : (2 : ℝ) ^ (p - 2 * c - 2) ≤
        (2 : ℝ) ^ ((p : ℝ) - 2 * Real.logb 2 ((N : ℝ) / 2)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_le
    have hdiv_le : 1 / (2 : ℝ) ^ ((p : ℝ) - 2 * Real.logb 2 ((N : ℝ) / 2)) ≤
        1 / (2 : ℝ) ^ (p - 2 * c - 2) :=
      one_div_le_one_div_of_le (by positivity) hpow_le
    have hdiv_lt : 1 / (2 : ℝ) ^ (p - 2 * c - 2) < |q| / (2 : ℝ) ^ (p - 2 * c - 2) := by
      rw [abs_of_pos hq_pos]
      exact div_lt_div_of_pos_right hq_gt_1 (by positivity)
    linarith
  -- Part 2 (Eq. (35)): `|z - q| < |q| / 2^(p - 2c - 2)`
  have hpart2 : |z - q| < |q| / (2 : ℝ) ^ (p - 2 * c - 2) := by
    have hneg2 : RelApprox (-2 * x) (-2 * a) p :=
      hx.relApprox.mul_const_left (by norm_num : (-2 : ℝ) ≠ 0)
    have hselfN : RelApprox (N : ℝ) (N : ℝ) p := relApprox_self (by linarith) p
    have hdiff_sign : (N : ℝ) * (-2 * a) < 0 := by nlinarith
    have habs_ne : |(N : ℝ)| ≠ |-2 * a| := by
      rw [abs_of_pos (by linarith : (0 : ℝ) < (N : ℝ)),
        abs_of_neg (by linarith : -2 * a < 0)]
      linarith
    have hadd_prec : addDiffPrecision (N : ℝ) (-2 * a) ≤ ((1 : ℕ) : ℝ) := by
      have hmax : 0 < max |(N : ℝ)| |-2 * a| :=
        lt_max_of_lt_left (abs_pos.mpr (by linarith))
      rw [addDiffPrecision_eq_logb_add_div_sub hmax habs_ne]
      rw [abs_of_pos (by linarith : (0 : ℝ) < (N : ℝ)),
        abs_of_neg (by linarith : -2 * a < 0)]
      have hsub_pos : 0 < (N : ℝ) - -(-2 * a) := by linarith
      have hnum_pos : 0 < (N : ℝ) + -(-2 * a) := by linarith
      rw [abs_of_pos hsub_pos]
      have hfrac_le : ((N : ℝ) + -(-2 * a)) / ((N : ℝ) - -(-2 * a)) ≤ 2 := by
        rw [div_le_iff₀ hsub_pos]
        linarith
      calc Real.logb 2 (((N : ℝ) + -(-2 * a)) / ((N : ℝ) - -(-2 * a)))
          ≤ Real.logb 2 2 :=
            Real.logb_le_logb_of_le (by norm_num) (div_pos hnum_pos hsub_pos) hfrac_le
        _ = ((1 : ℕ) : ℝ) := by simp [Real.logb_self_eq_one]
    have hden_approx : RelApprox ((N : ℝ) - 2 * x) ((N : ℝ) - 2 * a) (p - 1) := by
      have h := relApprox_add_diff_sign hdiff_sign habs_ne (by omega : 1 ≤ p) hadd_prec
        hselfN hneg2
      simpa [sub_eq_add_neg] using h
    have hinv_approx : RelApprox (((N : ℝ) - 2 * x)⁻¹) (((N : ℝ) - 2 * a)⁻¹) (p - 2) := by
      have h := relApprox_inv (by omega : 1 ≤ p - 1) hden_approx
      simpa [show p - 1 - 1 = p - 2 by omega] using h
    have hfrac_approx : RelApprox ((N : ℝ) / ((N : ℝ) - 2 * x))
        ((N : ℝ) / ((N : ℝ) - 2 * a)) (p - 2) := by
      have h := hinv_approx.mul_const_left (by linarith : (N : ℝ) ≠ 0)
      simpa [div_eq_mul_inv] using h
    have hc_eq : Nat.ceil (Real.logb 2 (k : ℝ)) = c := by rw [← hk_eq]
    have hpow_approx := relApprox_pow hk_ge_1 (by rw [hc_eq]; omega : 2 * Nat.ceil
      (Real.logb 2 (k : ℝ)) ≤ p - 2) hfrac_approx
    rw [hc_eq, show p - 2 - 2 * c = p - 2 * c - 2 by omega] at hpow_approx
    exact hpow_approx.abs_sub_lt
  -- Combine via triangle inequality and extract rational representation
  have htri : RelApprox (Real.exp x) q (p - 2 * c - 3) := by
    have hsucc : p - 2 * c - 3 + 1 = p - 2 * c - 2 := by omega
    exact RelApprox.of_triangle hq_pos.ne' (by rwa [hsucc]) (by rwa [hsucc])
  let rQ : ℚ := ((N : ℚ) / ((N : ℚ) - 2 * ((m : ℚ) / (n : ℚ)))) ^ k
  have hrQ_cast : (rQ : ℝ) = q := by
    simp only [rQ, q, a]
    push_cast
    rfl
  rw [← hrQ_cast] at htri
  obtain ⟨m', n', hmn', hrep⟩ := htri.exists_represents_of_rat
  exact ⟨m', n', by rw [hmn', hrQ_cast], hrep⟩

/-- Theorem 6.1 (negative branch, repaired with `Even N`):
if `x` is represented by `(m, n, p)` with `-1 < m / n < 0`, `N` is even with `2^((p + 11)/3) < N`,
and `2 * ⌈log₂(N / 2)⌉₊ + 4 ≤ p`, then `e^x` is represented at precision
`p - 2 * ⌈log₂(N / 2)⌉₊ - 4` by `((N / (N + 2m/n))^(N / 2))⁻¹`. -/
theorem thm_base_exp_neg {x : ℝ} {m n : ℤ} {p N : ℕ}
    (hx : Represents x m n p)
    (hgt : -1 < (m : ℝ) / n) (hneg : (m : ℝ) / n < 0)
    (hN_even : Even N)
    (hN : (2 : ℝ) ^ (((p : ℝ) + 11) / 3) < (N : ℝ))
    (hp : 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 4 ≤ p) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = (((N : ℝ) / (N + 2 * ((m : ℝ) / n))) ^ (N / 2))⁻¹ ∧
      Represents (Real.exp x) m' n' (p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 4) := by
  have hneg_rep : Represents (-x) (-m) n p := thm_unary_neg hx
  have hneg_div : ((-m : ℤ) : ℝ) / n = -((m : ℝ) / n) := by push_cast; ring
  have hpos' : 0 < ((-m : ℤ) : ℝ) / n := by rw [hneg_div]; linarith
  have hlt' : ((-m : ℤ) : ℝ) / n < 1 := by rw [hneg_div]; linarith
  obtain ⟨m₁, n₁, hval₁, hrep₁⟩ :=
    thm_base_exp_pos hneg_rep hpos' hlt' hN_even hN (by omega)
  have hinv := thm_inverse (by omega : 1 ≤ p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 3) hrep₁
  have hexp_inv : (Real.exp (-x))⁻¹ = Real.exp x := by rw [Real.exp_neg, inv_inv]
  have hprec : p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 3 - 1 =
      p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 4 := by omega
  rw [hexp_inv, hprec] at hinv
  refine ⟨n₁, m₁, ?_, hinv⟩
  rw [← inv_div, hval₁, hneg_div]
  ring_nf

/-! ### Range-extended exponential theorem (Theorem 6.2, repaired) -/

private lemma nat_ceil_logb_two_pow (k : ℕ) :
    Nat.ceil (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) = k := by
  have hlog : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog, Nat.ceil_natCast]

/-- Theorem 6.2 (positive branch, sharp repair):
if `x` is represented by `(m, n, p)` with `1 ≤ |m / n|`, `|m / (2^k * n)| < 1`, `m / n > 0`,
`2^((p + 11)/3) < N`, and `2 * ⌈log₂(N / 2)⌉₊ + 2k + 3 ≤ p`, then `e^x` is represented at precision
`p - 2 * ⌈log₂(N / 2)⌉₊ - 2k - 3` by `(N / (N - 2 * (m / (2^k * n)))) ^ (N * 2^(k - 1))`. -/
theorem thm_extend_exp_pos {x : ℝ} {m n : ℤ} {p k N : ℕ}
    (hx : Represents x m n p)
    (hge : 1 ≤ |(m : ℝ) / n|)
    (hk : |(m : ℝ) / ((2 : ℝ) ^ k * n)| < 1)
    (hpos : 0 < (m : ℝ) / n)
    (hN : (2 : ℝ) ^ (((p : ℝ) + 11) / 3) < (N : ℝ))
    (hp : 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 2 * k + 3 ≤ p) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' =
        ((N : ℝ) / (N - 2 * ((m : ℝ) / ((2 : ℝ) ^ k * n)))) ^ (N * 2 ^ (k - 1)) ∧
      Represents (Real.exp x) m' n'
        (p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 2 * k - 3) := by
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp only [pow_zero, one_mul] at hk
    linarith
  have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  set x' : ℝ := x / (2 : ℝ) ^ k
  set a : ℝ := (m : ℝ) / ((2 : ℝ) ^ k * n)
  set c : ℕ := Nat.ceil (Real.logb 2 ((N : ℝ) / 2))
  set M : ℕ := N * 2 ^ (k - 1)
  have hdiv_eq' : ((m : ℝ) / n) / (2 : ℝ) ^ k = a := by
    simp only [a]
    rw [div_div, mul_comm (n : ℝ) ((2 : ℝ) ^ k)]
  have hscaled_rel : RelApprox x' a p := by
    rw [← hdiv_eq']
    exact hx.relApprox.div_const h2k_ne
  have ha_pos : 0 < a := by
    rw [← hdiv_eq']
    exact div_pos hpos (by positivity)
  have ha_lt_1 : a < 1 := (abs_lt.mp hk).2
  have hN_gt_8 : (8 : ℝ) < (N : ℝ) := by
    have h3 : (3 : ℝ) < ((p : ℝ) + 11) / 3 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      linarith
    have hlt' : (2 : ℝ) ^ (3 : ℝ) < (2 : ℝ) ^ (((p : ℝ) + 11) / 3) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h3
    linarith [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
  have hN_ge_9 : 9 ≤ N := by
    have : (8 : ℕ) < N := by exact_mod_cast hN_gt_8
    omega
  have hN_ge_2 : 2 ≤ N := by omega
  have hx'_pos : 0 < x' := hscaled_rel.pos_of_pos ha_pos
  have hx'_lt_2 : x' < 2 := by
    have hhi := (hscaled_rel.bounds_of_pos ha_pos).2
    have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    have hdiv : 1 / (2 : ℝ) ^ p ≤ 1 := div_le_one_of_le₀ h1p (by positivity)
    nlinarith
  have hNx : 2 * x' < (N : ℝ) := by linarith
  have hNa_pos : 0 < (N : ℝ) - 2 * a := by linarith
  have hNx_pos : 0 < (N : ℝ) - 2 * x' := by linarith
  have hN4_pos : 0 < (N : ℝ) - 4 := by linarith
  have hM_ge_1 : 1 ≤ M := Nat.mul_pos (by omega) (by positivity)
  have hM_cast : (M : ℝ) = ((N : ℝ) / 2) * (2 : ℝ) ^ k := by
    have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    simp only [M]
    push_cast
    rw [h2k]
    ring
  have hceil_M : Nat.ceil (Real.logb 2 (M : ℝ)) = c + k := by
    have hlogM : Real.logb 2 (M : ℝ) = Real.logb 2 ((N : ℝ) / 2) + (k : ℝ) := by
      rw [hM_cast, Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hlogM]
    exact le_antisymm
      (Nat.ceil_le.mpr (by push_cast; linarith [Nat.le_ceil (Real.logb 2 ((N : ℝ) / 2))]))
      (by
        have hle := Nat.le_ceil (Real.logb 2 ((N : ℝ) / 2) + (k : ℝ))
        have hge_k : k ≤ Nat.ceil (Real.logb 2 ((N : ℝ) / 2) + (k : ℝ)) := by
          have : (k : ℝ) ≤ (Nat.ceil (Real.logb 2 ((N : ℝ) / 2) + (k : ℝ)) : ℝ) := by
            have h0 : 0 ≤ Real.logb 2 ((N : ℝ) / 2) :=
              Real.logb_nonneg (by norm_num) (by linarith)
            linarith
          exact_mod_cast this
        have hc_le : c ≤ Nat.ceil (Real.logb 2 ((N : ℝ) / 2) + (k : ℝ)) - k := by
          apply Nat.ceil_le.mpr
          rw [Nat.cast_sub hge_k]
          linarith
        omega)
  set B : ℝ := ((N : ℝ) / ((N : ℝ) - 2 * x')) ^ ((N : ℝ) / 2)
  set z : ℝ := ((N : ℝ) / ((N : ℝ) - 2 * x')) ^ M
  set q : ℝ := ((N : ℝ) / ((N : ℝ) - 2 * a)) ^ M
  have hbase_a_gt_1 : 1 < (N : ℝ) / ((N : ℝ) - 2 * a) := by
    rw [one_lt_div hNa_pos]; linarith
  have hbase_x_gt_1 : 1 < (N : ℝ) / ((N : ℝ) - 2 * x') := by
    rw [one_lt_div hNx_pos]; linarith
  have hq_pos : 0 < q := pow_pos (by linarith) M
  have hB_gt_1 : 1 < B := Real.one_lt_rpow hbase_x_gt_1 (by positivity)
  have hB_pos : 0 < B := by linarith
  have hB_pow : B ^ (2 ^ k) = z := by
    simp only [B, z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k by push_cast; rfl, ← hM_cast, Real.rpow_natCast]
  have hexp_pow : (Real.exp x') ^ (2 ^ k) = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [x']
    push_cast
    field_simp [h2k_ne]
  -- Part 2: `RelApprox z q (p - 2c - 2k - 2)`
  have hpart2_rel : RelApprox z q (p - 2 * c - 2 * k - 2) := by
    have hneg2 : RelApprox (-2 * x') (-2 * a) p :=
      hscaled_rel.mul_const_left (by norm_num : (-2 : ℝ) ≠ 0)
    have hselfN : RelApprox (N : ℝ) (N : ℝ) p := relApprox_self (by linarith) p
    have hdiff_sign : (N : ℝ) * (-2 * a) < 0 := by nlinarith
    have habs_ne : |(N : ℝ)| ≠ |-2 * a| := by
      rw [abs_of_pos (by linarith : (0 : ℝ) < (N : ℝ)),
        abs_of_neg (by linarith : -2 * a < 0)]
      linarith
    have hadd_prec : addDiffPrecision (N : ℝ) (-2 * a) ≤ ((1 : ℕ) : ℝ) := by
      have hmax : 0 < max |(N : ℝ)| |-2 * a| :=
        lt_max_of_lt_left (abs_pos.mpr (by linarith))
      rw [addDiffPrecision_eq_logb_add_div_sub hmax habs_ne,
        abs_of_pos (by linarith : (0 : ℝ) < (N : ℝ)),
        abs_of_neg (by linarith : -2 * a < 0)]
      have hsub_pos : 0 < (N : ℝ) - -(-2 * a) := by linarith
      have hnum_pos : 0 < (N : ℝ) + -(-2 * a) := by linarith
      rw [abs_of_pos hsub_pos]
      have hfrac_le : ((N : ℝ) + -(-2 * a)) / ((N : ℝ) - -(-2 * a)) ≤ 2 := by
        rw [div_le_iff₀ hsub_pos]; linarith
      calc Real.logb 2 (((N : ℝ) + -(-2 * a)) / ((N : ℝ) - -(-2 * a)))
          ≤ Real.logb 2 2 :=
            Real.logb_le_logb_of_le (by norm_num) (div_pos hnum_pos hsub_pos) hfrac_le
        _ = ((1 : ℕ) : ℝ) := by simp [Real.logb_self_eq_one]
    have hden_approx : RelApprox ((N : ℝ) - 2 * x') ((N : ℝ) - 2 * a) (p - 1) := by
      have h := relApprox_add_diff_sign hdiff_sign habs_ne (by omega : 1 ≤ p) hadd_prec
        hselfN hneg2
      simpa [sub_eq_add_neg] using h
    have hinv_approx : RelApprox (((N : ℝ) - 2 * x')⁻¹) (((N : ℝ) - 2 * a)⁻¹) (p - 2) := by
      have h := relApprox_inv (by omega : 1 ≤ p - 1) hden_approx
      simpa [show p - 1 - 1 = p - 2 by omega] using h
    have hfrac_approx : RelApprox ((N : ℝ) / ((N : ℝ) - 2 * x'))
        ((N : ℝ) / ((N : ℝ) - 2 * a)) (p - 2) := by
      have h := hinv_approx.mul_const_left (by linarith : (N : ℝ) ≠ 0)
      simpa [div_eq_mul_inv] using h
    have hpow := relApprox_pow hM_ge_1 (by rw [hceil_M]; omega) hfrac_approx
    rw [hceil_M, show p - 2 - 2 * (c + k) = p - 2 * c - 2 * k - 2 by omega] at hpow
    exact hpow
  -- Part 1: `|e^x - z| < |q| / 2^(p - 2c - 2k - 2)`
  have hpart1 : |Real.exp x - z| < |q| / (2 : ℝ) ^ (p - 2 * c - 2 * k - 2) := by
    have herr := exp_riemann_error hx'_pos hN_ge_2 hNx
    have hmono1 : 2 * x' ^ 2 / (N : ℝ) ≤ 8 / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith
    have hmono2 : B ≤ ((N : ℝ) / ((N : ℝ) - 4)) ^ ((N : ℝ) / 2) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact div_le_div_of_nonneg_left (by linarith) hN4_pos (by linarith)
    have hstep1 :
        |Real.exp x' - B| ≤ (8 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 4)) ^ ((N : ℝ) / 2) := by
      rw [abs_sub_comm]
      calc |B - Real.exp x'|
          ≤ (2 * x' ^ 2 / (N : ℝ)) * B := herr
        _ ≤ (8 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 4)) ^ ((N : ℝ) / 2) :=
            mul_le_mul hmono1 hmono2 (by positivity) (by positivity)
    have hstep2 := exp_base_part1_bound hN
    have hceil_le : ((p - 2 * c - 1 : ℕ) : ℝ) ≤ (p : ℝ) - 2 * Real.logb 2 ((N : ℝ) / 2) := by
      have hcast : ((p - 2 * c - 1 : ℕ) : ℝ) = (p : ℝ) - 2 * (c : ℝ) - 1 := by
        have hle : 2 * c + 1 ≤ p := by omega
        have hsub : p - 2 * c - 1 = p - (2 * c + 1) := by omega
        rw [hsub, Nat.cast_sub hle]
        push_cast
        ring
      have hlog_le : Real.logb 2 ((N : ℝ) / 2) ≤ (c : ℝ) := Nat.le_ceil _
      linarith
    have hpow_le : (2 : ℝ) ^ (p - 2 * c - 1) ≤
        (2 : ℝ) ^ ((p : ℝ) - 2 * Real.logb 2 ((N : ℝ) / 2)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_le
    have hdiv_le : 1 / (2 : ℝ) ^ ((p : ℝ) - 2 * Real.logb 2 ((N : ℝ) / 2)) ≤
        1 / (2 : ℝ) ^ (p - 2 * c - 1) :=
      one_div_le_one_div_of_le (by positivity) hpow_le
    have hbase_rel : RelApprox (Real.exp x') B (p - 2 * c - 1) := by
      refine relApprox_iff.mpr ⟨hB_pos.ne', ?_⟩
      rw [abs_of_pos hB_pos]
      have hdiv_lt : 1 / (2 : ℝ) ^ (p - 2 * c - 1) < B / (2 : ℝ) ^ (p - 2 * c - 1) :=
        div_lt_div_of_pos_right hB_gt_1 (by positivity)
      linarith
    have hpow_rel := relApprox_pow (k := 2 ^ k) Nat.one_le_two_pow
      (by rw [nat_ceil_logb_two_pow]; omega) hbase_rel
    rw [nat_ceil_logb_two_pow, hexp_pow, hB_pow,
      show p - 2 * c - 1 - 2 * k = p - 2 * c - 2 * k - 1 by omega] at hpow_rel
    have hz_pos : 0 < z := pow_pos (by linarith) M
    have hz_lt_2q : z < 2 * q := by
      have hhi := (hpart2_rel.bounds_of_pos hq_pos).2
      have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 2 * c - 2 * k - 2) := one_le_pow₀ (by norm_num)
      have hdiv : 1 / (2 : ℝ) ^ (p - 2 * c - 2 * k - 2) ≤ 1 := div_le_one_of_le₀ h1p (by positivity)
      nlinarith
    have hpow_abs := hpow_rel.abs_sub_lt
    rw [abs_of_pos hz_pos] at hpow_abs
    rw [abs_of_pos hq_pos]
    have hpow_succ : (2 : ℝ) ^ (p - 2 * c - 2 * k - 1) =
        2 * (2 : ℝ) ^ (p - 2 * c - 2 * k - 2) := by
      rw [show p - 2 * c - 2 * k - 1 = (p - 2 * c - 2 * k - 2) + 1 by omega, pow_succ, mul_comm]
    calc |Real.exp x - z|
        < z / (2 : ℝ) ^ (p - 2 * c - 2 * k - 1) := hpow_abs
      _ < (2 * q) / (2 : ℝ) ^ (p - 2 * c - 2 * k - 1) :=
          div_lt_div_of_pos_right hz_lt_2q (by positivity)
      _ = q / (2 : ℝ) ^ (p - 2 * c - 2 * k - 2) := by rw [hpow_succ]; ring
  -- Combine via triangle inequality and extract rational representation
  have htri : RelApprox (Real.exp x) q (p - 2 * c - 2 * k - 3) := by
    have hsucc : p - 2 * c - 2 * k - 3 + 1 = p - 2 * c - 2 * k - 2 := by omega
    exact RelApprox.of_triangle hq_pos.ne' (by rwa [hsucc])
      (by rw [hsucc]; exact hpart2_rel.abs_sub_lt)
  let rQ : ℚ := ((N : ℚ) / ((N : ℚ) - 2 * ((m : ℚ) / ((2 : ℚ) ^ k * (n : ℚ))))) ^ M
  have hrQ_cast : (rQ : ℝ) = q := by
    simp only [rQ, q, a]
    push_cast
    rfl
  rw [← hrQ_cast] at htri
  obtain ⟨m', n', hmn', hrep⟩ := htri.exists_represents_of_rat
  exact ⟨m', n', by rw [hmn', hrQ_cast], hrep⟩

/-- Theorem 6.2 (negative branch, sharp repair):
if `x` is represented by `(m, n, p)` with `1 ≤ |m / n|`, `|m / (2^k * n)| < 1`, `m / n < 0`,
`2^((p + 11)/3) < N`, and `2 * ⌈log₂(N / 2)⌉₊ + 2k + 4 ≤ p`, then `e^x` is represented at precision
`p - 2 * ⌈log₂(N / 2)⌉₊ - 2k - 4` by `((N / (N + 2 * (m / (2^k * n)))) ^ (N * 2^(k - 1)))⁻¹`. -/
theorem thm_extend_exp_neg {x : ℝ} {m n : ℤ} {p k N : ℕ}
    (hx : Represents x m n p)
    (hge : 1 ≤ |(m : ℝ) / n|)
    (hk : |(m : ℝ) / ((2 : ℝ) ^ k * n)| < 1)
    (hneg : (m : ℝ) / n < 0)
    (hN : (2 : ℝ) ^ (((p : ℝ) + 11) / 3) < (N : ℝ))
    (hp : 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 2 * k + 4 ≤ p) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' =
        (((N : ℝ) / (N + 2 * ((m : ℝ) / ((2 : ℝ) ^ k * n)))) ^ (N * 2 ^ (k - 1)))⁻¹ ∧
      Represents (Real.exp x) m' n'
        (p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 2 * k - 4) := by
  have hneg_rep : Represents (-x) (-m) n p := thm_unary_neg hx
  have hneg_div : ((-m : ℤ) : ℝ) / n = -((m : ℝ) / n) := by push_cast; ring
  have hneg_scaled : ((-m : ℤ) : ℝ) / ((2 : ℝ) ^ k * n) = -((m : ℝ) / ((2 : ℝ) ^ k * n)) := by
    push_cast; ring
  have hge' : 1 ≤ |((-m : ℤ) : ℝ) / n| := by rw [hneg_div, abs_neg]; exact hge
  have hk' : |((-m : ℤ) : ℝ) / ((2 : ℝ) ^ k * n)| < 1 := by rw [hneg_scaled, abs_neg]; exact hk
  have hpos' : 0 < ((-m : ℤ) : ℝ) / n := by rw [hneg_div]; linarith
  obtain ⟨m₁, n₁, hval₁, hrep₁⟩ :=
    thm_extend_exp_pos hneg_rep hge' hk' hpos' hN (by omega)
  have hinv := thm_inverse
    (by omega : 1 ≤ p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 2 * k - 3) hrep₁
  have hexp_inv : (Real.exp (-x))⁻¹ = Real.exp x := by rw [Real.exp_neg, inv_inv]
  have hprec : p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 2 * k - 3 - 1 =
      p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 2 * k - 4 := by omega
  rw [hexp_inv, hprec] at hinv
  refine ⟨n₁, m₁, ?_, hinv⟩
  rw [← inv_div, hval₁, hneg_scaled]
  ring_nf

/-! ### Counterexamples refuting unrepaired literal statements (see `README.md`) -/

private lemma not_rat_of_odd_pow_div {N : ℕ} (hN_odd : Odd N) (hN_ge : 2 ≤ N)
    (hval_even : (N - 1).factorization 2 = 1) (hval_odd : N.factorization 2 = 0)
    {m' n' : ℤ} (hm' : m' ≠ 0) (hn' : n' ≠ 0)
    (hrat : (m' : ℝ) / n' = ((N : ℝ) / ((N : ℝ) - 1)) ^ ((N : ℝ) / 2)) : False := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNm1_nat : 1 ≤ N - 1 := by omega
  have hNm1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    rw [← hNm1_cast]
    positivity
  have hsq : ((m' : ℝ) / n') ^ 2 = ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ N := by
    rw [hrat, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (div_nonneg hN_pos.le hNm1_pos.le)]
    have hexp : ((N : ℝ) / 2) * (2 : ℕ) = (N : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast, hNm1_cast]
  have hcross_real : (m' : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ^ N = (n' : ℝ) ^ 2 * (N : ℝ) ^ N := by
    have hn'r : (n' : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hn')
    have hNm1r : ((N - 1 : ℕ) : ℝ) ^ N ≠ 0 := pow_ne_zero N (by positivity)
    rw [div_pow, div_pow, div_eq_div_iff hn'r hNm1r] at hsq
    rw [hsq, mul_comm]
  have hcross_int : m' ^ 2 * ((N - 1 : ℕ) : ℤ) ^ N = n' ^ 2 * (N : ℤ) ^ N := by
    exact_mod_cast hcross_real
  have hcross_nat : m'.natAbs ^ 2 * (N - 1) ^ N = n'.natAbs ^ 2 * N ^ N := by
    have h1 : ((m'.natAbs ^ 2 * (N - 1) ^ N : ℕ) : ℤ) =
        ((n'.natAbs ^ 2 * N ^ N : ℕ) : ℤ) := by
      push_cast
      simpa [Int.natAbs_sq] using hcross_int
    exact_mod_cast h1
  have ha_ne : m'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm'
  have hb_ne : n'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn'
  have hv := congrArg (fun t : ℕ ↦ t.factorization 2) hcross_nat
  simp only [Nat.factorization_mul (pow_ne_zero 2 ha_ne) (pow_ne_zero N (by omega : N - 1 ≠ 0)),
    Nat.factorization_mul (pow_ne_zero 2 hb_ne) (pow_ne_zero N (by omega : N ≠ 0)),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
  rw [hval_even, hval_odd] at hv
  obtain ⟨k, rfl⟩ := hN_odd
  omega

/-- Counterexample to literal Theorem 6.1 without the parity condition `Even N`:
for `x = 1/2`, `m = 1`, `n = 2`, `p = 30`, and odd `N = 13007`, all stated hypotheses hold
(with output precision `1`), yet `(13007 / 13006)^(13007 / 2)` is irrational (its square has odd
2-adic valuation) so no integers `m', n'` satisfy `m' / n' = (N / (N - 2m/n))^(N/2)`. -/
theorem counterexample_base_exp_odd_N :
    ∃ (x : ℝ) (m n : ℤ) (p N : ℕ),
      Represents x m n p ∧
      0 < (m : ℝ) / n ∧ (m : ℝ) / n < 1 ∧
      (2 : ℝ) ^ (((p : ℝ) + 11) / 3) < (N : ℝ) ∧
      2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 3 ≤ p ∧
      ¬ ∃ m' n' : ℤ,
        (m' : ℝ) / n' = ((N : ℝ) / (N - 2 * ((m : ℝ) / n))) ^ ((N : ℝ) / 2) ∧
        Represents (Real.exp x) m' n'
          (p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 3) := by
  refine ⟨1 / 2, 1, 2, 30, 13007, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
    norm_num
  · have hcube : ((2 : ℝ) ^ (((30 : ℝ) + 11) / 3)) ^ (3 : ℝ) < (13007 : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      have hexp : (((30 : ℝ) + 11) / 3) * 3 = (41 : ℕ) := by norm_num
      have h3 : (3 : ℝ) = (3 : ℕ) := by norm_num
      rw [hexp, h3, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    by_contra hle
    push Not at hle
    have hpow := Real.rpow_le_rpow (by norm_num) hle (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  · have hceil : Nat.ceil (Real.logb 2 (((13007 : ℕ) : ℝ) / 2)) ≤ 13 := by
      rw [Nat.ceil_le]
      have hle : ((13007 : ℕ) : ℝ) / 2 ≤ (2 : ℝ) ^ (13 : ℕ) := by norm_num
      calc Real.logb 2 (((13007 : ℕ) : ℝ) / 2)
          ≤ Real.logb 2 ((2 : ℝ) ^ (13 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) hle
        _ = (13 : ℕ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    omega
  · rintro ⟨m', n', hrat, hrep⟩
    have hf13006 : (13007 - 1 : ℕ).factorization 2 = 1 := by
      have hprod : (13007 - 1 : ℕ) = 2 * 6503 := by norm_num
      rw [hprod, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply]
      have h2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
      have h6503 : (6503 : ℕ).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      omega
    have hf13007 : (13007 : ℕ).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    have hbase : ((13007 : ℕ) : ℝ) / ((13007 : ℕ) - 2 * (((1 : ℤ) : ℝ) / (2 : ℤ))) =
        ((13007 : ℕ) : ℝ) / (((13007 : ℕ) : ℝ) - 1) := by norm_num
    rw [hbase] at hrat
    exact not_rat_of_odd_pow_div ⟨6503, by norm_num⟩ (by omega) hf13006 hf13007
      hrep.m_ne_zero hrep.n_ne_zero hrat

private lemma contra_extend_exp_pos {N : ℕ} (hN_even : Even N) (hN2 : 2 < N)
    {m' n' : ℤ}
    (hrat : (m' : ℝ) / n' = ((N : ℝ) / ((N : ℝ) - 2)) ^ N)
    (hrep : Represents (Real.exp 1) m' n' 1) : False := by
  have hN2r : (2 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
  set q : ℝ := ((N : ℝ) / ((N : ℝ) - 2)) ^ N
  have hq_pos : 0 < q := pow_pos (div_pos (by linarith) (by linarith)) N
  have hrel : RelApprox (Real.exp 1) q 1 := hrat ▸ hrep.relApprox
  have hlo := (hrel.bounds_of_pos hq_pos).1
  have hq_lt : q < 2 * Real.exp 1 := by
    have hhalf1 : (1 : ℝ) - 1 / (2 : ℝ) ^ (1 : ℕ) = 1 / 2 := by norm_num
    rw [hhalf1] at hlo
    linarith
  obtain ⟨j, rfl⟩ := hN_even
  have hbd := (exp_riemann_bounds (x := 1) (N := j + j) (by norm_num) (by linarith)).2
  have hhalf : ((j + j : ℕ) : ℝ) / 2 = (j : ℕ) := by
    push_cast
    ring
  rw [hhalf, Real.rpow_natCast] at hbd
  have hq_ge : (Real.exp 1) ^ 2 ≤ q := by
    have hexp : j + j = j * 2 := by omega
    have hmul1 : ((j + j : ℕ) : ℝ) - 2 * 1 = ((j + j : ℕ) : ℝ) - 2 := by ring
    rw [hmul1] at hbd
    simpa only [q, hexp, pow_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le hbd 2
  have he_gt_2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h2e_lt : 2 * Real.exp 1 < (Real.exp 1) ^ 2 := by
    nlinarith [Real.exp_pos 1]
  exact lt_asymm (hq_ge.trans_lt hq_lt) h2e_lt

/-- Counterexample to literal Theorem 6.2 part i with unscaled denominator `N - 2m/n`:
for `x = 1`, `m = 1`, `n = 1`, `p = 36`, `k = 1`, and `N = 65536`, all hypotheses hold (including
`Even N` and output precision `1`), yet `(65536 / 65534)^65536 ≥ e^2 > 2e`, contradicting
`|e - q| < q / 2`. -/
theorem counterexample_extend_exp_pos :
    ∃ (x : ℝ) (m n : ℤ) (p k N : ℕ),
      Represents x m n p ∧
      1 ≤ |(m : ℝ) / n| ∧
      |(m : ℝ) / ((2 : ℝ) ^ k * n)| < 1 ∧
      0 < (m : ℝ) / n ∧
      Even N ∧
      (2 : ℝ) ^ (((p : ℝ) + 11) / 3) < (N : ℝ) ∧
      2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 2 * k + 3 ≤ p ∧
      ¬ ∃ m' n' : ℤ,
        (m' : ℝ) / n' =
          ((N : ℝ) / (N - 2 * ((m : ℝ) / n))) ^ (N * 2 ^ (k - 1)) ∧
        Represents (Real.exp x) m' n'
          (p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 2 * k - 3) := by
  have hceil15 : Nat.ceil (Real.logb 2 ((65536 : ℝ) / 2)) = 15 := by
    have h32768 : (65536 : ℝ) / 2 = (2 : ℝ) ^ (15 : ℕ) := by norm_num
    rw [h32768, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.ceil_natCast]
  refine ⟨1, 1, 1, 36, 1, 65536, ?_, by norm_num, by norm_num, by norm_num,
    ⟨32768, rfl⟩, ?_, ?_, ?_⟩
  · refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
    norm_num
  · have hlt : (((36 : ℝ) + 11) / 3) < (16 : ℝ) := by norm_num
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    have h16 : (2 : ℝ) ^ (16 : ℝ) = (65536 : ℝ) := by
      rw [show (16 : ℝ) = (16 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  · rw [show ((65536 : ℕ) : ℝ) = (65536 : ℝ) by norm_num, hceil15]
    omega
  · rintro ⟨m', n', hrat, hrep⟩
    rw [show ((65536 : ℕ) : ℝ) = (65536 : ℝ) by norm_num, hceil15] at hrep
    have hprec : 36 - 2 * 15 - 2 * 1 - 3 = 1 := by omega
    rw [hprec] at hrep
    have hbase : ((65536 : ℕ) : ℝ) / ((65536 : ℕ) - 2 * (((1 : ℤ) : ℝ) / (1 : ℤ))) =
        ((65536 : ℕ) : ℝ) / (((65536 : ℕ) : ℝ) - 2) := by norm_num
    have hexp : 65536 * 2 ^ (1 - 1) = 65536 := by norm_num
    rw [hbase, hexp] at hrat
    exact contra_extend_exp_pos ⟨32768, rfl⟩ (by omega) hrat hrep

private lemma contra_extend_exp_neg {N : ℕ} (hN_even : Even N) (hN2 : 2 < N)
    {m' n' : ℤ}
    (hrat : (m' : ℝ) / n' = (((N : ℝ) / ((N : ℝ) - 2)) ^ N)⁻¹)
    (hrep : Represents (Real.exp (-1)) m' n' 1) : False := by
  have hN2r : (2 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
  set q : ℝ := (((N : ℝ) / ((N : ℝ) - 2)) ^ N)⁻¹
  have hq_pos : 0 < q := inv_pos.mpr (pow_pos (div_pos (by linarith) (by linarith)) N)
  have hrel : RelApprox (Real.exp (-1)) q 1 := hrat ▸ hrep.relApprox
  have hhi := (hrel.bounds_of_pos hq_pos).2
  obtain ⟨j, rfl⟩ := hN_even
  have hbd := (exp_riemann_bounds (x := 1) (N := j + j) (by norm_num) (by linarith)).2
  have hhalf : ((j + j : ℕ) : ℝ) / 2 = (j : ℕ) := by
    push_cast
    ring
  rw [hhalf, Real.rpow_natCast] at hbd
  have hden_ge : (Real.exp 1) ^ 2 ≤ (((j + j : ℕ) : ℝ) / (((j + j : ℕ) : ℝ) - 2)) ^ (j + j) := by
    have hexp : j + j = j * 2 := by omega
    have hmul1 : ((j + j : ℕ) : ℝ) - 2 * 1 = ((j + j : ℕ) : ℝ) - 2 := by ring
    rw [hmul1] at hbd
    simpa only [hexp, pow_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le hbd 2
  have hq_le : q ≤ ((Real.exp 1) ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos (Real.exp_pos 1) 2) hden_ge
  have hhi' : Real.exp (-1) < q * (3 / 2) := by
    have h32 : (1 : ℝ) + 1 / (2 : ℝ) ^ (1 : ℕ) = 3 / 2 := by norm_num
    rwa [h32] at hhi
  have he_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hlt_inv : (Real.exp 1)⁻¹ < ((Real.exp 1) ^ 2)⁻¹ * (3 / 2) := by
    rw [← he_inv]
    exact hhi'.trans_le (mul_le_mul_of_nonneg_right hq_le (by norm_num))
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul := mul_lt_mul_of_pos_left hlt_inv (pow_pos he_pos 2)
  have hlhs : (Real.exp 1) ^ 2 * (Real.exp 1)⁻¹ = Real.exp 1 := by
    field_simp [he_pos.ne']
  have hrhs : (Real.exp 1) ^ 2 * (((Real.exp 1) ^ 2)⁻¹ * (3 / 2)) = 3 / 2 := by
    field_simp [he_pos.ne']
  rw [hlhs, hrhs] at hmul
  have he_gt_2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  linarith

/-- Counterexample to literal Theorem 6.2 part ii with unscaled denominator `N + 2m/n`:
for `x = -1`, `m = -1`, `n = 1`, `p = 39`, `k = 1`, and `N = 131072`, all hypotheses hold
(including `Even N`, strict `2^((39 + 11)/3) < 131072`, and output precision `1`), yet
`((131072 / 131070)^131072)⁻¹ ≤ e^{-2} < (2/3) e^{-1}`, contradicting
`|e^{-1} - q| < q / 2`. -/
theorem counterexample_extend_exp_neg :
    ∃ (x : ℝ) (m n : ℤ) (p k N : ℕ),
      Represents x m n p ∧
      1 ≤ |(m : ℝ) / n| ∧
      |(m : ℝ) / ((2 : ℝ) ^ k * n)| < 1 ∧
      (m : ℝ) / n < 0 ∧
      Even N ∧
      (2 : ℝ) ^ (((p : ℝ) + 11) / 3) < (N : ℝ) ∧
      2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 2 * k + 4 ≤ p ∧
      ¬ ∃ m' n' : ℤ,
        (m' : ℝ) / n' =
          (((N : ℝ) / (N + 2 * ((m : ℝ) / n))) ^ (N * 2 ^ (k - 1)))⁻¹ ∧
        Represents (Real.exp x) m' n'
          (p - 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) - 2 * k - 4) := by
  have hceil16 : Nat.ceil (Real.logb 2 ((131072 : ℝ) / 2)) = 16 := by
    have h65536 : (131072 : ℝ) / 2 = (2 : ℝ) ^ (16 : ℕ) := by norm_num
    rw [h65536, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.ceil_natCast]
  refine ⟨-1, -1, 1, 39, 1, 131072, ?_, by norm_num, by norm_num, by norm_num,
    ⟨65536, rfl⟩, ?_, ?_, ?_⟩
  · refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
    norm_num
  · have hlt : (((39 : ℝ) + 11) / 3) < (17 : ℝ) := by norm_num
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    have h17 : (2 : ℝ) ^ (17 : ℝ) = (131072 : ℝ) := by
      rw [show (17 : ℝ) = (17 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  · rw [show ((131072 : ℕ) : ℝ) = (131072 : ℝ) by norm_num, hceil16]
    omega
  · rintro ⟨m', n', hrat, hrep⟩
    rw [show ((131072 : ℕ) : ℝ) = (131072 : ℝ) by norm_num, hceil16] at hrep
    have hprec : 39 - 2 * 16 - 2 * 1 - 4 = 1 := by omega
    rw [hprec] at hrep
    have hbase : ((131072 : ℕ) : ℝ) / ((131072 : ℕ) + 2 * (((-1 : ℤ) : ℝ) / (1 : ℤ))) =
        ((131072 : ℕ) : ℝ) / (((131072 : ℕ) : ℝ) - 2) := by norm_num
    have hexp : 131072 * 2 ^ (1 - 1) = 131072 := by norm_num
    rw [hbase, hexp] at hrat
    exact contra_extend_exp_neg ⟨65536, rfl⟩ (by omega) hrat hrep

end Papers.arxiv_1509_06265
