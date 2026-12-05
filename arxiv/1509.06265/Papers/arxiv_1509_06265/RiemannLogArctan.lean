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

public import Papers.arxiv_1509_06265.Defs
public import Papers.arxiv_1509_06265.UsefulFacts
public import Papers.arxiv_1509_06265.Algebraic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Riemann-Sum Approximations for Natural Logarithm and Arctangent

This module formalizes the exact-argument Riemann-sum bounds and representation theorems for the
natural logarithm (Section 6.2, Theorem 6.3) and arctangent (Section 6.3, Theorem 6.4) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1509_06265.ln_riemann_bounds`: lower and upper Riemann-sum bounds for `Real.log`
  (`transcendental_func_riemann.tex:369`).
- `Papers.arxiv_1509_06265.ln_riemann_error`: absolute error bound Eq. (44)
  (`transcendental_func_riemann.tex:374-378`).
- `Papers.arxiv_1509_06265.thm_ln_gt_one_of_le`, `Papers.arxiv_1509_06265.thm_ln_gt_one`,
  `Papers.arxiv_1509_06265.thm_ln_lt_one`: Theorem 6.3, parts i and ii
  (`transcendental_func_riemann.tex:381-478`).
- `Papers.arxiv_1509_06265.arctan_riemann_bounds`: lower and upper Riemann-sum bounds for
  `Real.arctan` (`transcendental_func_riemann.tex:606`).
- `Papers.arxiv_1509_06265.arctan_riemann_error`: absolute error bound
  Eq. (52) (`transcendental_func_riemann.tex:611-613`).
- `Papers.arxiv_1509_06265.thm_arctan`: Theorem 6.4
  (`transcendental_func_riemann.tex:617-716`).

## Source correspondence

Corresponds to `arXiv:1509.06265v1`:
- `transcendental_func_riemann.tex:292-478` (Section 6.2, Eq. (44), Theorem 6.3)
- `transcendental_func_riemann.tex:527-716` (Section 6.3, Eq. (52),
  Theorem 6.4)

## Formalization notes

None in this module. Natural-number precision guards (`j + 4 ≤ p`, `j + 5 ≤ p`, `6 ≤ p`) ensure
output precisions belong to `ℕ` per Definition 1.
-/

public section

namespace Papers.arxiv_1509_06265

/-! ### Index-shifting helper for finite sums -/

private lemma sum_Icc_one_eq_sum_range_succ (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, f i = ∑ i ∈ Finset.range N, f (i + 1) := by
  have hset : Finset.Icc 1 N = (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hk1, hkN⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hset, Finset.sum_map]
  rfl

/-! ### Exact-argument Riemann-sum bounds for `ln` (Section 6.2) -/

private lemma ln_grid_pos {x : ℝ} (hx : 0 < x) {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ N) :
    0 < 1 + (i : ℝ) / N * (x - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hiN : (i : ℝ) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hi)
  have hi0 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
  have hrew : 1 + (i : ℝ) / N * (x - 1) = (1 - (i : ℝ) / N) * 1 + ((i : ℝ) / N) * x := by ring
  rw [hrew]
  rcases eq_or_lt_of_le hi0 with h0 | hpos
  · rw [← h0]; linarith
  · nlinarith

/-- Exact-argument lower and upper Riemann-sum bounds for `ln(x)`: for `x > 0` and `N ≥ 1`,
`lnSumLower x N ≤ Real.log x ≤ lnSumUpper x N`. -/
theorem ln_riemann_bounds {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    lnSumLower x N ≤ Real.log x ∧ Real.log x ≤ lnSumUpper x N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let t : ℕ → ℝ := fun i ↦ 1 + (i : ℝ) / N * (x - 1)
  have ht_pos : ∀ i ≤ N, 0 < t i := fun i hi ↦ ln_grid_pos hx hN hi
  have ht_zero : t 0 = 1 := by simp [t]
  have ht_N : t N = x := by
    simp only [t]
    field_simp [hNpos.ne']
    ring
  have ht_step : ∀ i : ℕ, t (i + 1) - t i = (x - 1) / N := by
    intro i
    simp only [t, Nat.cast_add, Nat.cast_one]
    field_simp [hNpos.ne']
    ring
  have htelescope :
      ∑ i ∈ Finset.range N, (Real.log (t (i + 1)) - Real.log (t i)) = Real.log x := by
    rw [Finset.sum_range_sub (fun i ↦ Real.log (t i)), ht_N, ht_zero, Real.log_one, sub_zero]
  constructor
  · rw [lnSumLower_def, sum_Icc_one_eq_sum_range_succ, Finset.mul_sum, ← htelescope]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have hti : 0 < t i := ht_pos i hiN.le
    have hti1 : 0 < t (i + 1) := ht_pos (i + 1) hiN
    have hlog := Real.log_le_sub_one_of_pos (div_pos hti hti1)
    rw [Real.log_div hti.ne' hti1.ne'] at hlog
    have hsub : t i / t (i + 1) - 1 = -(((x - 1) / N) * (1 / t (i + 1))) := by
      have hstep : (t (i + 1) - t i) * (N : ℝ) = x - 1 := by
        rw [ht_step i]
        field_simp [hNpos.ne']
      field_simp [hti1.ne', hNpos.ne']
      linarith
    rw [hsub] at hlog
    change ((x - 1) / N) * (1 / t (i + 1)) ≤ Real.log (t (i + 1)) - Real.log (t i)
    linarith
  · rw [lnSumUpper_def, Finset.mul_sum, ← htelescope]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have hti : 0 < t i := ht_pos i hiN.le
    have hti1 : 0 < t (i + 1) := ht_pos (i + 1) hiN
    have hlog := Real.log_le_sub_one_of_pos (div_pos hti1 hti)
    rw [Real.log_div hti1.ne' hti.ne'] at hlog
    have hsub : t (i + 1) / t i - 1 = ((x - 1) / N) * (1 / t i) := by
      have hstep : (t (i + 1) - t i) * (N : ℝ) = x - 1 := by
        rw [ht_step i]
        field_simp [hNpos.ne']
      field_simp [hti.ne', hNpos.ne']
      linarith
    rw [hsub] at hlog
    exact hlog

/-- Exact-argument Riemann-sum error bound for `ln(x)` (Eq. (44)):
for `x > 0` and `N ≥ 1`, `|lnSumUpper x N - Real.log x| ≤ (x - 1)^2 / (N * x)`. -/
theorem ln_riemann_error {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    |lnSumUpper x N - Real.log x| ≤ (x - 1) ^ 2 / ((N : ℝ) * x) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have ⟨hlo, hhi⟩ := ln_riemann_bounds hx hN
  rw [abs_of_nonneg (sub_nonneg.mpr hhi)]
  have hdiff : lnSumUpper x N - lnSumLower x N = (x - 1) ^ 2 / ((N : ℝ) * x) := by
    rw [lnSumUpper_def, lnSumLower_def, sum_Icc_one_eq_sum_range_succ, ← mul_sub,
      ← Finset.sum_sub_distrib]
    let f : ℕ → ℝ := fun i ↦ 1 / (1 + (i : ℝ) / N * (x - 1))
    change ((x - 1) / N) * ∑ i ∈ Finset.range N, (f i - f (i + 1)) = _
    rw [Finset.sum_range_sub' f N]
    have hf0 : f 0 = 1 := by simp [f]
    have hfN : f N = 1 / x := by
      simp only [f]
      have h1 : 1 + (N : ℝ) / N * (x - 1) = x := by
        field_simp [hNpos.ne']
        ring
      rw [h1]
    rw [hf0, hfN]
    field_simp [hNpos.ne', hx.ne']
  linarith

/-! ### Logarithm approximation theorem (Theorem 6.3) -/

private lemma addDiffPrecision_eq_logb_inv_of_gt_one {m n : ℤ} (hgt : 1 < (m : ℝ) / n) :
    addDiffPrecision ((m : ℝ) / n) (-1) =
      Real.logb 2 ((1 + (n : ℝ) / m) / (1 - (n : ℝ) / m)) := by
  have hqpos : 0 < (m : ℝ) / n := by linarith
  have hmin : min |(m : ℝ) / n| |(-1 : ℝ)| = 1 := by
    rw [abs_of_pos hqpos, abs_neg, abs_one]
    exact min_eq_right hgt.le
  have hmax : max |(m : ℝ) / n| |(-1 : ℝ)| = (m : ℝ) / n := by
    rw [abs_of_pos hqpos, abs_neg, abs_one]
    exact max_eq_left hgt.le
  rw [addDiffPrecision_def, hmin, hmax, one_div, inv_div]

private lemma sq_sub_one_div_le_three_halves {x q : ℝ} (hq : 1 < q)
    (hx_lo : 1 / 2 ≤ x) (hx_hi : x ≤ 3 * q / 2) :
    (x - 1) ^ 2 / x ≤ 3 * q / 2 := by
  have hxpos : 0 < x := by linarith
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : (x - 1) ^ 2 / x ≤ 1 / 2 := by
      rw [div_le_iff₀ hxpos]
      nlinarith
    linarith
  · have h1 : (x - 1) ^ 2 / x ≤ x := by
      rw [div_le_iff₀ hxpos]
      nlinarith
    linarith

private lemma lnSumUpper_gt_div_of_gt_one {q : ℝ} (hq : 1 < q) {N : ℕ} (hN : 1 ≤ N) :
    (q - 1) / q < lnSumUpper q N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hqpos : 0 < q := by linarith
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum : (N : ℝ) * (1 / q) <
      ∑ i ∈ Finset.range N, 1 / (1 + (i : ℝ) / N * (q - 1)) := by
    have hconst : (N : ℝ) * (1 / q) = ∑ _i ∈ Finset.range N, (1 / q) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ ?_
    have hiN : (i : ℝ) < (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    have hfrac : (i : ℝ) / N < 1 := (div_lt_one hNpos).mpr hiN
    have hden_pos : 0 < 1 + (i : ℝ) / N * (q - 1) := by
      have : (0 : ℝ) ≤ (i : ℝ) / N * (q - 1) := by positivity
      linarith
    have hden_lt : 1 + (i : ℝ) / N * (q - 1) < q := by nlinarith
    exact one_div_lt_one_div_of_lt hden_pos hden_lt
  rw [lnSumUpper_def]
  have hmul := mul_lt_mul_of_pos_left hsum (div_pos (by linarith : 0 < q - 1) hNpos)
  have hlhs : ((q - 1) / N) * ((N : ℝ) * (1 / q)) = (q - 1) / q := by
    field_simp [hNpos.ne', hqpos.ne']
  rwa [hlhs] at hmul

private lemma relApprox_lnSumUpper {x q : ℝ} {p j N : ℕ}
    (hx : RelApprox x q p) (hq : 1 < q) (hN : 1 ≤ N)
    (hj : addDiffPrecision q (-1) ≤ (j : ℝ)) (hp : j + 4 ≤ p) :
    RelApprox (lnSumUpper x N) (lnSumUpper q N) (p - j - 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsub : RelApprox (x - 1) (q - 1) (p - j) := by
    have hab : q * (-1) < 0 := by linarith
    have hne : |q| ≠ |(-1 : ℝ)| := by
      rw [abs_of_pos (by linarith : 0 < q), abs_neg, abs_one]
      exact hq.ne'
    have h1 := relApprox_add_diff_sign hab hne (by omega : j ≤ p)
      hj hx (relApprox_self (by norm_num : (-1 : ℝ) ≠ 0) p)
    simpa [sub_eq_add_neg] using h1
  have hstep : RelApprox ((x - 1) / N) ((q - 1) / N) (p - j) := hsub.div_const hNne
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum := relApprox_finset_sum_of_pos hne
    (f := fun i ↦ ((x - 1) / N) * (1 / (1 + (i : ℝ) / N * (x - 1))))
    (g := fun i ↦ ((q - 1) / N) * (1 / (1 + (i : ℝ) / N * (q - 1))))
    (p := p - j - 3)
    (fun i _ ↦ by
      have hden : 0 < 1 + (i : ℝ) / N * (q - 1) := by
        have : 0 ≤ (i : ℝ) / N * (q - 1) := by
          have : 0 < q - 1 := by linarith
          positivity
        linarith
      have hnum : 0 < (q - 1) / N := div_pos (by linarith) hNpos
      positivity)
    (fun i _ ↦ by
      by_cases hi0 : i = 0
      · subst hi0
        simpa using hstep.mono (by omega : p - j - 3 ≤ p - j)
      · have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
        have hcpos : (0 : ℝ) < (i : ℝ) / N := div_pos hipos hNpos
        have hscaled : RelApprox ((i : ℝ) / N * (x - 1)) ((i : ℝ) / N * (q - 1)) (p - j) :=
          hsub.mul_const_left hcpos.ne'
        have hadd : RelApprox (1 + (i : ℝ) / N * (x - 1)) (1 + (i : ℝ) / N * (q - 1)) (p - j) :=
          relApprox_add_same_sign
            (by
              have : 0 < q - 1 := by linarith
              positivity)
            (relApprox_self one_ne_zero (p - j)) hscaled
        have hinv : RelApprox (1 + (i : ℝ) / N * (x - 1))⁻¹
            (1 + (i : ℝ) / N * (q - 1))⁻¹ (p - j - 1) :=
          relApprox_inv (by omega : 1 ≤ p - j) hadd
        have hinv' : RelApprox (1 / (1 + (i : ℝ) / N * (x - 1)))
            (1 / (1 + (i : ℝ) / N * (q - 1))) (p - j - 1) := by
          simpa [one_div] using hinv
        have hprod := relApprox_mul (by omega : 2 ≤ p - j - 1)
          (hstep.mono (by omega : p - j - 1 ≤ p - j)) hinv'
        have hprec : p - j - 1 - 2 = p - j - 3 := by omega
        rwa [hprec] at hprod)
  rw [lnSumUpper_def, lnSumUpper_def, Finset.mul_sum, Finset.mul_sum]
  exact hsum

/-- Generalized first part of Theorem 6.3: for any `N ≥ 2^(p - 2) * (m/n)^2 / (m/n - 1)`
with `m / n > 1`, `lnSumUpper (m / n) N` represents `Real.log x` at precision `p - j - 4`. -/
theorem thm_ln_gt_one_of_le {x : ℝ} {m n : ℤ} {p j N : ℕ}
    (hx : Represents x m n p)
    (hgt : 1 < (m : ℝ) / n)
    (hj : Real.logb 2 ((1 + (n : ℝ) / m) / (1 - (n : ℝ) / m)) ≤ (j : ℝ))
    (hp : j + 4 ≤ p)
    (hN : (2 : ℝ) ^ (p - 2) * ((m : ℝ) / n) ^ 2 / ((m : ℝ) / n - 1) ≤ (N : ℝ)) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = lnSumUpper ((m : ℝ) / n) N ∧
      Represents (Real.log x) m' n' (p - j - 4) := by
  set q : ℝ := (m : ℝ) / n with hq_def
  have hqpos : 0 < q := by linarith
  have hNpos_r : (0 : ℝ) < (N : ℝ) := by
    have hthr : 0 < (2 : ℝ) ^ (p - 2) * q ^ 2 / (q - 1) :=
      div_pos (by positivity) (by linarith)
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (by
    intro h0; simp [h0] at hNpos_r)
  -- Bounds on `x` (Eq. (45))
  have ⟨hxlo, hxhi⟩ := hx.relApprox.bounds_of_pos hqpos
  have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv2p : 1 / (2 : ℝ) ^ p ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h2p
  have hx_ge : 1 / 2 ≤ x := by nlinarith
  have hx_le : x ≤ 3 * q / 2 := by nlinarith
  have hxpos : 0 < x := by linarith
  -- Part 1 (Eq. (47))
  have hsum_gt : (q - 1) / q < lnSumUpper q N := lnSumUpper_gt_div_of_gt_one hgt hN1
  have hsum_pos : 0 < lnSumUpper q N := lt_trans (div_pos (by linarith) hqpos) hsum_gt
  have hpart1 : |Real.log x - lnSumUpper x N| <
      |lnSumUpper q N| / (2 : ℝ) ^ ((p - j - 4) + 1) := by
    have herr := ln_riemann_error hxpos hN1
    rw [abs_sub_comm] at herr
    have hfx : (x - 1) ^ 2 / ((N : ℝ) * x) ≤ 3 * q / (2 * (N : ℝ)) := by
      have h1 := sq_sub_one_div_le_three_halves hgt hx_ge hx_le
      have hrew1 : (x - 1) ^ 2 / ((N : ℝ) * x) = ((x - 1) ^ 2 / x) / (N : ℝ) := by
        field_simp [hNpos_r.ne', hxpos.ne']
      have hrew2 : 3 * q / (2 * (N : ℝ)) = (3 * q / 2) / (N : ℝ) := by ring
      rw [hrew1, hrew2]
      exact div_le_div_of_nonneg_right h1 hNpos_r.le
    have hpow_split : (2 : ℝ) ^ (p - 2) = 2 * (2 : ℝ) ^ (p - 3) := by
      conv_lhs => rw [show p - 2 = (p - 3) + 1 by omega, pow_succ, mul_comm]
    have hcmp : 3 * q / (2 * (N : ℝ)) < (q - 1) / (q * (2 : ℝ) ^ (p - 3)) := by
      have hNmul : (2 : ℝ) ^ (p - 2) * q ^ 2 ≤ (N : ℝ) * (q - 1) :=
        (div_le_iff₀ (by linarith : 0 < q - 1)).mp hN
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (p - 3) := by positivity
      have hqsq : 0 < q ^ 2 := by positivity
      nlinarith
    have hprec_eq : (p - j - 4) + 1 = p - j - 3 := by omega
    have hpow_le : (2 : ℝ) ^ ((p - j - 4) + 1) ≤ (2 : ℝ) ^ (p - 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hlow : (q - 1) / (q * (2 : ℝ) ^ (p - 3)) <
        |lnSumUpper q N| / (2 : ℝ) ^ ((p - j - 4) + 1) := by
      rw [abs_of_pos hsum_pos]
      calc (q - 1) / (q * (2 : ℝ) ^ (p - 3))
          = ((q - 1) / q) / (2 : ℝ) ^ (p - 3) := by ring
        _ < lnSumUpper q N / (2 : ℝ) ^ (p - 3) :=
            div_lt_div_of_pos_right hsum_gt (by positivity)
        _ ≤ lnSumUpper q N / (2 : ℝ) ^ ((p - j - 4) + 1) :=
            div_le_div_of_nonneg_left hsum_pos.le (by positivity) hpow_le
    linarith
  -- Part 2 (Eq. (48))
  have hj' : addDiffPrecision q (-1) ≤ (j : ℝ) := by
    rwa [hq_def, addDiffPrecision_eq_logb_inv_of_gt_one hgt]
  have hpart2 : |lnSumUpper x N - lnSumUpper q N| <
      |lnSumUpper q N| / (2 : ℝ) ^ ((p - j - 4) + 1) := by
    have h := (relApprox_lnSumUpper hx.relApprox hgt hN1 hj' hp).abs_sub_lt
    rwa [show p - j - 3 = (p - j - 4) + 1 by omega] at h
  -- Combine and extract rational representation
  have hrel : RelApprox (Real.log x) (lnSumUpper q N) (p - j - 4) :=
    RelApprox.of_triangle hsum_pos.ne' hpart1 hpart2
  have hcast : ((lnSumUpperRat ((m : ℚ) / n) N : ℚ) : ℝ) = lnSumUpper q N := by
    rw [lnSumUpperRat_cast]
    simp [hq_def]
  rw [← hcast] at hrel
  obtain ⟨m', n', hdiv, hrep⟩ := hrel.exists_represents_of_rat
  exact ⟨m', n', by rw [hdiv, hcast], hrep⟩

/-- Theorem 6.3, part i: if `x` is represented by `(m, n, p)` with `m / n > 1`,
`log₂((1 + n/m) / (1 - n/m)) ≤ j`, and `j + 4 ≤ p`, then `ln(x)` is represented at precision
`p - j - 4` by `lnSumUpper (m / n) N` with `N = ⌈2^(p - 2) * (m/n)^2 / (m/n - 1)⌉`. -/
theorem thm_ln_gt_one {x : ℝ} {m n : ℤ} {p j : ℕ}
    (hx : Represents x m n p)
    (hgt : 1 < (m : ℝ) / n)
    (hj : Real.logb 2 ((1 + (n : ℝ) / m) / (1 - (n : ℝ) / m)) ≤ (j : ℝ))
    (hp : j + 4 ≤ p) :
    let N := Nat.ceil ((2 : ℝ) ^ (p - 2) * ((m : ℝ) / n) ^ 2 / ((m : ℝ) / n - 1))
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = lnSumUpper ((m : ℝ) / n) N ∧
      Represents (Real.log x) m' n' (p - j - 4) :=
  thm_ln_gt_one_of_le hx hgt hj hp (Nat.le_ceil _)

/-- Theorem 6.3, part ii: if `x` is represented by `(m, n, p)` with `0 < m / n < 1`,
`log₂((1 + m/n) / (1 - m/n)) ≤ j`, and `j + 5 ≤ p`, then `ln(x)` is represented at precision
`p - j - 5` by `-lnSumUpper (n / m) N` with `N = ⌈2^(p - 2) * (n/m)^2 / (n/m - 1)⌉`. -/
theorem thm_ln_lt_one {x : ℝ} {m n : ℤ} {p j : ℕ}
    (hx : Represents x m n p)
    (hpos : 0 < (m : ℝ) / n)
    (hlt : (m : ℝ) / n < 1)
    (hj : Real.logb 2 ((1 + (m : ℝ) / n) / (1 - (m : ℝ) / n)) ≤ (j : ℝ))
    (hp : j + 5 ≤ p) :
    let N := Nat.ceil ((2 : ℝ) ^ (p - 2) * ((n : ℝ) / m) ^ 2 / ((n : ℝ) / m - 1))
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = -lnSumUpper ((n : ℝ) / m) N ∧
      Represents (Real.log x) m' n' (p - j - 5) := by
  have hinv : Represents x⁻¹ n m (p - 1) := thm_inverse (by omega : 1 ≤ p) hx
  have hgt : 1 < (n : ℝ) / m := by
    rw [show (n : ℝ) / m = ((m : ℝ) / n)⁻¹ by rw [inv_div]]
    exact one_lt_inv₀ hpos |>.mpr hlt
  set N : ℕ := Nat.ceil ((2 : ℝ) ^ (p - 2) * ((n : ℝ) / m) ^ 2 / ((n : ℝ) / m - 1))
  have hN : (2 : ℝ) ^ ((p - 1) - 2) * ((n : ℝ) / m) ^ 2 / ((n : ℝ) / m - 1) ≤ (N : ℝ) := by
    have hpow : (2 : ℝ) ^ ((p - 1) - 2) ≤ (2 : ℝ) ^ (p - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hnonneg : 0 ≤ ((n : ℝ) / m) ^ 2 / ((n : ℝ) / m - 1) :=
      div_nonneg (by positivity) (by linarith)
    calc (2 : ℝ) ^ ((p - 1) - 2) * ((n : ℝ) / m) ^ 2 / ((n : ℝ) / m - 1)
        = (2 : ℝ) ^ ((p - 1) - 2) * (((n : ℝ) / m) ^ 2 / ((n : ℝ) / m - 1)) := by ring
      _ ≤ (2 : ℝ) ^ (p - 2) * (((n : ℝ) / m) ^ 2 / ((n : ℝ) / m - 1)) :=
          mul_le_mul_of_nonneg_right hpow hnonneg
      _ = (2 : ℝ) ^ (p - 2) * ((n : ℝ) / m) ^ 2 / ((n : ℝ) / m - 1) := by ring
      _ ≤ (N : ℝ) := Nat.le_ceil _
  obtain ⟨m₁, n₁, hdiv₁, hrep₁⟩ :=
    thm_ln_gt_one_of_le hinv hgt hj (by omega : j + 4 ≤ p - 1) hN
  have hneg := thm_unary_neg hrep₁
  rw [Real.log_inv, neg_neg, show p - 1 - j - 4 = p - j - 5 by omega] at hneg
  refine ⟨-m₁, n₁, ?_, hneg⟩
  rw [Int.cast_neg, neg_div, hdiv₁]

/-! ### Exact-argument Riemann-sum bounds for `arctan` (Section 6.3) -/

/-- Exact-argument lower and upper Riemann-sum bounds for `arctan(x)`: for `x > 0` and `N ≥ 1`,
`arctanSumLower x N ≤ Real.arctan x ≤ arctanSumUpper x N`. -/
theorem arctan_riemann_bounds {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    arctanSumLower x N ≤ Real.arctan x ∧ Real.arctan x ≤ arctanSumUpper x N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let t : ℕ → ℝ := fun i ↦ ((i : ℝ) / N) * x
  have ht_zero : t 0 = 0 := by simp [t]
  have ht_N : t N = x := by
    simp only [t]
    field_simp [hNpos.ne']
  have ht_step : ∀ i : ℕ, t (i + 1) - t i = x / N := by
    intro i
    simp only [t, Nat.cast_add, Nat.cast_one]
    field_simp [hNpos.ne']
    ring
  have ht_sq : ∀ k : ℕ, t k ^ 2 = ((k : ℝ) / N) ^ 2 * x ^ 2 := fun k ↦ by
    simp only [t, mul_pow]
  have hstep_bounds : ∀ i ∈ Finset.range N,
      (x / N) * (1 / (1 + ((i + 1 : ℕ) / (N : ℝ)) ^ 2 * x ^ 2)) ≤
        Real.arctan (t (i + 1)) - Real.arctan (t i) ∧
      Real.arctan (t (i + 1)) - Real.arctan (t i) ≤
        (x / N) * (1 / (1 + ((i : ℝ) / N) ^ 2 * x ^ 2)) := by
    intro i _
    have hlt : t i < t (i + 1) := by linarith [ht_step i, div_pos hx hNpos]
    obtain ⟨c, ⟨hci, hci1⟩, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan
      (fun s ↦ 1 / (1 + s ^ 2)) hlt Real.continuous_arctan.continuousOn
      (fun s _ ↦ Real.hasDerivAt_arctan s)
    have hti_nonneg : 0 ≤ t i := by
      simp only [t]
      positivity
    have hc_pos : 0 < c := lt_of_le_of_lt hti_nonneg hci
    have hsq_lo : t i ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith) hci.le
    have hsq_hi : c ^ 2 ≤ t (i + 1) ^ 2 := sq_le_sq' (by linarith) hci1.le
    have hslope : Real.arctan (t (i + 1)) - Real.arctan (t i) =
        (x / N) * (1 / (1 + c ^ 2)) := by
      have hne : t (i + 1) - t i ≠ 0 := (sub_pos.mpr hlt).ne'
      have h1 : Real.arctan (t (i + 1)) - Real.arctan (t i) =
          (t (i + 1) - t i) * (1 / (1 + c ^ 2)) := by
        rw [hc]
        field_simp [hne]
      rwa [ht_step i] at h1
    rw [hslope, ← ht_sq i, ← ht_sq (i + 1)]
    constructor
    · exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (by linarith)) (by positivity)
    · exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (by linarith)) (by positivity)
  have htelescope :
      ∑ i ∈ Finset.range N, (Real.arctan (t (i + 1)) - Real.arctan (t i)) = Real.arctan x := by
    rw [Finset.sum_range_sub (fun i ↦ Real.arctan (t i)), ht_N, ht_zero, Real.arctan_zero,
      sub_zero]
  constructor
  · rw [arctanSumLower_def, sum_Icc_one_eq_sum_range_succ, Finset.mul_sum, ← htelescope]
    exact Finset.sum_le_sum fun i hi ↦ (hstep_bounds i hi).1
  · rw [arctanSumUpper_def, Finset.mul_sum, ← htelescope]
    exact Finset.sum_le_sum fun i hi ↦ (hstep_bounds i hi).2

/-- Exact-argument Riemann-sum error bound for `arctan(x)` (Eq. (52)):
for `x > 0` and `N ≥ 1`, `|arctanSumUpper x N - Real.arctan x| ≤ x^3 / (N * (1 + x^2))`. -/
theorem arctan_riemann_error {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    |arctanSumUpper x N - Real.arctan x| ≤ x ^ 3 / ((N : ℝ) * (1 + x ^ 2)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have ⟨hlo, hhi⟩ := arctan_riemann_bounds hx hN
  rw [abs_of_nonneg (sub_nonneg.mpr hhi)]
  have hdiff : arctanSumUpper x N - arctanSumLower x N = x ^ 3 / ((N : ℝ) * (1 + x ^ 2)) := by
    rw [arctanSumUpper_def, arctanSumLower_def, sum_Icc_one_eq_sum_range_succ, ← mul_sub,
      ← Finset.sum_sub_distrib]
    let f : ℕ → ℝ := fun i ↦ 1 / (1 + ((i : ℝ) / N) ^ 2 * x ^ 2)
    change (x / N) * ∑ i ∈ Finset.range N, (f i - f (i + 1)) = _
    rw [Finset.sum_range_sub' f N]
    have hf0 : f 0 = 1 := by simp [f]
    have hfN : f N = 1 / (1 + x ^ 2) := by
      simp only [f, div_self hNpos.ne', one_pow, one_mul]
    rw [hf0, hfN]
    have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hNpos.ne', hden]
    ring
  linarith

/-! ### Arctangent approximation theorem (Theorem 6.4) -/

private lemma arctanSumUpper_gt_div_of_pos {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 1 ≤ N) :
    q / (1 + q ^ 2) < arctanSumUpper q N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum : (N : ℝ) * (1 / (1 + q ^ 2)) <
      ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℝ) / N) ^ 2 * q ^ 2) := by
    have hconst : (N : ℝ) * (1 / (1 + q ^ 2)) =
        ∑ _i ∈ Finset.range N, (1 / (1 + q ^ 2)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ ?_
    have hiN : (i : ℝ) < (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    have hfrac0 : 0 ≤ (i : ℝ) / N := by positivity
    have hfrac1 : (i : ℝ) / N < 1 := (div_lt_one hNpos).mpr hiN
    have hsq_lt : ((i : ℝ) / N) ^ 2 < 1 := by nlinarith
    have hden_lt : 1 + ((i : ℝ) / N) ^ 2 * q ^ 2 < 1 + q ^ 2 := by
      have hqsq : 0 < q ^ 2 := by positivity
      nlinarith
    exact one_div_lt_one_div_of_lt (by positivity) hden_lt
  rw [arctanSumUpper_def]
  have hmul := mul_lt_mul_of_pos_left hsum (div_pos hq hNpos)
  have hlhs : (q / N) * ((N : ℝ) * (1 / (1 + q ^ 2))) = q / (1 + q ^ 2) := by
    field_simp [hNpos.ne', (by positivity : (1 + q ^ 2 : ℝ) ≠ 0)]
  rwa [hlhs] at hmul

private lemma relApprox_arctanSumUpper {x q : ℝ} {p N : ℕ}
    (hx : RelApprox x q p) (hq : 0 < q) (hN : 1 ≤ N) (hp : 6 ≤ p) :
    RelApprox (arctanSumUpper x N) (arctanSumUpper q N) (p - 5) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hstep : RelApprox (x / N) (q / N) p := hx.div_const hNne
  have hsq : RelApprox (x ^ 2) (q ^ 2) (p - 2) := by
    simpa [sq] using relApprox_mul (by omega : 2 ≤ p) hx hx
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum := relApprox_finset_sum_of_pos hne
    (f := fun i ↦ (x / N) * (1 / (1 + ((i : ℝ) / N) ^ 2 * x ^ 2)))
    (g := fun i ↦ (q / N) * (1 / (1 + ((i : ℝ) / N) ^ 2 * q ^ 2)))
    (p := p - 5)
    (fun i _ ↦ by positivity)
    (fun i _ ↦ by
      by_cases hi0 : i = 0
      · subst hi0
        simpa using hstep.mono (by omega : p - 5 ≤ p)
      · have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
        have hcpos : (0 : ℝ) < ((i : ℝ) / N) ^ 2 := by positivity
        have hscaled : RelApprox (((i : ℝ) / N) ^ 2 * x ^ 2)
            (((i : ℝ) / N) ^ 2 * q ^ 2) (p - 2) :=
          hsq.mul_const_left hcpos.ne'
        have hadd : RelApprox (1 + ((i : ℝ) / N) ^ 2 * x ^ 2)
            (1 + ((i : ℝ) / N) ^ 2 * q ^ 2) (p - 2) :=
          relApprox_add_same_sign (by positivity)
            (relApprox_self one_ne_zero (p - 2)) hscaled
        have hinv : RelApprox (1 / (1 + ((i : ℝ) / N) ^ 2 * x ^ 2))
            (1 / (1 + ((i : ℝ) / N) ^ 2 * q ^ 2)) (p - 2 - 1) := by
          simpa [one_div] using relApprox_inv (by omega : 1 ≤ p - 2) hadd
        have hprod := relApprox_mul (by omega : 2 ≤ p - 2 - 1)
          (hstep.mono (by omega : p - 2 - 1 ≤ p)) hinv
        have hprec : p - 2 - 1 - 2 = p - 5 := by omega
        rwa [hprec] at hprod)
  rw [arctanSumUpper_def, arctanSumUpper_def, Finset.mul_sum, Finset.mul_sum]
  exact hsum

private lemma thm_arctan_pos {x : ℝ} {m n : ℤ} {p : ℕ}
    (hx : Represents x m n p) (hp : 6 ≤ p) (hpos : 0 < (m : ℝ) / n) :
    let N := 2 ^ (p - 2) * Nat.ceil (((m : ℝ) / n) ^ 2)
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = arctanSumUpper ((m : ℝ) / n) N ∧
      Represents (Real.arctan x) m' n' (p - 6) := by
  set q : ℝ := (m : ℝ) / n with hq_def
  set N : ℕ := 2 ^ (p - 2) * Nat.ceil (q ^ 2) with hN_def
  have hceil_pos : 1 ≤ Nat.ceil (q ^ 2) := Nat.ceil_pos.mpr (by positivity)
  have hN1 : 1 ≤ N := Nat.mul_pos (by positivity) hceil_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge : (2 : ℝ) ^ (p - 2) * q ^ 2 ≤ (N : ℝ) := by
    have hcast : (N : ℝ) = (2 : ℝ) ^ (p - 2) * (Nat.ceil (q ^ 2) : ℝ) := by
      simp [hN_def]
    rw [hcast]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  -- Bounds on `x` (Eq. (53))
  have hxpos : 0 < x := hx.pos_of_div_pos hpos
  have hxhi : x < 2 * q := by
    have h2 := (hx.relApprox.bounds_of_pos hpos).2
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    have hinv : 1 / (2 : ℝ) ^ p ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    nlinarith
  -- Part 1 (Eq. (55))
  have hsum_gt : q / (1 + q ^ 2) < arctanSumUpper q N :=
    arctanSumUpper_gt_div_of_pos hpos hN1
  have hsum_pos : 0 < arctanSumUpper q N := lt_trans (by positivity) hsum_gt
  have hpart1 : |Real.arctan x - arctanSumUpper x N| <
      |arctanSumUpper q N| / (2 : ℝ) ^ ((p - 6) + 1) := by
    have herr := arctan_riemann_error hxpos hN1
    rw [abs_sub_comm] at herr
    have hmono : x ^ 3 / (1 + x ^ 2) ≤ (2 * q) ^ 3 / (1 + (2 * q) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 0 ≤ (2 * q - x) * ((2 * q) ^ 2 + (2 * q) * x + x ^ 2) := by positivity
      have h2 : 0 ≤ x ^ 2 * (2 * q) ^ 2 * (2 * q - x) := by positivity
      nlinarith
    have hup1 : x ^ 3 / ((N : ℝ) * (1 + x ^ 2)) ≤ 8 * q ^ 3 / ((N : ℝ) * (1 + 4 * q ^ 2)) := by
      have hrew1 : x ^ 3 / ((N : ℝ) * (1 + x ^ 2)) = (x ^ 3 / (1 + x ^ 2)) / (N : ℝ) := by
        field_simp [hNpos.ne', (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)]
      have hrew2 : 8 * q ^ 3 / ((N : ℝ) * (1 + 4 * q ^ 2)) =
          ((2 * q) ^ 3 / (1 + (2 * q) ^ 2)) / (N : ℝ) := by
        have hden : (1 + 4 * q ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hNpos.ne', hden]
        ring
      rw [hrew1, hrew2]
      exact div_le_div_of_nonneg_right hmono hNpos.le
    have hup2 : 8 * q ^ 3 / ((N : ℝ) * (1 + 4 * q ^ 2)) <
        8 * q ^ 3 / ((N : ℝ) * (1 + q ^ 2)) := by
      have hqsq : 0 < q ^ 2 := by positivity
      exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
    have hpow_split : (2 : ℝ) ^ (p - 2) = 8 * (2 : ℝ) ^ (p - 5) := by
      conv_lhs => rw [show p - 2 = (p - 5) + 3 by omega, pow_add]
      norm_num
      ring
    have hcmp : 8 * q ^ 3 / ((N : ℝ) * (1 + q ^ 2)) ≤
        q / ((2 : ℝ) ^ (p - 5) * (1 + q ^ 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 8 * (2 : ℝ) ^ (p - 5) * q ^ 2 ≤ (N : ℝ) := by
        rwa [hpow_split] at hN_ge
      have hfac : 0 < q * (1 + q ^ 2) := by positivity
      nlinarith
    have hlow : q / ((2 : ℝ) ^ (p - 5) * (1 + q ^ 2)) <
        |arctanSumUpper q N| / (2 : ℝ) ^ ((p - 6) + 1) := by
      have hrew : q / ((2 : ℝ) ^ (p - 5) * (1 + q ^ 2)) =
          (q / (1 + q ^ 2)) / (2 : ℝ) ^ (p - 5) := by
        rw [mul_comm ((2 : ℝ) ^ (p - 5)) (1 + q ^ 2), ← div_div]
      rw [abs_of_pos hsum_pos, show (p - 6) + 1 = p - 5 by omega, hrew]
      exact div_lt_div_of_pos_right hsum_gt (by positivity)
    linarith
  -- Part 2 (Eq. (56))
  have hpart2 : |arctanSumUpper x N - arctanSumUpper q N| <
      |arctanSumUpper q N| / (2 : ℝ) ^ ((p - 6) + 1) := by
    have h := (relApprox_arctanSumUpper hx.relApprox hpos hN1 hp).abs_sub_lt
    rwa [show p - 5 = (p - 6) + 1 by omega] at h
  -- Combine and extract rational representation
  have hrel : RelApprox (Real.arctan x) (arctanSumUpper q N) (p - 6) :=
    RelApprox.of_triangle hsum_pos.ne' hpart1 hpart2
  have hcast : ((arctanSumUpperRat ((m : ℚ) / n) N : ℚ) : ℝ) = arctanSumUpper q N := by
    rw [arctanSumUpperRat_cast]
    simp [hq_def]
  rw [← hcast] at hrel
  obtain ⟨m', n', hdiv, hrep⟩ := hrel.exists_represents_of_rat
  exact ⟨m', n', by rw [hdiv, hcast], hrep⟩

/-- Theorem 6.4: if `x` is represented by `(m, n, p)` with `6 ≤ p`, then `arctan(x)` is
represented at precision `p - 6` by `arctanSumUpper (m / n) N` with `N = 2^(p - 2) * ⌈(m/n)^2⌉`. -/
theorem thm_arctan {x : ℝ} {m n : ℤ} {p : ℕ}
    (hx : Represents x m n p) (hp : 6 ≤ p) :
    let N := 2 ^ (p - 2) * Nat.ceil (((m : ℝ) / n) ^ 2)
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = arctanSumUpper ((m : ℝ) / n) N ∧
      Represents (Real.arctan x) m' n' (p - 6) := by
  rcases lt_or_gt_of_ne hx.div_ne_zero with hneg | hpos
  · have hx_neg : Represents (-x) (-m) n p := thm_unary_neg hx
    have hpos' : 0 < ((-m : ℤ) : ℝ) / n := by
      rw [Int.cast_neg, neg_div]
      linarith
    have hsq_eq : (((-m : ℤ) : ℝ) / n) ^ 2 = ((m : ℝ) / n) ^ 2 := by
      rw [Int.cast_neg, neg_div, neg_sq]
    obtain ⟨m₁, n₁, hdiv₁, hrep₁⟩ := thm_arctan_pos hx_neg hp hpos'
    have hrep := thm_unary_neg hrep₁
    rw [Real.arctan_neg, neg_neg] at hrep
    refine ⟨-m₁, n₁, ?_, hrep⟩
    rw [Int.cast_neg, neg_div, hdiv₁, hsq_eq, Int.cast_neg, neg_div, arctanSumUpper_neg, neg_neg]
  · exact thm_arctan_pos hx hp hpos

end Papers.arxiv_1509_06265
