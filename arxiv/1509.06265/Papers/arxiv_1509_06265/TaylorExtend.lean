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

public import Papers.arxiv_1509_06265.Algebraic
public import Papers.arxiv_1509_06265.Defs
public import Papers.arxiv_1509_06265.TaylorBase
public import Papers.arxiv_1509_06265.UsefulFacts

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Range-Reduced Taylor Approximations for Sine and Cosine

This module formalizes the range-reduction Theorems 7.3 and 7.4
(`transcendental_func_taylor.tex:260-474`) together with counterexamples refuting the literal
source statements where sign factors and absolute values were omitted.

## Main declarations

- `Papers.arxiv_1509_06265.thm_extend_sin_1`, `Papers.arxiv_1509_06265.thm_extend_sin_2`,
  `Papers.arxiv_1509_06265.thm_extend_sin_3`: repaired Theorem 7.3
  (`transcendental_func_taylor.tex:271-352`) with the `(-1)^k` sign factor, `|k * (m' / n')|`
  in `s₁`, and odd `N₁..N₄`.
- `Papers.arxiv_1509_06265.thm_extend_cos_1`, `Papers.arxiv_1509_06265.thm_extend_cos_2`,
  `Papers.arxiv_1509_06265.thm_extend_cos_3`: repaired Theorem 7.4
  (`transcendental_func_taylor.tex:425-473`) with `|(2k + 1) * m' / (2n')|` in `s₁` and odd
  `N₁..N₄`.
- `Papers.arxiv_1509_06265.counterexample_extend_sin_missing_sign`: refutation of literal
  Theorem 7.3 for odd `k = -1` (missing `(-1)^k`).
- `Papers.arxiv_1509_06265.counterexample_extend_sin_missing_abs`: refutation of literal
  Theorem 7.3 for even `k = -2` (missing absolute value around `k * m' / n'` in `s₁`).
- `Papers.arxiv_1509_06265.counterexample_extend_cos_missing_abs`: refutation of literal
  Theorem 7.4 for `k = -1` (missing absolute value around `(2k + 1) * m' / (2n')` in `s₁`).

## Source correspondence

Corresponds to `arXiv:1509.06265v1`:
- `transcendental_func_taylor.tex:271-352` (Theorem 7.3)
- `transcendental_func_taylor.tex:425-473` (Theorem 7.4)

## Formalization notes

1. Theorem 7.3 (`transcendental_func_taylor.tex:271-308`, proof L313): omits the sign factor
   `(-1)^k` (since `sin(x) = (-1)^k * sin(x + k * π)`), omits the absolute value around
   `k * m' / n'` in the lower bound for `s₁` (giving `s₁ = 0` whenever `k < 0`), and omits the
   oddness condition on `N₁..N₄` required by Theorems 7.1 and 7.2.
2. Theorem 7.4 (`transcendental_func_taylor.tex:425-461`): omits the absolute value around
   `(2k + 1) * m' / (2n')` in the lower bound for `s₁` (giving `s₁ = 0` whenever `2k + 1 < 0`),
   and omits the oddness condition on `N₁..N₄`.
-/

public section

namespace Papers.arxiv_1509_06265

/-! ### Helper identities and shared reduced-interval bounds -/

private lemma zpow_neg_one_eq_one_or_neg_one (k : ℤ) :
    (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
  rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · left
    rw [← two_mul, zpow_mul]
    norm_num
  · right
    rw [zpow_add₀ (by norm_num), zpow_mul]
    norm_num

private lemma zpow_neg_one_ne_zero (k : ℤ) : (-1 : ℝ) ^ k ≠ 0 := by
  rcases zpow_neg_one_eq_one_or_neg_one k with h | h <;> rw [h] <;> norm_num

private lemma sin_eq_zpow_mul_sin_add_int_pi (x : ℝ) (k : ℤ) :
    Real.sin x = (-1 : ℝ) ^ k * Real.sin (x + (k : ℝ) * Real.pi) := by
  rw [Real.sin_add_int_mul_pi]
  rcases zpow_neg_one_eq_one_or_neg_one k with h | h <;> rw [h] <;> ring

private lemma cos_eq_zpow_mul_sin_add_half_pi (x : ℝ) (k : ℤ) :
    Real.cos x = (-1 : ℝ) ^ k * Real.sin (x + ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2)) := by
  have harg : x + ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) =
      (x + (k : ℝ) * Real.pi) + Real.pi / 2 := by
    push_cast; ring
  rw [harg, Real.sin_add_pi_div_two, Real.cos_add_int_mul_pi]
  rcases zpow_neg_one_eq_one_or_neg_one k with h | h <;> rw [h] <;> ring

private lemma sin_quarter_identity (y : ℝ) :
    Real.sin y =
      8 * Real.sin (y / 4) * Real.cos (y / 4) *
        Real.sin (Real.pi / 4 - y / 4) * Real.cos (Real.pi / 4 - y / 4) := by
  have h1 : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
    have := Real.sin_two_mul (y / 2)
    simpa [show 2 * (y / 2) = y by ring] using this
  have h2 : Real.sin (y / 2) = 2 * Real.sin (y / 4) * Real.cos (y / 4) := by
    have := Real.sin_two_mul (y / 4)
    simpa [show 2 * (y / 4) = y / 2 by ring] using this
  have h3 : Real.cos (y / 2) = Real.sin (Real.pi / 2 - y / 2) :=
    (Real.sin_pi_div_two_sub (y / 2)).symm
  have h4 : Real.sin (Real.pi / 2 - y / 2) =
      2 * Real.sin (Real.pi / 4 - y / 4) * Real.cos (Real.pi / 4 - y / 4) := by
    have := Real.sin_two_mul (Real.pi / 4 - y / 4)
    simpa [show 2 * (Real.pi / 4 - y / 4) = Real.pi / 2 - y / 2 by ring] using this
  rw [h1, h2, h3, h4]
  ring

private lemma pi_approx_lt_four {m' n' : ℤ} {p : ℕ} (hp : 3 ≤ p)
    (hpi : Represents Real.pi m' n' p) : (m' : ℝ) / n' < 4 := by
  have hpos : 0 < (m' : ℝ) / n' := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hneg | heq
    · have := hpi.neg_of_div_neg hneg
      linarith [Real.pi_pos]
    · exact hpi.div_ne_zero heq
  have hlo := (hpi.relApprox.bounds_of_pos hpos).1
  have h2p : (8 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp
  have h1m : (7 / 8 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ p := by
    have : 1 / (2 : ℝ) ^ p ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h2p
    linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith

private lemma pi_approx_pos {m' n' : ℤ} {p : ℕ} (hpi : Represents Real.pi m' n' p) :
    0 < (m' : ℝ) / n' := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hneg | heq
  · have := hpi.neg_of_div_neg hneg
    linarith [Real.pi_pos]
  · exact hpi.div_ne_zero heq

/-- Shared Case i (`0 < w < 1`) approximation of `sin y` from `RelApprox y w q`. -/
private lemma relApprox_sin_reduced_1 {y w : ℝ} {q N₁ : ℕ}
    (hy : RelApprox y w q) (hw0 : 0 < w) (hw1 : w < 1)
    (hN₁_odd : Odd N₁)
    (hN₁ : (2 : ℝ) ^ q <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hq : 2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3 ≤ q) :
    RelApprox (Real.sin y) (taylorSin 0 N₁ w)
      (q - (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)) := by
  have h := relApprox_base_sin hy (by linarith) hw1 hN₁_odd hN₁ hq
  rwa [Nat.sub_sub] at h

/-- Shared Case ii (`1 ≤ w < 2`) approximation of `sin y` from `RelApprox y w q`. -/
private lemma relApprox_sin_reduced_2 {y w : ℝ} {q N₁ N₂ : ℕ}
    (hy : RelApprox y w q) (hw1 : 1 ≤ w) (hw2 : w < 2)
    (hN₁_odd : Odd N₁) (hN₂_odd : Odd N₂)
    (hN₁ : (2 : ℝ) ^ q <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hN₂ : (2 : ℝ) ^ q <
      (((2 * N₂ + 1).factorial : ℝ) * ((2 * N₂ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₂)))
    (hq : max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3) + 2 ≤ q) :
    let t₂ := max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
      (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3)
    RelApprox (Real.sin y) (2 * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2))
      (q - t₂ - 2) := by
  intro t₂
  have ht1_le : 2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3 ≤ t₂ := le_max_left _ _
  have ht2_le : 2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3 ≤ t₂ := le_max_right _ _
  have hy_half : RelApprox (y / 2) (w / 2) q := hy.div_const (by norm_num)
  have hsin := (relApprox_base_sin hy_half (by linarith) (by linarith) hN₁_odd hN₁
    (by omega)).mono (by omega : q - t₂ ≤ q - 2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) - 3)
  have hcos := (relApprox_base_cos hy_half (by linarith) (by linarith) hN₂_odd hN₂
    (by omega)).mono (by omega : q - t₂ ≤ q - 2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) - 3)
  have hmul := (relApprox_mul (by omega : 2 ≤ q - t₂) hsin hcos).mul_const_left
    (by norm_num : (2 : ℝ) ≠ 0)
  have htrig : 2 * (Real.sin (y / 2) * Real.cos (y / 2)) = Real.sin y := by
    have := Real.sin_two_mul (y / 2)
    have h2 : 2 * (y / 2) = y := by ring
    rw [h2] at this
    linarith
  have happrox : 2 * (taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2)) =
      2 * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2) := by ring
  rwa [htrig, happrox] at hmul

/-- Shared Case iii (`2 ≤ w < m' / n'`) approximation of `sin y` from `RelApprox y w q`. -/
private lemma relApprox_sin_reduced_3 {y w : ℝ} {m' n' : ℤ} {p q s₂ N₁ N₂ N₃ N₄ : ℕ}
    (hpi : Represents Real.pi m' n' p) (hqp : q ≤ p)
    (hy : RelApprox y w q) (hw2 : 2 ≤ w) (hw_lt : w < (m' : ℝ) / n')
    (hs₂ : addDiffPrecision ((m' : ℝ) / (4 * n')) (w / 4) ≤ (s₂ : ℝ))
    (hN₁_odd : Odd N₁) (hN₂_odd : Odd N₂) (hN₃_odd : Odd N₃) (hN₄_odd : Odd N₄)
    (hN₁ : (2 : ℝ) ^ q <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hN₂ : (2 : ℝ) ^ q <
      (((2 * N₂ + 1).factorial : ℝ) * ((2 * N₂ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₂)))
    (hN₃ : (2 : ℝ) ^ (q - s₂) <
      (5 / 6 : ℝ) * (((2 * N₃ + 2).factorial : ℝ) * ((2 * N₃ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₃)))
    (hN₄ : (2 : ℝ) ^ (q - s₂) <
      (((2 * N₄ + 1).factorial : ℝ) * ((2 * N₄ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₄)))
    (hq : s₂ + max (max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3))
        (max (2 * Nat.ceil (Real.logb 2 ((2 * N₃ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₄ - 2 : ℕ) : ℝ)) + 3)) + 6 ≤ q) :
    let t₃ := max (max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3))
        (max (2 * Nat.ceil (Real.logb 2 ((2 * N₃ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₄ - 2 : ℕ) : ℝ)) + 3))
    RelApprox (Real.sin y)
      (8 * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
        taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
        taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4))
      (q - s₂ - t₃ - 6) := by
  intro t₃
  have ht1 : 2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3 ≤ t₃ :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have ht2 : 2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3 ≤ t₃ :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have ht3 : 2 * Nat.ceil (Real.logb 2 ((2 * N₃ - 1 : ℕ) : ℝ)) + 3 ≤ t₃ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have ht4 : 2 * Nat.ceil (Real.logb 2 ((2 * N₄ - 2 : ℕ) : ℝ)) + 3 ≤ t₃ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hpi_lt4 : (m' : ℝ) / n' < 4 := pi_approx_lt_four (by omega) hpi
  have hpi_div4 : (m' : ℝ) / (4 * n') = ((m' : ℝ) / n') / 4 := by ring
  have hw4_lo : -1 < w / 4 := by linarith
  have hw4_hi : w / 4 < 1 := by linarith
  have hdiff_lo : -1 < (m' : ℝ) / (4 * n') - w / 4 := by rw [hpi_div4]; linarith
  have hdiff_hi : (m' : ℝ) / (4 * n') - w / 4 < 1 := by rw [hpi_div4]; linarith
  have hy4 : RelApprox (y / 4) (w / 4) q := hy.div_const (by norm_num)
  have hpi4 : RelApprox (Real.pi / 4) ((m' : ℝ) / (4 * n')) q := by
    rw [hpi_div4]
    exact (hpi.relApprox.mono hqp).div_const (by norm_num)
  have hdiff_approx :
      RelApprox (Real.pi / 4 - y / 4) ((m' : ℝ) / (4 * n') - w / 4) (q - s₂) := by
    have hprod : ((m' : ℝ) / (4 * n')) * (-(w / 4)) < 0 := by
      rw [hpi_div4]
      have h1 : 0 < ((m' : ℝ) / n') / 4 := by linarith
      have h2 : -(w / 4) < 0 := by linarith
      exact mul_neg_of_pos_of_neg h1 h2
    have hne : |(m' : ℝ) / (4 * n')| ≠ |-(w / 4)| := by
      rw [hpi_div4, abs_neg, abs_of_pos (by linarith : 0 < ((m' : ℝ) / n') / 4),
        abs_of_pos (by linarith : 0 < w / 4)]
      linarith
    have hs₂' : addDiffPrecision ((m' : ℝ) / (4 * n')) (-(w / 4)) ≤ (s₂ : ℝ) := by
      simpa [addDiffPrecision_def, abs_neg] using hs₂
    have h := relApprox_add_diff_sign hprod hne (by omega : s₂ ≤ q) hs₂' hpi4 hy4.neg
    simpa [sub_eq_add_neg] using h
  set r := q - s₂ - t₃
  have h1 := (relApprox_base_sin hy4 hw4_lo hw4_hi hN₁_odd hN₁ (by omega)).mono (by omega : r ≤ _)
  have h2 := (relApprox_base_cos hy4 hw4_lo hw4_hi hN₂_odd hN₂ (by omega)).mono (by omega : r ≤ _)
  have h3 := (relApprox_base_sin hdiff_approx hdiff_lo hdiff_hi hN₃_odd hN₃ (by omega)).mono
    (by omega : r ≤ _)
  have h4 := (relApprox_base_cos hdiff_approx hdiff_lo hdiff_hi hN₄_odd hN₄ (by omega)).mono
    (by omega : r ≤ _)
  have h12 := relApprox_mul (by omega : 2 ≤ r) h1 h2
  have h34 := relApprox_mul (by omega : 2 ≤ r) h3 h4
  have h1234 := (relApprox_mul (by omega : 2 ≤ r - 2) h12 h34).mono (by omega : r - 6 ≤ r - 2 - 2)
  have h8 := h1234.mul_const_left (by norm_num : (8 : ℝ) ≠ 0)
  have htrig : 8 * (Real.sin (y / 4) * Real.cos (y / 4) *
      (Real.sin (Real.pi / 4 - y / 4) * Real.cos (Real.pi / 4 - y / 4))) = Real.sin y := by
    rw [sin_quarter_identity y]; ring
  have happrox : 8 * (taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
      (taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
        taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4))) =
      8 * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
        taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
        taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4) := by ring
  rwa [htrig, happrox] at h8

private lemma relApprox_shift_sin {x : ℝ} {m n m' n' : ℤ} {p s₁ : ℕ} {k : ℤ}
    (hx : Represents x m n p) (hpi : Represents Real.pi m' n' p)
    (hw0 : 0 < (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n'))
    (hw_lt : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < (m' : ℝ) / n')
    (hs₁_le : s₁ ≤ p)
    (hs₁ : addDiffPrecision ((m : ℝ) / n) ((k : ℝ) * ((m' : ℝ) / n')) ≤ (s₁ : ℝ)) :
    RelApprox (x + (k : ℝ) * Real.pi) ((m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')) (p - s₁) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hx.relApprox.mono (Nat.sub_le p s₁)
  · have hpi_pos : 0 < (m' : ℝ) / n' := pi_approx_pos hpi
    have hkx : RelApprox ((k : ℝ) * Real.pi) ((k : ℝ) * ((m' : ℝ) / n')) p :=
      hpi.relApprox.mul_const_left (Int.cast_ne_zero.mpr hk)
    rcases lt_or_gt_of_ne hx.div_ne_zero with hmn_neg | hmn_pos
    · have hk_pos : (0 : ℝ) < (k : ℝ) * ((m' : ℝ) / n') := by linarith
      have hprod : ((m : ℝ) / n) * ((k : ℝ) * ((m' : ℝ) / n')) < 0 :=
        mul_neg_of_neg_of_pos hmn_neg hk_pos
      have hne : |(m : ℝ) / n| ≠ |(k : ℝ) * ((m' : ℝ) / n')| := by
        rw [abs_of_neg hmn_neg, abs_of_pos hk_pos]; linarith
      exact relApprox_add_diff_sign hprod hne hs₁_le hs₁ hx.relApprox hkx
    · have hk_neg : (k : ℝ) * ((m' : ℝ) / n') < 0 := by
        have hk_lt1 : k < 1 := by
          by_contra hge
          push Not at hge
          have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          nlinarith
        have hk_lt0 : (k : ℝ) < 0 := by exact_mod_cast (show k < 0 by omega)
        exact mul_neg_of_neg_of_pos hk_lt0 hpi_pos
      have hprod : ((m : ℝ) / n) * ((k : ℝ) * ((m' : ℝ) / n')) < 0 :=
        mul_neg_of_pos_of_neg hmn_pos hk_neg
      have hne : |(m : ℝ) / n| ≠ |(k : ℝ) * ((m' : ℝ) / n')| := by
        rw [abs_of_pos hmn_pos, abs_of_neg hk_neg]; linarith
      exact relApprox_add_diff_sign hprod hne hs₁_le hs₁ hx.relApprox hkx

private lemma relApprox_shift_cos {x : ℝ} {m n m' n' : ℤ} {p s₁ : ℕ} {k : ℤ}
    (hx : Represents x m n p) (hpi : Represents Real.pi m' n' p)
    (hw0 : 0 < (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')))
    (hs₁_le : s₁ ≤ p)
    (hs₁ : addDiffPrecision ((m : ℝ) / n) (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) ≤
      (s₁ : ℝ)) :
    RelApprox (x + ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2))
      ((m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) (p - s₁) := by
  have h2k_ne : ((2 * k + 1 : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (show (2 * k + 1 : ℤ) ≠ 0 by omega)
  have hpi_half : RelApprox (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2))
      (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) p := by
    have h1 := (hpi.relApprox.div_const (by norm_num : (2 : ℝ) ≠ 0)).mul_const_left h2k_ne
    have h2 : ((m' : ℝ) / n') / 2 = (m' : ℝ) / (2 * n') := by ring
    rwa [h2] at h1
  have hterm_ne : ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')) ≠ 0 := hpi_half.ne_zero
  have hprod_ne : ((m : ℝ) / n) * (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) ≠ 0 :=
    mul_ne_zero hx.div_ne_zero hterm_ne
  rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
  · have hne : |(m : ℝ) / n| ≠ |((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))| := by
      rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_neg h2]; linarith
      · rw [abs_of_neg h1, abs_of_pos h2]; linarith
    exact relApprox_add_diff_sign hneg hne hs₁_le hs₁ hx.relApprox hpi_half
  · exact (relApprox_add_same_sign hpos hx.relApprox hpi_half).mono (Nat.sub_le p s₁)

/-! ### Repaired Theorem 7.3 (`transcendental_func_taylor.tex:271-352`) -/

/-- Repaired Theorem 7.3, Part i (`0 < w < 1`): includes the sign factor `(-1)^k`,
`addDiffPrecision (m / n) (k * (m' / n'))` (with absolute value), and odd `N₁`. -/
theorem thm_extend_sin_1 {x : ℝ} {m n m' n' : ℤ} {p s₁ N₁ : ℕ} {k : ℤ}
    (hx : Represents x m n p) (hpi : Represents Real.pi m' n' p)
    (hw0 : 0 < (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n'))
    (hw1 : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < 1)
    (hw_lt : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < (m' : ℝ) / n')
    (hs₁ : addDiffPrecision ((m : ℝ) / n) ((k : ℝ) * ((m' : ℝ) / n')) ≤ (s₁ : ℝ))
    (hN₁_odd : Odd N₁)
    (hN₁ : (2 : ℝ) ^ (p - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hp : s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3) ≤ p) :
    let w := (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')
    let i₁ := s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
    ∃ m₁ n₁ : ℤ,
      (m₁ : ℝ) / n₁ = (-1 : ℝ) ^ k * taylorSin 0 N₁ w ∧
      Represents (Real.sin x) m₁ n₁ (p - i₁) := by
  intro w i₁
  have hy := relApprox_shift_sin hx hpi hw0 hw_lt (by omega) hs₁
  have hsin := relApprox_sin_reduced_1 hy hw0 hw1 hN₁_odd hN₁ (by omega)
  have hfull := hsin.mul_const_left (zpow_neg_one_ne_zero k)
  rw [← sin_eq_zpow_mul_sin_add_int_pi x k, Nat.sub_sub] at hfull
  let wq : ℚ := (m : ℚ) / n + (k : ℚ) * ((m' : ℚ) / n')
  let r : ℚ := (-1 : ℚ) ^ k * taylorSinRat 0 N₁ wq
  have hr : (r : ℝ) = (-1 : ℝ) ^ k * taylorSin 0 N₁ w := by
    simp [r, wq, w]
  rw [← hr] at hfull
  obtain ⟨m₁, n₁, hdiv, hrep⟩ := hfull.exists_represents_of_rat
  exact ⟨m₁, n₁, by rw [hdiv, hr], hrep⟩

/-- Repaired Theorem 7.3, Part ii (`1 ≤ w < 2`): includes the sign factor `(-1)^k`,
`addDiffPrecision (m / n) (k * (m' / n'))`, and odd `N₁, N₂`. -/
theorem thm_extend_sin_2 {x : ℝ} {m n m' n' : ℤ} {p s₁ N₁ N₂ : ℕ} {k : ℤ}
    (hx : Represents x m n p) (hpi : Represents Real.pi m' n' p)
    (hw1 : 1 ≤ (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n'))
    (hw2 : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < 2)
    (hw_lt : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < (m' : ℝ) / n')
    (hs₁ : addDiffPrecision ((m : ℝ) / n) ((k : ℝ) * ((m' : ℝ) / n')) ≤ (s₁ : ℝ))
    (hN₁_odd : Odd N₁) (hN₂_odd : Odd N₂)
    (hN₁ : (2 : ℝ) ^ (p - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hN₂ : (2 : ℝ) ^ (p - s₁) <
      (((2 * N₂ + 1).factorial : ℝ) * ((2 * N₂ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₂)))
    (hp : s₁ + max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3) + 2 ≤ p) :
    let w := (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')
    let t₂ := max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
      (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3)
    let i₂ := s₁ + t₂ + 2
    ∃ m₂ n₂ : ℤ,
      (m₂ : ℝ) / n₂ = 2 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2) ∧
      Represents (Real.sin x) m₂ n₂ (p - i₂) := by
  intro w t₂ i₂
  have hy := relApprox_shift_sin hx hpi (by linarith) hw_lt (by omega) hs₁
  have hsin := relApprox_sin_reduced_2 hy hw1 hw2 hN₁_odd hN₂_odd hN₁ hN₂ (by omega)
  have hfull := hsin.mul_const_left (zpow_neg_one_ne_zero k)
  rw [← sin_eq_zpow_mul_sin_add_int_pi x k, show p - s₁ - t₂ - 2 = p - i₂ by omega] at hfull
  have hrew : (-1 : ℝ) ^ k * (2 * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2)) =
      2 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2) := by ring
  rw [hrew] at hfull
  let wq : ℚ := (m : ℚ) / n + (k : ℚ) * ((m' : ℚ) / n')
  let r : ℚ := 2 * (-1 : ℚ) ^ k * taylorSinRat 0 N₁ (wq / 2) * taylorCosRat 0 N₂ (wq / 2)
  have hr : (r : ℝ) = 2 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2) := by
    simp [r, wq, w]
  rw [← hr] at hfull
  obtain ⟨m₂, n₂, hdiv, hrep⟩ := hfull.exists_represents_of_rat
  exact ⟨m₂, n₂, by rw [hdiv, hr], hrep⟩

/-- Repaired Theorem 7.3, Part iii (`2 ≤ w < m' / n'`): includes the sign factor
`(-1)^k`, `addDiffPrecision (m / n) (k * (m' / n'))`, and odd `N₁..N₄`. -/
theorem thm_extend_sin_3 {x : ℝ} {m n m' n' : ℤ} {p s₁ s₂ N₁ N₂ N₃ N₄ : ℕ} {k : ℤ}
    (hx : Represents x m n p) (hpi : Represents Real.pi m' n' p)
    (hw2 : 2 ≤ (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n'))
    (hw_lt : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < (m' : ℝ) / n')
    (hs₁ : addDiffPrecision ((m : ℝ) / n) ((k : ℝ) * ((m' : ℝ) / n')) ≤ (s₁ : ℝ))
    (hs₂ : addDiffPrecision ((m' : ℝ) / (4 * n'))
      (((m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')) / 4) ≤ (s₂ : ℝ))
    (hN₁_odd : Odd N₁) (hN₂_odd : Odd N₂) (hN₃_odd : Odd N₃) (hN₄_odd : Odd N₄)
    (hN₁ : (2 : ℝ) ^ (p - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hN₂ : (2 : ℝ) ^ (p - s₁) <
      (((2 * N₂ + 1).factorial : ℝ) * ((2 * N₂ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₂)))
    (hN₃ : (2 : ℝ) ^ (p - s₁ - s₂) <
      (5 / 6 : ℝ) * (((2 * N₃ + 2).factorial : ℝ) * ((2 * N₃ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₃)))
    (hN₄ : (2 : ℝ) ^ (p - s₁ - s₂) <
      (((2 * N₄ + 1).factorial : ℝ) * ((2 * N₄ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₄)))
    (hp : s₁ + s₂ + max (max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3))
        (max (2 * Nat.ceil (Real.logb 2 ((2 * N₃ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₄ - 2 : ℕ) : ℝ)) + 3)) + 6 ≤ p) :
    let w := (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')
    let t₃ := max (max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3))
        (max (2 * Nat.ceil (Real.logb 2 ((2 * N₃ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₄ - 2 : ℕ) : ℝ)) + 3))
    let i₃ := s₁ + s₂ + t₃ + 6
    ∃ m₃ n₃ : ℤ,
      (m₃ : ℝ) / n₃ =
        8 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
          taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
          taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4) ∧
      Represents (Real.sin x) m₃ n₃ (p - i₃) := by
  intro w t₃ i₃
  have hy := relApprox_shift_sin hx hpi (by linarith) hw_lt (by omega) hs₁
  have hsin := relApprox_sin_reduced_3 hpi (Nat.sub_le p s₁) hy hw2 hw_lt hs₂
    hN₁_odd hN₂_odd hN₃_odd hN₄_odd hN₁ hN₂ hN₃ hN₄ (by omega)
  have hfull := hsin.mul_const_left (zpow_neg_one_ne_zero k)
  rw [← sin_eq_zpow_mul_sin_add_int_pi x k, show p - s₁ - s₂ - t₃ - 6 = p - i₃ by omega] at hfull
  have hrew : (-1 : ℝ) ^ k * (8 * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
      taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
      taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4)) =
      8 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
        taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
        taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4) := by ring
  rw [hrew] at hfull
  let wq : ℚ := (m : ℚ) / n + (k : ℚ) * ((m' : ℚ) / n')
  let r : ℚ := 8 * (-1 : ℚ) ^ k * taylorSinRat 0 N₁ (wq / 4) * taylorCosRat 0 N₂ (wq / 4) *
    taylorSinRat 0 N₃ ((m' : ℚ) / (4 * n') - wq / 4) *
    taylorCosRat 0 N₄ ((m' : ℚ) / (4 * n') - wq / 4)
  have hr : (r : ℝ) = 8 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
      taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
      taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4) := by
    simp [r, wq, w]
  rw [← hr] at hfull
  obtain ⟨m₃, n₃, hdiv, hrep⟩ := hfull.exists_represents_of_rat
  exact ⟨m₃, n₃, by rw [hdiv, hr], hrep⟩

/-! ### Repaired Theorem 7.4 (`transcendental_func_taylor.tex:425-473`) -/

/-- Repaired Theorem 7.4, Part i (`0 < w < 1`): uses
`addDiffPrecision (m / n) ((2k + 1) * m' / (2n'))` (with absolute value) and odd `N₁`. -/
theorem thm_extend_cos_1 {x : ℝ} {m n m' n' : ℤ} {p s₁ N₁ : ℕ} {k : ℤ}
    (hx : Represents x m n p) (hpi : Represents Real.pi m' n' p)
    (hw0 : 0 < (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')))
    (hw1 : (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')) < 1)
    (hs₁ : addDiffPrecision ((m : ℝ) / n)
      (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) ≤ (s₁ : ℝ))
    (hN₁_odd : Odd N₁)
    (hN₁ : (2 : ℝ) ^ (p - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hp : s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3) ≤ p) :
    let w := (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))
    let i₁ := s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
    ∃ m₁ n₁ : ℤ,
      (m₁ : ℝ) / n₁ = (-1 : ℝ) ^ k * taylorSin 0 N₁ w ∧
      Represents (Real.cos x) m₁ n₁ (p - i₁) := by
  intro w i₁
  have hy := relApprox_shift_cos hx hpi hw0 (by omega) hs₁
  have hsin := relApprox_sin_reduced_1 hy hw0 hw1 hN₁_odd hN₁ (by omega)
  have hfull := hsin.mul_const_left (zpow_neg_one_ne_zero k)
  rw [← cos_eq_zpow_mul_sin_add_half_pi x k, Nat.sub_sub] at hfull
  let wq : ℚ := (m : ℚ) / n + ((2 * k + 1 : ℤ) : ℚ) * ((m' : ℚ) / (2 * n'))
  let r : ℚ := (-1 : ℚ) ^ k * taylorSinRat 0 N₁ wq
  have hr : (r : ℝ) = (-1 : ℝ) ^ k * taylorSin 0 N₁ w := by
    simp [r, wq, w]
  rw [← hr] at hfull
  obtain ⟨m₁, n₁, hdiv, hrep⟩ := hfull.exists_represents_of_rat
  exact ⟨m₁, n₁, by rw [hdiv, hr], hrep⟩

/-- Repaired Theorem 7.4, Part ii (`1 ≤ w < 2`): uses
`addDiffPrecision (m / n) ((2k + 1) * m' / (2n'))` and odd `N₁, N₂`. -/
theorem thm_extend_cos_2 {x : ℝ} {m n m' n' : ℤ} {p s₁ N₁ N₂ : ℕ} {k : ℤ}
    (hx : Represents x m n p) (hpi : Represents Real.pi m' n' p)
    (hw1 : 1 ≤ (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')))
    (hw2 : (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')) < 2)
    (hs₁ : addDiffPrecision ((m : ℝ) / n)
      (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) ≤ (s₁ : ℝ))
    (hN₁_odd : Odd N₁) (hN₂_odd : Odd N₂)
    (hN₁ : (2 : ℝ) ^ (p - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hN₂ : (2 : ℝ) ^ (p - s₁) <
      (((2 * N₂ + 1).factorial : ℝ) * ((2 * N₂ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₂)))
    (hp : s₁ + max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3) + 2 ≤ p) :
    let w := (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))
    let t₂ := max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
      (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3)
    let i₂ := s₁ + t₂ + 2
    ∃ m₂ n₂ : ℤ,
      (m₂ : ℝ) / n₂ = 2 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2) ∧
      Represents (Real.cos x) m₂ n₂ (p - i₂) := by
  intro w t₂ i₂
  have hy := relApprox_shift_cos hx hpi (by linarith) (by omega) hs₁
  have hsin := relApprox_sin_reduced_2 hy hw1 hw2 hN₁_odd hN₂_odd hN₁ hN₂ (by omega)
  have hfull := hsin.mul_const_left (zpow_neg_one_ne_zero k)
  rw [← cos_eq_zpow_mul_sin_add_half_pi x k, show p - s₁ - t₂ - 2 = p - i₂ by omega] at hfull
  have hrew : (-1 : ℝ) ^ k * (2 * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2)) =
      2 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2) := by ring
  rw [hrew] at hfull
  let wq : ℚ := (m : ℚ) / n + ((2 * k + 1 : ℤ) : ℚ) * ((m' : ℚ) / (2 * n'))
  let r : ℚ := 2 * (-1 : ℚ) ^ k * taylorSinRat 0 N₁ (wq / 2) * taylorCosRat 0 N₂ (wq / 2)
  have hr : (r : ℝ) = 2 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2) := by
    simp [r, wq, w]
  rw [← hr] at hfull
  obtain ⟨m₂, n₂, hdiv, hrep⟩ := hfull.exists_represents_of_rat
  exact ⟨m₂, n₂, by rw [hdiv, hr], hrep⟩

/-- Repaired Theorem 7.4, Part iii (`2 ≤ w < m' / n'`): uses
`addDiffPrecision (m / n) ((2k + 1) * m' / (2n'))` and odd `N₁..N₄`. -/
theorem thm_extend_cos_3 {x : ℝ} {m n m' n' : ℤ} {p s₁ s₂ N₁ N₂ N₃ N₄ : ℕ} {k : ℤ}
    (hx : Represents x m n p) (hpi : Represents Real.pi m' n' p)
    (hw2 : 2 ≤ (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')))
    (hw_lt : (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')) < (m' : ℝ) / n')
    (hs₁ : addDiffPrecision ((m : ℝ) / n)
      (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) ≤ (s₁ : ℝ))
    (hs₂ : addDiffPrecision ((m' : ℝ) / (4 * n'))
      (((m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) / 4) ≤ (s₂ : ℝ))
    (hN₁_odd : Odd N₁) (hN₂_odd : Odd N₂) (hN₃_odd : Odd N₃) (hN₄_odd : Odd N₄)
    (hN₁ : (2 : ℝ) ^ (p - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hN₂ : (2 : ℝ) ^ (p - s₁) <
      (((2 * N₂ + 1).factorial : ℝ) * ((2 * N₂ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₂)))
    (hN₃ : (2 : ℝ) ^ (p - s₁ - s₂) <
      (5 / 6 : ℝ) * (((2 * N₃ + 2).factorial : ℝ) * ((2 * N₃ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₃)))
    (hN₄ : (2 : ℝ) ^ (p - s₁ - s₂) <
      (((2 * N₄ + 1).factorial : ℝ) * ((2 * N₄ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₄)))
    (hp : s₁ + s₂ + max (max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3))
        (max (2 * Nat.ceil (Real.logb 2 ((2 * N₃ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₄ - 2 : ℕ) : ℝ)) + 3)) + 6 ≤ p) :
    let w := (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))
    let t₃ := max (max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3))
        (max (2 * Nat.ceil (Real.logb 2 ((2 * N₃ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₄ - 2 : ℕ) : ℝ)) + 3))
    let i₃ := s₁ + s₂ + t₃ + 6
    ∃ m₃ n₃ : ℤ,
      (m₃ : ℝ) / n₃ =
        8 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
          taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
          taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4) ∧
      Represents (Real.cos x) m₃ n₃ (p - i₃) := by
  intro w t₃ i₃
  have hy := relApprox_shift_cos hx hpi (by linarith) (by omega) hs₁
  have hsin := relApprox_sin_reduced_3 hpi (Nat.sub_le p s₁) hy hw2 hw_lt hs₂
    hN₁_odd hN₂_odd hN₃_odd hN₄_odd hN₁ hN₂ hN₃ hN₄ (by omega)
  have hfull := hsin.mul_const_left (zpow_neg_one_ne_zero k)
  rw [← cos_eq_zpow_mul_sin_add_half_pi x k, show p - s₁ - s₂ - t₃ - 6 = p - i₃ by omega] at hfull
  have hrew : (-1 : ℝ) ^ k * (8 * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
      taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
      taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4)) =
      8 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
        taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
        taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4) := by ring
  rw [hrew] at hfull
  let wq : ℚ := (m : ℚ) / n + ((2 * k + 1 : ℤ) : ℚ) * ((m' : ℚ) / (2 * n'))
  let r : ℚ := 8 * (-1 : ℚ) ^ k * taylorSinRat 0 N₁ (wq / 4) * taylorCosRat 0 N₂ (wq / 4) *
    taylorSinRat 0 N₃ ((m' : ℚ) / (4 * n') - wq / 4) *
    taylorCosRat 0 N₄ ((m' : ℚ) / (4 * n') - wq / 4)
  have hr : (r : ℝ) = 8 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
      taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
      taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4) := by
    simp [r, wq, w]
  rw [← hr] at hfull
  obtain ⟨m₃, n₃, hdiv, hrep⟩ := hfull.exists_represents_of_rat
  exact ⟨m₃, n₃, by rw [hdiv, hr], hrep⟩

/-! ### Counterexamples to the literal statements of Theorems 7.3 and 7.4 -/

private lemma taylorSin_pos_of_odd {N : ℕ} (hodd : Odd N) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < taylorSin 0 N y := by
  obtain ⟨k, rfl⟩ := hodd
  have hpair : taylorSin 0 (2 * k + 1) y =
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ (2 * i) / ((4 * i + 1).factorial : ℝ) * y ^ (4 * i + 1) +
          (-1 : ℝ) ^ (2 * i + 1) / ((4 * i + 3).factorial : ℝ) * y ^ (4 * i + 3)) := by
    induction k with
    | zero =>
      rw [taylorSin_def, Finset.sum_range_one]
      have h01 : Finset.Icc 0 1 = {0, 1} := by decide
      rw [h01, Finset.sum_pair (by decide)]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, taylorSin_def, taylorSin_def]
      have hsplit : Finset.Icc 0 (2 * (k + 1) + 1) =
          insert (2 * k + 3) (insert (2 * k + 2) (Finset.Icc 0 (2 * k + 1))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
      have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      have h3 : 4 * (k + 1) + 1 = 2 * (2 * k + 2) + 1 := by omega
      have h4 : 4 * (k + 1) + 3 = 2 * (2 * k + 3) + 1 := by omega
      rw [h2, h1, h3, h4]
      ring
  rw [hpair]
  exact Finset.sum_pos (fun i _ ↦ prop_sin_sign_pos hy0 hy1 i)
    ⟨0, Finset.mem_range.mpr (by omega)⟩

private lemma pi_rep_18 : Represents Real.pi 3141593 1000000 18 := by
  refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
  have hlo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hhi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  push_cast
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3141593 / 1000000), abs_sub_lt_iff]
  constructor <;> linarith

private lemma ceil_logb_two_five : Nat.ceil (Real.logb 2 ((2 * 3 - 1 : ℕ) : ℝ)) ≤ 3 := by
  rw [show ((2 * 3 - 1 : ℕ) : ℝ) = 5 by norm_num, Nat.ceil_le, Real.logb,
    div_le_iff₀ (Real.log_pos (by norm_num))]
  push_cast
  have h8 : (3 : ℝ) * Real.log 2 = Real.log 8 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [h8]
  exact Real.log_le_log (by norm_num) (by norm_num)

private lemma addDiffPrecision_seven_half_bounds :
    (4 : ℝ) < addDiffPrecision ((7 : ℝ) / 2) (-((3141593 : ℝ) / 1000000)) ∧
      addDiffPrecision ((7 : ℝ) / 2) (-((3141593 : ℝ) / 1000000)) ≤ 5 := by
  rw [addDiffPrecision_eq_logb_add_div_sub (by norm_num) (by norm_num)]
  have hratio : (|(7 : ℝ) / 2| + |-((3141593 : ℝ) / 1000000)|) /
      |(|(7 : ℝ) / 2| - |-((3141593 : ℝ) / 1000000)|)| = 6641593 / 358407 := by
    norm_num
  rw [hratio]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [Real.logb, lt_div_iff₀ hlog2]
    have h16 : (4 : ℝ) * Real.log 2 = Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h16]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [Real.logb, div_le_iff₀ hlog2]
    have h32 : (5 : ℝ) * Real.log 2 = Real.log 32 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h32]
    exact Real.log_le_log (by norm_num) (by norm_num)

/-- Counterexample to literal Theorem 7.3 (`transcendental_func_taylor.tex:271-308`):
for `x = 7/2`, `m = 7`, `n = 2`, `m' = 3141593`, `n' = 1000000`, `k = -1`, `p = 18`, minimal
`s₁ = 5`, and minimal odd `N₁ = 3`, every standing and local hypothesis of Theorem 7.3
Part i holds (including `0 < w < 1`, `w < m'/n'`, minimality of `s₁` and odd `N₁`, and
`s₁ + (2 * ⌈log₂(2N₁ - 1)⌉₊ + 3) < p`), yet `sin(7/2) < 0 < taylorSin 0 N₁ w`, so the unsigned
approximation fails `Represents (sin x) m₁ n₁ q` at every precision `q : ℕ`. -/
theorem counterexample_extend_sin_missing_sign :
    ∃ (x : ℝ) (m n m' n' k : ℤ) (p s₁ N₁ : ℕ),
      Represents x m n p ∧ 1 ≤ |(m : ℝ) / n| ∧ Represents Real.pi m' n' p ∧
      0 < (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') ∧
      (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < 1 ∧
      (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < (m' : ℝ) / n' ∧
      addDiffPrecision ((m : ℝ) / n) ((k : ℝ) * ((m' : ℝ) / n')) ≤ (s₁ : ℝ) ∧
      (∀ s < s₁, ¬ (addDiffPrecision ((m : ℝ) / n) ((k : ℝ) * ((m' : ℝ) / n')) ≤ (s : ℝ))) ∧
      Odd N₁ ∧
      (2 : ℝ) ^ (p - s₁) <
        (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
          (2 : ℝ) ^ (2 * N₁)) ∧
      (∀ M < N₁, Odd M →
        ¬ ((2 : ℝ) ^ (p - s₁) <
          (5 / 6 : ℝ) * (((2 * M + 2).factorial : ℝ) * ((2 * M - 1 : ℕ) : ℝ) ^ 2 /
            (2 : ℝ) ^ (2 * M)))) ∧
      s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3) < p ∧
      ∀ (m₁ n₁ : ℤ) (q : ℕ),
        (m₁ : ℝ) / n₁ = taylorSin 0 N₁ ((m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')) →
        ¬ Represents (Real.sin x) m₁ n₁ q := by
  refine ⟨7 / 2, 7, 2, 3141593, 1000000, -1, 18, 5, 3, ?_, ?_, pi_rep_18, ?_, ?_, ?_, ?_, ?_,
    ⟨1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact Represents.of_relApprox (by norm_num) (by norm_num)
      (by push_cast; exact relApprox_self (by norm_num) 18)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · push_cast
    simpa [neg_one_mul] using addDiffPrecision_seven_half_bounds.2
  · intro s hs hle
    push_cast at hle
    rw [neg_one_mul] at hle
    have h4 : (s : ℝ) ≤ 4 := by exact_mod_cast (show s ≤ 4 by omega)
    linarith [addDiffPrecision_seven_half_bounds.1]
  · norm_num [Nat.factorial]
  · intro M hM ⟨r, hr⟩
    have hr0 : r = 0 := by omega
    subst hr0
    subst hr
    norm_num [Nat.factorial]
  · have hceil := ceil_logb_two_five
    omega
  · intro m₁ n₁ q hdiv hrep
    have hw0 : (0 : ℝ) < (7 : ℝ) / 2 + (-1 : ℤ) * ((3141593 : ℝ) / 1000000) := by norm_num
    have hw1 : (7 : ℝ) / 2 + (-1 : ℤ) * ((3141593 : ℝ) / 1000000) < 1 := by norm_num
    have htpos : 0 < (m₁ : ℝ) / n₁ := by
      rw [hdiv]
      exact taylorSin_pos_of_odd ⟨1, rfl⟩ hw0 hw1
    have hsin_pos : 0 < Real.sin (7 / 2) := hrep.pos_of_div_pos htpos
    have hsin_neg : Real.sin (7 / 2) < 0 := by
      have harg : (7 : ℝ) / 2 = (7 / 2 - Real.pi) + Real.pi := by ring
      rw [harg, Real.sin_add_pi]
      have hpos : 0 < Real.sin (7 / 2 - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_lt_d2]) (by linarith [Real.pi_gt_three])
      linarith
    linarith

private lemma logb_lt_zero_of_neg_ratio {a b : ℝ} (ha : 0 < a) (hb : b < 0) (hab : -b < a) :
    Real.logb 2 ((1 + min a b / max a b) / (1 - min a b / max a b)) < 0 := by
  have hmin : min a b = b := min_eq_right (by linarith)
  have hmax : max a b = a := max_eq_left (by linarith)
  rw [hmin, hmax]
  have hr_neg : b / a < 0 := div_neg_of_neg_of_pos hb ha
  have hr_gt : -1 < b / a := by
    rw [lt_div_iff₀ ha]; linarith
  have hnum_pos : 0 < 1 + b / a := by linarith
  have hden_pos : 0 < 1 - b / a := by linarith
  have hfrac_lt : (1 + b / a) / (1 - b / a) < 1 := (div_lt_one hden_pos).mpr (by linarith)
  exact Real.logb_neg (by norm_num) (div_pos hnum_pos hden_pos) hfrac_lt

private lemma ceil_logb_two_nine : Nat.ceil (Real.logb 2 ((2 * 5 - 1 : ℕ) : ℝ)) = 4 := by
  rw [show ((2 * 5 - 1 : ℕ) : ℝ) = 9 by norm_num]
  apply le_antisymm
  · rw [Nat.ceil_le, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    push_cast
    have h16 : (4 : ℝ) * Real.log 2 = Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h16]
    exact Real.log_le_log (by norm_num) (by norm_num)
  · by_contra hlt
    push Not at hlt
    have hle3 : Nat.ceil (Real.logb 2 (9 : ℝ)) ≤ 3 := by omega
    rw [Nat.ceil_le, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))] at hle3
    push_cast at hle3
    have h8 : (3 : ℝ) * Real.log 2 = Real.log 8 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h8] at hle3
    have : (9 : ℝ) ≤ 8 := (Real.log_le_log_iff (by norm_num) (by norm_num)).mp hle3
    norm_num at this

/-- Counterexample to literal Theorem 7.3 (`transcendental_func_taylor.tex:296`) with even
`k = -2` (independent of the `(-1)^k` sign error): omitting the absolute value around `k * m' / n'`
makes the literal lower bound for `s₁` negative, so minimal `s₁ = 0` and minimal odd `N₁ = 5`
satisfy every standing and local hypothesis (including `w < m'/n'` and non-underflowing output
precision), while the resulting precision bound `p - t₁ = 7` is violated. -/
theorem counterexample_extend_sin_missing_abs :
    ∃ (x : ℝ) (m n m' n' k : ℤ) (p s₁ N₁ : ℕ),
      Even k ∧
      Represents x m n p ∧ 1 ≤ |(m : ℝ) / n| ∧ Represents Real.pi m' n' p ∧
      0 < (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') ∧
      (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < 1 ∧
      (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < (m' : ℝ) / n' ∧
      Real.logb 2
        ((1 + min |(m : ℝ) / n| ((k : ℝ) * ((m' : ℝ) / n')) /
            max |(m : ℝ) / n| ((k : ℝ) * ((m' : ℝ) / n'))) /
         (1 - min |(m : ℝ) / n| ((k : ℝ) * ((m' : ℝ) / n')) /
            max |(m : ℝ) / n| ((k : ℝ) * ((m' : ℝ) / n')))) ≤ (s₁ : ℝ) ∧
      (∀ s < s₁,
        ¬ (Real.logb 2
          ((1 + min |(m : ℝ) / n| ((k : ℝ) * ((m' : ℝ) / n')) /
              max |(m : ℝ) / n| ((k : ℝ) * ((m' : ℝ) / n'))) /
           (1 - min |(m : ℝ) / n| ((k : ℝ) * ((m' : ℝ) / n')) /
              max |(m : ℝ) / n| ((k : ℝ) * ((m' : ℝ) / n')))) ≤ (s : ℝ))) ∧
      Odd N₁ ∧
      (2 : ℝ) ^ (p - s₁) <
        (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
          (2 : ℝ) ^ (2 * N₁)) ∧
      (∀ M < N₁, Odd M →
        ¬ ((2 : ℝ) ^ (p - s₁) <
          (5 / 6 : ℝ) * (((2 * M + 2).factorial : ℝ) * ((2 * M - 1 : ℕ) : ℝ) ^ 2 /
            (2 : ℝ) ^ (2 * M)))) ∧
      s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3) < p ∧
      ∀ (m₁ n₁ : ℤ),
        (m₁ : ℝ) / n₁ = taylorSin 0 N₁ ((m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')) →
        ¬ Represents (Real.sin x) m₁ n₁
          (p - (s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3))) := by
  let m : ℤ := 2 * 3141593 * 512 + 1000000
  let n : ℤ := 512000000
  let x : ℝ := (m : ℝ) / n + 1 / 50000
  refine ⟨x, m, n, 3141593, 1000000, -2, 18, 0, 5, ⟨-1, rfl⟩, ?_, ?_, pi_rep_18, ?_, ?_, ?_, ?_,
    ?_, ⟨2, rfl⟩, ?_, ?_, ?_, ?_⟩
  · -- `Represents x m n 18`
    refine represents_iff.mpr ⟨by norm_num [m], by norm_num [n], ?_⟩
    simp only [x, m, n]
    norm_num
  · norm_num [m, n]
  · norm_num [m, n]
  · norm_num [m, n]
  · norm_num [m, n]
  · -- Literal `s₁ = 0` bound holds because `k * m' / n' < 0`
    have hneg := logb_lt_zero_of_neg_ratio
      (a := |(m : ℝ) / n|) (b := ((-2 : ℤ) : ℝ) * ((3141593 : ℝ) / 1000000))
      (by norm_num [m, n]) (by norm_num) (by norm_num [m, n])
    exact le_of_lt (by simpa using hneg)
  · intro s hs
    omega
  · -- `2^18 < (5/6) * 12! * 9^2 / 2^10`
    norm_num [Nat.factorial]
  · intro M hM ⟨r, hr⟩
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with rfl | rfl <;> subst hr <;> norm_num [Nat.factorial]
  · rw [ceil_logb_two_nine]
    omega
  · intro m₁ n₁ hdiv hrep
    set w : ℝ := (m : ℝ) / n + ((-2 : ℤ) : ℝ) * ((3141593 : ℝ) / 1000000)
    have hw : w = 1 / 512 := by norm_num [w, m, n]
    have hceil : Nat.ceil (Real.logb 2 ((2 * 5 - 1 : ℕ) : ℝ)) = 4 := ceil_logb_two_nine
    have hprec : 18 - (0 + (2 * Nat.ceil (Real.logb 2 ((2 * 5 - 1 : ℕ) : ℝ)) + 3)) = 7 := by
      rw [hceil]
    rw [hprec] at hrep
    have hsin_eq : Real.sin x = Real.sin (x - 2 * Real.pi) := (Real.sin_sub_two_pi x).symm
    have hy_lo : (1 : ℝ) / 512 + 1 / 50000 < x - 2 * Real.pi := by
      have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
      have hx_val : x = 2 * ((3141593 : ℝ) / 1000000) + 1 / 512 + 1 / 50000 := by
        norm_num [x, m, n]
      linarith
    have hy_hi : x - 2 * Real.pi < 1 / 400 := by
      have hpi_gt : 3.141592 < Real.pi := Real.pi_gt_d6
      have hx_val : x = 2 * ((3141593 : ℝ) / 1000000) + 1 / 512 + 1 / 50000 := by
        norm_num [x, m, n]
      linarith
    -- `sin y ≥ y - y^3 / 6` for `y > 0`, while `taylorSin 0 5 (1/512) ≤ 1/512`
    have hrem_y := abs_sin_sub_taylorSin_le 0 (x - 2 * Real.pi)
    have hts0 : taylorSin 0 0 (x - 2 * Real.pi) = x - 2 * Real.pi := by
      rw [taylorSin_def]; simp
    rw [hts0] at hrem_y
    have hy_pos : 0 < x - 2 * Real.pi := lt_trans (by norm_num) hy_lo
    rw [abs_of_pos hy_pos] at hrem_y
    have hsin_lb : (x - 2 * Real.pi) - (x - 2 * Real.pi) ^ 2 / 2 ≤ Real.sin x := by
      rw [hsin_eq]
      have h := (abs_sub_le_iff.mp hrem_y).2
      rw [show 2 * 0 + 2 = 2 from rfl,
        show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial]] at h
      linarith
    have hrem_w := abs_sin_sub_taylorSin_le 5 w
    have hsin_w_le : Real.sin w ≤ w := Real.sin_le (by rw [hw]; norm_num)
    have htw_ub : taylorSin 0 5 w ≤ w + w ^ 12 / ((12 : ℕ).factorial : ℝ) := by
      have h := (abs_sub_le_iff.mp hrem_w).2
      rw [abs_of_pos (by rw [hw]; norm_num), show 2 * 5 + 2 = 12 from rfl] at h
      calc taylorSin 0 5 w
          = Real.sin w + (taylorSin 0 5 w - Real.sin w) := by ring
        _ ≤ w + w ^ 12 / ((12 : ℕ).factorial : ℝ) := add_le_add hsin_w_le h
    have htw_pos : 0 < taylorSin 0 5 w := taylorSin_pos_of_odd ⟨2, rfl⟩
      (by rw [hw]; norm_num) (by rw [hw]; norm_num)
    have hbound := hrep.abs_sub_lt
    have harg_w : (m : ℝ) / n + ((-2 : ℤ) : ℝ) *
        (((3141593 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ)) = w := by
      simp only [w]; push_cast; ring
    rw [harg_w] at hdiv
    rw [hdiv, abs_of_pos htw_pos] at hbound
    have hupper := (abs_sub_lt_iff.mp hbound).1
    have hy_sq : (x - 2 * Real.pi) ^ 2 / 2 < 1 / 300000 := by nlinarith
    have hw12 : w ^ 12 / ((12 : ℕ).factorial : ℝ) < 1 / 1000000 := by
      rw [hw]; norm_num [Nat.factorial]
    have htw_div : taylorSin 0 5 w / (2 : ℝ) ^ 7 < 16 / 1000000 := by
      rw [hw] at htw_ub
      linarith
    rw [hw] at htw_ub
    linarith

/-- Counterexample to literal Theorem 7.4 (`transcendental_func_taylor.tex:425-461`):
omitting the absolute value around `(2k + 1) * m' / (2n')` makes the literal lower bound for `s₁`
negative whenever `2k + 1 < 0` (here `k = -1`), so minimal `s₁ = 0` and minimal odd `N₁ = 5`
satisfy every standing and local hypothesis (including `w < m'/n'` and non-underflowing output
precision), while the resulting precision bound `p - t₁ = 7` is violated. -/
theorem counterexample_extend_cos_missing_abs :
    ∃ (x : ℝ) (m n m' n' k : ℤ) (p s₁ N₁ : ℕ),
      Represents x m n p ∧ 1 ≤ |(m : ℝ) / n| ∧ Represents Real.pi m' n' p ∧
      0 < (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')) ∧
      (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')) < 1 ∧
      (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')) < (m' : ℝ) / n' ∧
      Real.logb 2
        ((1 + min |(m : ℝ) / n| (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) /
            max |(m : ℝ) / n| (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')))) /
         (1 - min |(m : ℝ) / n| (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) /
            max |(m : ℝ) / n| (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))))) ≤ (s₁ : ℝ) ∧
      (∀ s < s₁,
        ¬ (Real.logb 2
          ((1 + min |(m : ℝ) / n| (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) /
              max |(m : ℝ) / n| (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')))) /
           (1 - min |(m : ℝ) / n| (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) /
              max |(m : ℝ) / n| (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))))) ≤ (s : ℝ))) ∧
      Odd N₁ ∧
      (2 : ℝ) ^ (p - s₁) <
        (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
          (2 : ℝ) ^ (2 * N₁)) ∧
      (∀ M < N₁, Odd M →
        ¬ ((2 : ℝ) ^ (p - s₁) <
          (5 / 6 : ℝ) * (((2 * M + 2).factorial : ℝ) * ((2 * M - 1 : ℕ) : ℝ) ^ 2 /
            (2 : ℝ) ^ (2 * M)))) ∧
      s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3) < p ∧
      ∀ (m₁ n₁ : ℤ),
        (m₁ : ℝ) / n₁ =
          (-1 : ℝ) ^ k *
            taylorSin 0 N₁ ((m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) →
        ¬ Represents (Real.cos x) m₁ n₁
          (p - (s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3))) := by
  let m : ℤ := 3141593 * 1024 + 1000000
  let n : ℤ := 2048000000
  let x : ℝ := (m : ℝ) / n + 1 / 200000
  refine ⟨x, m, n, 3141593, 1000000, -1, 18, 0, 5, ?_, ?_, pi_rep_18, ?_, ?_, ?_, ?_, ?_,
    ⟨2, rfl⟩, ?_, ?_, ?_, ?_⟩
  · refine represents_iff.mpr ⟨by norm_num [m], by norm_num [n], ?_⟩
    simp only [x, m, n]
    norm_num
  · norm_num [m, n]
  · norm_num [m, n]
  · norm_num [m, n]
  · norm_num [m, n]
  · have hneg := logb_lt_zero_of_neg_ratio
      (a := |(m : ℝ) / n|) (b := ((2 * (-1 : ℤ) + 1 : ℤ) : ℝ) * ((3141593 : ℝ) / (2 * 1000000)))
      (by norm_num [m, n]) (by norm_num) (by norm_num [m, n])
    exact le_of_lt (by simpa using hneg)
  · intro s hs
    omega
  · norm_num [Nat.factorial]
  · intro M hM ⟨r, hr⟩
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with rfl | rfl <;> subst hr <;> norm_num [Nat.factorial]
  · rw [ceil_logb_two_nine]
    omega
  · intro m₁ n₁ hdiv hrep
    set w : ℝ := (m : ℝ) / n + ((2 * (-1 : ℤ) + 1 : ℤ) : ℝ) * ((3141593 : ℝ) / (2 * 1000000))
    have hw : w = 1 / 2048 := by norm_num [w, m, n]
    have hceil : Nat.ceil (Real.logb 2 ((2 * 5 - 1 : ℕ) : ℝ)) = 4 := ceil_logb_two_nine
    have hprec : 18 - (0 + (2 * Nat.ceil (Real.logb 2 ((2 * 5 - 1 : ℕ) : ℝ)) + 3)) = 7 := by
      rw [hceil]
    rw [hprec] at hrep
    have hcos_eq : Real.cos x = -Real.sin (x - Real.pi / 2) := by
      have h := cos_eq_zpow_mul_sin_add_half_pi x (-1)
      have harg : x + ((2 * (-1 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) = x - Real.pi / 2 := by
        push_cast; ring
      rw [harg] at h
      simpa using h
    have hy_lo : (1 : ℝ) / 2048 + 1 / 200000 < x - Real.pi / 2 := by
      have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
      have hx_val : x = ((3141593 : ℝ) / (2 * 1000000)) + 1 / 2048 + 1 / 200000 := by
        norm_num [x, m, n]
      linarith
    have hy_hi : x - Real.pi / 2 < 1 / 1000 := by
      have hpi_gt : 3.141592 < Real.pi := Real.pi_gt_d6
      have hx_val : x = ((3141593 : ℝ) / (2 * 1000000)) + 1 / 2048 + 1 / 200000 := by
        norm_num [x, m, n]
      linarith
    have hrem_y := abs_sin_sub_taylorSin_le 0 (x - Real.pi / 2)
    have hts0 : taylorSin 0 0 (x - Real.pi / 2) = x - Real.pi / 2 := by
      rw [taylorSin_def]; simp
    rw [hts0] at hrem_y
    have hy_pos : 0 < x - Real.pi / 2 := lt_trans (by norm_num) hy_lo
    rw [abs_of_pos hy_pos] at hrem_y
    have hsin_lb : (x - Real.pi / 2) - (x - Real.pi / 2) ^ 2 / 2 ≤ Real.sin (x - Real.pi / 2) := by
      have h := (abs_sub_le_iff.mp hrem_y).2
      rw [show 2 * 0 + 2 = 2 from rfl,
        show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial]] at h
      linarith
    have hrem_w := abs_sin_sub_taylorSin_le 5 w
    have hsin_w_le : Real.sin w ≤ w := Real.sin_le (by rw [hw]; norm_num)
    have htw_ub : taylorSin 0 5 w ≤ w + w ^ 12 / ((12 : ℕ).factorial : ℝ) := by
      have h := (abs_sub_le_iff.mp hrem_w).2
      rw [abs_of_pos (by rw [hw]; norm_num), show 2 * 5 + 2 = 12 from rfl] at h
      calc taylorSin 0 5 w
          = Real.sin w + (taylorSin 0 5 w - Real.sin w) := by ring
        _ ≤ w + w ^ 12 / ((12 : ℕ).factorial : ℝ) := add_le_add hsin_w_le h
    have htw_pos : 0 < taylorSin 0 5 w := taylorSin_pos_of_odd ⟨2, rfl⟩
      (by rw [hw]; norm_num) (by rw [hw]; norm_num)
    have hbound := hrep.abs_sub_lt
    have harg_w : (m : ℝ) / n + ((2 * (-1 : ℤ) + 1 : ℤ) : ℝ) *
        (((3141593 : ℤ) : ℝ) / (2 * ((1000000 : ℤ) : ℝ))) = w := by
      simp only [w]; push_cast; ring
    have hm1 : (m₁ : ℝ) / n₁ = -taylorSin 0 5 w := by
      rw [hdiv, harg_w]
      norm_num
    rw [hm1, hcos_eq, abs_neg, abs_of_pos htw_pos] at hbound
    have hdiff_eq : |-Real.sin (x - Real.pi / 2) - -taylorSin 0 5 w| =
        |Real.sin (x - Real.pi / 2) - taylorSin 0 5 w| := by
      rw [show -Real.sin (x - Real.pi / 2) - -taylorSin 0 5 w =
        -(Real.sin (x - Real.pi / 2) - taylorSin 0 5 w) by ring, abs_neg]
    rw [hdiff_eq] at hbound
    have hupper := (abs_sub_lt_iff.mp hbound).1
    have hy_sq : (x - Real.pi / 2) ^ 2 / 2 < 1 / 1000000 := by nlinarith
    have hw12 : w ^ 12 / ((12 : ℕ).factorial : ℝ) < 1 / 10000000 := by
      rw [hw]; norm_num [Nat.factorial]
    have htw_div : taylorSin 0 5 w / (2 : ℝ) ^ 7 < 39 / 10000000 := by
      rw [hw] at htw_ub
      linarith
    rw [hw] at htw_ub
    linarith

end Papers.arxiv_1509_06265
