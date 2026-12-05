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

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Operations and Power Precision Bounds

This module formalizes the exact-real approximation theorems for unary negation (Theorem 5.1),
multiplication (Theorem 5.2), inversion (Theorem 5.3), same-sign and opposite-sign addition
(Theorem 5.4), and integer powers (Lemma 1), together with reusable `RelApprox` versions (including
finite same-sign sums) used in the square-root and transcendental-function proofs.

## Main declarations

- `Papers.arxiv_1509_06265.thm_unary_neg`: Theorem 5.1
  (`algebraic_operations.tex:7-18`).
- `Papers.arxiv_1509_06265.thm_mult`: Theorem 5.2 (`algebraic_operations.tex:42-91`).
- `Papers.arxiv_1509_06265.thm_inverse`: Theorem 5.3
  (`algebraic_operations.tex:117-156`).
- `Papers.arxiv_1509_06265.thm_add_same_sign`, `Papers.arxiv_1509_06265.thm_add_diff_sign`:
  Theorem 5.4 (`algebraic_operations.tex:180-248`).
- `Papers.arxiv_1509_06265.lm_power`: Lemma 1 (`useful_facts.tex:157-168`).
- `Papers.arxiv_1509_06265.relApprox_mul`, `Papers.arxiv_1509_06265.relApprox_inv`,
  `Papers.arxiv_1509_06265.relApprox_add_same_sign`,
  `Papers.arxiv_1509_06265.relApprox_add_diff_sign`,
  `Papers.arxiv_1509_06265.relApprox_finset_sum_of_pos`,
  `Papers.arxiv_1509_06265.relApprox_finset_sum_of_neg`,
  `Papers.arxiv_1509_06265.relApprox_pow`: real-valued `RelApprox` counterparts.

## Source correspondence

Corresponds to `arXiv:1509.06265v1`:
- `algebraic_operations.tex:7-248` (Theorem 5.1, Theorem 5.2, Theorem 5.3, Theorem 5.4)
- `useful_facts.tex:157-168` (Lemma 1)

## Formalization notes

None in this module. Natural-number precision bounds (`2 ≤ p`, `1 ≤ p`, `i ≤ p`,
`2 * ⌈log₂ k⌉₊ ≤ p`) and non-cancellation (`m * n' + m' * n ≠ 0`) ensure output precisions belong
to `ℕ` and output numerators lie in `ℤ \ {0}` per Definition 1.
-/

public section

namespace Papers.arxiv_1509_06265

/-! ### Unary negation (Theorem 5.1) -/

/-- Theorem 5.1: if `x` is represented by `(m, n, p)`, then `-x` is represented by
`(-m, n, p)`. -/
theorem thm_unary_neg {x : ℝ} {m n : ℤ} {p : ℕ} (hx : Represents x m n p) :
    Represents (-x) (-m) n p := by
  have h := hx.relApprox.neg
  have hdiv : ((-m : ℤ) : ℝ) / n = -((m : ℝ) / n) := by
    push_cast
    ring
  refine Represents.of_relApprox (neg_ne_zero.mpr hx.m_ne_zero) hx.n_ne_zero ?_
  rwa [hdiv]

/-! ### Multiplication (Theorem 5.2) -/

/-- Real-valued multiplication theorem (Theorem 5.2): if `RelApprox x a p` and `RelApprox y b p`
with `2 ≤ p`, then `RelApprox (x * y) (a * b) (p - 2)`. -/
theorem relApprox_mul {x y a b : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hx : RelApprox x a p) (hy : RelApprox y b p) :
    RelApprox (x * y) (a * b) (p - 2) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have h1m : 0 ≤ 1 - 1 / (2 : ℝ) ^ p := by
    have : 1 / (2 : ℝ) ^ p ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have h1p : 0 < 1 + 1 / (2 : ℝ) ^ p := by positivity
  have hpos2 := prop_prec2_pos_nat hp
  have hneg2 := prop_prec2_neg_nat hp
  rcases lt_or_gt_of_ne hx.ne_zero with ha | ha <;>
    rcases lt_or_gt_of_ne hy.ne_zero with hb | hb
  · -- Case `a < 0, b < 0` (`a * b > 0`)
    have ⟨hxlo, hxhi⟩ := hx.bounds_of_neg ha
    have ⟨hylo, hyhi⟩ := hy.bounds_of_neg hb
    have hxneg : x < 0 := hx.neg_of_neg ha
    have hyneg : y < 0 := hy.neg_of_neg hb
    have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
    apply RelApprox.of_bounds_of_pos hab
    · have hmul : (a * (1 - 1 / (2 : ℝ) ^ p)) * (b * (1 - 1 / (2 : ℝ) ^ p)) < x * y := by
        have h1' : 0 < -x := neg_pos.mpr hxneg
        have h2' : 0 < -y := neg_pos.mpr hyneg
        have h3' : 0 ≤ -(a * (1 - 1 / (2 : ℝ) ^ p)) := by nlinarith
        have h4' : 0 ≤ -(b * (1 - 1 / (2 : ℝ) ^ p)) := by nlinarith
        have hlt : (-(a * (1 - 1 / (2 : ℝ) ^ p))) * (-(b * (1 - 1 / (2 : ℝ) ^ p))) <
            (-x) * (-y) := by
          have : -(a * (1 - 1 / (2 : ℝ) ^ p)) < -x := by linarith
          have : -(b * (1 - 1 / (2 : ℝ) ^ p)) < -y := by linarith
          nlinarith
        linarith
      calc (a * b) * (1 - 1 / (2 : ℝ) ^ (p - 2))
          ≤ (a * b) * (1 - 1 / (2 : ℝ) ^ p) ^ 2 :=
            mul_le_mul_of_nonneg_left hneg2 hab.le
        _ = (a * (1 - 1 / (2 : ℝ) ^ p)) * (b * (1 - 1 / (2 : ℝ) ^ p)) := by ring
        _ < x * y := hmul
    · have hmul : x * y < (a * (1 + 1 / (2 : ℝ) ^ p)) * (b * (1 + 1 / (2 : ℝ) ^ p)) := by
        have h1' : 0 < -x := neg_pos.mpr hxneg
        have h2' : 0 < -y := neg_pos.mpr hyneg
        have : -x < -(a * (1 + 1 / (2 : ℝ) ^ p)) := by linarith
        have : -y < -(b * (1 + 1 / (2 : ℝ) ^ p)) := by linarith
        have hlt : (-x) * (-y) <
            (-(a * (1 + 1 / (2 : ℝ) ^ p))) * (-(b * (1 + 1 / (2 : ℝ) ^ p))) := by nlinarith
        linarith
      calc x * y
          < (a * (1 + 1 / (2 : ℝ) ^ p)) * (b * (1 + 1 / (2 : ℝ) ^ p)) := hmul
        _ = (a * b) * (1 + 1 / (2 : ℝ) ^ p) ^ 2 := by ring
        _ ≤ (a * b) * (1 + 1 / (2 : ℝ) ^ (p - 2)) :=
            mul_le_mul_of_nonneg_left hpos2 hab.le
  · -- Case `a < 0, b > 0` (`a * b < 0`)
    have ⟨hxlo, hxhi⟩ := hx.bounds_of_neg ha
    have ⟨hylo, hyhi⟩ := hy.bounds_of_pos hb
    have hxneg : x < 0 := hx.neg_of_neg ha
    have hypos : 0 < y := hy.pos_of_pos hb
    have hab : a * b < 0 := mul_neg_of_neg_of_pos ha hb
    apply RelApprox.of_bounds_of_neg hab
    · have hmul : (a * (1 + 1 / (2 : ℝ) ^ p)) * (b * (1 + 1 / (2 : ℝ) ^ p)) < x * y := by
        have : 0 < -x := neg_pos.mpr hxneg
        have : -x < -(a * (1 + 1 / (2 : ℝ) ^ p)) := by linarith
        have : 0 < -(a * (1 + 1 / (2 : ℝ) ^ p)) := by linarith
        have : (-x) * y < (-(a * (1 + 1 / (2 : ℝ) ^ p))) * (b * (1 + 1 / (2 : ℝ) ^ p)) := by
          nlinarith
        linarith
      calc (a * b) * (1 + 1 / (2 : ℝ) ^ (p - 2))
          ≤ (a * b) * (1 + 1 / (2 : ℝ) ^ p) ^ 2 :=
            mul_le_mul_of_nonpos_left hpos2 hab.le
        _ = (a * (1 + 1 / (2 : ℝ) ^ p)) * (b * (1 + 1 / (2 : ℝ) ^ p)) := by ring
        _ < x * y := hmul
    · have hmul : x * y < (a * (1 - 1 / (2 : ℝ) ^ p)) * (b * (1 - 1 / (2 : ℝ) ^ p)) := by
        have : 0 < -x := neg_pos.mpr hxneg
        have : 0 ≤ -(a * (1 - 1 / (2 : ℝ) ^ p)) := by nlinarith
        have : 0 ≤ b * (1 - 1 / (2 : ℝ) ^ p) := by nlinarith
        have : -(a * (1 - 1 / (2 : ℝ) ^ p)) < -x := by linarith
        have : (-(a * (1 - 1 / (2 : ℝ) ^ p))) * (b * (1 - 1 / (2 : ℝ) ^ p)) < (-x) * y := by
          nlinarith
        linarith
      calc x * y
          < (a * (1 - 1 / (2 : ℝ) ^ p)) * (b * (1 - 1 / (2 : ℝ) ^ p)) := hmul
        _ = (a * b) * (1 - 1 / (2 : ℝ) ^ p) ^ 2 := by ring
        _ ≤ (a * b) * (1 - 1 / (2 : ℝ) ^ (p - 2)) :=
            mul_le_mul_of_nonpos_left hneg2 hab.le
  · -- Case `a > 0, b < 0` (`a * b < 0`)
    have ⟨hxlo, hxhi⟩ := hx.bounds_of_pos ha
    have ⟨hylo, hyhi⟩ := hy.bounds_of_neg hb
    have hxpos : 0 < x := hx.pos_of_pos ha
    have hyneg : y < 0 := hy.neg_of_neg hb
    have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
    apply RelApprox.of_bounds_of_neg hab
    · have hmul : (a * (1 + 1 / (2 : ℝ) ^ p)) * (b * (1 + 1 / (2 : ℝ) ^ p)) < x * y := by
        have : 0 < -y := neg_pos.mpr hyneg
        have : -y < -(b * (1 + 1 / (2 : ℝ) ^ p)) := by linarith
        have : 0 < -(b * (1 + 1 / (2 : ℝ) ^ p)) := by linarith
        have : x * (-y) < (a * (1 + 1 / (2 : ℝ) ^ p)) * (-(b * (1 + 1 / (2 : ℝ) ^ p))) := by
          nlinarith
        linarith
      calc (a * b) * (1 + 1 / (2 : ℝ) ^ (p - 2))
          ≤ (a * b) * (1 + 1 / (2 : ℝ) ^ p) ^ 2 :=
            mul_le_mul_of_nonpos_left hpos2 hab.le
        _ = (a * (1 + 1 / (2 : ℝ) ^ p)) * (b * (1 + 1 / (2 : ℝ) ^ p)) := by ring
        _ < x * y := hmul
    · have hmul : x * y < (a * (1 - 1 / (2 : ℝ) ^ p)) * (b * (1 - 1 / (2 : ℝ) ^ p)) := by
        have : 0 < -y := neg_pos.mpr hyneg
        have : 0 ≤ a * (1 - 1 / (2 : ℝ) ^ p) := by nlinarith
        have : 0 ≤ -(b * (1 - 1 / (2 : ℝ) ^ p)) := by nlinarith
        have : -(b * (1 - 1 / (2 : ℝ) ^ p)) < -y := by linarith
        have : (a * (1 - 1 / (2 : ℝ) ^ p)) * (-(b * (1 - 1 / (2 : ℝ) ^ p))) < x * (-y) := by
          nlinarith
        linarith
      calc x * y
          < (a * (1 - 1 / (2 : ℝ) ^ p)) * (b * (1 - 1 / (2 : ℝ) ^ p)) := hmul
        _ = (a * b) * (1 - 1 / (2 : ℝ) ^ p) ^ 2 := by ring
        _ ≤ (a * b) * (1 - 1 / (2 : ℝ) ^ (p - 2)) :=
            mul_le_mul_of_nonpos_left hneg2 hab.le
  · -- Case `a > 0, b > 0` (`a * b > 0`)
    have ⟨hxlo, hxhi⟩ := hx.bounds_of_pos ha
    have ⟨hylo, hyhi⟩ := hy.bounds_of_pos hb
    have hxpos : 0 < x := hx.pos_of_pos ha
    have hypos : 0 < y := hy.pos_of_pos hb
    have hab : 0 < a * b := mul_pos ha hb
    apply RelApprox.of_bounds_of_pos hab
    · have hmul : (a * (1 - 1 / (2 : ℝ) ^ p)) * (b * (1 - 1 / (2 : ℝ) ^ p)) < x * y := by
        have : 0 ≤ a * (1 - 1 / (2 : ℝ) ^ p) := by nlinarith
        have : 0 ≤ b * (1 - 1 / (2 : ℝ) ^ p) := by nlinarith
        nlinarith
      calc (a * b) * (1 - 1 / (2 : ℝ) ^ (p - 2))
          ≤ (a * b) * (1 - 1 / (2 : ℝ) ^ p) ^ 2 :=
            mul_le_mul_of_nonneg_left hneg2 hab.le
        _ = (a * (1 - 1 / (2 : ℝ) ^ p)) * (b * (1 - 1 / (2 : ℝ) ^ p)) := by ring
        _ < x * y := hmul
    · have hmul : x * y < (a * (1 + 1 / (2 : ℝ) ^ p)) * (b * (1 + 1 / (2 : ℝ) ^ p)) := by
        nlinarith
      calc x * y
          < (a * (1 + 1 / (2 : ℝ) ^ p)) * (b * (1 + 1 / (2 : ℝ) ^ p)) := hmul
        _ = (a * b) * (1 + 1 / (2 : ℝ) ^ p) ^ 2 := by ring
        _ ≤ (a * b) * (1 + 1 / (2 : ℝ) ^ (p - 2)) :=
            mul_le_mul_of_nonneg_left hpos2 hab.le

/-- Theorem 5.2: if `x` and `y` are represented by `(m, n, p)` and `(m', n', p)`
with `2 ≤ p`, then `x * y` is represented by `(m * m', n * n', p - 2)`. -/
theorem thm_mult {x y : ℝ} {m n m' n' : ℤ} {p : ℕ} (hp : 2 ≤ p)
    (hx : Represents x m n p) (hy : Represents y m' n' p) :
    Represents (x * y) (m * m') (n * n') (p - 2) := by
  have h := relApprox_mul hp hx.relApprox hy.relApprox
  have hdiv : ((m * m' : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ) = ((m : ℝ) / n) * ((m' : ℝ) / n') := by
    push_cast
    ring
  refine Represents.of_relApprox (mul_ne_zero hx.m_ne_zero hy.m_ne_zero)
    (mul_ne_zero hx.n_ne_zero hy.n_ne_zero) ?_
  rwa [hdiv]

/-! ### Inversion (Theorem 5.3) -/

/-- Real-valued inversion theorem (Theorem 5.3): if `RelApprox x a p` with `1 ≤ p`, then
`RelApprox x⁻¹ a⁻¹ (p - 1)`. -/
theorem relApprox_inv {x a : ℝ} {p : ℕ} (hp : 1 ≤ p) (hx : RelApprox x a p) :
    RelApprox x⁻¹ a⁻¹ (p - 1) := by
  have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h1m_pos : 0 < 1 - 1 / (2 : ℝ) ^ p := by
    have : 1 / (2 : ℝ) ^ p ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpow_pos (by norm_num)]
      linarith
    linarith
  have h1p_pos : 0 < 1 + 1 / (2 : ℝ) ^ p := by positivity
  have hpos1 := prop_prec1_pos hp
  have hneg1 := prop_prec1_neg hp
  have hinv_m : (1 - 1 / (2 : ℝ) ^ p)⁻¹ = (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) := by
    field_simp [hpow_pos.ne', (by linarith : (2 : ℝ) ^ p - 1 ≠ 0)]
  have hinv_p : (1 + 1 / (2 : ℝ) ^ p)⁻¹ = (2 : ℝ) ^ p / ((2 : ℝ) ^ p + 1) := by
    field_simp [hpow_pos.ne', (by linarith : (2 : ℝ) ^ p + 1 ≠ 0)]
  rcases lt_or_gt_of_ne hx.ne_zero with ha | ha
  · -- Case `a < 0`
    have ⟨hlo, hhi⟩ := hx.bounds_of_neg ha
    have hxneg : x < 0 := hx.neg_of_neg ha
    have hainv : a⁻¹ < 0 := inv_lt_zero.mpr ha
    apply RelApprox.of_bounds_of_neg hainv
    · have h1 : a⁻¹ * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) < x⁻¹ := by
        have hneg_rhs : a * (1 - 1 / (2 : ℝ) ^ p) < 0 := mul_neg_of_neg_of_pos ha h1m_pos
        have hlt := (inv_lt_inv_of_neg hneg_rhs hxneg).mpr hhi
        rwa [mul_inv, hinv_m] at hlt
      calc a⁻¹ * (1 + 1 / (2 : ℝ) ^ (p - 1))
          ≤ a⁻¹ * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) :=
            mul_le_mul_of_nonpos_left hpos1 hainv.le
        _ < x⁻¹ := h1
    · have h2 : x⁻¹ < a⁻¹ * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p + 1)) := by
        have hneg_lhs : a * (1 + 1 / (2 : ℝ) ^ p) < 0 := mul_neg_of_neg_of_pos ha h1p_pos
        have hlt := (inv_lt_inv_of_neg hxneg hneg_lhs).mpr hlo
        rwa [mul_inv, hinv_p] at hlt
      calc x⁻¹
          < a⁻¹ * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p + 1)) := h2
        _ ≤ a⁻¹ * (1 - 1 / (2 : ℝ) ^ (p - 1)) :=
            mul_le_mul_of_nonpos_left hneg1 hainv.le
  · -- Case `a > 0`
    have ⟨hlo, hhi⟩ := hx.bounds_of_pos ha
    have hxpos : 0 < x := hx.pos_of_pos ha
    have hainv : 0 < a⁻¹ := inv_pos.mpr ha
    apply RelApprox.of_bounds_of_pos hainv
    · have h1 : a⁻¹ * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p + 1)) < x⁻¹ := by
        have hlt := inv_strictAnti₀ hxpos hhi
        rwa [mul_inv, hinv_p] at hlt
      calc a⁻¹ * (1 - 1 / (2 : ℝ) ^ (p - 1))
          ≤ a⁻¹ * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p + 1)) :=
            mul_le_mul_of_nonneg_left hneg1 hainv.le
        _ < x⁻¹ := h1
    · have h2 : x⁻¹ < a⁻¹ * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) := by
        have : 0 < a * (1 - 1 / (2 : ℝ) ^ p) := mul_pos ha h1m_pos
        have hlt := inv_strictAnti₀ this hlo
        rwa [mul_inv, hinv_m] at hlt
      calc x⁻¹
          < a⁻¹ * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) := h2
        _ ≤ a⁻¹ * (1 + 1 / (2 : ℝ) ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left hpos1 hainv.le

/-- Theorem 5.3: if `x` is represented by `(m, n, p)` with `1 ≤ p`, then `x⁻¹` is
represented by `(n, m, p - 1)`. -/
theorem thm_inverse {x : ℝ} {m n : ℤ} {p : ℕ} (hp : 1 ≤ p) (hx : Represents x m n p) :
    Represents x⁻¹ n m (p - 1) := by
  have h := relApprox_inv hp hx.relApprox
  have hdiv : (n : ℝ) / m = ((m : ℝ) / n)⁻¹ := by
    rw [inv_div]
  refine Represents.of_relApprox hx.n_ne_zero hx.m_ne_zero ?_
  rwa [hdiv]

/-! ### Addition (Theorem 5.4) -/

/-- Real-valued same-sign addition (Theorem 5.4(i)): if `RelApprox x a p` and
`RelApprox y b p` with `a * b > 0`, then `RelApprox (x + y) (a + b) p`. -/
theorem relApprox_add_same_sign {x y a b : ℝ} {p : ℕ} (hab : 0 < a * b)
    (hx : RelApprox x a p) (hy : RelApprox y b p) :
    RelApprox (x + y) (a + b) p := by
  have habs : |a + b| = |a| + |b| := by
    rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos (by linarith)]
    · rw [abs_of_neg ha, abs_of_neg hb, abs_of_neg (by linarith)]
      ring
  have hne : a + b ≠ 0 := by
    rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
  refine relApprox_iff.mpr ⟨hne, ?_⟩
  have htri : |x + y - (a + b)| ≤ |x - a| + |y - b| := by
    simpa [show x + y - (a + b) = (x - a) + (y - b) by ring] using abs_add_le (x - a) (y - b)
  calc |x + y - (a + b)|
      ≤ |x - a| + |y - b| := htri
    _ < |a| / (2 : ℝ) ^ p + |b| / (2 : ℝ) ^ p := add_lt_add hx.abs_sub_lt hy.abs_sub_lt
    _ = (|a| + |b|) / (2 : ℝ) ^ p := (add_div _ _ _).symm
    _ = |a + b| / (2 : ℝ) ^ p := by rw [habs]

/-- Finite same-sign sum of positive approximations preserves `RelApprox` precision. -/
theorem relApprox_finset_sum_of_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {p : ℕ}
    (hg : ∀ i ∈ s, 0 < g i)
    (hfg : ∀ i ∈ s, RelApprox (f i) (g i) p) :
    RelApprox (∑ i ∈ s, f i) (∑ i ∈ s, g i) p := by
  have hsum_pos : 0 < ∑ i ∈ s, g i := Finset.sum_pos hg hs
  refine relApprox_iff.mpr ⟨hsum_pos.ne', ?_⟩
  rw [← Finset.sum_sub_distrib, abs_of_pos hsum_pos, Finset.sum_div]
  calc |∑ i ∈ s, (f i - g i)|
      ≤ ∑ i ∈ s, |f i - g i| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ i ∈ s, g i / (2 : ℝ) ^ p := by
        refine Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ ?_
        simpa [abs_of_pos (hg i hi)] using (hfg i hi).abs_sub_lt

/-- Finite same-sign sum of negative approximations preserves `RelApprox` precision. -/
theorem relApprox_finset_sum_of_neg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {p : ℕ}
    (hg : ∀ i ∈ s, g i < 0)
    (hfg : ∀ i ∈ s, RelApprox (f i) (g i) p) :
    RelApprox (∑ i ∈ s, f i) (∑ i ∈ s, g i) p := by
  have hpos := relApprox_finset_sum_of_pos hs (f := fun i ↦ -f i) (g := fun i ↦ -g i)
    (fun i hi ↦ neg_pos.mpr (hg i hi)) (fun i hi ↦ (hfg i hi).neg)
  simpa [Finset.sum_neg_distrib] using hpos.neg

/-- Real-valued opposite-sign addition (Theorem 5.4(ii)): if `RelApprox x a p` and
`RelApprox y b p` with `a * b < 0`, `|a| ≠ |b|`, `i ≤ p`, and `addDiffPrecision a b ≤ i`, then
`RelApprox (x + y) (a + b) (p - i)`. -/
theorem relApprox_add_diff_sign {x y a b : ℝ} {p i : ℕ}
    (hab : a * b < 0) (hne : |a| ≠ |b|) (hip : i ≤ p)
    (hi : addDiffPrecision a b ≤ (i : ℝ))
    (hx : RelApprox x a p) (hy : RelApprox y b p) :
    RelApprox (x + y) (a + b) (p - i) := by
  have ha_ne : a ≠ 0 := hx.ne_zero
  have hb_ne : b ≠ 0 := hy.ne_zero
  have hmax_pos : 0 < max |a| |b| := lt_max_of_lt_left (abs_pos.mpr ha_ne)
  have hsum_abs : |a + b| = |(|a| - |b|)| := by
    rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_pos ha, abs_of_neg hb, sub_neg_eq_add]
    · rw [abs_of_neg ha, abs_of_pos hb]
      have : -a - b = -(a + b) := by ring
      rw [this, abs_neg]
  have hab_ne : a + b ≠ 0 := by
    intro h0
    have : |(|a| - |b|)| = 0 := by rw [← hsum_abs, h0, abs_zero]
    exact hne (sub_eq_zero.mp (abs_eq_zero.mp this))
  have hdiff_pos : 0 < |a + b| := abs_pos.mpr hab_ne
  rw [addDiffPrecision_eq_logb_add_div_sub hmax_pos hne, ← hsum_abs] at hi
  have hratio_pos : 0 < (|a| + |b|) / |a + b| := div_pos (by positivity) hdiff_pos
  have hpow_ge : (|a| + |b|) / |a + b| ≤ (2 : ℝ) ^ i := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, div_le_iff₀ hlog2] at hi
    have hexp : Real.exp (Real.log ((|a| + |b|) / |a + b|)) ≤ Real.exp ((i : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr hi
    rw [Real.exp_log hratio_pos] at hexp
    have hrhs : Real.exp ((i : ℝ) * Real.log 2) = (2 : ℝ) ^ i := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rwa [hrhs] at hexp
  have hineq : (|a| + |b|) / (2 : ℝ) ^ i ≤ |a + b| := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hdiff_pos).mp hpow_ge
  refine relApprox_iff.mpr ⟨hab_ne, ?_⟩
  have htri : |x + y - (a + b)| ≤ |x - a| + |y - b| := by
    simpa [show x + y - (a + b) = (x - a) + (y - b) by ring] using abs_add_le (x - a) (y - b)
  have hpow_split : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - i) * (2 : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hip]
  calc |x + y - (a + b)|
      ≤ |x - a| + |y - b| := htri
    _ < |a| / (2 : ℝ) ^ p + |b| / (2 : ℝ) ^ p := add_lt_add hx.abs_sub_lt hy.abs_sub_lt
    _ = ((|a| + |b|) / (2 : ℝ) ^ i) / (2 : ℝ) ^ (p - i) := by
        rw [hpow_split]
        field_simp
    _ ≤ |a + b| / (2 : ℝ) ^ (p - i) :=
        div_le_div_of_nonneg_right hineq (by positivity)

/-- Theorem 5.4(i): if `x` and `y` are represented by `(m, n, p)` and
`(m', n', p)` with `(m * m') / (n * n') > 0`, then `x + y` is represented by
`(m * n' + m' * n, n * n', p)`. -/
theorem thm_add_same_sign {x y : ℝ} {m n m' n' : ℤ} {p : ℕ}
    (hsgn : 0 < ((m * m' : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ))
    (hx : Represents x m n p) (hy : Represents y m' n' p) :
    Represents (x + y) (m * n' + m' * n) (n * n') p := by
  have hab : 0 < ((m : ℝ) / n) * ((m' : ℝ) / n') := by
    have : ((m * m' : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ) = ((m : ℝ) / n) * ((m' : ℝ) / n') := by
      push_cast; ring
    linarith
  have h := relApprox_add_same_sign hab hx.relApprox hy.relApprox
  have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx.n_ne_zero
  have hn'_ne : (n' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy.n_ne_zero
  have hdiv : ((m * n' + m' * n : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ) =
      (m : ℝ) / n + (m' : ℝ) / n' := by
    push_cast
    field_simp [hn_ne, hn'_ne]
  have hnum_ne : m * n' + m' * n ≠ 0 := by
    intro h0
    have h0r : ((m * n' + m' * n : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ) = 0 := by simp [h0]
    rw [hdiv] at h0r
    exact h.ne_zero h0r
  refine Represents.of_relApprox hnum_ne (mul_ne_zero hx.n_ne_zero hy.n_ne_zero) ?_
  rwa [hdiv]

/-- Theorem 5.4(ii): if `x` and `y` are represented by `(m, n, p)` and
`(m', n', p)` with `(m * m') / (n * n') < 0`, `|m / n| ≠ |m' / n'|`, `i ≤ p`, and
`addDiffPrecision (m / n) (m' / n') ≤ i`, then `x + y` is represented by
`(m * n' + m' * n, n * n', p - i)`. -/
theorem thm_add_diff_sign {x y : ℝ} {m n m' n' : ℤ} {p i : ℕ}
    (hsgn : ((m * m' : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ) < 0)
    (hne : |(m : ℝ) / n| ≠ |(m' : ℝ) / n'|)
    (hip : i ≤ p)
    (hi : addDiffPrecision ((m : ℝ) / n) ((m' : ℝ) / n') ≤ (i : ℝ))
    (hx : Represents x m n p) (hy : Represents y m' n' p) :
    Represents (x + y) (m * n' + m' * n) (n * n') (p - i) := by
  have hab : ((m : ℝ) / n) * ((m' : ℝ) / n') < 0 := by
    have : ((m * m' : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ) = ((m : ℝ) / n) * ((m' : ℝ) / n') := by
      push_cast; ring
    linarith
  have h := relApprox_add_diff_sign hab hne hip hi hx.relApprox hy.relApprox
  have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx.n_ne_zero
  have hn'_ne : (n' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy.n_ne_zero
  have hdiv : ((m * n' + m' * n : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ) =
      (m : ℝ) / n + (m' : ℝ) / n' := by
    push_cast
    field_simp [hn_ne, hn'_ne]
  have hnum_ne : m * n' + m' * n ≠ 0 := by
    intro h0
    have h0r : ((m * n' + m' * n : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ) = 0 := by simp [h0]
    rw [hdiv] at h0r
    exact h.ne_zero h0r
  refine Represents.of_relApprox hnum_ne (mul_ne_zero hx.n_ne_zero hy.n_ne_zero) ?_
  rwa [hdiv]

/-! ### Power precision bound (Lemma 1) -/

private lemma nat_ceil_logb_le_iff {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Nat.ceil (Real.logb 2 (k : ℝ)) ≤ r ↔ k ≤ 2 ^ r := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Nat.ceil_le, Real.logb, div_le_iff₀ hlog2]
  constructor
  · intro h
    have hexp : Real.exp (Real.log (k : ℝ)) ≤ Real.exp ((r : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr h
    rw [Real.exp_log hk_pos, Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    exact_mod_cast hexp
  · intro h
    have hr : (k : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast h
    have hlog := Real.log_le_log hk_pos hr
    rwa [Real.log_pow] at hlog

private lemma relApprox_pow_of_le_pow_two {x a : ℝ} {p r : ℕ}
    (hr : 2 * r ≤ p) (hx : RelApprox x a p) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ r → RelApprox (x ^ k) (a ^ k) (p - 2 * r) := by
  induction r generalizing p with
  | zero =>
    intro k hk1 hkle
    have hk : k = 1 := by omega
    subst hk
    simpa using hx
  | succ r ih =>
    intro k hk1 hkle
    rcases le_or_gt k (2 ^ r) with hsmall | hbig
    · have hrec := ih (by omega : 2 * r ≤ p) hx k hk1 hsmall
      exact hrec.mono (by omega)
    · have hhalf1 : 1 ≤ k / 2 := by omega
      have hhalf2 : 1 ≤ k - k / 2 := by omega
      have hle1 : k / 2 ≤ 2 ^ r := by
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
        omega
      have hle2 : k - k / 2 ≤ 2 ^ r := by
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
        omega
      have h1 := ih (by omega : 2 * r ≤ p) hx (k / 2) hhalf1 hle1
      have h2 := ih (by omega : 2 * r ≤ p) hx (k - k / 2) hhalf2 hle2
      have hmul := relApprox_mul (p := p - 2 * r) (by omega) h1 h2
      have hpowx : x ^ (k / 2) * x ^ (k - k / 2) = x ^ k := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self k 2)]
      have hpowa : a ^ (k / 2) * a ^ (k - k / 2) = a ^ k := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self k 2)]
      have hsub : p - 2 * r - 2 = p - 2 * (r + 1) := by omega
      rwa [hpowx, hpowa, hsub] at hmul

/-- Real-valued power precision lemma (Lemma 1): if `RelApprox x a p` and `1 ≤ k` with
`2 * ⌈log₂ k⌉₊ ≤ p`, then `RelApprox (x ^ k) (a ^ k) (p - 2 * ⌈log₂ k⌉₊)`. -/
theorem relApprox_pow {x a : ℝ} {p k : ℕ} (hk : 1 ≤ k)
    (hp : 2 * Nat.ceil (Real.logb 2 (k : ℝ)) ≤ p) (hx : RelApprox x a p) :
    RelApprox (x ^ k) (a ^ k) (p - 2 * Nat.ceil (Real.logb 2 (k : ℝ))) := by
  have hle : k ≤ 2 ^ Nat.ceil (Real.logb 2 (k : ℝ)) :=
    (nat_ceil_logb_le_iff hk _).mp le_rfl
  exact relApprox_pow_of_le_pow_two hp hx k hk hle

/-- Lemma 1: if `x` is represented by `(m, n, p)` and `1 ≤ k` with `2 * ⌈log₂ k⌉₊ ≤ p`,
then `x ^ k` is represented by `(m ^ k, n ^ k, p - 2 * ⌈log₂ k⌉₊)`. -/
theorem lm_power {x : ℝ} {m n : ℤ} {p k : ℕ} (hk : 1 ≤ k)
    (hp : 2 * Nat.ceil (Real.logb 2 (k : ℝ)) ≤ p) (hx : Represents x m n p) :
    Represents (x ^ k) (m ^ k) (n ^ k) (p - 2 * Nat.ceil (Real.logb 2 (k : ℝ))) := by
  have h := relApprox_pow hk hp hx.relApprox
  have hdiv : ((m ^ k : ℤ) : ℝ) / ((n ^ k : ℤ) : ℝ) = ((m : ℝ) / n) ^ k := by
    push_cast
    rw [div_pow]
  refine Represents.of_relApprox (pow_ne_zero k hx.m_ne_zero) (pow_ne_zero k hx.n_ne_zero) ?_
  rwa [hdiv]

end Papers.arxiv_1509_06265
