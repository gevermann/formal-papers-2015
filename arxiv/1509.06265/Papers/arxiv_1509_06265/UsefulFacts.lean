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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_1509_06265.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix Propositions, Condition Numbers, and Elementary Identities

This module formalizes Propositions 1–8 from the Appendix (`useful_facts.tex`), the perturbation
condition-number evaluations across Sections 5–7, and the derived trigonometric identities from
Section 3 (`representation.tex:36-42`).

## Main declarations

- `Papers.arxiv_1509_06265.prop_prec2_pos`, `Papers.arxiv_1509_06265.prop_prec2_neg`:
  Proposition 1 (`useful_facts.tex:2-19`).
- `Papers.arxiv_1509_06265.prop_prec1_pos`, `Papers.arxiv_1509_06265.prop_prec1_neg`:
  Proposition 2 (`useful_facts.tex:21-39`).
- `Papers.arxiv_1509_06265.prop_ln_bounds`: Proposition 3 (`useful_facts.tex:42-60`).
- `Papers.arxiv_1509_06265.prop_arctan_condition`: Proposition 4 (`useful_facts.tex:65-91`).
- `Papers.arxiv_1509_06265.prop_sin_sign_pos`, `Papers.arxiv_1509_06265.prop_sin_sign_neg`:
  Proposition 5 (`useful_facts.tex:94-109`).
- `Papers.arxiv_1509_06265.prop_cos_sign`: Proposition 6 (`useful_facts.tex:112-126`).
- `Papers.arxiv_1509_06265.prop_sin_condition`: Proposition 7 (`useful_facts.tex:129-140`).
- `Papers.arxiv_1509_06265.prop_cos_condition`: Proposition 8 (`useful_facts.tex:143-154`).
- Condition number formulas for negation, multiplication, inverse, addition, square root,
  exponential, logarithm, arctangent, sine, and cosine.

## Source correspondence

Corresponds to `arXiv:1509.06265v1`:
- `useful_facts.tex:2-154` (Propositions 1–8)
- `representation.tex:36-42` (derived trigonometric identities)
- `algebraic_operations.tex:22, 109, 173, 281, 455`,
  `transcendental_func_riemann.tex:287, 519, 738`,
  `transcendental_func_taylor.tex:145, 256` (perturbation condition numbers)

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_1509_06265

/-! ### Proposition 1 -/

/-- First inequality of Proposition 1 (Eq. (84)):
`(1 + 1 / 2^p)^2 ≤ 1 + 1 / 2^(p - 2)` for all `p : ℕ` (with integer exponent `p - 2`). -/
theorem prop_prec2_pos (p : ℕ) :
    (1 + 1 / (2 : ℝ) ^ p) ^ 2 ≤ 1 + 1 / (2 : ℝ) ^ ((p : ℤ) - 2) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ ((p : ℤ) - 2) = (2 : ℝ) ^ p / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  rw [h2, div_div_eq_mul_div, one_mul]
  have hsq : 1 / ((2 : ℝ) ^ p) ^ 2 ≤ 2 / (2 : ℝ) ^ p := by
    rw [div_le_div_iff₀ (by positivity) hpow]
    nlinarith
  have hexp : (1 + 1 / (2 : ℝ) ^ p) ^ 2 = 1 + 2 / (2 : ℝ) ^ p + 1 / ((2 : ℝ) ^ p) ^ 2 := by
    ring
  have hadd : 2 / (2 : ℝ) ^ p + 2 / (2 : ℝ) ^ p = 4 / (2 : ℝ) ^ p := by ring
  linarith

/-- Second inequality of Proposition 1 (Eq. (85)):
`1 - 1 / 2^(p - 2) ≤ (1 - 1 / 2^p)^2` for all `p : ℕ` (with integer exponent `p - 2`). -/
theorem prop_prec2_neg (p : ℕ) :
    1 - 1 / (2 : ℝ) ^ ((p : ℤ) - 2) ≤ (1 - 1 / (2 : ℝ) ^ p) ^ 2 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h2 : (2 : ℝ) ^ ((p : ℤ) - 2) = (2 : ℝ) ^ p / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  rw [h2, div_div_eq_mul_div, one_mul]
  have hsq : 0 ≤ 1 / ((2 : ℝ) ^ p) ^ 2 := by positivity
  have hexp : (1 - 1 / (2 : ℝ) ^ p) ^ 2 = 1 - 2 / (2 : ℝ) ^ p + 1 / ((2 : ℝ) ^ p) ^ 2 := by
    ring
  have hlt : 2 / (2 : ℝ) ^ p ≤ 4 / (2 : ℝ) ^ p :=
    div_le_div_of_nonneg_right (by norm_num) hpow.le
  linarith

/-- Natural-exponent form of Eq. (84) when `2 ≤ p`. -/
theorem prop_prec2_pos_nat {p : ℕ} (hp : 2 ≤ p) :
    (1 + 1 / (2 : ℝ) ^ p) ^ 2 ≤ 1 + 1 / (2 : ℝ) ^ (p - 2) := by
  have h := prop_prec2_pos p
  have hcast : ((p : ℤ) - 2) = ((p - 2 : ℕ) : ℤ) := by omega
  simpa [hcast, zpow_natCast] using h

/-- Natural-exponent form of Eq. (85) when `2 ≤ p`. -/
theorem prop_prec2_neg_nat {p : ℕ} (hp : 2 ≤ p) :
    1 - 1 / (2 : ℝ) ^ (p - 2) ≤ (1 - 1 / (2 : ℝ) ^ p) ^ 2 := by
  have h := prop_prec2_neg p
  have hcast : ((p : ℤ) - 2) = ((p - 2 : ℕ) : ℤ) := by omega
  simpa [hcast, zpow_natCast] using h

/-! ### Proposition 2 -/

/-- First inequality of Proposition 2 (Eq. (86)):
`2^p / (2^p - 1) ≤ 1 + 1 / 2^(p - 1)` for `1 ≤ p`. -/
theorem prop_prec1_pos {p : ℕ} (hp : 1 ≤ p) :
    (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) ≤ 1 + 1 / (2 : ℝ) ^ (p - 1) := by
  have hpow : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, mul_comm]
  have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := one_le_pow₀ (by norm_num)
  have hden : 0 < (2 : ℝ) ^ p - 1 := by linarith
  have h2 : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p - 1 := by linarith
  have hrew : (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) = 1 + 1 / ((2 : ℝ) ^ p - 1) := by
    field_simp [hden.ne']
    ring
  rw [hrew]
  have hinv : 1 / ((2 : ℝ) ^ p - 1) ≤ 1 / (2 : ℝ) ^ (p - 1) :=
    one_div_le_one_div_of_le (by positivity) h2
  linarith

/-- Second inequality of Proposition 2 (Eq. (87)):
`1 - 1 / 2^(p - 1) ≤ 2^p / (2^p + 1)` for `1 ≤ p`. -/
theorem prop_prec1_neg {p : ℕ} (hp : 1 ≤ p) :
    1 - 1 / (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p / ((2 : ℝ) ^ p + 1) := by
  have hpow : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, mul_comm]
  have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := one_le_pow₀ (by norm_num)
  have hden : 0 < (2 : ℝ) ^ p + 1 := by positivity
  have h2 : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p + 1 := by linarith
  have hrew : (2 : ℝ) ^ p / ((2 : ℝ) ^ p + 1) = 1 - 1 / ((2 : ℝ) ^ p + 1) := by
    field_simp [hden.ne']
    ring
  rw [hrew]
  have hinv : 1 / ((2 : ℝ) ^ p + 1) ≤ 1 / (2 : ℝ) ^ (p - 1) :=
    one_div_le_one_div_of_le (by positivity) h2
  linarith

/-! ### Proposition 3 -/

/-- Proposition 3: `log₂(1 + y) ≤ y / ln(2)` for all `0 < y`
(generalizing `0 < y < 1` in `useful_facts.tex:42-47`). -/
theorem prop_ln_bounds {y : ℝ} (hy0 : 0 < y) :
    Real.logb 2 (1 + y) ≤ y / Real.log 2 := by
  rw [Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + y)
  linarith

/-! ### Proposition 4 -/

private lemma arctan_mul_one_add_sq_gt {x : ℝ} (hx : 0 < x) :
    x < (1 + x ^ 2) * Real.arctan x := by
  let g : ℝ → ℝ := fun t ↦ (1 + t ^ 2) * Real.arctan t - t
  have hderiv : ∀ t : ℝ, HasDerivAt g (2 * t * Real.arctan t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      have := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
      convert this using 1
      ring
    have h2 : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan t
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) * Real.arctan s)
        (2 * t * Real.arctan t + (1 + t ^ 2) * (1 / (1 + t ^ 2))) t := h1.mul h2
    have hne : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h4 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) * Real.arctan s - s)
        (2 * t * Real.arctan t + (1 + t ^ 2) * (1 / (1 + t ^ 2)) - 1) t :=
      h3.sub (hasDerivAt_id t)
    have hval : 2 * t * Real.arctan t + (1 + t ^ 2) * (1 / (1 + t ^ 2)) - 1 =
        2 * t * Real.arctan t := by
      field_simp [hne]
      ring
    rwa [hval] at h4
  have hcont : ContinuousOn g (Set.Icc 0 x) :=
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨hc0, _⟩, hc⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ 2 * t * Real.arctan t)
    hx hcont (fun t _ ↦ hderiv t)
  have hg0 : g 0 = 0 := by simp [g]
  have hpos : 0 < 2 * c * Real.arctan c := by
    have hatan : 0 < Real.arctan c := Real.arctan_pos.mpr hc0
    positivity
  rw [hg0, sub_zero, sub_zero] at hc
  have hgx : 0 < g x := by
    have : 0 < g x / x := hc ▸ hpos
    exact (div_pos_iff_of_pos_right hx).mp this
  linarith [show g x = (1 + x ^ 2) * Real.arctan x - x from rfl]

/-- Proposition 4: for `x ≠ 0`, `|x / ((1 + x^2) * arctan x)| < 1`. -/
theorem prop_arctan_condition {x : ℝ} (hx : x ≠ 0) :
    |x / ((1 + x ^ 2) * Real.arctan x)| < 1 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hpos' : 0 < -x := neg_pos.mpr hneg
    have hgt := arctan_mul_one_add_sq_gt hpos'
    have hden : 0 < (1 + (-x) ^ 2) * Real.arctan (-x) := by linarith
    have heq : x / ((1 + x ^ 2) * Real.arctan x) =
        (-x) / ((1 + (-x) ^ 2) * Real.arctan (-x)) := by
      rw [Real.arctan_neg, neg_sq, mul_neg, div_neg, neg_div, neg_neg]
    rw [heq, abs_of_pos (div_pos hpos' hden)]
    exact (div_lt_one hden).mpr hgt
  · have hgt := arctan_mul_one_add_sq_gt hpos
    have hden : 0 < (1 + x ^ 2) * Real.arctan x := by linarith
    rw [abs_of_pos (div_pos hpos hden)]
    exact (div_lt_one hden).mpr hgt

/-! ### Proposition 5 -/

private lemma sin_pair_factor (y : ℝ) (i : ℕ) :
    (-1 : ℝ) ^ (2 * i) / ((4 * i + 1).factorial : ℝ) * y ^ (4 * i + 1) +
      (-1 : ℝ) ^ (2 * i + 1) / ((4 * i + 3).factorial : ℝ) * y ^ (4 * i + 3) =
    y ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) *
      (1 - y ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ))) := by
  have heven : (-1 : ℝ) ^ (2 * i) = 1 := by simp [pow_mul]
  have hodd : (-1 : ℝ) ^ (2 * i + 1) = -1 := by simp [pow_succ, pow_mul]
  have hfac : ((4 * i + 3).factorial : ℝ) =
      ((4 * i + 3 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 1).factorial : ℝ) := by
    have h1 : (4 * i + 3).factorial = (4 * i + 3) * (4 * i + 2).factorial :=
      Nat.factorial_succ (4 * i + 2)
    have h2 : (4 * i + 2).factorial = (4 * i + 2) * (4 * i + 1).factorial :=
      Nat.factorial_succ (4 * i + 1)
    rw [h1, h2]
    push_cast
    ring
  have hpow : y ^ (4 * i + 3) = y ^ (4 * i + 1) * y ^ 2 := by
    rw [← pow_add]
  have hfne : ((4 * i + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2ne : ((4 * i + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3ne : ((4 * i + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [heven, hodd, hfac, hpow]
  field_simp [hfne, h2ne, h3ne]
  ring

/-- Proposition 5 (positive branch): for `0 < y < 1` and `i : ℕ`,
the paired Taylor term `y^(4i+1)/(4i+1)! - y^(4i+3)/(4i+3)!` is strictly positive. -/
theorem prop_sin_sign_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (i : ℕ) :
    0 < (-1 : ℝ) ^ (2 * i) / ((4 * i + 1).factorial : ℝ) * y ^ (4 * i + 1) +
      (-1 : ℝ) ^ (2 * i + 1) / ((4 * i + 3).factorial : ℝ) * y ^ (4 * i + 3) := by
  rw [sin_pair_factor]
  have hysq : y ^ 2 < 1 := by nlinarith
  have hden : (6 : ℝ) ≤ ((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hfrac : y ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hfac1 : 0 < y ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) := by positivity
  have hfac2 : 0 < 1 - y ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ)) := by linarith
  exact mul_pos hfac1 hfac2

/-- Proposition 5 (negative branch): for `-1 < y < 0` and `i : ℕ`,
the paired Taylor term `y^(4i+1)/(4i+1)! - y^(4i+3)/(4i+3)!` is strictly negative. -/
theorem prop_sin_sign_neg {y : ℝ} (hy0 : -1 < y) (hy1 : y < 0) (i : ℕ) :
    (-1 : ℝ) ^ (2 * i) / ((4 * i + 1).factorial : ℝ) * y ^ (4 * i + 1) +
      (-1 : ℝ) ^ (2 * i + 1) / ((4 * i + 3).factorial : ℝ) * y ^ (4 * i + 3) < 0 := by
  rw [sin_pair_factor]
  have hysq : y ^ 2 < 1 := by nlinarith
  have hden : (6 : ℝ) ≤ ((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hfrac : y ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hpow_neg : y ^ (4 * i + 1) < 0 := Odd.pow_neg ⟨2 * i, by ring⟩ hy1
  have hfac1 : y ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) < 0 :=
    div_neg_of_neg_of_pos hpow_neg (by positivity)
  have hfac2 : 0 < 1 - y ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ)) := by linarith
  exact mul_neg_of_neg_of_pos hfac1 hfac2

/-! ### Proposition 6 -/

private lemma cos_pair_factor (y : ℝ) (i : ℕ) :
    (-1 : ℝ) ^ (2 * i) / ((4 * i).factorial : ℝ) * y ^ (4 * i) +
      (-1 : ℝ) ^ (2 * i + 1) / ((4 * i + 2).factorial : ℝ) * y ^ (4 * i + 2) =
    y ^ (4 * i) / ((4 * i).factorial : ℝ) *
      (1 - y ^ 2 / (((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ))) := by
  have heven : (-1 : ℝ) ^ (2 * i) = 1 := by simp [pow_mul]
  have hodd : (-1 : ℝ) ^ (2 * i + 1) = -1 := by simp [pow_succ, pow_mul]
  have hfac : ((4 * i + 2).factorial : ℝ) =
      ((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 1 : ℕ) : ℝ) * ((4 * i).factorial : ℝ) := by
    have h1 : (4 * i + 2).factorial = (4 * i + 2) * (4 * i + 1).factorial :=
      Nat.factorial_succ (4 * i + 1)
    have h2 : (4 * i + 1).factorial = (4 * i + 1) * (4 * i).factorial :=
      Nat.factorial_succ (4 * i)
    rw [h1, h2]
    push_cast
    ring
  have hpow : y ^ (4 * i + 2) = y ^ (4 * i) * y ^ 2 := by
    rw [← pow_add]
  have hfne : ((4 * i).factorial : ℝ) ≠ 0 := by positivity
  have h1ne : ((4 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2ne : ((4 * i + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [heven, hodd, hfac, hpow]
  field_simp [hfne, h1ne, h2ne]
  ring

/-- Proposition 6: for `y ∈ (-1, 0) ∪ (0, 1)` and `i : ℕ`,
the paired Taylor term `y^(4i)/(4i)! - y^(4i+2)/(4i+2)!` is strictly positive. -/
theorem prop_cos_sign {y : ℝ} (hy_lo : -1 < y) (hy_hi : y < 1) (hy_ne : y ≠ 0) (i : ℕ) :
    0 < (-1 : ℝ) ^ (2 * i) / ((4 * i).factorial : ℝ) * y ^ (4 * i) +
      (-1 : ℝ) ^ (2 * i + 1) / ((4 * i + 2).factorial : ℝ) * y ^ (4 * i + 2) := by
  rw [cos_pair_factor]
  have hysq : y ^ 2 < 1 := by nlinarith
  have hden : (2 : ℝ) ≤ ((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hfrac : y ^ 2 / (((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hpow_pos : 0 < y ^ (4 * i) := by
    have : y ^ (4 * i) = (y ^ 2) ^ (2 * i) := by rw [← pow_mul]; ring_nf
    rw [this]
    have hysq_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
    positivity
  have hfac1 : 0 < y ^ (4 * i) / ((4 * i).factorial : ℝ) := by positivity
  have hfac2 : 0 < 1 - y ^ 2 / (((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ)) := by linarith
  exact mul_pos hfac1 hfac2

/-! ### Proposition 7 -/

private lemma x_mul_cos_lt_sin {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * Real.cos x < Real.sin x := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.cos s) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    ring
  have hcont : ContinuousOn g (Set.Icc 0 x) :=
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨hc0, hcx⟩, hc⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t * Real.sin t)
    hx0 hcont (fun t _ ↦ hderiv t)
  have hc_lt_pi : c < Real.pi := by linarith [Real.pi_gt_three]
  have hsin_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hc_lt_pi
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hc
  have hpos : 0 < g x / x := hc ▸ mul_pos hc0 hsin_c
  have hgx : 0 < g x := (div_pos_iff_of_pos_right hx0).mp hpos
  linarith [show g x = Real.sin x - x * Real.cos x from rfl]

/-- Proposition 7: for `x ∈ (-1, 1) \ {0}`, `|x * cot(x)| < 1`. -/
theorem prop_sin_condition {x : ℝ} (hx_lo : -1 < x) (hx_hi : x < 1) (hx_ne : x ≠ 0) :
    |x * (Real.cos x / Real.sin x)| < 1 := by
  have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  rcases lt_or_gt_of_ne hx_ne with hneg | hpos
  · have hpos' : 0 < -x := neg_pos.mpr hneg
    have hlt1 : -x < 1 := by linarith
    have hsin : 0 < Real.sin (-x) := Real.sin_pos_of_pos_of_lt_pi hpos' (by linarith)
    have hcos : 0 < Real.cos (-x) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hbound := x_mul_cos_lt_sin hpos' hlt1
    have heq : x * (Real.cos x / Real.sin x) = (-x) * (Real.cos (-x) / Real.sin (-x)) := by
      rw [Real.cos_neg, Real.sin_neg]
      ring
    rw [heq, abs_of_pos (mul_pos hpos' (div_pos hcos hsin)), ← mul_div_assoc]
    exact (div_lt_one hsin).mpr hbound
  · have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hbound := x_mul_cos_lt_sin hpos hx_hi
    rw [abs_of_pos (mul_pos hpos (div_pos hcos hsin)), ← mul_div_assoc]
    exact (div_lt_one hsin).mpr hbound

/-! ### Proposition 8 -/

private lemma tan_strictMono_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < Real.pi / 2) :
    Real.tan a < Real.tan b := by
  have hcos_pos : ∀ t ∈ Set.Icc a b, 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := fun t ht ↦
    Real.hasDerivAt_tan (hcos_pos t ht).ne'
  have hcont : ContinuousOn Real.tan (Set.Icc a b) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨hca, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope Real.tan (fun t ↦ 1 / Real.cos t ^ 2)
    hab hcont (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hpos : 0 < 1 / Real.cos c ^ 2 := by
    have := hcos_pos c ⟨hca.le, hcb.le⟩
    positivity
  have hslope : 0 < (Real.tan b - Real.tan a) / (b - a) := hc ▸ hpos
  have hsub : 0 < Real.tan b - Real.tan a := (div_pos_iff_of_pos_right (by linarith)).mp hslope
  linarith

/-- Proposition 8: for `x ∈ (-1, 1)`, `|x * tan(x)| < tan(1)`. -/
theorem prop_cos_condition {x : ℝ} (hx_lo : -1 < x) (hx_hi : x < 1) :
    |x * Real.tan x| < Real.tan 1 := by
  have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have habs_lt : |x| < 1 := abs_lt.mpr ⟨hx_lo, hx_hi⟩
  have htan_nonneg : 0 ≤ Real.tan |x| := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg x) (by linarith))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg x, Real.pi_pos], by linarith⟩).le
  have htan_lt : Real.tan |x| < Real.tan 1 :=
    tan_strictMono_Ico (abs_nonneg x) habs_lt hpi2
  have heq : |x * Real.tan x| = |x| * Real.tan |x| := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (mul_nonneg hx (by simpa [abs_of_nonneg hx] using
        htan_nonneg))]
    · rw [abs_of_neg hx]
      have hneg : x * Real.tan x = (-x) * Real.tan (-x) := by
        rw [Real.tan_neg]
        ring
      rw [hneg, abs_of_nonneg (mul_nonneg (by linarith) (by simpa [abs_of_neg hx] using
        htan_nonneg))]
  rw [heq]
  calc |x| * Real.tan |x| ≤ 1 * Real.tan |x| :=
        mul_le_mul_of_nonneg_right habs_lt.le htan_nonneg
    _ = Real.tan |x| := one_mul _
    _ < Real.tan 1 := htan_lt

/-! ### Perturbation condition numbers (Sections 5–7) -/

/-- Condition number of unary negation `f(x) = -x` is `1` (`algebraic_operations.tex:22`). -/
theorem unaryConditionNumber_neg {x : ℝ} (hx : x ≠ 0) :
    unaryConditionNumber (fun t : ℝ ↦ -t) x = 1 := by
  rw [unaryConditionNumber_def]
  have hd : deriv (fun t : ℝ ↦ -t) x = -1 := (hasDerivAt_id x).neg.deriv
  rw [hd]
  have : x * (-1) / (-x) = 1 := by field_simp [hx]
  rw [this, abs_one]

/-- Condition number of multiplication `f(x, y) = x * y` is `2`
(`algebraic_operations.tex:109`). -/
theorem binaryConditionNumber_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    binaryConditionNumber (fun a b : ℝ ↦ a * b) x y = 2 := by
  rw [binaryConditionNumber_def]
  have hdx : deriv (fun a : ℝ ↦ a * y) x = y := by simp
  have hdy : deriv (fun b : ℝ ↦ x * b) y = x := by simp
  rw [hdx, hdy]
  have h1 : x * y / (x * y) = 1 := div_self (mul_ne_zero hx hy)
  have h2 : y * x / (x * y) = 1 := by rw [mul_comm y x]; exact h1
  rw [h1, h2, abs_one]
  norm_num

/-- Condition number of inversion `f(x) = x⁻¹` is `1` (`algebraic_operations.tex:173`). -/
theorem unaryConditionNumber_inv {x : ℝ} (hx : x ≠ 0) :
    unaryConditionNumber (fun t : ℝ ↦ t⁻¹) x = 1 := by
  rw [unaryConditionNumber_def]
  have hd : deriv (fun t : ℝ ↦ t⁻¹) x = -(x ^ 2)⁻¹ := (hasDerivAt_inv hx).deriv
  rw [hd]
  have : x * -(x ^ 2)⁻¹ / x⁻¹ = -1 := by field_simp [hx]
  rw [this, abs_neg, abs_one]

/-- Condition number of addition `f(x, y) = x + y` is `|x / (x + y)| + |y / (x + y)|`
(`algebraic_operations.tex:281`). -/
theorem binaryConditionNumber_add (x y : ℝ) :
    binaryConditionNumber (fun a b : ℝ ↦ a + b) x y = |x / (x + y)| + |y / (x + y)| := by
  rw [binaryConditionNumber_def]
  have hdx : deriv (fun a : ℝ ↦ a + y) x = 1 := ((hasDerivAt_id x).add_const y).deriv
  have hdy : deriv (fun b : ℝ ↦ x + b) y = 1 := ((hasDerivAt_id y).const_add x).deriv
  rw [hdx, hdy, mul_one, mul_one]

/-- When `x * y > 0`, the condition number of addition `x + y` equals `1`
(`algebraic_operations.tex:284`). -/
theorem binaryConditionNumber_add_same_sign {x y : ℝ} (hxy : 0 < x * y) :
    binaryConditionNumber (fun a b : ℝ ↦ a + b) x y = 1 := by
  rw [binaryConditionNumber_add, abs_div, abs_div, ← add_div]
  rcases mul_pos_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_pos hx, abs_of_pos hy, abs_of_pos (by linarith)]
    exact div_self (by linarith)
  · rw [abs_of_neg hx, abs_of_neg hy, abs_of_neg (by linarith)]
    have : -x + -y = -(x + y) := by ring
    rw [this]
    exact div_self (by linarith)

/-- Condition number of `f(x) = √x` is `1 / 2` for `x > 0` (`algebraic_operations.tex:455`). -/
theorem unaryConditionNumber_sqrt {x : ℝ} (hx : 0 < x) :
    unaryConditionNumber Real.sqrt x = 1 / 2 := by
  rw [unaryConditionNumber_def]
  have hsqrt_rpow : Real.sqrt = (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) := by
    ext t
    exact Real.sqrt_eq_rpow t
  have hderiv_rpow : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd : deriv Real.sqrt x = (2 * Real.sqrt x)⁻¹ := by
    rw [hsqrt_rpow, hderiv_rpow.deriv]
    have hpow : x ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt x)⁻¹ := by
      rw [show ((1 : ℝ) / 2 - 1) = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hx.le,
        ← Real.sqrt_eq_rpow]
    rw [hpow, ← hsqrt_rpow]
    ring
  rw [hd]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hsne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hval : x * (2 * Real.sqrt x)⁻¹ / Real.sqrt x = 1 / 2 := by
    field_simp [hsne]
    nlinarith
  rw [hval]
  norm_num

/-- Condition number of `f(x) = e^x` is `|x|` (`transcendental_func_riemann.tex:287`). -/
theorem unaryConditionNumber_exp (x : ℝ) :
    unaryConditionNumber Real.exp x = |x| := by
  rw [unaryConditionNumber_def, Real.deriv_exp]
  rw [mul_div_cancel_right₀ x (Real.exp_ne_zero x)]

/-- Condition number of `f(x) = ln(x)` is `|1 / ln(x)|` for `x > 0`
(`transcendental_func_riemann.tex:519`). -/
theorem unaryConditionNumber_log {x : ℝ} (hx : 0 < x) :
    unaryConditionNumber Real.log x = |1 / Real.log x| := by
  rw [unaryConditionNumber_def, Real.deriv_log, mul_inv_cancel₀ hx.ne']

/-- Condition number of `f(x) = arctan(x)` is `|x / ((1 + x^2) * arctan(x))|`
(`transcendental_func_riemann.tex:738`). -/
theorem unaryConditionNumber_arctan (x : ℝ) :
    unaryConditionNumber Real.arctan x = |x / ((1 + x ^ 2) * Real.arctan x)| := by
  rw [unaryConditionNumber_def, (Real.hasDerivAt_arctan x).deriv]
  congr 1
  rw [mul_one_div, div_div]

/-- Condition number of `f(x) = sin(x)` is `|x * (cos x / sin x)|`
(`transcendental_func_taylor.tex:145`). -/
theorem unaryConditionNumber_sin (x : ℝ) :
    unaryConditionNumber Real.sin x = |x * (Real.cos x / Real.sin x)| := by
  rw [unaryConditionNumber_def, Real.deriv_sin]
  congr 1
  ring

/-- Condition number of `f(x) = cos(x)` is `|x * tan(x)|`
(`transcendental_func_taylor.tex:256`). -/
theorem unaryConditionNumber_cos (x : ℝ) :
    unaryConditionNumber Real.cos x = |x * Real.tan x| := by
  rw [unaryConditionNumber_def, Real.deriv_cos, Real.tan_eq_sin_div_cos]
  have : x * -Real.sin x / Real.cos x = -(x * (Real.sin x / Real.cos x)) := by ring
  rw [this, abs_neg]

/-! ### Derived trigonometric identities (`representation.tex:36-42`) -/

/-- `arcsin(x) = arctan(x / √(1 - x^2))` for `|x| < 1` (`representation.tex:39`). -/
theorem arcsin_eq_arctan_div_sqrt {x : ℝ} (hx : |x| < 1) :
    Real.arcsin x = Real.arctan (x / Real.sqrt (1 - x ^ 2)) := by
  have hlo : -1 < x := (abs_lt.mp hx).1
  have hhi : x < 1 := (abs_lt.mp hx).2
  have hcos : Real.cos (Real.arcsin x) = Real.sqrt (1 - x ^ 2) := Real.cos_arcsin x
  have htan : Real.tan (Real.arcsin x) = x / Real.sqrt (1 - x ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin hlo.le hhi.le, hcos]
  rw [← htan]
  have hmem : Real.arcsin x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · rw [← Real.arcsin_neg_one]
      exact Real.arcsin_lt_arcsin le_rfl hlo hhi.le
    · rw [← Real.arcsin_one]
      exact Real.arcsin_lt_arcsin hlo.le hhi le_rfl
  exact (Real.arctan_tan hmem.1 hmem.2).symm

/-- `arccos(x) = arctan(√(1 - x^2) / x)` for `0 < x ≤ 1` (`representation.tex:40`). -/
theorem arccos_eq_arctan_sqrt_div {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.arccos x = Real.arctan (Real.sqrt (1 - x ^ 2) / x) := by
  have hsin : Real.sin (Real.arccos x) = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos (by linarith) hx1
  have htan : Real.tan (Real.arccos x) = Real.sqrt (1 - x ^ 2) / x := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]
  rw [← htan]
  have hlt : Real.arccos x < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hx0 hx1
  have hlo : -(Real.pi / 2) < Real.arccos x := by
    linarith [Real.arccos_nonneg x, Real.pi_pos]
  exact (Real.arctan_tan hlo hlt).symm

end Papers.arxiv_1509_06265
