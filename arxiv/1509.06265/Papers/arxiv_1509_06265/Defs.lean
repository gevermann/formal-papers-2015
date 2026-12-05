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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Exact Real Arithmetic with Perturbation Analysis

This module defines the relative-error real number representation (Definition 1), the expression
grammar (Eq. (1)), perturbation condition numbers (Section 4), and the rational and
real approximation operators (Newton-Raphson square root sequences, Riemann sums for `ln` and
`arctan`, and Taylor partial sums for `sin` and `cos`) used throughout the formalization.

## Main declarations

- `Papers.arxiv_1509_06265.Represents`: relative-error representation `(m, n, p)` of `x : ℝ`
  (Definition 1, `representation.tex:6-12`).
- `Papers.arxiv_1509_06265.RelApprox`: real-valued relative-error bound `|x - q| < |q| / 2^p`
  bridging `Represents` and rational approximations.
- `Papers.arxiv_1509_06265.Expr`, `Papers.arxiv_1509_06265.Expr.eval`: expression syntax
  and real semantics (Eq. (1), `representation.tex:17-33`).
- `Papers.arxiv_1509_06265.unaryConditionNumber`,
  `Papers.arxiv_1509_06265.binaryConditionNumber`: condition numbers (Section 4).
- `Papers.arxiv_1509_06265.addDiffPrecision`, `Papers.arxiv_1509_06265.newtonSqrtSeq`,
  `Papers.arxiv_1509_06265.lnSumUpper`, `Papers.arxiv_1509_06265.lnSumLower`,
  `Papers.arxiv_1509_06265.arctanSumUpper`, `Papers.arxiv_1509_06265.arctanSumLower`,
  `Papers.arxiv_1509_06265.taylorSin`, `Papers.arxiv_1509_06265.taylorCos`, and their
  rational counterparts.

## Source correspondence

Corresponds to `arXiv:1509.06265v1`:
- `representation.tex:6-33` (Definition 1, Eq. (1))
- `conditioning.tex:7-38` (Eq. (2), Eq. (4))
- `real_numbers.tex:66-84` (Taylor and Riemann sum macros)
- `algebraic_operations.tex:311, 322, 342` (Newton-Raphson square root iteration)

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_1509_06265

/-! ### Relative-error representation (Definition 1) -/

/-- A real number `x` is represented by `(m, n, p)` with `m, n ∈ ℤ \ {0}` and `p ∈ ℕ` when
`|x - m / n| < |m / n| / 2^p`. -/
def Represents (x : ℝ) (m n : ℤ) (p : ℕ) : Prop :=
  m ≠ 0 ∧ n ≠ 0 ∧ |x - (m : ℝ) / n| < |(m : ℝ) / n| / (2 : ℝ) ^ p

/-- Real-valued relative-error approximation `|x - q| < |q| / 2^p` with `q ≠ 0`. -/
def RelApprox (x q : ℝ) (p : ℕ) : Prop :=
  q ≠ 0 ∧ |x - q| < |q| / (2 : ℝ) ^ p

theorem represents_def (x : ℝ) (m n : ℤ) (p : ℕ) :
    Represents x m n p = (m ≠ 0 ∧ n ≠ 0 ∧ |x - (m : ℝ) / n| < |(m : ℝ) / n| / (2 : ℝ) ^ p) := by
  rfl

theorem relApprox_def (x q : ℝ) (p : ℕ) :
    RelApprox x q p = (q ≠ 0 ∧ |x - q| < |q| / (2 : ℝ) ^ p) := by
  rfl

@[simp]
theorem represents_iff {x : ℝ} {m n : ℤ} {p : ℕ} :
    Represents x m n p ↔ m ≠ 0 ∧ n ≠ 0 ∧ |x - (m : ℝ) / n| < |(m : ℝ) / n| / (2 : ℝ) ^ p := by
  rfl

@[simp]
theorem relApprox_iff {x q : ℝ} {p : ℕ} :
    RelApprox x q p ↔ q ≠ 0 ∧ |x - q| < |q| / (2 : ℝ) ^ p := by
  rfl

/-- Bridge from `Represents` to `RelApprox`. -/
theorem Represents.relApprox {x : ℝ} {m n : ℤ} {p : ℕ} (h : Represents x m n p) :
    RelApprox x ((m : ℝ) / n) p := by
  refine ⟨div_ne_zero (Int.cast_ne_zero.mpr h.1) (Int.cast_ne_zero.mpr h.2.1), h.2.2⟩

/-- Bridge from `RelApprox` to `Represents`. -/
theorem Represents.of_relApprox {x : ℝ} {m n : ℤ} {p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : RelApprox x ((m : ℝ) / n) p) : Represents x m n p :=
  ⟨hm, hn, h.2⟩

/-- Nonzero numerator from a representation. -/
theorem Represents.m_ne_zero {x : ℝ} {m n : ℤ} {p : ℕ} (h : Represents x m n p) : m ≠ 0 := h.1

/-- Nonzero denominator from a representation. -/
theorem Represents.n_ne_zero {x : ℝ} {m n : ℤ} {p : ℕ} (h : Represents x m n p) : n ≠ 0 := h.2.1

/-- Nonzero rational approximant from a representation. -/
theorem Represents.div_ne_zero {x : ℝ} {m n : ℤ} {p : ℕ} (h : Represents x m n p) :
    (m : ℝ) / n ≠ 0 :=
  h.relApprox.1

/-- Relative error bound from a representation. -/
theorem Represents.abs_sub_lt {x : ℝ} {m n : ℤ} {p : ℕ} (h : Represents x m n p) :
    |x - (m : ℝ) / n| < |(m : ℝ) / n| / (2 : ℝ) ^ p :=
  h.2.2

/-- Nonzero approximant from `RelApprox`. -/
theorem RelApprox.ne_zero {x q : ℝ} {p : ℕ} (h : RelApprox x q p) : q ≠ 0 := h.1

/-- Relative error bound from `RelApprox`. -/
theorem RelApprox.abs_sub_lt {x q : ℝ} {p : ℕ} (h : RelApprox x q p) :
    |x - q| < |q| / (2 : ℝ) ^ p :=
  h.2

/-- Precision weakening for `RelApprox`. -/
theorem RelApprox.mono {x q : ℝ} {p p' : ℕ} (hle : p' ≤ p) (h : RelApprox x q p) :
    RelApprox x q p' := by
  refine ⟨h.1, h.2.trans_le ?_⟩
  have hpow : (2 : ℝ) ^ p' ≤ (2 : ℝ) ^ p :=
    pow_le_pow_right₀ (by norm_num) hle
  exact div_le_div_of_nonneg_left (abs_nonneg q) (by positivity) hpow

/-- Precision weakening for `Represents`. -/
theorem Represents.mono {x : ℝ} {m n : ℤ} {p p' : ℕ} (hle : p' ≤ p) (h : Represents x m n p) :
    Represents x m n p' :=
  Represents.of_relApprox h.1 h.2.1 (h.relApprox.mono hle)

/-- Two-sided multiplicative bounds when the approximant `q` is positive. -/
theorem RelApprox.bounds_of_pos {x q : ℝ} {p : ℕ} (h : RelApprox x q p) (hq : 0 < q) :
    q * (1 - 1 / (2 : ℝ) ^ p) < x ∧ x < q * (1 + 1 / (2 : ℝ) ^ p) := by
  have habs := h.2
  rw [abs_of_pos hq, abs_sub_lt_iff] at habs
  have h1 : q * (1 - 1 / (2 : ℝ) ^ p) = q - q / (2 : ℝ) ^ p := by ring
  have h2 : q * (1 + 1 / (2 : ℝ) ^ p) = q + q / (2 : ℝ) ^ p := by ring
  rw [h1, h2]
  constructor <;> linarith

/-- Two-sided multiplicative bounds when the approximant `q` is negative. -/
theorem RelApprox.bounds_of_neg {x q : ℝ} {p : ℕ} (h : RelApprox x q p) (hq : q < 0) :
    q * (1 + 1 / (2 : ℝ) ^ p) < x ∧ x < q * (1 - 1 / (2 : ℝ) ^ p) := by
  have habs := h.2
  rw [abs_of_neg hq, neg_div, abs_sub_lt_iff] at habs
  have h1 : q * (1 + 1 / (2 : ℝ) ^ p) = q + q / (2 : ℝ) ^ p := by ring
  have h2 : q * (1 - 1 / (2 : ℝ) ^ p) = q - q / (2 : ℝ) ^ p := by ring
  rw [h1, h2]
  constructor <;> linarith

/-- Constructing `RelApprox` from two-sided bounds when `q > 0`. -/
theorem RelApprox.of_bounds_of_pos {x q : ℝ} {p : ℕ} (hq : 0 < q)
    (hlo : q * (1 - 1 / (2 : ℝ) ^ p) < x) (hhi : x < q * (1 + 1 / (2 : ℝ) ^ p)) :
    RelApprox x q p := by
  refine ⟨hq.ne', ?_⟩
  rw [abs_of_pos hq, abs_sub_lt_iff]
  have h1 : q * (1 - 1 / (2 : ℝ) ^ p) = q - q / (2 : ℝ) ^ p := by ring
  have h2 : q * (1 + 1 / (2 : ℝ) ^ p) = q + q / (2 : ℝ) ^ p := by ring
  rw [h1] at hlo
  rw [h2] at hhi
  constructor <;> linarith

/-- Constructing `RelApprox` from two-sided bounds when `q < 0`. -/
theorem RelApprox.of_bounds_of_neg {x q : ℝ} {p : ℕ} (hq : q < 0)
    (hlo : q * (1 + 1 / (2 : ℝ) ^ p) < x) (hhi : x < q * (1 - 1 / (2 : ℝ) ^ p)) :
    RelApprox x q p := by
  refine ⟨hq.ne, ?_⟩
  rw [abs_of_neg hq, neg_div, abs_sub_lt_iff]
  have h1 : q * (1 + 1 / (2 : ℝ) ^ p) = q + q / (2 : ℝ) ^ p := by ring
  have h2 : q * (1 - 1 / (2 : ℝ) ^ p) = q - q / (2 : ℝ) ^ p := by ring
  rw [h1] at hlo
  rw [h2] at hhi
  constructor <;> linarith

/-- If `RelApprox x q p` and `q > 0`, then `x > 0`. -/
theorem RelApprox.pos_of_pos {x q : ℝ} {p : ℕ} (h : RelApprox x q p) (hq : 0 < q) : 0 < x := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have h2 : 1 / (2 : ℝ) ^ p ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  have hlo := (h.bounds_of_pos hq).1
  nlinarith

/-- If `RelApprox x q p` and `q < 0`, then `x < 0`. -/
theorem RelApprox.neg_of_neg {x q : ℝ} {p : ℕ} (h : RelApprox x q p) (hq : q < 0) : x < 0 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have h2 : 1 / (2 : ℝ) ^ p ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  have hhi := (h.bounds_of_neg hq).2
  nlinarith

/-- Any approximated real number is nonzero. -/
theorem RelApprox.x_ne_zero {x q : ℝ} {p : ℕ} (h : RelApprox x q p) : x ≠ 0 := by
  rcases lt_or_gt_of_ne h.1 with hq | hq
  · exact (h.neg_of_neg hq).ne
  · exact (h.pos_of_pos hq).ne'

/-- Positivity of `x` from `Represents x m n p` and `m / n > 0`. -/
theorem Represents.pos_of_div_pos {x : ℝ} {m n : ℤ} {p : ℕ} (h : Represents x m n p)
    (hpos : 0 < (m : ℝ) / n) : 0 < x :=
  h.relApprox.pos_of_pos hpos

/-- Negativity of `x` from `Represents x m n p` and `m / n < 0`. -/
theorem Represents.neg_of_div_neg {x : ℝ} {m n : ℤ} {p : ℕ} (h : Represents x m n p)
    (hneg : (m : ℝ) / n < 0) : x < 0 :=
  h.relApprox.neg_of_neg hneg

/-- Nonvanishing of `x` from `Represents x m n p`. -/
theorem Represents.x_ne_zero {x : ℝ} {m n : ℤ} {p : ℕ} (h : Represents x m n p) : x ≠ 0 :=
  h.relApprox.x_ne_zero

/-- Negation preserves `RelApprox`. -/
theorem RelApprox.neg {x q : ℝ} {p : ℕ} (h : RelApprox x q p) : RelApprox (-x) (-q) p := by
  refine ⟨neg_ne_zero.mpr h.1, ?_⟩
  have hsub : -x - -q = -(x - q) := by ring
  rw [hsub, abs_neg, abs_neg]
  exact h.2

/-- Exact nonzero scalar multiplication on the left preserves `RelApprox`. -/
theorem RelApprox.mul_const_left {x q c : ℝ} {p : ℕ} (hc : c ≠ 0) (h : RelApprox x q p) :
    RelApprox (c * x) (c * q) p := by
  refine ⟨mul_ne_zero hc h.1, ?_⟩
  rw [← mul_sub, abs_mul, abs_mul, mul_div_assoc]
  exact mul_lt_mul_of_pos_left h.2 (abs_pos.mpr hc)

/-- Exact nonzero scalar multiplication on the right preserves `RelApprox`. -/
theorem RelApprox.mul_const_right {x q c : ℝ} {p : ℕ} (hc : c ≠ 0) (h : RelApprox x q p) :
    RelApprox (x * c) (q * c) p := by
  simpa [mul_comm] using h.mul_const_left hc

/-- Exact nonzero scalar division preserves `RelApprox`. -/
theorem RelApprox.div_const {x q c : ℝ} {p : ℕ} (hc : c ≠ 0) (h : RelApprox x q p) :
    RelApprox (x / c) (q / c) p := by
  simpa [div_eq_mul_inv] using h.mul_const_right (inv_ne_zero hc)

/-- Combining two half-precision triangle-inequality bounds yields `RelApprox` at precision `p`. -/
theorem RelApprox.of_triangle {x z q : ℝ} {p : ℕ} (hq : q ≠ 0)
    (h1 : |x - z| < |q| / (2 : ℝ) ^ (p + 1))
    (h2 : |z - q| < |q| / (2 : ℝ) ^ (p + 1)) : RelApprox x q p := by
  refine ⟨hq, ?_⟩
  have htri : |x - q| ≤ |x - z| + |z - q| := by
    simpa [sub_add_sub_cancel] using abs_add_le (x - z) (z - q)
  have hsum : |q| / (2 : ℝ) ^ (p + 1) + |q| / (2 : ℝ) ^ (p + 1) = |q| / (2 : ℝ) ^ p := by
    rw [pow_succ]
    ring
  linarith

/-- Any nonzero rational `r : ℚ` witnessing `RelApprox x r p` yields an integer-pair
representation `(m', n', p)` of `x` with `m' / n' = r`. -/
theorem RelApprox.exists_represents_of_rat {x : ℝ} {r : ℚ} {p : ℕ}
    (h : RelApprox x (r : ℝ) p) :
    ∃ m' n' : ℤ, (m' : ℝ) / n' = (r : ℝ) ∧ Represents x m' n' p := by
  have hr : r ≠ 0 := by
    intro hr0
    exact h.1 (by simp [hr0])
  refine ⟨r.num, (r.den : ℤ), ?_, ?_⟩
  · simp [Rat.cast_def]
  · refine ⟨Rat.num_ne_zero.mpr hr, Int.natCast_ne_zero.mpr r.den_ne_zero, ?_⟩
    simpa [Rat.cast_def] using h.2

/-- Exact self-approximation of any nonzero real at arbitrary precision. -/
theorem relApprox_self {q : ℝ} (hq : q ≠ 0) (p : ℕ) : RelApprox q q p := by
  refine ⟨hq, ?_⟩
  rw [sub_self, abs_zero]
  exact div_pos (abs_pos.mpr hq) (by positivity)

/-! ### Precision-loss function for opposite-sign addition (Theorem 5.4) -/

/-- The precision-loss threshold
`log₂((1 + min(|a|, |b|) / max(|a|, |b|)) / (1 - min(|a|, |b|) / max(|a|, |b|)))`
appearing in opposite-sign addition (Theorem 5.4(ii)), logarithm (Theorem 6.3),
and range reduction for sine and cosine (Theorem 7.3, Theorem 7.4). -/
noncomputable def addDiffPrecision (a b : ℝ) : ℝ :=
  Real.logb 2
    ((1 + min |a| |b| / max |a| |b|) / (1 - min |a| |b| / max |a| |b|))

theorem addDiffPrecision_def (a b : ℝ) :
    addDiffPrecision a b =
      Real.logb 2
        ((1 + min |a| |b| / max |a| |b|) / (1 - min |a| |b| / max |a| |b|)) := by
  rfl

/-- Symmetry of `addDiffPrecision`. -/
theorem addDiffPrecision_comm (a b : ℝ) : addDiffPrecision a b = addDiffPrecision b a := by
  simp only [addDiffPrecision, min_comm, max_comm]

@[simp]
theorem addDiffPrecision_abs_left (a b : ℝ) : addDiffPrecision |a| b = addDiffPrecision a b := by
  simp only [addDiffPrecision, abs_abs]

@[simp]
theorem addDiffPrecision_abs_right (a b : ℝ) : addDiffPrecision a |b| = addDiffPrecision a b := by
  simp only [addDiffPrecision, abs_abs]

/-- Equivalent form `log₂((|a| + |b|) / ||a| - |b||)` when `|a| ≠ |b|` and `max |a| |b| > 0`. -/
theorem addDiffPrecision_eq_logb_add_div_sub {a b : ℝ} (hmax : 0 < max |a| |b|)
    (hne : |a| ≠ |b|) :
    addDiffPrecision a b = Real.logb 2 ((|a| + |b|) / |(|a| - |b|)|) := by
  rw [addDiffPrecision_def]
  congr 1
  have hsum : max |a| |b| + min |a| |b| = |a| + |b| := max_add_min |a| |b|
  have hdiff : max |a| |b| - min |a| |b| = |(|a| - |b|)| := by
    rcases le_total |a| |b| with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hdiff_ne : max |a| |b| - min |a| |b| ≠ 0 := by
    rw [hdiff]
    exact abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hmax_ne : max |a| |b| ≠ 0 := hmax.ne'
  rw [← hsum, ← hdiff]
  field_simp [hmax_ne, hdiff_ne]

/-- Scaling invariance of `addDiffPrecision` by any nonzero constant. -/
theorem addDiffPrecision_mul_left {c a b : ℝ} (hc : c ≠ 0) :
    addDiffPrecision (c * a) (c * b) = addDiffPrecision a b := by
  rw [addDiffPrecision_def, addDiffPrecision_def]
  have hcpos : 0 < |c| := abs_pos.mpr hc
  rw [abs_mul, abs_mul, ← mul_min_of_nonneg _ _ hcpos.le, ← mul_max_of_nonneg _ _ hcpos.le]
  rw [mul_div_mul_left _ _ hcpos.ne']

/-- When `a, b ≠ 0` and `|a| ≠ |b|`, `addDiffPrecision a b > 0`. -/
theorem addDiffPrecision_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hne : |a| ≠ |b|) :
    0 < addDiffPrecision a b := by
  have hmax : 0 < max |a| |b| := lt_max_of_lt_left (abs_pos.mpr ha)
  rw [addDiffPrecision_eq_logb_add_div_sub hmax hne]
  apply Real.logb_pos (by norm_num)
  have hden : 0 < |(|a| - |b|)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [one_lt_div hden]
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hb' : 0 < |b| := abs_pos.mpr hb
  rcases le_total |a| |b| with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith

/-! ### Expression grammar (Eq. (1)) -/

/-- Arithmetic and transcendental expression grammar from Section 3 (Eq. (1)). -/
inductive Expr : Type
  | const (c : ℚ)
  | neg (e : Expr)
  | mul (e₁ e₂ : Expr)
  | inv (e : Expr)
  | add (e₁ e₂ : Expr)
  | sqrt (e : Expr)
  | exp (e : Expr)
  | log (e : Expr)
  | arctan (e : Expr)
  | cos (e : Expr)
  | sin (e : Expr)
  deriving DecidableEq, Repr

/-- Real-valued semantics of an expression in `Expr`. -/
noncomputable def Expr.eval : Expr → ℝ
  | .const c => (c : ℝ)
  | .neg e => -e.eval
  | .mul e₁ e₂ => e₁.eval * e₂.eval
  | .inv e => e.eval⁻¹
  | .add e₁ e₂ => e₁.eval + e₂.eval
  | .sqrt e => Real.sqrt e.eval
  | .exp e => Real.exp e.eval
  | .log e => Real.log e.eval
  | .arctan e => Real.arctan e.eval
  | .cos e => Real.cos e.eval
  | .sin e => Real.sin e.eval

@[simp] theorem Expr.eval_const (c : ℚ) : (Expr.const c).eval = (c : ℝ) := by rfl
@[simp] theorem Expr.eval_neg (e : Expr) : (Expr.neg e).eval = -e.eval := by rfl
@[simp] theorem Expr.eval_mul (e₁ e₂ : Expr) : (Expr.mul e₁ e₂).eval = e₁.eval * e₂.eval := by rfl
@[simp] theorem Expr.eval_inv (e : Expr) : (Expr.inv e).eval = e.eval⁻¹ := by rfl
@[simp] theorem Expr.eval_add (e₁ e₂ : Expr) : (Expr.add e₁ e₂).eval = e₁.eval + e₂.eval := by rfl
@[simp] theorem Expr.eval_sqrt (e : Expr) : (Expr.sqrt e).eval = Real.sqrt e.eval := by rfl
@[simp] theorem Expr.eval_exp (e : Expr) : (Expr.exp e).eval = Real.exp e.eval := by rfl
@[simp] theorem Expr.eval_log (e : Expr) : (Expr.log e).eval = Real.log e.eval := by rfl
@[simp] theorem Expr.eval_arctan (e : Expr) : (Expr.arctan e).eval = Real.arctan e.eval := by rfl
@[simp] theorem Expr.eval_cos (e : Expr) : (Expr.cos e).eval = Real.cos e.eval := by rfl
@[simp] theorem Expr.eval_sin (e : Expr) : (Expr.sin e).eval = Real.sin e.eval := by rfl

/-! ### Perturbation condition numbers (Section 4) -/

/-- Relative condition number `|a * f'(a) / f(a)|` of a unary real function `f` at `a`
(Eq. (2)). -/
noncomputable def unaryConditionNumber (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  |a * deriv f a / f a|

/-- Componentwise relative condition number
`|a * f_x(a, b) / f(a, b)| + |b * f_y(a, b) / f(a, b)|` of a binary real function `f` at `(a, b)`
(Eq. (4)). -/
noncomputable def binaryConditionNumber (f : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  |a * deriv (fun x ↦ f x b) a / f a b| + |b * deriv (fun y ↦ f a y) b / f a b|

theorem unaryConditionNumber_def (f : ℝ → ℝ) (a : ℝ) :
    unaryConditionNumber f a = |a * deriv f a / f a| := by
  rfl

theorem binaryConditionNumber_def (f : ℝ → ℝ → ℝ) (a b : ℝ) :
    binaryConditionNumber f a b =
      |a * deriv (fun x ↦ f x b) a / f a b| + |b * deriv (fun y ↦ f a y) b / f a b| := by
  rfl

/-! ### Newton-Raphson square root sequence (Section 5.5) -/

/-- Newton-Raphson iteration `y_{k+1} = (y_k^2 + c) / (2 * y_k)` starting at `y₀` on `ℝ`. -/
noncomputable def newtonSqrtSeq (c y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | k + 1 =>
    let y := newtonSqrtSeq c y₀ k
    (y ^ 2 + c) / (2 * y)

/-- Rational Newton-Raphson iteration `y_{k+1} = (y_k^2 + c) / (2 * y_k)` starting at `y₀`
on `ℚ`. -/
def newtonSqrtSeqRat (c y₀ : ℚ) : ℕ → ℚ
  | 0 => y₀
  | k + 1 =>
    let y := newtonSqrtSeqRat c y₀ k
    (y ^ 2 + c) / (2 * y)

@[simp]
theorem newtonSqrtSeq_zero (c y₀ : ℝ) : newtonSqrtSeq c y₀ 0 = y₀ := by rfl

@[simp]
theorem newtonSqrtSeq_succ (c y₀ : ℝ) (k : ℕ) :
    newtonSqrtSeq c y₀ (k + 1) =
      (newtonSqrtSeq c y₀ k ^ 2 + c) / (2 * newtonSqrtSeq c y₀ k) := by rfl

@[simp]
theorem newtonSqrtSeqRat_zero (c y₀ : ℚ) : newtonSqrtSeqRat c y₀ 0 = y₀ := by rfl

@[simp]
theorem newtonSqrtSeqRat_succ (c y₀ : ℚ) (k : ℕ) :
    newtonSqrtSeqRat c y₀ (k + 1) =
      (newtonSqrtSeqRat c y₀ k ^ 2 + c) / (2 * newtonSqrtSeqRat c y₀ k) := by rfl

/-- Cast compatibility between rational and real Newton-Raphson square root sequences. -/
@[simp]
theorem newtonSqrtSeqRat_cast (c y₀ : ℚ) (k : ℕ) :
    ((newtonSqrtSeqRat c y₀ k : ℚ) : ℝ) = newtonSqrtSeq (c : ℝ) (y₀ : ℝ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [newtonSqrtSeqRat_succ, newtonSqrtSeq_succ, Rat.cast_div, Rat.cast_add,
      Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat, ih]

/-! ### Riemann sums for `ln` and `arctan` (Section 6) -/

/-- Upper (left-endpoint) Riemann sum `((x - 1) / N) * ∑_{i=0}^{N-1} 1 / (1 + (i/N)(x - 1))`
approximating `ln(x)`. -/
noncomputable def lnSumUpper (x : ℝ) (N : ℕ) : ℝ :=
  ((x - 1) / N) * ∑ i ∈ Finset.range N, 1 / (1 + (i : ℝ) / N * (x - 1))

/-- Lower (right-endpoint) Riemann sum `((x - 1) / N) * ∑_{i=1}^{N} 1 / (1 + (i/N)(x - 1))`
approximating `ln(x)`. -/
noncomputable def lnSumLower (x : ℝ) (N : ℕ) : ℝ :=
  ((x - 1) / N) * ∑ i ∈ Finset.Icc 1 N, 1 / (1 + (i : ℝ) / N * (x - 1))

/-- Rational upper Riemann sum for `ln`. -/
def lnSumUpperRat (x : ℚ) (N : ℕ) : ℚ :=
  ((x - 1) / N) * ∑ i ∈ Finset.range N, 1 / (1 + (i : ℚ) / N * (x - 1))

theorem lnSumUpper_def (x : ℝ) (N : ℕ) :
    lnSumUpper x N =
      ((x - 1) / N) * ∑ i ∈ Finset.range N, 1 / (1 + (i : ℝ) / N * (x - 1)) := by rfl

theorem lnSumLower_def (x : ℝ) (N : ℕ) :
    lnSumLower x N =
      ((x - 1) / N) * ∑ i ∈ Finset.Icc 1 N, 1 / (1 + (i : ℝ) / N * (x - 1)) := by rfl

theorem lnSumUpperRat_def (x : ℚ) (N : ℕ) :
    lnSumUpperRat x N =
      ((x - 1) / N) * ∑ i ∈ Finset.range N, 1 / (1 + (i : ℚ) / N * (x - 1)) := by rfl

/-- Cast compatibility for the rational upper Riemann sum for `ln`. -/
@[simp]
theorem lnSumUpperRat_cast (x : ℚ) (N : ℕ) :
    ((lnSumUpperRat x N : ℚ) : ℝ) = lnSumUpper (x : ℝ) N := by
  simp [lnSumUpperRat, lnSumUpper]

/-- Upper (left-endpoint) Riemann sum `(x / N) * ∑_{i=0}^{N-1} 1 / (1 + (i/N)^2 x^2)`
approximating `arctan(x)`. -/
noncomputable def arctanSumUpper (x : ℝ) (N : ℕ) : ℝ :=
  (x / N) * ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℝ) / N) ^ 2 * x ^ 2)

/-- Lower (right-endpoint) Riemann sum `(x / N) * ∑_{i=1}^{N} 1 / (1 + (i/N)^2 x^2)`
approximating `arctan(x)`. -/
noncomputable def arctanSumLower (x : ℝ) (N : ℕ) : ℝ :=
  (x / N) * ∑ i ∈ Finset.Icc 1 N, 1 / (1 + ((i : ℝ) / N) ^ 2 * x ^ 2)

/-- Rational upper Riemann sum for `arctan`. -/
def arctanSumUpperRat (x : ℚ) (N : ℕ) : ℚ :=
  (x / N) * ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℚ) / N) ^ 2 * x ^ 2)

theorem arctanSumUpper_def (x : ℝ) (N : ℕ) :
    arctanSumUpper x N =
      (x / N) * ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℝ) / N) ^ 2 * x ^ 2) := by rfl

theorem arctanSumLower_def (x : ℝ) (N : ℕ) :
    arctanSumLower x N =
      (x / N) * ∑ i ∈ Finset.Icc 1 N, 1 / (1 + ((i : ℝ) / N) ^ 2 * x ^ 2) := by rfl

theorem arctanSumUpperRat_def (x : ℚ) (N : ℕ) :
    arctanSumUpperRat x N =
      (x / N) * ∑ i ∈ Finset.range N, 1 / (1 + ((i : ℚ) / N) ^ 2 * x ^ 2) := by rfl

/-- Cast compatibility for the rational upper Riemann sum for `arctan`. -/
@[simp]
theorem arctanSumUpperRat_cast (x : ℚ) (N : ℕ) :
    ((arctanSumUpperRat x N : ℚ) : ℝ) = arctanSumUpper (x : ℝ) N := by
  simp [arctanSumUpperRat, arctanSumUpper]

/-- Oddness of `arctanSumUpper` in `x`. -/
theorem arctanSumUpper_neg (x : ℝ) (N : ℕ) :
    arctanSumUpper (-x) N = -arctanSumUpper x N := by
  simp [arctanSumUpper, neg_div]

/-! ### Taylor partial sums for `sin` and `cos` (Section 7) -/

/-- Taylor partial sum `∑_{i=a}^{b} (-1)^i / (2i + 1)! * x^(2i + 1)` for `sin(x)`. -/
noncomputable def taylorSin (a b : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc a b, (-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * x ^ (2 * i + 1)

/-- Taylor partial sum `∑_{i=a}^{b} (-1)^i / (2i)! * x^(2i)` for `cos(x)`. -/
noncomputable def taylorCos (a b : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc a b, (-1 : ℝ) ^ i / ((2 * i).factorial : ℝ) * x ^ (2 * i)

/-- Rational Taylor partial sum for `sin`. -/
def taylorSinRat (a b : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.Icc a b, (-1 : ℚ) ^ i / ((2 * i + 1).factorial : ℚ) * x ^ (2 * i + 1)

/-- Rational Taylor partial sum for `cos`. -/
def taylorCosRat (a b : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.Icc a b, (-1 : ℚ) ^ i / ((2 * i).factorial : ℚ) * x ^ (2 * i)

theorem taylorSin_def (a b : ℕ) (x : ℝ) :
    taylorSin a b x =
      ∑ i ∈ Finset.Icc a b, (-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * x ^ (2 * i + 1) := by
  rfl

theorem taylorCos_def (a b : ℕ) (x : ℝ) :
    taylorCos a b x =
      ∑ i ∈ Finset.Icc a b, (-1 : ℝ) ^ i / ((2 * i).factorial : ℝ) * x ^ (2 * i) := by
  rfl

theorem taylorSinRat_def (a b : ℕ) (x : ℚ) :
    taylorSinRat a b x =
      ∑ i ∈ Finset.Icc a b, (-1 : ℚ) ^ i / ((2 * i + 1).factorial : ℚ) * x ^ (2 * i + 1) := by
  rfl

theorem taylorCosRat_def (a b : ℕ) (x : ℚ) :
    taylorCosRat a b x =
      ∑ i ∈ Finset.Icc a b, (-1 : ℚ) ^ i / ((2 * i).factorial : ℚ) * x ^ (2 * i) := by
  rfl

/-- Cast compatibility for the rational Taylor partial sum for `sin`. -/
@[simp]
theorem taylorSinRat_cast (a b : ℕ) (x : ℚ) :
    ((taylorSinRat a b x : ℚ) : ℝ) = taylorSin a b (x : ℝ) := by
  simp [taylorSinRat, taylorSin]

/-- Cast compatibility for the rational Taylor partial sum for `cos`. -/
@[simp]
theorem taylorCosRat_cast (a b : ℕ) (x : ℚ) :
    ((taylorCosRat a b x : ℚ) : ℝ) = taylorCos a b (x : ℝ) := by
  simp [taylorCosRat, taylorCos]

/-- Oddness of `taylorSin` in `x`. -/
theorem taylorSin_neg (a b : ℕ) (x : ℝ) : taylorSin a b (-x) = -taylorSin a b x := by
  simp only [taylorSin, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Odd.neg_pow ⟨i, rfl⟩]
  ring

/-- Evenness of `taylorCos` in `x`. -/
theorem taylorCos_neg (a b : ℕ) (x : ℝ) : taylorCos a b (-x) = taylorCos a b x := by
  simp only [taylorCos]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (-x) ^ (2 * i) = x ^ (2 * i) from (even_two_mul i).neg_pow x]

end Papers.arxiv_1509_06265
