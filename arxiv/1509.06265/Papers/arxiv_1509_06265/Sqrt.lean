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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1509_06265.Algebraic
import Papers.arxiv_1509_06265.UsefulFacts

/-!
# Square Root Approximation via Newton-Raphson Iteration

This module formalizes the loss-of-significance rationalization and condition number for
`√(x + 1) - √x`, together with the Newton-Raphson square root approximation theorem (Theorem 5.5)
and its normalized binary-fraction specialization.

## Main declarations

- `Papers.arxiv_1509_06265.sqrt_sub_rationalize`: rationalization identity
  `√(x + 1) - √x = 1 / (√(x + 1) + √x)` for `0 ≤ x` (`algebraic_operations.tex:294`).
- `Papers.arxiv_1509_06265.unaryConditionNumber_sqrt_diff`,
  `Papers.arxiv_1509_06265.unaryConditionNumber_sqrt_diff_lt`: condition number evaluation
  `(1 / 2) * √(x / (x + 1))` and bound `< 1 / 2` for `f(x) = √(x + 1) - √x`
  (`algebraic_operations.tex:298`).
- `Papers.arxiv_1509_06265.thm_sqrt`: Newton-Raphson square root approximation theorem
  (Theorem 5.5, `algebraic_operations.tex:315-422`) in dyadic-interval form
  `2^(a - 1) ≤ m / n < 2^a` matching `a = ⌊log₂(m / n)⌋ + 1` in Algorithm 5.
- `Papers.arxiv_1509_06265.thm_sqrt_binary`: exact normalized binary-fraction specialization
  `m / n = 0.b₁…bₖ × 2^a` with `b₁ = 1` (`algebraic_operations.tex:318-323`).

## Source correspondence

Corresponds to `arXiv:1509.06265v1`:
- `algebraic_operations.tex:290-301` (rationalization and condition number of `√(x + 1) - √x`)
- `algebraic_operations.tex:306-450` (Section 5.5, Theorem 5.5, Algorithm 5)

## Formalization notes

None in this module. In the proof of Theorem 5.5, the paper's intermediate ratio bound
`z₀ / √x < 4 / ⁴√2` (`algebraic_operations.tex:383`) is replaced by the sharp bound
`z₀ / √x < 4√2`, which still satisfies `(4√2 + 1) / (4√2 - 1) > √2` and yields the exact stated
iteration count `N = ⌈log₂(log₂(2^(p + 3) + 1))⌉ + 1` and precision `p - 4 * N`.
-/

public section

namespace Papers.arxiv_1509_06265

/-! ### Loss-of-significance example: `√(x + 1) - √x` -/

/-- Rationalization identity `√(x + 1) - √x = 1 / (√(x + 1) + √x)` for `0 ≤ x`. -/
theorem sqrt_sub_rationalize {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x + 1) - Real.sqrt x = 1 / (Real.sqrt (x + 1) + Real.sqrt x) := by
  have hs1 : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsum_pos : 0 < Real.sqrt (x + 1) + Real.sqrt x := by linarith
  rw [eq_div_iff hsum_pos.ne']
  have hdiff : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) =
      Real.sqrt (x + 1) ^ 2 - Real.sqrt x ^ 2 := by ring
  rw [hdiff, Real.sq_sqrt (by linarith), Real.sq_sqrt hx]
  ring

/-- Derivative of `Real.sqrt` at any positive real number. -/
private theorem hasDerivAt_sqrt_pos {y : ℝ} (hy : 0 < y) :
    HasDerivAt Real.sqrt (2 * Real.sqrt y)⁻¹ y := by
  have hsqrt_rpow : Real.sqrt = (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) := by
    ext t
    exact Real.sqrt_eq_rpow t
  have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 2 - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have hval : ((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 2 - 1) = (2 * Real.sqrt y)⁻¹ := by
    have hpow : y ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt y)⁻¹ := by
      rw [show ((1 : ℝ) / 2 - 1) = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hy.le,
        ← Real.sqrt_eq_rpow]
    rw [hpow]
    ring
  rw [← hval]
  simpa only [hsqrt_rpow] using hderiv

/-- Condition number of `f(t) = √(t + 1) - √t` at `x > 0` equals `(1 / 2) * √(x / (x + 1))`. -/
theorem unaryConditionNumber_sqrt_diff {x : ℝ} (hx : 0 < x) :
    unaryConditionNumber (fun t : ℝ ↦ Real.sqrt (t + 1) - Real.sqrt t) x =
      (1 / 2) * Real.sqrt (x / (x + 1)) := by
  rw [unaryConditionNumber_def]
  have hx1 : 0 < x + 1 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t + 1)) (2 * Real.sqrt (x + 1))⁻¹ x := by
    have hcomp := (hasDerivAt_sqrt_pos hx1).comp x ((hasDerivAt_id x).add_const 1)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  have hd : deriv (fun t : ℝ ↦ Real.sqrt (t + 1) - Real.sqrt t) x =
      (2 * Real.sqrt (x + 1))⁻¹ - (2 * Real.sqrt x)⁻¹ :=
    (hd1.sub (hasDerivAt_sqrt_pos hx)).deriv
  rw [hd]
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs1 : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr hx1
  have hsub_pos : 0 < Real.sqrt (x + 1) - Real.sqrt x :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hx.le (by linarith))
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hval :
      x * ((2 * Real.sqrt (x + 1))⁻¹ - (2 * Real.sqrt x)⁻¹) /
          (Real.sqrt (x + 1) - Real.sqrt x) =
        -((1 / 2) * (Real.sqrt x / Real.sqrt (x + 1))) := by
    field_simp [hs0.ne', hs1.ne', hsub_pos.ne']
    nlinarith
  rw [hval, abs_neg, Real.sqrt_div hx.le, abs_of_nonneg (by positivity)]

/-- For `x > 0`, the condition number of `f(t) = √(t + 1) - √t` is strictly less than `1 / 2`. -/
theorem unaryConditionNumber_sqrt_diff_lt {x : ℝ} (hx : 0 < x) :
    unaryConditionNumber (fun t : ℝ ↦ Real.sqrt (t + 1) - Real.sqrt t) x < 1 / 2 := by
  rw [unaryConditionNumber_sqrt_diff hx]
  have hlt : x / (x + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsqrt_lt : Real.sqrt (x / (x + 1)) < 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity) hlt
  linarith

/-! ### Helper lemmas for Newton-Raphson square root iteration (Theorem 5.5) -/

/-- For any integer `a`, `a ≤ 2 * ⌈a / 2⌉` and `2 * ⌈a / 2⌉ ≤ a + 1`. -/
private theorem int_ceil_half_bounds (a : ℤ) :
    a ≤ 2 * Int.ceil ((a : ℝ) / 2) ∧ 2 * Int.ceil ((a : ℝ) / 2) ≤ a + 1 := by
  constructor
  · have hle : (a : ℝ) / 2 ≤ (Int.ceil ((a : ℝ) / 2) : ℝ) := Int.le_ceil _
    have hle' : (a : ℝ) ≤ ((2 * Int.ceil ((a : ℝ) / 2) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hle'
  · rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hcast : (((k + k : ℤ) : ℝ) / 2) = (k : ℝ) := by
        push_cast
        ring
      rw [hcast, Int.ceil_intCast]
      omega
    · have hle : Int.ceil (((2 * k + 1 : ℤ) : ℝ) / 2) ≤ k + 1 := by
        rw [Int.ceil_le]
        push_cast
        linarith
      omega

/-- Exact lower bound on the iteration count `N = ⌈log₂(log₂(2^(p + 3) + 1))⌉₊ + 1`. -/
private theorem sqrt_iter_bound (p : ℕ) :
    let M := Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1)))
    (2 : ℝ) ^ (p + 3) + 1 ≤ (2 : ℝ) ^ (2 ^ M) := by
  intro M
  have harg_gt : (1 : ℝ) < (2 : ℝ) ^ (p + 3) + 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 3) := one_le_pow₀ (by norm_num)
    linarith
  have harg_pos : (0 : ℝ) < (2 : ℝ) ^ (p + 3) + 1 := by linarith
  have hlog1_pos : 0 < Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1) :=
    Real.logb_pos (by norm_num) harg_gt
  have hM : Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1)) ≤ (M : ℝ) := Nat.le_ceil _
  have hstep1 : Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1) ≤ (2 : ℝ) ^ M := by
    calc Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1)
        = (2 : ℝ) ^ Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hlog1_pos).symm
      _ ≤ (2 : ℝ) ^ (M : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hM
      _ = (2 : ℝ) ^ M := Real.rpow_natCast 2 M
  calc (2 : ℝ) ^ (p + 3) + 1
      = (2 : ℝ) ^ Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1) :=
        (Real.rpow_logb (by norm_num) (by norm_num) harg_pos).symm
    _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ M) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hstep1
    _ = (2 : ℝ) ^ (((2 ^ M : ℕ) : ℝ)) := by norm_cast
    _ = (2 : ℝ) ^ (2 ^ M) := Real.rpow_natCast 2 (2 ^ M)

/-- Lower bound `1 ≤ ⌈log₂(log₂(2^(p + 3) + 1))⌉₊`, ensuring `N ≥ 2` and `p ≥ 8`. -/
private theorem sqrt_iter_ceil_pos (p : ℕ) :
    1 ≤ Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1))) := by
  have hgt4 : (4 : ℝ) < (2 : ℝ) ^ (p + 3) + 1 := by
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (p + 3) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (p + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hlog1_gt : (2 : ℝ) < Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1) := by
    have h2 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := h2.symm
      _ < Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1) :=
          Real.logb_lt_logb (by norm_num) (by norm_num) hgt4
  have hlog2_pos : 0 < Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1)) :=
    Real.logb_pos (by norm_num) (by linarith)
  exact Nat.ceil_pos.mpr hlog2_pos

/-- Elementary strict inequality `√2 < (4√2 + 1) / (4√2 - 1)`. -/
private theorem sqrt_two_lt_ratio :
    Real.sqrt 2 < (4 * Real.sqrt 2 + 1) / (4 * Real.sqrt 2 - 1) := by
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)
  have hden_pos : 0 < 4 * Real.sqrt 2 - 1 := by linarith
  rw [lt_div_iff₀ hden_pos]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h7 : (7 : ℝ) < 5 * Real.sqrt 2 := by
    have hs : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  nlinarith

/-- One Newton-Raphson step satisfies `y_{k+1} - √c = (y_k - √c)^2 / (2 y_k)` for `c ≥ 0`. -/
private theorem newtonSqrtSeq_sub_sqrt {c y₀ : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (hy : newtonSqrtSeq c y₀ k ≠ 0) :
    newtonSqrtSeq c y₀ (k + 1) - Real.sqrt c =
      (newtonSqrtSeq c y₀ k - Real.sqrt c) ^ 2 / (2 * newtonSqrtSeq c y₀ k) := by
  rw [newtonSqrtSeq_succ]
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  field_simp [hy]
  nlinarith

/-- One Newton-Raphson step satisfies `y_{k+1} + √c = (y_k + √c)^2 / (2 y_k)` for `c ≥ 0`. -/
private theorem newtonSqrtSeq_add_sqrt {c y₀ : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (hy : newtonSqrtSeq c y₀ k ≠ 0) :
    newtonSqrtSeq c y₀ (k + 1) + Real.sqrt c =
      (newtonSqrtSeq c y₀ k + Real.sqrt c) ^ 2 / (2 * newtonSqrtSeq c y₀ k) := by
  rw [newtonSqrtSeq_succ]
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  field_simp [hy]
  nlinarith

/-- If `y₀ > √x` and `x > 0`, every iterate of `newtonSqrtSeq x y₀` stays strictly above `√x`. -/
private theorem newtonSqrtSeq_gt_sqrt {x y₀ : ℝ} (hx : 0 < x) (hy₀ : Real.sqrt x < y₀) :
    ∀ k : ℕ, Real.sqrt x < newtonSqrtSeq x y₀ k := by
  intro k
  induction k with
  | zero => simpa using hy₀
  | succ k ih =>
    have hpos : 0 < newtonSqrtSeq x y₀ k := lt_trans (Real.sqrt_pos.mpr hx) ih
    have hsub := newtonSqrtSeq_sub_sqrt hx.le k hpos.ne'
    have hnum_pos : 0 < (newtonSqrtSeq x y₀ k - Real.sqrt x) ^ 2 :=
      pow_pos (sub_pos.mpr ih) 2
    have hdiff_pos : 0 < newtonSqrtSeq x y₀ (k + 1) - Real.sqrt x := by
      rw [hsub]
      exact div_pos hnum_pos (by linarith)
    linarith

/-- Quadratic convergence ratio identity:
`(z_k + √x) / (z_k - √x) = ((y₀ + √x) / (y₀ - √x)) ^ (2^k)` when `x > 0` and `y₀ > √x`. -/
private theorem newtonSqrtSeq_ratio_pow {x y₀ : ℝ} (hx : 0 < x) (hy₀ : Real.sqrt x < y₀) :
    ∀ k : ℕ,
      (newtonSqrtSeq x y₀ k + Real.sqrt x) / (newtonSqrtSeq x y₀ k - Real.sqrt x) =
        ((y₀ + Real.sqrt x) / (y₀ - Real.sqrt x)) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hgt := newtonSqrtSeq_gt_sqrt hx hy₀ k
    have hpos : 0 < newtonSqrtSeq x y₀ k := lt_trans (Real.sqrt_pos.mpr hx) hgt
    have hsub_ne : newtonSqrtSeq x y₀ k - Real.sqrt x ≠ 0 := (sub_pos.mpr hgt).ne'
    rw [newtonSqrtSeq_add_sqrt hx.le k hpos.ne', newtonSqrtSeq_sub_sqrt hx.le k hpos.ne',
      div_div_div_cancel_right₀ (by linarith : 2 * newtonSqrtSeq x y₀ k ≠ 0), ← div_pow, ih,
      ← pow_mul, pow_succ]

/-- Lower bound `√(x / 2) < y_k` for every iterate of `newtonSqrtSeq q y₀` when `x / 2 < q` and
`√x < y₀`. -/
private theorem newtonSqrtSeq_gt_sqrt_half {x q y₀ : ℝ} (hx : 0 < x) (hq : x / 2 < q)
    (hy₀ : Real.sqrt x < y₀) :
    ∀ k : ℕ, Real.sqrt (x / 2) < newtonSqrtSeq q y₀ k := by
  have hq_pos : 0 < q := by linarith
  intro k
  induction k with
  | zero =>
    have h1 : Real.sqrt (x / 2) < Real.sqrt x :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    simpa using lt_trans h1 hy₀
  | succ k ih =>
    have hpos : 0 < newtonSqrtSeq q y₀ k :=
      lt_trans (Real.sqrt_pos.mpr (by positivity)) ih
    have hsub := newtonSqrtSeq_sub_sqrt hq_pos.le k hpos.ne'
    have hge : Real.sqrt q ≤ newtonSqrtSeq q y₀ (k + 1) := by
      have hnonneg : 0 ≤ (newtonSqrtSeq q y₀ k - Real.sqrt q) ^ 2 /
          (2 * newtonSqrtSeq q y₀ k) := by positivity
      linarith
    have hlt : Real.sqrt (x / 2) < Real.sqrt q :=
      Real.sqrt_lt_sqrt (by positivity) hq
    exact lt_of_lt_of_le hlt hge

/-- Inductive precision-loss bound between exact (`z_k`) and approximate (`y_k`) Newton-Raphson
iterates: for `j` with `4 * j ≤ p`, `RelApprox (z_{j+1}) (y_{j+1}) (p - 4 * j)`. -/
private theorem newtonSqrtSeq_relApprox_step {x q y₀ : ℝ} {p : ℕ}
    (hq : 0 < q) (hy₀ : 0 < y₀) (hxq : RelApprox x q p)
    (hy_pos : ∀ k : ℕ, 0 < newtonSqrtSeq q y₀ k) :
    ∀ j : ℕ, 4 * j ≤ p →
      RelApprox (newtonSqrtSeq x y₀ (j + 1)) (newtonSqrtSeq q y₀ (j + 1)) (p - 4 * j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.mul_zero, Nat.sub_zero, zero_add]
    refine relApprox_iff.mpr ⟨(hy_pos 1).ne', ?_⟩
    rw [newtonSqrtSeq_succ, newtonSqrtSeq_succ, newtonSqrtSeq_zero, newtonSqrtSeq_zero]
    have h2y₀ : 0 < 2 * y₀ := by linarith
    have hsub : (y₀ ^ 2 + x) / (2 * y₀) - (y₀ ^ 2 + q) / (2 * y₀) = (x - q) / (2 * y₀) := by
      ring
    rw [hsub, abs_div, abs_of_pos h2y₀,
      abs_of_pos (by positivity : 0 < (y₀ ^ 2 + q) / (2 * y₀))]
    have hxq_lt : |x - q| < q / (2 : ℝ) ^ p := by
      simpa [abs_of_pos hq] using hxq.abs_sub_lt
    have hq_lt : q < y₀ ^ 2 + q := by nlinarith
    have hpow : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    calc |x - q| / (2 * y₀)
        < (q / (2 : ℝ) ^ p) / (2 * y₀) := div_lt_div_of_pos_right hxq_lt h2y₀
      _ = (q / (2 * y₀)) / (2 : ℝ) ^ p := by ring
      _ < ((y₀ ^ 2 + q) / (2 * y₀)) / (2 : ℝ) ^ p :=
          div_lt_div_of_pos_right (div_lt_div_of_pos_right hq_lt h2y₀) hpow
  | succ j ih =>
    intro hle
    have h_ih := ih (by omega)
    set r := p - 4 * j
    have hr4 : 4 ≤ r := by omega
    have hrp : r ≤ p := by omega
    have h_sq : RelApprox (newtonSqrtSeq x y₀ (j + 1) ^ 2)
        (newtonSqrtSeq q y₀ (j + 1) ^ 2) (r - 2) := by
      simpa [sq] using relApprox_mul (by omega : 2 ≤ r) h_ih h_ih
    have hx_r : RelApprox x q (r - 2) := hxq.mono (by omega)
    have h_num : RelApprox (newtonSqrtSeq x y₀ (j + 1) ^ 2 + x)
        (newtonSqrtSeq q y₀ (j + 1) ^ 2 + q) (r - 2) :=
      relApprox_add_same_sign (mul_pos (pow_pos (hy_pos (j + 1)) 2) hq) h_sq hx_r
    have h_inv : RelApprox (newtonSqrtSeq x y₀ (j + 1))⁻¹
        (newtonSqrtSeq q y₀ (j + 1))⁻¹ (r - 1) :=
      relApprox_inv (by omega : 1 ≤ r) h_ih
    have h_den : RelApprox ((newtonSqrtSeq x y₀ (j + 1))⁻¹ / 2)
        ((newtonSqrtSeq q y₀ (j + 1))⁻¹ / 2) (r - 2) :=
      (h_inv.div_const (by norm_num : (2 : ℝ) ≠ 0)).mono (by omega)
    have h_prod := relApprox_mul (by omega : 2 ≤ r - 2) h_num h_den
    have heq_p : r - 2 - 2 = p - 4 * (j + 1) := by omega
    have hz_eq : (newtonSqrtSeq x y₀ (j + 1) ^ 2 + x) * ((newtonSqrtSeq x y₀ (j + 1))⁻¹ / 2) =
        newtonSqrtSeq x y₀ (j + 1 + 1) := by
      rw [newtonSqrtSeq_succ x y₀ (j + 1)]
      ring
    have hy_eq : (newtonSqrtSeq q y₀ (j + 1) ^ 2 + q) * ((newtonSqrtSeq q y₀ (j + 1))⁻¹ / 2) =
        newtonSqrtSeq q y₀ (j + 1 + 1) := by
      rw [newtonSqrtSeq_succ q y₀ (j + 1)]
      ring
    rwa [heq_p, hz_eq, hy_eq] at h_prod

/-! ### Newton-Raphson square root theorem (Theorem 5.5) -/

/-- Newton-Raphson square root theorem (Theorem 5.5): given `Represents x m n p` with
`2^(a - 1) ≤ m / n < 2^a` and `4 * N ≤ p` where
`N = ⌈log₂(log₂(2^(p + 3) + 1))⌉₊ + 1` and `y₀ = 2^(⌈a / 2⌉ + 1)`, the `N`-th Newton-Raphson
iterate starting from `y₀` for `m / n` represents `√x` with precision `p - 4 * N`. -/
theorem thm_sqrt {x : ℝ} {m n : ℤ} {p : ℕ} {a : ℤ}
    (hx : Represents x m n p)
    (ha_lo : (2 : ℝ) ^ (a - 1) ≤ (m : ℝ) / n)
    (ha_hi : (m : ℝ) / n < (2 : ℝ) ^ a)
    (hp : 4 * (Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1))) + 1) ≤ p) :
    let N := Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1))) + 1
    let y₀ := (2 : ℝ) ^ (Int.ceil ((a : ℝ) / 2) + 1)
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = newtonSqrtSeq ((m : ℝ) / n) y₀ N ∧
      Represents (Real.sqrt x) m' n' (p - 4 * N) := by
  intro N y₀
  set q : ℝ := (m : ℝ) / n
  set M : ℕ := Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1)))
  set c : ℤ := Int.ceil ((a : ℝ) / 2)
  have hM_pos : 1 ≤ M := sqrt_iter_ceil_pos p
  have hN_ge : 2 ≤ N := by omega
  have hp_ge : 8 ≤ p := by omega
  have hq_pos : 0 < q := lt_of_lt_of_le (zpow_pos (by norm_num) (a - 1)) ha_lo
  have hx_pos : 0 < x := hx.pos_of_div_pos hq_pos
  have hy₀_pos : 0 < y₀ := zpow_pos (by norm_num) (c + 1)
  have h2p_ge : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv_le : 1 / (2 : ℝ) ^ p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ⟨hx_lo, hx_hi⟩ := hx.relApprox.bounds_of_pos hq_pos
  have hq_half_lt_x : q / 2 < x := by nlinarith
  have hx_lt_two_q : x < 2 * q := by nlinarith
  have ⟨hc_lo, hc_hi⟩ := int_ceil_half_bounds a
  have hy₀_sq : y₀ ^ 2 = (2 : ℝ) ^ (2 * c + 2) := by
    change ((2 : ℝ) ^ (c + 1)) ^ 2 = (2 : ℝ) ^ (2 * c + 2)
    rw [← zpow_natCast ((2 : ℝ) ^ (c + 1)) 2, ← zpow_mul]
    congr 1
    omega
  -- Show `√x < y₀`
  have hsqrt_lt_y₀ : Real.sqrt x < y₀ := by
    have hx_lt_sq : x < y₀ ^ 2 := by
      have h2q : 2 * q < (2 : ℝ) ^ (a + 1) := by
        calc 2 * q < 2 * (2 : ℝ) ^ a := by linarith
          _ = (2 : ℝ) ^ (a + 1) := by
              rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
              ring
      have hpow : (2 : ℝ) ^ (a + 1) < (2 : ℝ) ^ (2 * c + 2) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      linarith
    rw [← Real.sqrt_sq hy₀_pos.le]
    exact Real.sqrt_lt_sqrt hx_pos.le hx_lt_sq
  -- Show `y₀ < 4 * √2 * √x`
  have hy₀_lt_bound : y₀ < 4 * Real.sqrt 2 * Real.sqrt x := by
    have hsq_lt : y₀ ^ 2 < (4 * Real.sqrt 2 * Real.sqrt x) ^ 2 := by
      have hpow : (2 : ℝ) ^ (2 * c + 2) ≤ (2 : ℝ) ^ (a + 3) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h16 : (2 : ℝ) ^ (a + 3) = 16 * (2 : ℝ) ^ (a - 1) := by
        rw [show a + 3 = (a - 1) + 4 by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        ring
      have hrhs : (4 * Real.sqrt 2 * Real.sqrt x) ^ 2 = 32 * x := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
        calc (4 * Real.sqrt 2 * Real.sqrt x) ^ 2
            = 16 * Real.sqrt 2 ^ 2 * Real.sqrt x ^ 2 := by ring
          _ = 32 * x := by rw [h2, hx2]; ring
      rw [hy₀_sq, hrhs]
      linarith
    have hrhs_nonneg : 0 ≤ 4 * Real.sqrt 2 * Real.sqrt x := by positivity
    rw [← Real.sqrt_sq hy₀_pos.le, ← Real.sqrt_sq hrhs_nonneg]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  -- Lower bound `√(x / 2) < y_k` and positivity of `y_k`
  have hy_gt_half : ∀ k : ℕ, Real.sqrt (x / 2) < newtonSqrtSeq q y₀ k :=
    newtonSqrtSeq_gt_sqrt_half hx_pos (by linarith) hsqrt_lt_y₀
  have hy_pos : ∀ k : ℕ, 0 < newtonSqrtSeq q y₀ k := fun k ↦
    lt_trans (Real.sqrt_pos.mpr (by positivity)) (hy_gt_half k)
  -- Part 1: `|√x - z_N| < |y_N| / 2^(p - 4N + 1)`
  have h_part1 :
      |Real.sqrt x - newtonSqrtSeq x y₀ N| <
        |newtonSqrtSeq q y₀ N| / (2 : ℝ) ^ (p - 4 * N + 1) := by
    have hz_gt : Real.sqrt x < newtonSqrtSeq x y₀ N :=
      newtonSqrtSeq_gt_sqrt hx_pos hsqrt_lt_y₀ N
    have hratio_gt : Real.sqrt 2 < (y₀ + Real.sqrt x) / (y₀ - Real.sqrt x) := by
      have h1 : (4 * Real.sqrt 2 + 1) / (4 * Real.sqrt 2 - 1) <
          (y₀ + Real.sqrt x) / (y₀ - Real.sqrt x) := by
        have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
          simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)
        rw [div_lt_div_iff₀ (by linarith) (sub_pos.mpr hsqrt_lt_y₀)]
        nlinarith
      exact lt_trans sqrt_two_lt_ratio h1
    have hpow_gt :
        (2 : ℝ) ^ (p + 3) + 1 <
          (newtonSqrtSeq x y₀ N + Real.sqrt x) / (newtonSqrtSeq x y₀ N - Real.sqrt x) := by
      rw [newtonSqrtSeq_ratio_pow hx_pos hsqrt_lt_y₀ N]
      have hsqrt_pow : (Real.sqrt 2) ^ (2 ^ N) = (2 : ℝ) ^ (2 ^ M) := by
        have hN_pow : 2 ^ N = 2 * 2 ^ M := by
          change 2 ^ (M + 1) = 2 * 2 ^ M
          rw [pow_succ']
        rw [hN_pow, pow_mul, Real.sq_sqrt (by norm_num)]
      have h1 : (2 : ℝ) ^ (p + 3) + 1 ≤ (Real.sqrt 2) ^ (2 ^ N) := by
        rw [hsqrt_pow]
        exact sqrt_iter_bound p
      have h2 : (Real.sqrt 2) ^ (2 ^ N) < ((y₀ + Real.sqrt x) / (y₀ - Real.sqrt x)) ^ (2 ^ N) :=
        pow_lt_pow_left₀ hratio_gt (Real.sqrt_nonneg 2) (by positivity)
      exact lt_of_le_of_lt h1 h2
    have hdiff_lt : newtonSqrtSeq x y₀ N - Real.sqrt x < Real.sqrt x / (2 : ℝ) ^ (p + 2) := by
      have hz_sub_pos : 0 < newtonSqrtSeq x y₀ N - Real.sqrt x := sub_pos.mpr hz_gt
      have hmul : ((2 : ℝ) ^ (p + 3) + 1) * (newtonSqrtSeq x y₀ N - Real.sqrt x) <
          newtonSqrtSeq x y₀ N + Real.sqrt x :=
        (lt_div_iff₀ hz_sub_pos).mp hpow_gt
      have h2p3 : (2 : ℝ) ^ (p + 3) = 2 * (2 : ℝ) ^ (p + 2) := by
        rw [show p + 3 = (p + 2) + 1 by omega, pow_succ']
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (p + 2))]
      nlinarith
    have hsqrt_lt_2y : Real.sqrt x < 2 * newtonSqrtSeq q y₀ N := by
      have hyN := hy_gt_half N
      rw [Real.sqrt_div hx_pos.le] at hyN
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs2_lt2 : Real.sqrt 2 < 2 := by
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← h4]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h1 : Real.sqrt x < newtonSqrtSeq q y₀ N * Real.sqrt 2 :=
        (div_lt_iff₀ hs2_pos).mp hyN
      nlinarith [hy_pos N]
    have hpow_le : 2 * (2 : ℝ) ^ (p - 4 * N + 1) ≤ (2 : ℝ) ^ (p + 2) := by
      have h1 : 2 * (2 : ℝ) ^ (p - 4 * N + 1) = (2 : ℝ) ^ (p - 4 * N + 2) := by
        exact (pow_succ' (2 : ℝ) (p - 4 * N + 1)).symm
      rw [h1]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_of_neg (sub_neg.mpr hz_gt), neg_sub, abs_of_pos (hy_pos N)]
    calc newtonSqrtSeq x y₀ N - Real.sqrt x
        < Real.sqrt x / (2 : ℝ) ^ (p + 2) := hdiff_lt
      _ < (2 * newtonSqrtSeq q y₀ N) / (2 : ℝ) ^ (p + 2) :=
          div_lt_div_of_pos_right hsqrt_lt_2y (by positivity)
      _ ≤ (2 * newtonSqrtSeq q y₀ N) / (2 * (2 : ℝ) ^ (p - 4 * N + 1)) :=
          div_le_div_of_nonneg_left (by linarith [hy_pos N]) (by positivity) hpow_le
      _ = newtonSqrtSeq q y₀ N / (2 : ℝ) ^ (p - 4 * N + 1) := by ring
  -- Part 2: `|z_N - y_N| < |y_N| / 2^(p - 4N + 1)`
  have h_part2 :
      |newtonSqrtSeq x y₀ N - newtonSqrtSeq q y₀ N| <
        |newtonSqrtSeq q y₀ N| / (2 : ℝ) ^ (p - 4 * N + 1) := by
    have hstep := newtonSqrtSeq_relApprox_step hq_pos hy₀_pos hx.relApprox hy_pos M (by omega)
    have hmono : RelApprox (newtonSqrtSeq x y₀ N) (newtonSqrtSeq q y₀ N) (p - 4 * N + 1) :=
      hstep.mono (by omega)
    exact hmono.abs_sub_lt
  -- Combine Part 1 and Part 2 via triangle inequality and rationality of `y_N`
  have hrel : RelApprox (Real.sqrt x) (newtonSqrtSeq q y₀ N) (p - 4 * N) :=
    RelApprox.of_triangle (hy_pos N).ne' h_part1 h_part2
  let qRat : ℚ := (m : ℚ) / n
  let y₀Rat : ℚ := (2 : ℚ) ^ (c + 1)
  have hrat_eq : ((newtonSqrtSeqRat qRat y₀Rat N : ℚ) : ℝ) = newtonSqrtSeq q y₀ N := by
    rw [newtonSqrtSeqRat_cast]
    congr 1
    · simp [qRat, q]
    · simp [y₀Rat, y₀, c]
  have hrel_rat : RelApprox (Real.sqrt x) ((newtonSqrtSeqRat qRat y₀Rat N : ℚ) : ℝ) (p - 4 * N) :=
    hrat_eq.symm ▸ hrel
  obtain ⟨m', n', heq, hrep⟩ := hrel_rat.exists_represents_of_rat
  exact ⟨m', n', heq.trans hrat_eq, hrep⟩

/-- Geometric sum `∑_{i=0}^{k-1} 1 / 2^(i + 1) = 1 - 1 / 2^k`. -/
private theorem sum_inv_two_pow_succ (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (i + 1) = 1 - 1 / (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Normalized binary-fraction specialization of `thm_sqrt`: if `x` is represented by `(m, n, p)`
with `m / n = (∑ i : Fin k, b i / 2^(i + 1)) * 2^a` where `b i ∈ {0, 1}`, `k ≥ 1`, and `b 0 = 1`,
then the `N`-th Newton-Raphson iterate represents `√x` with precision `p - 4 * N`. -/
theorem thm_sqrt_binary {x : ℝ} {m n : ℤ} {p k : ℕ} {a : ℤ} {b : Fin k → ℕ}
    (hx : Represents x m n p)
    (hk : 1 ≤ k)
    (hb : ∀ i : Fin k, b i = 0 ∨ b i = 1)
    (hb0 : b ⟨0, hk⟩ = 1)
    (hbin : (m : ℝ) / n =
      (∑ i : Fin k, (b i : ℝ) / (2 : ℝ) ^ (i.val + 1)) * (2 : ℝ) ^ a)
    (hp : 4 * (Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1))) + 1) ≤ p) :
    let N := Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p + 3) + 1))) + 1
    let y₀ := (2 : ℝ) ^ (Int.ceil ((a : ℝ) / 2) + 1)
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = newtonSqrtSeq ((m : ℝ) / n) y₀ N ∧
      Represents (Real.sqrt x) m' n' (p - 4 * N) := by
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := zpow_pos (by norm_num) a
  have hsum_lo : (1 : ℝ) / 2 ≤ ∑ i : Fin k, (b i : ℝ) / (2 : ℝ) ^ (i.val + 1) := by
    have hterm : (b ⟨0, hk⟩ : ℝ) / (2 : ℝ) ^ ((⟨0, hk⟩ : Fin k).val + 1) = 1 / 2 := by
      simp [hb0]
    rw [← hterm]
    exact Finset.single_le_sum (f := fun i : Fin k ↦ (b i : ℝ) / (2 : ℝ) ^ (i.val + 1))
      (fun i _ ↦ by positivity) (Finset.mem_univ (⟨0, hk⟩ : Fin k))
  have hsum_hi : ∑ i : Fin k, (b i : ℝ) / (2 : ℝ) ^ (i.val + 1) < 1 := by
    have hle : ∑ i : Fin k, (b i : ℝ) / (2 : ℝ) ^ (i.val + 1) ≤
        ∑ i : Fin k, (1 : ℝ) / (2 : ℝ) ^ (i.val + 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hbi : (b i : ℝ) ≤ 1 := by
        rcases hb i with h0 | h1
        · simp [h0]
        · simp [h1]
      exact div_le_div_of_nonneg_right hbi (by positivity)
    have heq : ∑ i : Fin k, (1 : ℝ) / (2 : ℝ) ^ (i.val + 1) =
        ∑ i ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (i + 1) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (i + 1)) k
    rw [heq, sum_inv_two_pow_succ] at hle
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
    linarith
  have ha_lo : (2 : ℝ) ^ (a - 1) ≤ (m : ℝ) / n := by
    rw [hbin, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    nlinarith
  have ha_hi : (m : ℝ) / n < (2 : ℝ) ^ a := by
    rw [hbin]
    nlinarith
  exact thm_sqrt hx ha_lo ha_hi hp

end Papers.arxiv_1509_06265
