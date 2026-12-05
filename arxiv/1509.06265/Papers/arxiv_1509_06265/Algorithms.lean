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
public import Papers.arxiv_1509_06265.RiemannExp
public import Papers.arxiv_1509_06265.RiemannLogArctan
public import Papers.arxiv_1509_06265.Sqrt
public import Papers.arxiv_1509_06265.TaylorBase
public import Papers.arxiv_1509_06265.TaylorExtend
public import Papers.arxiv_1509_06265.UsefulFacts

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of Computation Procedures (Algorithms 1–10) and Non-Vacuity Witnesses

This module formalizes the branch soundness and parameter-existence properties of Algorithms 1–10
(negation, multiplication, inverse, addition, square root, exponential, logarithm, arctangent, sine,
and cosine) from `arXiv:1509.06265v1`, derives the rational
`π = 4 * arctan(1)` approximation used in Algorithms 9–10, proves the remaining derived
inverse-cotangent identity from Section 3 (`representation.tex:41`), and establishes explicit
joint-hypothesis non-vacuity witnesses for the main approximation theorems.

## Main declarations

- `Papers.arxiv_1509_06265.alg_negation_correct`, `Papers.arxiv_1509_06265.alg_mult_correct`,
  `Papers.arxiv_1509_06265.alg_inverse_correct`: one-pass soundness of Algorithms 1–3.
- `Papers.arxiv_1509_06265.alg_addition_branch_same_sign`,
  `Papers.arxiv_1509_06265.alg_addition_branch_diff_sign`: return-branch soundness of Algorithm 4.
- `Papers.arxiv_1509_06265.exists_sqrt_input_precision`,
  `Papers.arxiv_1509_06265.alg_square_root_correct`: parameter existence and soundness of
  Algorithm 5.
- `Papers.arxiv_1509_06265.exists_exp_params`,
  `Papers.arxiv_1509_06265.alg_exp_branch_base_pos`,
  `Papers.arxiv_1509_06265.alg_exp_branch_base_neg`,
  `Papers.arxiv_1509_06265.alg_exp_branch_extend_pos`,
  `Papers.arxiv_1509_06265.alg_exp_branch_extend_neg`: parameter existence and return-branch
  soundness of repaired Algorithm 6.
- `Papers.arxiv_1509_06265.alg_log_branch_gt_one`,
  `Papers.arxiv_1509_06265.alg_log_branch_lt_one`: return-branch soundness of Algorithm 7.
- `Papers.arxiv_1509_06265.alg_arctan_correct`, `Papers.arxiv_1509_06265.alg_pi_approx`:
  soundness of Algorithm 8 and `π = 4 * arctan(1)` approximation.
- `Papers.arxiv_1509_06265.exists_sin_degree`, `Papers.arxiv_1509_06265.exists_cos_degree`,
  `Papers.arxiv_1509_06265.alg_sin_branch_base`,
  `Papers.arxiv_1509_06265.alg_sin_branch_extend_1`,
  `Papers.arxiv_1509_06265.alg_sin_branch_extend_2`,
  `Papers.arxiv_1509_06265.alg_sin_branch_extend_3`,
  `Papers.arxiv_1509_06265.alg_cos_branch_base`,
  `Papers.arxiv_1509_06265.alg_cos_branch_extend_1`,
  `Papers.arxiv_1509_06265.alg_cos_branch_extend_2`,
  `Papers.arxiv_1509_06265.alg_cos_branch_extend_3`: parameter existence and return-branch
  soundness of repaired Algorithms 9–10.
- `Papers.arxiv_1509_06265.arccot_eq_arccos_div_sqrt`: Section 3 derived identity
  `arccot(x) = arccos(x / √(1 + x^2))` (`representation.tex:41`).
- Non-vacuity witnesses (`nonvacuous_sqrt`, `nonvacuous_exp`, `nonvacuous_ln_arctan`,
  `nonvacuous_base_sin_cos`, `nonvacuous_extend_sin_cos`).

## Source correspondence

Corresponds to `arXiv:1509.06265v1`:
- `representation.tex:41` (`arccot` identity)
- `algebraic_operations.tex:27-37, 93-104, 158-168, 250-273, 426-450` (Algorithms 1–5)
- `transcendental_func_riemann.tex:250-282, 480-513, 718-730` (Algorithms 6–8)
- `transcendental_func_taylor.tex:354-416, 475-538` (Algorithms 9–10)

## Formalization notes

Algorithms 6, 9, and 10 inherit the repairable theorem discrepancies documented in
`RiemannExp.lean`, `TaylorExtend.lean`, and `README.md` (`## Formalization Notes`) (and
Algorithm 10 lines 480–481, 511–512, 525 have minor pseudocode precision-index typos compared
to Theorems 7.2 and 7.4). The branch
soundness theorems below use the repaired theorem hypotheses.
-/

public section

namespace Papers.arxiv_1509_06265

/-! ### Derived inverse-cotangent identity (`representation.tex:41`) -/

/-- Derived identity `arccot(x) = arccos(x / √(1 + x^2))` for all `x : ℝ`, where
`arccot(x) = π / 2 - arctan(x)` (`representation.tex:41`). -/
theorem arccot_eq_arccos_div_sqrt (x : ℝ) :
    Real.pi / 2 - Real.arctan x = Real.arccos (x / Real.sqrt (1 + x ^ 2)) := by
  have hcos : Real.cos (Real.pi / 2 - Real.arctan x) = x / Real.sqrt (1 + x ^ 2) := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
  rw [← hcos]
  have hlo : 0 ≤ Real.pi / 2 - Real.arctan x := by
    linarith [Real.arctan_lt_pi_div_two x]
  have hhi : Real.pi / 2 - Real.arctan x ≤ Real.pi := by
    linarith [Real.neg_pi_div_two_lt_arctan x]
  exact (Real.arccos_cos hlo hhi).symm

/-! ### One-pass algorithms: Negation, Multiplication, Inverse (Algorithms 1–3) -/

/-- Soundness of Algorithm 1 (`algebraic_operations.tex:27-37`). -/
theorem alg_negation_correct {x : ℝ} {m n : ℤ} {p : ℕ}
    (hx : Represents x m n p) :
    Represents (-x) (-m) n p :=
  thm_unary_neg hx

/-- Soundness of Algorithm 2 (`algebraic_operations.tex:93-104`). -/
theorem alg_mult_correct {x y : ℝ} {m n m' n' : ℤ} {p : ℕ}
    (hx : Represents x m n (p + 2)) (hy : Represents y m' n' (p + 2)) :
    Represents (x * y) (m * m') (n * n') p := by
  simpa using thm_mult (by omega : 2 ≤ p + 2) hx hy

/-- Soundness of Algorithm 3 (`algebraic_operations.tex:158-168`). -/
theorem alg_inverse_correct {x : ℝ} {m n : ℤ} {p : ℕ}
    (hx : Represents x m n (p + 1)) :
    Represents x⁻¹ n m p := by
  simpa using thm_inverse (by omega : 1 ≤ p + 1) hx

/-! ### Addition (Algorithm 4) -/

/-- Same-sign return branch of Algorithm 4 (`algebraic_operations.tex:260-261`). -/
theorem alg_addition_branch_same_sign {x y : ℝ} {m n m' n' : ℤ} {p dp : ℕ}
    (hdp : p ≤ dp)
    (hsgn : 0 < ((m * m' : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ))
    (hx : Represents x m n dp) (hy : Represents y m' n' dp) :
    Represents (x + y) (m * n' + m' * n) (n * n') p :=
  (thm_add_same_sign hsgn hx hy).mono hdp

/-- Opposite-sign return branch of Algorithm 4 (`algebraic_operations.tex:262-265`). -/
theorem alg_addition_branch_diff_sign {x y : ℝ} {m n m' n' : ℤ} {p dp i : ℕ}
    (hsgn : ((m * m' : ℤ) : ℝ) / ((n * n' : ℤ) : ℝ) < 0)
    (hne : |(m : ℝ) / n| ≠ |(m' : ℝ) / n'|)
    (hi : addDiffPrecision ((m : ℝ) / n) ((m' : ℝ) / n') ≤ (i : ℝ))
    (hguard : p + i ≤ dp)
    (hx : Represents x m n dp) (hy : Represents y m' n' dp) :
    Represents (x + y) (m * n' + m' * n) (n * n') p :=
  (thm_add_diff_sign hsgn hne (by omega) hi hx hy).mono (by omega)

/-! ### Square Root (Algorithm 5) -/

/-- Line 440 of Algorithm 5: for `q > 0`, setting `a = ⌊log₂(q)⌋ + 1` yields
`2^(a - 1) ≤ q < 2^a`. -/
theorem floor_logb_two_bounds {q : ℝ} (hq : 0 < q) :
    let a : ℤ := Int.floor (Real.logb 2 q) + 1
    (2 : ℝ) ^ (a - 1) ≤ q ∧ q < (2 : ℝ) ^ a := by
  intro a
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hfl_le : (Int.floor (Real.logb 2 q) : ℝ) ≤ Real.logb 2 q := Int.floor_le _
  have hfl_lt : Real.logb 2 q < (Int.floor (Real.logb 2 q) : ℝ) + 1 := Int.lt_floor_add_one _
  have hrpow_zpow : ∀ z : ℤ, (2 : ℝ) ^ z = Real.exp ((z : ℝ) * Real.log 2) := by
    intro z
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  constructor
  · have ha1 : a - 1 = Int.floor (Real.logb 2 q) := by simp [a]
    calc (2 : ℝ) ^ (a - 1)
        = Real.exp ((Int.floor (Real.logb 2 q) : ℝ) * Real.log 2) := by
            rw [ha1, hrpow_zpow]
      _ ≤ Real.exp (Real.log q) := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hfl_le)
      _ = q := Real.exp_log hq
  · have ha_cast : (a : ℝ) = (Int.floor (Real.logb 2 q) : ℝ) + 1 := by simp [a]
    calc q
        = Real.exp (Real.log q) := (Real.exp_log hq).symm
      _ < Real.exp ((a : ℝ) * Real.log 2) := by
            apply Real.exp_lt_exp.mpr
            rw [ha_cast]
            exact (div_lt_iff₀ hlog2).mp hfl_lt
      _ = (2 : ℝ) ^ a := (hrpow_zpow a).symm

private lemma linear_le_two_pow_add_ten (p : ℕ) : 5 * p + 48 ≤ 2 ^ (p + 10) := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    have hpow : 2 ^ (p + 1 + 10) = 2 * 2 ^ (p + 10) := by
      rw [show p + 1 + 10 = (p + 10) + 1 by omega, pow_succ, mul_comm]
    omega

/-- Existence of the input precision `p_x` requested in line 432 of Algorithm 5:
for every target precision `p : ℕ`, there exists `p_x : ℕ` with
`p + 4 * ⌈log₂(log₂(2^(p_x + 3) + 1))⌉₊ + 4 ≤ p_x`. -/
theorem exists_sqrt_input_precision (p : ℕ) :
    ∃ p_x : ℕ,
      p + 4 * Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p_x + 3) + 1))) + 4 ≤ p_x := by
  refine ⟨2 ^ (p + 10), ?_⟩
  set p_x : ℕ := 2 ^ (p + 10)
  have h1 : (2 : ℝ) ^ (p_x + 3) + 1 < (2 : ℝ) ^ (p_x + 4) := by
    have hpow : (2 : ℝ) ^ (p_x + 4) = 2 * (2 : ℝ) ^ (p_x + 3) := by
      rw [show p_x + 4 = (p_x + 3) + 1 by omega, pow_succ, mul_comm]
    have hge : (1 : ℝ) < (2 : ℝ) ^ (p_x + 3) :=
      one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
    linarith
  have hlog1 : Real.logb 2 ((2 : ℝ) ^ (p_x + 3) + 1) < ((p_x + 4 : ℕ) : ℝ) := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlt
  have hpx4_le : ((p_x + 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (p + 11) := by
    have hnat : p_x + 4 ≤ 2 ^ (p + 11) := by
      have h2 : 2 ^ (p + 11) = 2 * p_x := by
        simp only [p_x]
        rw [show p + 11 = (p + 10) + 1 by omega, pow_succ, mul_comm]
      have hpos : 4 ≤ p_x := by
        have : 2 ^ 10 ≤ 2 ^ (p + 10) := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [p_x]
        omega
      omega
    exact_mod_cast hnat
  have hlog1_pos : 0 < Real.logb 2 ((2 : ℝ) ^ (p_x + 3) + 1) := by
    apply Real.logb_pos (by norm_num)
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (p_x + 3) := one_le_pow₀ (by norm_num)
    linarith
  have hlog2 : Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p_x + 3) + 1)) ≤ ((p + 11 : ℕ) : ℝ) := by
    calc Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p_x + 3) + 1))
        ≤ Real.logb 2 ((2 : ℝ) ^ (p + 11)) :=
          Real.logb_le_logb_of_le (by norm_num) hlog1_pos (hlog1.le.trans hpx4_le)
      _ = ((p + 11 : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hceil : Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p_x + 3) + 1))) ≤ p + 11 :=
    Nat.ceil_le.mpr hlog2
  have hlin := linear_le_two_pow_add_ten p
  omega

/-- Soundness of Algorithm 5 (`algebraic_operations.tex:426-450`): given `p_x`
meeting line 432 and a positive representation `(m, n, p_x)` of `x`, the `N`-th Newton-Raphson
iterate starting at `y₀ = 2^(⌈a/2⌉ + 1)` with `a = ⌊log₂(m/n)⌋ + 1` represents `√x` at
precision `p`. -/
theorem alg_square_root_correct {x : ℝ} {m n : ℤ} {p p_x : ℕ}
    (hpx : p + 4 * Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p_x + 3) + 1))) + 4 ≤ p_x)
    (hx : Represents x m n p_x) (hpos : 0 < (m : ℝ) / n) :
    let N := Nat.ceil (Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ (p_x + 3) + 1))) + 1
    let a : ℤ := Int.floor (Real.logb 2 ((m : ℝ) / n)) + 1
    let y₀ := (2 : ℝ) ^ (Int.ceil ((a : ℝ) / 2) + 1)
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = newtonSqrtSeq ((m : ℝ) / n) y₀ N ∧
      Represents (Real.sqrt x) m' n' p := by
  intro N a y₀
  have ⟨hlo, hhi⟩ := floor_logb_two_bounds hpos
  obtain ⟨m', n', hrat, hrep⟩ := thm_sqrt hx hlo hhi (by omega)
  exact ⟨m', n', hrat, hrep.mono (by omega)⟩

/-! ### Exponential Function (Algorithm 6, repaired) -/

private lemma nat_ceil_logb_two_pow_eq (r : ℕ) :
    Nat.ceil (Real.logb 2 ((2 ^ r : ℕ) : ℝ)) = r := by
  have h : Real.logb 2 ((2 ^ r : ℕ) : ℝ) = (r : ℝ) := by
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [h, Nat.ceil_natCast]

private lemma exists_exp_params_of_r (p k r : ℕ) (hr : p + 2 * k + 15 ≤ r) :
    let p_x : ℕ := 3 * r - 11
    let N : ℕ := 2 ^ (r + 1)
    Even N ∧
    (2 : ℝ) ^ (((p_x : ℝ) + 11) / 3) < (N : ℝ) ∧
    p + 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 2 * k + 4 ≤ p_x := by
  intro p_x N
  have hN_even : Even N := by
    refine ⟨2 ^ r, ?_⟩
    change 2 ^ (r + 1) = 2 ^ r + 2 ^ r
    rw [pow_succ]
    ring
  have hdiv2 : (N : ℝ) / 2 = ((2 ^ r : ℕ) : ℝ) := by
    have hcast : (N : ℝ) = (2 : ℝ) ^ (r + 1) := by
      change ((2 ^ (r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1)
      push_cast
      rfl
    rw [hcast, pow_succ]
    push_cast
    ring
  refine ⟨hN_even, ?_, ?_⟩
  · have hexp_eq : ((p_x : ℝ) + 11) / 3 = (r : ℝ) := by
      have hr11 : 11 ≤ 3 * r := by omega
      have hp_cast : (p_x : ℝ) = 3 * (r : ℝ) - 11 := by
        change ((3 * r - 11 : ℕ) : ℝ) = 3 * (r : ℝ) - 11
        rw [Nat.cast_sub hr11]
        push_cast
        ring
      rw [hp_cast]
      ring
    rw [hexp_eq, Real.rpow_natCast]
    have hcast : (N : ℝ) = (2 : ℝ) ^ (r + 1) := by
      change ((2 ^ (r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1)
      push_cast
      rfl
    rw [hcast]
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.lt_succ_self r)
  · rw [hdiv2, nat_ceil_logb_two_pow_eq]
    omega

/-- Existence of valid parameters `(p_x, N)` for repaired Algorithm 6: for any target
precision `p` and range-reduction exponent `k`, there exist `p_x` and even `N` satisfying
`2^((p_x + 11) / 3) < N` and `p + 2 * ⌈log₂(N / 2)⌉₊ + 2 * k + 4 ≤ p_x`. -/
theorem exists_exp_params (p k : ℕ) :
    ∃ p_x N : ℕ,
      Even N ∧
      (2 : ℝ) ^ (((p_x : ℝ) + 11) / 3) < (N : ℝ) ∧
      p + 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 2 * k + 4 ≤ p_x :=
  ⟨3 * (p + 2 * k + 15) - 11, 2 ^ (p + 2 * k + 15 + 1),
    exists_exp_params_of_r p k (p + 2 * k + 15) le_rfl⟩

/-- Positive base-interval return branch of repaired Algorithm 6 (lines 259–261). -/
theorem alg_exp_branch_base_pos {x : ℝ} {m n : ℤ} {p p_x N : ℕ}
    (hx : Represents x m n p_x)
    (hpos : 0 < (m : ℝ) / n) (hlt : (m : ℝ) / n < 1)
    (hN_even : Even N)
    (hN : (2 : ℝ) ^ (((p_x : ℝ) + 11) / 3) < (N : ℝ))
    (hguard : p + 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 3 ≤ p_x) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = ((N : ℝ) / (N - 2 * ((m : ℝ) / n))) ^ (N / 2) ∧
      Represents (Real.exp x) m' n' p := by
  obtain ⟨m', n', hrat, hrep⟩ := thm_base_exp_pos hx hpos hlt hN_even hN (by omega)
  exact ⟨m', n', hrat, hrep.mono (by omega)⟩

/-- Negative base-interval return branch of repaired Algorithm 6 (lines 262–264). -/
theorem alg_exp_branch_base_neg {x : ℝ} {m n : ℤ} {p p_x N : ℕ}
    (hx : Represents x m n p_x)
    (hgt : -1 < (m : ℝ) / n) (hneg : (m : ℝ) / n < 0)
    (hN_even : Even N)
    (hN : (2 : ℝ) ^ (((p_x : ℝ) + 11) / 3) < (N : ℝ))
    (hguard : p + 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 4 ≤ p_x) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = (((N : ℝ) / (N + 2 * ((m : ℝ) / n))) ^ (N / 2))⁻¹ ∧
      Represents (Real.exp x) m' n' p := by
  obtain ⟨m', n', hrat, hrep⟩ := thm_base_exp_neg hx hgt hneg hN_even hN (by omega)
  exact ⟨m', n', hrat, hrep.mono (by omega)⟩

/-- Positive extended-range return branch of repaired Algorithm 6 (lines 267–270). -/
theorem alg_exp_branch_extend_pos {x : ℝ} {m n : ℤ} {p p_x k N : ℕ}
    (hx : Represents x m n p_x)
    (hge : 1 ≤ |(m : ℝ) / n|) (hk : |(m : ℝ) / ((2 : ℝ) ^ k * n)| < 1)
    (hpos : 0 < (m : ℝ) / n)
    (hN : (2 : ℝ) ^ (((p_x : ℝ) + 11) / 3) < (N : ℝ))
    (hguard : p + 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 2 * k + 3 ≤ p_x) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' =
        ((N : ℝ) / (N - 2 * ((m : ℝ) / ((2 : ℝ) ^ k * n)))) ^ (N * 2 ^ (k - 1)) ∧
      Represents (Real.exp x) m' n' p := by
  obtain ⟨m', n', hrat, hrep⟩ := thm_extend_exp_pos hx hge hk hpos hN (by omega)
  exact ⟨m', n', hrat, hrep.mono (by omega)⟩

/-- Negative extended-range return branch of repaired Algorithm 6 (lines 271–274). -/
theorem alg_exp_branch_extend_neg {x : ℝ} {m n : ℤ} {p p_x k N : ℕ}
    (hx : Represents x m n p_x)
    (hge : 1 ≤ |(m : ℝ) / n|) (hk : |(m : ℝ) / ((2 : ℝ) ^ k * n)| < 1)
    (hneg : (m : ℝ) / n < 0)
    (hN : (2 : ℝ) ^ (((p_x : ℝ) + 11) / 3) < (N : ℝ))
    (hguard : p + 2 * Nat.ceil (Real.logb 2 ((N : ℝ) / 2)) + 2 * k + 4 ≤ p_x) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' =
        (((N : ℝ) / (N + 2 * ((m : ℝ) / ((2 : ℝ) ^ k * n)))) ^ (N * 2 ^ (k - 1)))⁻¹ ∧
      Represents (Real.exp x) m' n' p := by
  obtain ⟨m', n', hrat, hrep⟩ := thm_extend_exp_neg hx hge hk hneg hN (by omega)
  exact ⟨m', n', hrat, hrep.mono (by omega)⟩

/-! ### Natural Logarithm and Arctangent (Algorithms 7–8) -/

/-- Return branch `m / n > 1` of Algorithm 7 (`transcendental_func_riemann.tex:488-503`).
-/
theorem alg_log_branch_gt_one {x : ℝ} {m n : ℤ} {p p_x j : ℕ}
    (hx : Represents x m n p_x)
    (hgt : 1 < (m : ℝ) / n)
    (hj : Real.logb 2 ((1 + (n : ℝ) / m) / (1 - (n : ℝ) / m)) ≤ (j : ℝ))
    (hguard : p + j + 4 ≤ p_x) :
    let N := Nat.ceil ((2 : ℝ) ^ (p_x - 2) * ((m : ℝ) / n) ^ 2 / ((m : ℝ) / n - 1))
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = lnSumUpper ((m : ℝ) / n) N ∧
      Represents (Real.log x) m' n' p := by
  obtain ⟨m', n', hrat, hrep⟩ := thm_ln_gt_one hx hgt hj (by omega)
  exact ⟨m', n', hrat, hrep.mono (by omega)⟩

/-- Return branch `0 < m / n < 1` of Algorithm 7 (`transcendental_func_riemann.tex:491-505`). -/
theorem alg_log_branch_lt_one {x : ℝ} {m n : ℤ} {p p_x j : ℕ}
    (hx : Represents x m n p_x)
    (hpos : 0 < (m : ℝ) / n) (hlt : (m : ℝ) / n < 1)
    (hj : Real.logb 2 ((1 + (m : ℝ) / n) / (1 - (m : ℝ) / n)) ≤ (j : ℝ))
    (hguard : p + j + 5 ≤ p_x) :
    let N := Nat.ceil ((2 : ℝ) ^ (p_x - 2) * ((n : ℝ) / m) ^ 2 / ((n : ℝ) / m - 1))
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = -lnSumUpper ((n : ℝ) / m) N ∧
      Represents (Real.log x) m' n' p := by
  obtain ⟨m', n', hrat, hrep⟩ := thm_ln_lt_one hx hpos hlt hj (by omega)
  exact ⟨m', n', hrat, hrep.mono (by omega)⟩

/-- Soundness of Algorithm 8 (`transcendental_func_riemann.tex:718-730`). -/
theorem alg_arctan_correct {x : ℝ} {m n : ℤ} {p : ℕ}
    (hx : Represents x m n (p + 6)) :
    let N := 2 ^ (p + 4) * Nat.ceil (((m : ℝ) / n) ^ 2)
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = arctanSumUpper ((m : ℝ) / n) N ∧
      Represents (Real.arctan x) m' n' p := by
  have h := thm_arctan hx (by omega : 6 ≤ p + 6)
  simpa [show p + 6 - 2 = p + 4 by omega, show p + 6 - 6 = p by omega] using h

/-- Explicit rational approximation of `π = 4 * arctan(1)` at arbitrary precision `p : ℕ`,
justifying `Compute(4 arctan(1), p_x)` in Algorithms 9–10 (Algorithm 9 line 367,
Algorithm 10 line 488). -/
theorem alg_pi_approx (p : ℕ) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = 4 * arctanSumUpper 1 (2 ^ (p + 4)) ∧
      Represents Real.pi m' n' p := by
  have h1 : Represents (1 : ℝ) 1 1 (p + 6) := by
    refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
    simp
  obtain ⟨m₁, n₁, hrat, hrep⟩ := alg_arctan_correct h1
  have hN : 2 ^ (p + 4) * Nat.ceil (((1 : ℤ) / (1 : ℤ) : ℝ) ^ 2) = 2 ^ (p + 4) := by
    norm_num
  rw [hN] at hrat
  have hrel : RelApprox (4 * Real.arctan 1) (4 * ((m₁ : ℝ) / n₁)) p :=
    hrep.relApprox.mul_const_left (by norm_num : (4 : ℝ) ≠ 0)
  have hpi : 4 * Real.arctan 1 = Real.pi := by
    rw [Real.arctan_one]
    ring
  rw [hpi] at hrel
  refine ⟨4 * m₁, n₁, ?_, Represents.of_relApprox (mul_ne_zero (by norm_num) hrep.m_ne_zero)
    hrep.n_ne_zero ?_⟩
  · push_cast
    rw [mul_div_assoc, hrat]
    norm_num
  · have hdiv : ((4 * m₁ : ℤ) : ℝ) / n₁ = 4 * ((m₁ : ℝ) / n₁) := by push_cast; ring
    rwa [hdiv]

/-! ### Sine and Cosine (Algorithms 9–10, repaired) -/

private lemma two_pow_le_factorial_div_pow (N : ℕ) (hN : 2 ≤ N) :
    (2 : ℝ) ^ N ≤ ((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hstep : ((2 * (k + 1) + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) =
        (((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) / 4) *
          (((2 * k + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * k)) := by
      have hfac : (2 * (k + 1) + 1).factorial =
          (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
          show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
        ring
      have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        norm_num
        ring
      rw [hfac, hpow]
      push_cast
      have hne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      field_simp [hne]
    have hge2 : (2 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) / 4 := by
      have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast
      nlinarith
    have hpow1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
      rw [pow_succ, mul_comm]
    rw [hstep, hpow1]
    exact mul_le_mul hge2 ih (by positivity) (by positivity)

/-- Existence of an odd Taylor truncation degree `N` satisfying the sine threshold
`(5/6) * ((2N + 2)! * (2N - 1)^2 / 2^(2N)) > 2^M` for any `M : ℕ`. -/
theorem exists_sin_degree (M : ℕ) :
    ∃ N : ℕ, Odd N ∧
      (2 : ℝ) ^ M <
        (5 / 6 : ℝ) * (((2 * N + 2).factorial : ℝ) * ((2 * N - 1 : ℕ) : ℝ) ^ 2 /
          (2 : ℝ) ^ (2 * N)) := by
  let N : ℕ := 2 * M + 3
  refine ⟨N, ⟨M + 1, by omega⟩, ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hbase := two_pow_le_factorial_div_pow N hN2
  have hfac : ((2 * N + 2).factorial : ℝ) =
      ((2 * N + 2 : ℕ) : ℝ) * ((2 * N + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hge1 : (1 : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N - 1)
    nlinarith
  have hgt1 : (1 : ℝ) < (5 / 6 : ℝ) * ((2 * N + 2 : ℕ) : ℝ) := by
    have : (8 : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 2 * N + 2)
    linarith
  have hpowM : (2 : ℝ) ^ M < (2 : ℝ) ^ N :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hrew : (5 / 6 : ℝ) * (((2 * N + 2).factorial : ℝ) * ((2 * N - 1 : ℕ) : ℝ) ^ 2 /
      (2 : ℝ) ^ (2 * N)) =
      ((5 / 6 : ℝ) * ((2 * N + 2 : ℕ) : ℝ)) * ((2 * N - 1 : ℕ) : ℝ) ^ 2 *
        (((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N)) := by
    rw [hfac]
    ring
  rw [hrew]
  have hfac_pos : (0 : ℝ) < ((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N) := by positivity
  have hprod_ge : (1 : ℝ) ≤ ((5 / 6 : ℝ) * ((2 * N + 2 : ℕ) : ℝ)) * ((2 * N - 1 : ℕ) : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hgt1.le hge1
  calc (2 : ℝ) ^ M
      < (2 : ℝ) ^ N := hpowM
    _ ≤ ((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N) := hbase
    _ = 1 * (((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N)) := (one_mul _).symm
    _ ≤ ((5 / 6 : ℝ) * ((2 * N + 2 : ℕ) : ℝ)) * ((2 * N - 1 : ℕ) : ℝ) ^ 2 *
          (((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N)) :=
        mul_le_mul_of_nonneg_right hprod_ge hfac_pos.le

/-- Existence of an odd Taylor truncation degree `N` satisfying the cosine threshold
`((2N + 1)! * (2N - 2)^2 / 2^(2N)) > 2^M` for any `M : ℕ`. -/
theorem exists_cos_degree (M : ℕ) :
    ∃ N : ℕ, Odd N ∧
      (2 : ℝ) ^ M <
        (((2 * N + 1).factorial : ℝ) * ((2 * N - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N)) := by
  let N : ℕ := 2 * M + 3
  refine ⟨N, ⟨M + 1, by omega⟩, ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hbase := two_pow_le_factorial_div_pow N hN2
  have hge1 : (1 : ℝ) ≤ ((2 * N - 2 : ℕ) : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ ((2 * N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * N - 2)
    nlinarith
  have hpowM : (2 : ℝ) ^ M < (2 : ℝ) ^ N :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hrew : ((2 * N + 1).factorial : ℝ) * ((2 * N - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N) =
      ((2 * N - 2 : ℕ) : ℝ) ^ 2 * (((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N)) := by ring
  rw [hrew]
  have hfac_pos : (0 : ℝ) < ((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N) := by positivity
  calc (2 : ℝ) ^ M
      < (2 : ℝ) ^ N := hpowM
    _ ≤ ((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N) := hbase
    _ = 1 * (((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N)) := (one_mul _).symm
    _ ≤ ((2 * N - 2 : ℕ) : ℝ) ^ 2 * (((2 * N + 1).factorial : ℝ) / (2 : ℝ) ^ (2 * N)) :=
        mul_le_mul_of_nonneg_right hge1 hfac_pos.le

/-- Base-interval return branch of Algorithm 9 (lines 363–365). -/
theorem alg_sin_branch_base {x : ℝ} {m n : ℤ} {p p_x N : ℕ}
    (hx : Represents x m n p_x)
    (hlo : -1 < (m : ℝ) / n) (hhi : (m : ℝ) / n < 1)
    (hN_odd : Odd N)
    (hN : (2 : ℝ) ^ p_x <
      (5 / 6 : ℝ) * (((2 * N + 2).factorial : ℝ) * ((2 * N - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N)))
    (hguard : p + 2 * Nat.ceil (Real.logb 2 ((2 * N - 1 : ℕ) : ℝ)) + 3 ≤ p_x) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = taylorSin 0 N ((m : ℝ) / n) ∧
      Represents (Real.sin x) m' n' p := by
  obtain ⟨m', n', hrat, hrep⟩ := thm_base_sin hx hlo hhi hN_odd hN (by omega)
  exact ⟨m', n', hrat, hrep.mono (by omega)⟩

/-- Extended return branch i (`0 < w < 1`) of repaired Algorithm 9 (lines 373–377). -/
theorem alg_sin_branch_extend_1 {x : ℝ} {m n m' n' : ℤ} {p p_x s₁ N₁ : ℕ} {k : ℤ}
    (hx : Represents x m n p_x) (hpi : Represents Real.pi m' n' p_x)
    (hw0 : 0 < (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n'))
    (hw1 : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < 1)
    (hw_lt : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < (m' : ℝ) / n')
    (hs₁ : addDiffPrecision ((m : ℝ) / n) ((k : ℝ) * ((m' : ℝ) / n')) ≤ (s₁ : ℝ))
    (hN₁_odd : Odd N₁)
    (hN₁ : (2 : ℝ) ^ (p_x - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hguard : p + s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3) ≤ p_x) :
    let w := (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')
    ∃ m₁ n₁ : ℤ,
      (m₁ : ℝ) / n₁ = (-1 : ℝ) ^ k * taylorSin 0 N₁ w ∧
      Represents (Real.sin x) m₁ n₁ p := by
  obtain ⟨m₁, n₁, hrat, hrep⟩ :=
    thm_extend_sin_1 hx hpi hw0 hw1 hw_lt hs₁ hN₁_odd hN₁ (by omega)
  exact ⟨m₁, n₁, hrat, hrep.mono (by omega)⟩

/-- Extended return branch ii (`1 ≤ w < 2`) of repaired Algorithm 9 (lines 381–385). -/
theorem alg_sin_branch_extend_2 {x : ℝ} {m n m' n' : ℤ} {p p_x s₁ N₁ N₂ : ℕ} {k : ℤ}
    (hx : Represents x m n p_x) (hpi : Represents Real.pi m' n' p_x)
    (hw1 : 1 ≤ (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n'))
    (hw2 : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < 2)
    (hw_lt : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < (m' : ℝ) / n')
    (hs₁ : addDiffPrecision ((m : ℝ) / n) ((k : ℝ) * ((m' : ℝ) / n')) ≤ (s₁ : ℝ))
    (hN₁_odd : Odd N₁) (hN₂_odd : Odd N₂)
    (hN₁ : (2 : ℝ) ^ (p_x - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hN₂ : (2 : ℝ) ^ (p_x - s₁) <
      (((2 * N₂ + 1).factorial : ℝ) * ((2 * N₂ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₂)))
    (hguard : p + s₁ + max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3) + 2 ≤ p_x) :
    let w := (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')
    ∃ m₂ n₂ : ℤ,
      (m₂ : ℝ) / n₂ = 2 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2) ∧
      Represents (Real.sin x) m₂ n₂ p := by
  obtain ⟨m₂, n₂, hrat, hrep⟩ :=
    thm_extend_sin_2 hx hpi hw1 hw2 hw_lt hs₁ hN₁_odd hN₂_odd hN₁ hN₂ (by omega)
  exact ⟨m₂, n₂, hrat, hrep.mono (by omega)⟩

/-- Extended return branch iii (`2 ≤ w < m'/n'`) of repaired Algorithm 9 (lines 389–407). -/
theorem alg_sin_branch_extend_3 {x : ℝ} {m n m' n' : ℤ} {p p_x s₁ s₂ N₁ N₂ N₃ N₄ : ℕ} {k : ℤ}
    (hx : Represents x m n p_x) (hpi : Represents Real.pi m' n' p_x)
    (hw2 : 2 ≤ (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n'))
    (hw_lt : (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n') < (m' : ℝ) / n')
    (hs₁ : addDiffPrecision ((m : ℝ) / n) ((k : ℝ) * ((m' : ℝ) / n')) ≤ (s₁ : ℝ))
    (hs₂ : addDiffPrecision ((m' : ℝ) / (4 * n'))
      (((m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')) / 4) ≤ (s₂ : ℝ))
    (hN₁_odd : Odd N₁) (hN₂_odd : Odd N₂) (hN₃_odd : Odd N₃) (hN₄_odd : Odd N₄)
    (hN₁ : (2 : ℝ) ^ (p_x - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hN₂ : (2 : ℝ) ^ (p_x - s₁) <
      (((2 * N₂ + 1).factorial : ℝ) * ((2 * N₂ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₂)))
    (hN₃ : (2 : ℝ) ^ (p_x - s₁ - s₂) <
      (5 / 6 : ℝ) * (((2 * N₃ + 2).factorial : ℝ) * ((2 * N₃ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₃)))
    (hN₄ : (2 : ℝ) ^ (p_x - s₁ - s₂) <
      (((2 * N₄ + 1).factorial : ℝ) * ((2 * N₄ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₄)))
    (hguard : p + s₁ + s₂ +
        max (max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
          (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3))
          (max (2 * Nat.ceil (Real.logb 2 ((2 * N₃ - 1 : ℕ) : ℝ)) + 3)
          (2 * Nat.ceil (Real.logb 2 ((2 * N₄ - 2 : ℕ) : ℝ)) + 3)) + 6 ≤ p_x) :
    let w := (m : ℝ) / n + (k : ℝ) * ((m' : ℝ) / n')
    ∃ m₃ n₃ : ℤ,
      (m₃ : ℝ) / n₃ =
        8 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
          taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
          taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4) ∧
      Represents (Real.sin x) m₃ n₃ p := by
  obtain ⟨m₃, n₃, hrat, hrep⟩ :=
    thm_extend_sin_3 hx hpi hw2 hw_lt hs₁ hs₂ hN₁_odd hN₂_odd hN₃_odd hN₄_odd
      hN₁ hN₂ hN₃ hN₄ (by omega)
  exact ⟨m₃, n₃, hrat, hrep.mono (by omega)⟩

/-- Base-interval return branch of repaired Algorithm 10 (lines 484–486). -/
theorem alg_cos_branch_base {x : ℝ} {m n : ℤ} {p p_x N : ℕ}
    (hx : Represents x m n p_x)
    (hlo : -1 < (m : ℝ) / n) (hhi : (m : ℝ) / n < 1)
    (hN_odd : Odd N)
    (hN : (2 : ℝ) ^ p_x <
      (((2 * N + 1).factorial : ℝ) * ((2 * N - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N)))
    (hguard : p + 2 * Nat.ceil (Real.logb 2 ((2 * N - 2 : ℕ) : ℝ)) + 3 ≤ p_x) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = taylorCos 0 N ((m : ℝ) / n) ∧
      Represents (Real.cos x) m' n' p := by
  obtain ⟨m', n', hrat, hrep⟩ := thm_base_cos hx hlo hhi hN_odd hN (by omega)
  exact ⟨m', n', hrat, hrep.mono (by omega)⟩

/-- Extended return branch i (`0 < w < 1`) of repaired Algorithm 10 (lines 494–498). -/
theorem alg_cos_branch_extend_1 {x : ℝ} {m n m' n' : ℤ} {p p_x s₁ N₁ : ℕ} {k : ℤ}
    (hx : Represents x m n p_x) (hpi : Represents Real.pi m' n' p_x)
    (hw0 : 0 < (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')))
    (hw1 : (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')) < 1)
    (hs₁ : addDiffPrecision ((m : ℝ) / n)
      (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) ≤ (s₁ : ℝ))
    (hN₁_odd : Odd N₁)
    (hN₁ : (2 : ℝ) ^ (p_x - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hguard : p + s₁ + (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3) ≤ p_x) :
    let w := (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))
    ∃ m₁ n₁ : ℤ,
      (m₁ : ℝ) / n₁ = (-1 : ℝ) ^ k * taylorSin 0 N₁ w ∧
      Represents (Real.cos x) m₁ n₁ p := by
  obtain ⟨m₁, n₁, hrat, hrep⟩ :=
    thm_extend_cos_1 hx hpi hw0 hw1 hs₁ hN₁_odd hN₁ (by omega)
  exact ⟨m₁, n₁, hrat, hrep.mono (by omega)⟩

/-- Extended return branch ii (`1 ≤ w < 2`) of repaired Algorithm 10 (lines 502–506). -/
theorem alg_cos_branch_extend_2 {x : ℝ} {m n m' n' : ℤ} {p p_x s₁ N₁ N₂ : ℕ} {k : ℤ}
    (hx : Represents x m n p_x) (hpi : Represents Real.pi m' n' p_x)
    (hw1 : 1 ≤ (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')))
    (hw2 : (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')) < 2)
    (hs₁ : addDiffPrecision ((m : ℝ) / n)
      (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) ≤ (s₁ : ℝ))
    (hN₁_odd : Odd N₁) (hN₂_odd : Odd N₂)
    (hN₁ : (2 : ℝ) ^ (p_x - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hN₂ : (2 : ℝ) ^ (p_x - s₁) <
      (((2 * N₂ + 1).factorial : ℝ) * ((2 * N₂ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₂)))
    (hguard : p + s₁ + max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
        (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3) + 2 ≤ p_x) :
    let w := (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))
    ∃ m₂ n₂ : ℤ,
      (m₂ : ℝ) / n₂ = 2 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 2) * taylorCos 0 N₂ (w / 2) ∧
      Represents (Real.cos x) m₂ n₂ p := by
  obtain ⟨m₂, n₂, hrat, hrep⟩ :=
    thm_extend_cos_2 hx hpi hw1 hw2 hs₁ hN₁_odd hN₂_odd hN₁ hN₂ (by omega)
  exact ⟨m₂, n₂, hrat, hrep.mono (by omega)⟩

/-- Extended return branch iii (`2 ≤ w < m'/n'`) of repaired Algorithm 10 (lines 510–529). -/
theorem alg_cos_branch_extend_3 {x : ℝ} {m n m' n' : ℤ} {p p_x s₁ s₂ N₁ N₂ N₃ N₄ : ℕ} {k : ℤ}
    (hx : Represents x m n p_x) (hpi : Represents Real.pi m' n' p_x)
    (hw2 : 2 ≤ (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')))
    (hw_lt : (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n')) < (m' : ℝ) / n')
    (hs₁ : addDiffPrecision ((m : ℝ) / n)
      (((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) ≤ (s₁ : ℝ))
    (hs₂ : addDiffPrecision ((m' : ℝ) / (4 * n'))
      (((m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))) / 4) ≤ (s₂ : ℝ))
    (hN₁_odd : Odd N₁) (hN₂_odd : Odd N₂) (hN₃_odd : Odd N₃) (hN₄_odd : Odd N₄)
    (hN₁ : (2 : ℝ) ^ (p_x - s₁) <
      (5 / 6 : ℝ) * (((2 * N₁ + 2).factorial : ℝ) * ((2 * N₁ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₁)))
    (hN₂ : (2 : ℝ) ^ (p_x - s₁) <
      (((2 * N₂ + 1).factorial : ℝ) * ((2 * N₂ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₂)))
    (hN₃ : (2 : ℝ) ^ (p_x - s₁ - s₂) <
      (5 / 6 : ℝ) * (((2 * N₃ + 2).factorial : ℝ) * ((2 * N₃ - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N₃)))
    (hN₄ : (2 : ℝ) ^ (p_x - s₁ - s₂) <
      (((2 * N₄ + 1).factorial : ℝ) * ((2 * N₄ - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N₄)))
    (hguard : p + s₁ + s₂ +
        max (max (2 * Nat.ceil (Real.logb 2 ((2 * N₁ - 1 : ℕ) : ℝ)) + 3)
          (2 * Nat.ceil (Real.logb 2 ((2 * N₂ - 2 : ℕ) : ℝ)) + 3))
          (max (2 * Nat.ceil (Real.logb 2 ((2 * N₃ - 1 : ℕ) : ℝ)) + 3)
          (2 * Nat.ceil (Real.logb 2 ((2 * N₄ - 2 : ℕ) : ℝ)) + 3)) + 6 ≤ p_x) :
    let w := (m : ℝ) / n + ((2 * k + 1 : ℤ) : ℝ) * ((m' : ℝ) / (2 * n'))
    ∃ m₃ n₃ : ℤ,
      (m₃ : ℝ) / n₃ =
        8 * (-1 : ℝ) ^ k * taylorSin 0 N₁ (w / 4) * taylorCos 0 N₂ (w / 4) *
          taylorSin 0 N₃ ((m' : ℝ) / (4 * n') - w / 4) *
          taylorCos 0 N₄ ((m' : ℝ) / (4 * n') - w / 4) ∧
      Represents (Real.cos x) m₃ n₃ p := by
  obtain ⟨m₃, n₃, hrat, hrep⟩ :=
    thm_extend_cos_3 hx hpi hw2 hw_lt hs₁ hs₂ hN₁_odd hN₂_odd hN₃_odd hN₄_odd
      hN₁ hN₂ hN₃ hN₄ (by omega)
  exact ⟨m₃, n₃, hrat, hrep.mono (by omega)⟩

/-! ### Joint-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness for `thm_sqrt` / `alg_square_root_correct` at `x = 2`, precision `p = 4`.
-/
theorem nonvacuous_sqrt :
    ∃ m' n' : ℤ, Represents (Real.sqrt 2) m' n' 4 := by
  obtain ⟨p_x, hpx⟩ := exists_sqrt_input_precision 4
  have h2 : Represents (2 : ℝ) 2 1 p_x := by
    refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
    simp
  obtain ⟨m', n', _, hrep⟩ := alg_square_root_correct hpx h2 (by norm_num)
  exact ⟨m', n', hrep⟩

/-- Non-vacuity witness for `thm_base_exp_pos` and `thm_extend_exp_pos` at `x = 1/2` and `x = 2`.
-/
theorem nonvacuous_exp :
    (∃ m' n' : ℤ, Represents (Real.exp (1 / 2)) m' n' 4) ∧
    (∃ m' n' : ℤ, Represents (Real.exp 2) m' n' 4) := by
  constructor
  · obtain ⟨p_x, N, hN_even, hN, hguard⟩ := exists_exp_params 4 0
    have hx : Represents (1 / 2 : ℝ) 1 2 p_x := by
      refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
      simp
    obtain ⟨m', n', _, hrep⟩ :=
      alg_exp_branch_base_pos (p := 4) hx (by norm_num) (by norm_num) hN_even hN (by omega)
    exact ⟨m', n', hrep⟩
  · obtain ⟨p_x, N, _, hN, hguard⟩ := exists_exp_params 4 2
    have hx : Represents (2 : ℝ) 2 1 p_x := by
      refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
      simp
    obtain ⟨m', n', _, hrep⟩ :=
      alg_exp_branch_extend_pos (p := 4) (k := 2) hx (by norm_num) (by norm_num) (by norm_num)
        hN (by omega)
    exact ⟨m', n', hrep⟩

/-- Non-vacuity witness for `thm_ln_gt_one` and `thm_arctan` at `x = 2` and `x = 1`. -/
theorem nonvacuous_ln_arctan :
    (∃ m' n' : ℤ, Represents (Real.log 2) m' n' 4) ∧
    (∃ m' n' : ℤ, Represents (Real.arctan 1) m' n' 4) := by
  constructor
  · have hx : Represents (2 : ℝ) 2 1 10 := by
      refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
      simp
    have hj : Real.logb 2 ((1 + (1 : ℝ) / 2) / (1 - (1 : ℝ) / 2)) ≤ (2 : ℕ) := by
      have h3 : (1 + (1 : ℝ) / 2) / (1 - (1 : ℝ) / 2) = 3 := by norm_num
      rw [h3]
      calc Real.logb 2 (3 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        _ = (2 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    obtain ⟨m', n', _, hrep⟩ := alg_log_branch_gt_one (p := 4) (j := 2) hx (by norm_num)
      (by simpa using hj) (by omega)
    exact ⟨m', n', hrep⟩
  · have hx : Represents (1 : ℝ) 1 1 10 := by
      refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
      simp
    obtain ⟨m', n', _, hrep⟩ := alg_arctan_correct (p := 4) hx
    exact ⟨m', n', hrep⟩

/-- Non-vacuity witness for `thm_base_sin` and `thm_base_cos` at `x = 1/2`. -/
theorem nonvacuous_base_sin_cos :
    (∃ m' n' : ℤ, Represents (Real.sin (1 / 2)) m' n' 1) ∧
    (∃ m' n' : ℤ, Represents (Real.cos (1 / 2)) m' n' 1) := by
  have hx : Represents (1 / 2 : ℝ) 1 2 12 := by
    refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
    simp
  have hceil9 : Nat.ceil (Real.logb 2 ((2 * 5 - 1 : ℕ) : ℝ)) ≤ 4 := by
    apply Nat.ceil_le.mpr
    calc Real.logb 2 ((2 * 5 - 1 : ℕ) : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = (4 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hceil8 : Nat.ceil (Real.logb 2 ((2 * 5 - 2 : ℕ) : ℝ)) ≤ 3 := by
    apply Nat.ceil_le.mpr
    calc Real.logb 2 ((2 * 5 - 2 : ℕ) : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = (3 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  constructor
  · obtain ⟨m', n', _, hrep⟩ := alg_sin_branch_base (p := 1) (N := 5) hx (by norm_num)
      (by norm_num) ⟨2, rfl⟩ (by norm_num [Nat.factorial]) (by omega)
    exact ⟨m', n', hrep⟩
  · obtain ⟨m', n', _, hrep⟩ := alg_cos_branch_base (p := 1) (N := 5) hx (by norm_num)
      (by norm_num) ⟨2, rfl⟩ (by norm_num [Nat.factorial]) (by omega)
    exact ⟨m', n', hrep⟩

/-- Non-vacuity witness for `thm_extend_sin_1` and `thm_extend_cos_1` at `x = 3.5` and `x = 2`. -/
theorem nonvacuous_extend_sin_cos :
    (∃ m' n' : ℤ, Represents (Real.sin (7 / 2)) m' n' 1) ∧
    (∃ m' n' : ℤ, Represents (Real.cos 2) m' n' 1) := by
  have hpi : Represents Real.pi 3141593 1000000 18 := by
    refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
    have hlo : 3.141592 < Real.pi := Real.pi_gt_d6
    have hhi : Real.pi < 3.141593 := Real.pi_lt_d6
    rw [abs_of_neg (by linarith), abs_of_pos (by norm_num)]
    linarith
  have hceil9 : Nat.ceil (Real.logb 2 ((2 * 5 - 1 : ℕ) : ℝ)) ≤ 4 := by
    apply Nat.ceil_le.mpr
    calc Real.logb 2 ((2 * 5 - 1 : ℕ) : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = (4 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  constructor
  · have hx : Represents (7 / 2 : ℝ) 7 2 18 := by
      refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
      simp
    have hs₁ : addDiffPrecision ((7 : ℝ) / 2) ((-1 : ℤ) * ((3141593 : ℝ) / 1000000)) ≤
        (5 : ℕ) := by
      rw [addDiffPrecision_eq_logb_add_div_sub (by norm_num) (by norm_num)]
      have harg : (|(7 : ℝ) / 2| + |(-1 : ℤ) * ((3141593 : ℝ) / 1000000)|) /
          |(|(7 : ℝ) / 2| - |(-1 : ℤ) * ((3141593 : ℝ) / 1000000)|)| ≤ (2 : ℝ) ^ (5 : ℕ) := by
        norm_num
      calc Real.logb 2 ((|(7 : ℝ) / 2| + |(-1 : ℤ) * ((3141593 : ℝ) / 1000000)|) /
            |(|(7 : ℝ) / 2| - |(-1 : ℤ) * ((3141593 : ℝ) / 1000000)|)|)
          ≤ Real.logb 2 ((2 : ℝ) ^ (5 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) harg
        _ = (5 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    obtain ⟨m', n', _, hrep⟩ := alg_sin_branch_extend_1 (p := 1) (s₁ := 5) (N₁ := 5) (k := -1)
      hx hpi (by norm_num) (by norm_num) (by norm_num) (by simpa using hs₁) ⟨2, rfl⟩
      (by norm_num [Nat.factorial]) (by omega)
    exact ⟨m', n', hrep⟩
  · have hx : Represents (2 : ℝ) 2 1 18 := by
      refine represents_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
      simp
    have hs₁ : addDiffPrecision ((2 : ℝ) / 1)
        (((2 * (-1 : ℤ) + 1 : ℤ) : ℝ) * ((3141593 : ℝ) / (2 * 1000000))) ≤ (5 : ℕ) := by
      rw [addDiffPrecision_eq_logb_add_div_sub (by norm_num) (by norm_num)]
      have harg : (|(2 : ℝ) / 1| +
            |((2 * (-1 : ℤ) + 1 : ℤ) : ℝ) * ((3141593 : ℝ) / (2 * 1000000))|) /
          |(|(2 : ℝ) / 1| -
            |((2 * (-1 : ℤ) + 1 : ℤ) : ℝ) * ((3141593 : ℝ) / (2 * 1000000))|)| ≤
          (2 : ℝ) ^ (5 : ℕ) := by
        norm_num
      calc Real.logb 2 _
          ≤ Real.logb 2 ((2 : ℝ) ^ (5 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) harg
        _ = (5 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    obtain ⟨m', n', _, hrep⟩ := alg_cos_branch_extend_1 (p := 1) (s₁ := 5) (N₁ := 5) (k := -1)
      hx hpi (by norm_num) (by norm_num) (by simpa using hs₁) ⟨2, rfl⟩
      (by norm_num [Nat.factorial]) (by omega)
    exact ⟨m', n', hrep⟩

end Papers.arxiv_1509_06265
