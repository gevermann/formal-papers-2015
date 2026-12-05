module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerico B. Bacani, Julius Fergy T. Rabago,
   "On Generalized Fibonacci Numbers", arXiv:1503.05305 (v1), https://arxiv.org/abs/1503.05305v1,
   DOI: https://doi.org/10.12988/ams.2015.5163. Original paper copyright (c) 2015 Jerico B. Bacani
   and Julius Fergy T. Rabago, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Horadam

/-!
# Periodic Fibonacci, Tribonacci, and `k`-Nary Fibonacci-Like Sequences

This module formalizes the subsection *`$k$-Periodic Fibonacci Sequences`* of Jerico B. Bacani and
Julius Fergy T. Rabago, *On Generalized Fibonacci Numbers* (`arXiv:1503.05305v1`, lines 369--536),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1503_05305.periodicFib2`, `Papers.arxiv_1503_05305.periodicFibLike2`,
  `Papers.arxiv_1503_05305.IsPeriodicFibLike2`: `2`-periodic Fibonacci and Fibonacci-like
  sequences over semirings, ring-homomorphism functoriality, and symbolic evaluations at `n = 2..7`.
* `Papers.arxiv_1503_05305.periodicFibLike2_eq_add_mul_periodicFib2`,
  `Papers.arxiv_1503_05305.periodicFib2_odd_swap`,
  `Papers.arxiv_1503_05305.periodicFib2_swap_pred_eq_pow_div_mul`,
  `Papers.arxiv_1503_05305.periodicFibLike2_eq_add_pow_div_mul`: basis representation, odd-index
  parameter symmetry, and parity-scaling identities over fields.
* `Papers.arxiv_1503_05305.periodicFibConst`,
  `Papers.arxiv_1503_05305.tendsto_periodicFib2_self_succ_div`,
  `Papers.arxiv_1503_05305.tendsto_periodicFibLike2_self_succ_div`,
  `Papers.arxiv_1503_05305.tendsto_periodicFib2_even_div_odd`,
  `Papers.arxiv_1503_05305.tendsto_periodicFib2_odd_div_even`,
  `Papers.arxiv_1503_05305.tendsto_periodicFib2_add_two_div`,
  `Papers.arxiv_1503_05305.not_exists_tendsto_periodicFib2_succ_div`,
  `Papers.arxiv_1503_05305.tendsto_periodicFibLike2_even_div_odd`,
  `Papers.arxiv_1503_05305.tendsto_periodicFibLike2_odd_div_even`,
  `Papers.arxiv_1503_05305.tendsto_periodicFibLike2_add_two_div`,
  `Papers.arxiv_1503_05305.periodicFibLike2Floor`: Horadam decimation, asymptotic ratio limits,
  non-convergence for `a ≠ b`, counterexamples for swapped limits, and floor extension.
* `Papers.arxiv_1503_05305.periodicTrib3`, `Papers.arxiv_1503_05305.periodicTribLike3`,
  `Papers.arxiv_1503_05305.shiftParams`, `Papers.arxiv_1503_05305.periodicKFib`,
  `Papers.arxiv_1503_05305.periodicKFibLike`,
  `Papers.arxiv_1503_05305.periodicKFibLike_eq_sum_periodicKFib`,
  `Papers.arxiv_1503_05305.periodicTribLike3_eq_add_mul_periodicTrib3`: `3`-periodic ternary
  Tribonacci and general `k`-periodic `k`-nary Fibonacci recurrences and their basis expansions.

## Source correspondence

* `arXiv:1503.05305v1`, Subsection *`$k$-Periodic Fibonacci Sequences`* (lines 369--536):
  Eqs. (15)--(16), table lines 390--403 (`periodicFib2`, `periodicFibLike2`, `IsPeriodicFibLike2`,
  `periodicFib2_two`..`periodicFibLike2_seven`); Theorem 2.12 (Eq. (17))
  (`periodicFibLike2_eq_add_mul_periodicFib2`, `IsPeriodicFibLike2.eq_add_mul_periodicFib2`);
  Eq. (18), lines 435--437, 455 (`periodicFib2_odd_swap`, `periodicFib2_swap_pred_eq_pow_div_mul`,
  `periodicFibLike2_eq_add_pow_div_mul`); Eq. (19), lines 438--474, 491 (`periodicFibConst`,
  `tendsto_periodicFib2_*`, `tendsto_periodicFibLike2_*`,
  `not_exists_tendsto_periodicFib2_succ_div`); Eq. (20), lines 476--490 (`periodicFibLike2Floor`,
  `tendsto_periodicFibLike2_*_floor_*`); Eq. (21), line 516 (`periodicTrib3`, `periodicTribLike3`,
  `periodicTribLike3_eq_add_mul_periodicTrib3`); Remark 2.13 (Eqs. (22)--(23)) (`shiftParams`,
  `periodicKFib`, `periodicKFibLike`, `periodicKFibLike_eq_sum_periodicKFib`,
  `IsPeriodicKFibLike.eq_sum_periodicKFib`).

## Formalization notes

In `arXiv:1503.05305v1` (lines 466--474 and 487--488), when dividing numerator and denominator of
`G_{2n}^{(a,b)} / G_{2n-1}^{(a,b)}` by `F_{2n-1}^{(a,b)} = F_{2n-1}^{(b,a)}`, the displayed
calculation replaces `F_{2n}^{(a,b)}` with `F_{2n}^{(b,a)}` and `F_{2n-2}^{(b,a)}` with
`F_{2n-2}^{(a,b)}`. Because even-indexed terms satisfy `a * F_{2n}^{(b,a)} = b * F_{2n}^{(a,b)}`
rather than `F_{2n}^{(b,a)} = F_{2n}^{(a,b)}` whenever `a ≠ b`, the denominators `a` and `b` in the
resulting parity limits are interchanged: for `0 < a`, `0 < b`, `0 ≤ A`, `0 ≤ B`, and
`A ≠ 0 ∨ B ≠ 0`, `G_{2n}^{(a,b)} / G_{2n-1}^{(a,b)}` converges to `α / b` (not `α / a`), while
`G_{2n+1}^{(a,b)} / G_{2n}^{(a,b)}` converges to `α / a` (not `α / b`), matching `(A, B) = (0, 1)`
on line 452. Both the disproof of the swapped values on `(A, B, a, b) = (2, 3, 1 / 5, 3 / 10)` and
the repaired general limits are proved below.
-/

@[expose] public section

namespace Papers.arxiv_1503_05305

/-! ### Edson--Yayenie `2`-periodic Fibonacci and Fibonacci-like sequences -/

section Semiring2

variable {R : Type*} [Semiring R]

/-- The Edson--Yayenie `2`-periodic Fibonacci sequence `F_n^{(a,b)}` over a semiring `R`. -/
def periodicFib2 (a b : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => (if Even (n + 2) then a else b) * periodicFib2 a b (n + 1) + periodicFib2 a b n

/-- Recursive unfolding equation for `periodicFib2`. -/
theorem periodicFib2_def (a b : R) (n : ℕ) :
    periodicFib2 a b n = match n with
      | 0 => 0 | 1 => 1
      | n + 2 => (if Even (n + 2) then a else b) * periodicFib2 a b (n + 1) + periodicFib2 a b n :=
  by cases n with | zero => rfl | succ n => cases n <;> rfl

/-- Initial value `F_0^{(a,b)} = 0` of `periodicFib2`. -/
@[simp, grind =] theorem periodicFib2_zero (a b : R) : periodicFib2 a b 0 = 0 := rfl
/-- Initial value `F_1^{(a,b)} = 1` of `periodicFib2`. -/
@[simp, grind =] theorem periodicFib2_one (a b : R) : periodicFib2 a b 1 = 1 := rfl
/-- Two-step recurrence step for `periodicFib2` at index `n + 2`. -/
@[simp, grind =] theorem periodicFib2_add_two (a b : R) (n : ℕ) :
    periodicFib2 a b (n + 2) =
      (if Even (n + 2) then a else b) * periodicFib2 a b (n + 1) + periodicFib2 a b n := rfl

/-- The `2`-periodic Fibonacci-like sequence `G_n^{(a,b)}` starting from `A, B`. -/
def periodicFibLike2 (A B a b : R) : ℕ → R
  | 0 => A | 1 => B
  | n + 2 =>
    (if Even (n + 2) then a else b) * periodicFibLike2 A B a b (n + 1) + periodicFibLike2 A B a b n

/-- Recursive unfolding equation for `periodicFibLike2`. -/
theorem periodicFibLike2_def (A B a b : R) (n : ℕ) :
    periodicFibLike2 A B a b n = match n with
      | 0 => A | 1 => B
      | n + 2 =>
        (if Even (n + 2) then a else b) * periodicFibLike2 A B a b (n + 1) +
          periodicFibLike2 A B a b n :=
  by cases n with | zero => rfl | succ n => cases n <;> rfl

/-- Initial value `G_0^{(a,b)} = A` of `periodicFibLike2`. -/
@[simp, grind =] theorem periodicFibLike2_zero (A B a b : R) : periodicFibLike2 A B a b 0 = A := rfl
/-- Initial value `G_1^{(a,b)} = B` of `periodicFibLike2`. -/
@[simp, grind =] theorem periodicFibLike2_one (A B a b : R) : periodicFibLike2 A B a b 1 = B := rfl
/-- Two-step recurrence step for `periodicFibLike2` at index `n + 2`. -/
@[simp, grind =] theorem periodicFibLike2_add_two (A B a b : R) (n : ℕ) :
    periodicFibLike2 A B a b (n + 2) =
      (if Even (n + 2) then a else b) * periodicFibLike2 A B a b (n + 1) +
        periodicFibLike2 A B a b n := rfl

/-- With standard initial conditions `(0, 1)`, `periodicFibLike2` reduces to `periodicFib2`. -/
@[simp, grind =] theorem periodicFibLike2_zero_one_eq_periodicFib2 (a b : R) (n : ℕ) :
    periodicFibLike2 0 1 a b n = periodicFib2 a b n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl | one => rfl
  | more m ih0 ih1 => simp only [periodicFibLike2_add_two, periodicFib2_add_two, ih0, ih1]

/-- Recurrence equation for `periodicFibLike2` at an even index `n ≥ 2`. -/
theorem periodicFibLike2_even (A B a b : R) {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    periodicFibLike2 A B a b n =
      a * periodicFibLike2 A B a b (n - 1) + periodicFibLike2 A B a b (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; simp [he]

/-- Recurrence equation for `periodicFibLike2` at an odd index `n ≥ 2`. -/
theorem periodicFibLike2_odd (A B a b : R) {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) :
    periodicFibLike2 A B a b n =
      b * periodicFibLike2 A B a b (n - 1) + periodicFibLike2 A B a b (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; simp [Nat.not_even_iff_odd.mpr ho]

/-- Recurrence equation for `periodicFib2` at an even index `n ≥ 2`. -/
theorem periodicFib2_even (a b : R) {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    periodicFib2 a b n = a * periodicFib2 a b (n - 1) + periodicFib2 a b (n - 2) := by
  simpa using periodicFibLike2_even 0 1 a b hn he

/-- Recurrence equation for `periodicFib2` at an odd index `n ≥ 2`. -/
theorem periodicFib2_odd (a b : R) {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) :
    periodicFib2 a b n = b * periodicFib2 a b (n - 1) + periodicFib2 a b (n - 2) := by
  simpa using periodicFibLike2_odd 0 1 a b hn ho

/-- Predicate characterizing sequences satisfying the `2`-periodic recurrence for `n ≥ 2`. -/
def IsPeriodicFibLike2 (a b : R) (G : ℕ → R) : Prop :=
  ∀ n, 2 ≤ n → G n = (if Even n then a else b) * G (n - 1) + G (n - 2)
/-- Definitional unfolding of `IsPeriodicFibLike2`. -/
theorem IsPeriodicFibLike2_def (a b : R) (G : ℕ → R) :
    IsPeriodicFibLike2 a b G =
      ∀ n, 2 ≤ n → G n = (if Even n then a else b) * G (n - 1) + G (n - 2) := rfl
/-- Logical equivalence characterization of `IsPeriodicFibLike2`. -/
@[simp, grind =] theorem isPeriodicFibLike2_iff (a b : R) (G : ℕ → R) :
    IsPeriodicFibLike2 a b G ↔
      ∀ n, 2 ≤ n → G n = (if Even n then a else b) * G (n - 1) + G (n - 2) := Iff.rfl
/-- `periodicFibLike2 A B a b` satisfies `IsPeriodicFibLike2 a b`. -/
theorem isPeriodicFibLike2_periodicFibLike2 (A B a b : R) :
    IsPeriodicFibLike2 a b (periodicFibLike2 A B a b) := by
  intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; rfl
/-- `periodicFib2 a b` satisfies `IsPeriodicFibLike2 a b`. -/
theorem isPeriodicFibLike2_periodicFib2 (a b : R) :
    IsPeriodicFibLike2 a b (periodicFib2 a b) := by
  intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; rfl

/-- Every sequence satisfying `IsPeriodicFibLike2 a b` agrees with
`periodicFibLike2 (G 0) (G 1)`. -/
theorem IsPeriodicFibLike2.eq_periodicFibLike2 {a b : R} {G : ℕ → R}
    (hG : IsPeriodicFibLike2 a b G) (n : ℕ) : G n = periodicFibLike2 (G 0) (G 1) a b n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl | one => rfl
  | more m ih0 ih1 => rw [hG (m + 2) (by omega), periodicFibLike2_add_two, ← ih0, ← ih1]; rfl

/-- Semiring homomorphisms preserve `periodicFibLike2`. -/
theorem map_periodicFibLike2 {S : Type*} [Semiring S] (f : R →+* S) (A B a b : R) (n : ℕ) :
    f (periodicFibLike2 A B a b n) = periodicFibLike2 (f A) (f B) (f a) (f b) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    simp only [periodicFibLike2_add_two, map_add, map_mul, ih0, ih1]; split_ifs <;> rfl

/-- Semiring homomorphisms preserve `periodicFib2`. -/
theorem map_periodicFib2 {S : Type*} [Semiring S] (f : R →+* S) (a b : R) (n : ℕ) :
    f (periodicFib2 a b n) = periodicFib2 (f a) (f b) n := by
  simpa using map_periodicFibLike2 f 0 1 a b n

end Semiring2

section CommSemiring2

variable {R : Type*} [CommSemiring R]

/-- Symbolic evaluation `F_2^{(a,b)} = a`. -/
theorem periodicFib2_two (a b : R) : periodicFib2 a b 2 = a := by
  rw [periodicFib2_even a b (by omega) ⟨1, rfl⟩]; simp
/-- Symbolic evaluation `F_3^{(a,b)} = a * b + 1`. -/
theorem periodicFib2_three (a b : R) : periodicFib2 a b 3 = a * b + 1 := by
  rw [periodicFib2_odd a b (n := 3) (by omega) ⟨1, rfl⟩, show 3 - 1 = 2 from rfl, periodicFib2_two]
  simp [mul_comm]
/-- Symbolic evaluation `F_4^{(a,b)} = a ^ 2 * b + 2 * a`. -/
theorem periodicFib2_four (a b : R) : periodicFib2 a b 4 = a ^ 2 * b + 2 * a := by
  rw [periodicFib2_even a b (n := 4) (by omega) ⟨2, rfl⟩, show 4 - 1 = 3 from rfl,
    show 4 - 2 = 2 from rfl, periodicFib2_three, periodicFib2_two]; ring
/-- Symbolic evaluation `F_5^{(a,b)} = a ^ 2 * b ^ 2 + 3 * a * b + 1`. -/
theorem periodicFib2_five (a b : R) : periodicFib2 a b 5 = a ^ 2 * b ^ 2 + 3 * a * b + 1 := by
  rw [periodicFib2_odd a b (n := 5) (by omega) ⟨2, rfl⟩, show 5 - 1 = 4 from rfl,
    show 5 - 2 = 3 from rfl, periodicFib2_four, periodicFib2_three]; ring
/-- Symbolic evaluation `F_6^{(a,b)} = a ^ 3 * b ^ 2 + 4 * a ^ 2 * b + 3 * a`. -/
theorem periodicFib2_six (a b : R) :
    periodicFib2 a b 6 = a ^ 3 * b ^ 2 + 4 * a ^ 2 * b + 3 * a := by
  rw [periodicFib2_even a b (n := 6) (by omega) ⟨3, rfl⟩, show 6 - 1 = 5 from rfl,
    show 6 - 2 = 4 from rfl, periodicFib2_five, periodicFib2_four]; ring
/-- Symbolic evaluation `F_7^{(a,b)} = a ^ 3 * b ^ 3 + 5 * a ^ 2 * b ^ 2 + 6 * a * b + 1`. -/
theorem periodicFib2_seven (a b : R) :
    periodicFib2 a b 7 = a ^ 3 * b ^ 3 + 5 * a ^ 2 * b ^ 2 + 6 * a * b + 1 := by
  rw [periodicFib2_odd a b (n := 7) (by omega) ⟨3, rfl⟩, show 7 - 1 = 6 from rfl,
    show 7 - 2 = 5 from rfl, periodicFib2_six, periodicFib2_five]; ring

/-- Shifted basis formula for `periodicFibLike2 A B a b (m + 1)`. -/
theorem periodicFibLike2_succ_eq (A B a b : R) (m : ℕ) :
    periodicFibLike2 A B a b (m + 1) = B * periodicFib2 a b (m + 1) + A * periodicFib2 b a m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rw [periodicFibLike2_even A B a b (by omega) ⟨1, rfl⟩, periodicFib2_two]; simp; ring
  | more k ih0 ih1 =>
    have hpar : (if Even (k + 3) then a else b) = (if Even (k + 2) then b else a) := by
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · simp [show Even (2 * j + 2) from ⟨j + 1, by ring⟩,
          Nat.not_even_iff_odd.mpr (⟨j + 1, by ring⟩ : Odd (2 * j + 3))]
      · simp [Nat.not_even_iff_odd.mpr (⟨j + 1, by ring⟩ : Odd (2 * j + 1 + 2)),
          show Even (2 * j + 1 + 3) from ⟨j + 2, by ring⟩]
    change periodicFibLike2 A B a b ((k + 1) + 2) =
      B * periodicFib2 a b ((k + 1) + 2) + A * periodicFib2 b a (k + 2)
    rw [periodicFibLike2_add_two, periodicFib2_add_two, periodicFib2_add_two, ih0, ih1]
    change (if Even (k + 3) then a else b) *
        (B * periodicFib2 a b (k + 2) + A * periodicFib2 b a (k + 1)) +
        (B * periodicFib2 a b (k + 1) + A * periodicFib2 b a k) =
      B * ((if Even (k + 3) then a else b) * periodicFib2 a b (k + 2) + periodicFib2 a b (k + 1)) +
      A * ((if Even (k + 2) then b else a) * periodicFib2 b a (k + 1) + periodicFib2 b a k)
    rw [← hpar]; ring

/-- Symbolic evaluation `G_2^{(a,b)} = a * B + A`. -/
theorem periodicFibLike2_two (A B a b : R) : periodicFibLike2 A B a b 2 = a * B + A := by
  rw [periodicFibLike2_succ_eq A B a b 1, periodicFib2_two, periodicFib2_one]; ring
/-- Symbolic evaluation `G_3^{(a,b)} = (a * b + 1) * B + b * A`. -/
theorem periodicFibLike2_three (A B a b : R) :
    periodicFibLike2 A B a b 3 = (a * b + 1) * B + b * A := by
  rw [periodicFibLike2_succ_eq A B a b 2, periodicFib2_three, periodicFib2_two]; ring
/-- Symbolic evaluation `G_4^{(a,b)} = (a ^ 2 * b + 2 * a) * B + (a * b + 1) * A`. -/
theorem periodicFibLike2_four (A B a b : R) :
    periodicFibLike2 A B a b 4 = (a ^ 2 * b + 2 * a) * B + (a * b + 1) * A := by
  rw [periodicFibLike2_succ_eq A B a b 3, periodicFib2_four, periodicFib2_three]; ring
/-- Symbolic evaluation `G_5^{(a,b)}` in terms of `A, B, a, b`. -/
theorem periodicFibLike2_five (A B a b : R) :
    periodicFibLike2 A B a b 5 =
      (a ^ 2 * b ^ 2 + 3 * a * b + 1) * B + (a * b ^ 2 + 2 * b) * A := by
  rw [periodicFibLike2_succ_eq A B a b 4, periodicFib2_five, periodicFib2_four]; ring
/-- Symbolic evaluation `G_6^{(a,b)}` in terms of `A, B, a, b`. -/
theorem periodicFibLike2_six (A B a b : R) :
    periodicFibLike2 A B a b 6 =
      (a ^ 3 * b ^ 2 + 4 * a ^ 2 * b + 3 * a) * B + (a ^ 2 * b ^ 2 + 3 * a * b + 1) * A := by
  rw [periodicFibLike2_succ_eq A B a b 5, periodicFib2_six, periodicFib2_five]; ring
/-- Symbolic evaluation `G_7^{(a,b)}` in terms of `A, B, a, b`. -/
theorem periodicFibLike2_seven (A B a b : R) :
    periodicFibLike2 A B a b 7 =
      (a ^ 3 * b ^ 3 + 5 * a ^ 2 * b ^ 2 + 6 * a * b + 1) * B +
        (a ^ 2 * b ^ 3 + 4 * a * b ^ 2 + 3 * b) * A := by
  rw [periodicFibLike2_succ_eq A B a b 6, periodicFib2_seven, periodicFib2_six]; ring

/-- Basis representation of `periodicFibLike2 A B a b n` (`1 ≤ n`) in terms of `periodicFib2 a b n`
and `periodicFib2 b a (n - 1)`. -/
theorem periodicFibLike2_eq_add_mul_periodicFib2 (A B a b : R) {n : ℕ} (hn : 1 ≤ n) :
    periodicFibLike2 A B a b n =
      periodicFibLike2 A B a b 1 * periodicFib2 a b n +
        periodicFibLike2 A B a b 0 * periodicFib2 b a (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using periodicFibLike2_succ_eq A B a b m

/-- Basis representation for any `G` satisfying `IsPeriodicFibLike2 a b G` (`1 ≤ n`). -/
theorem IsPeriodicFibLike2.eq_add_mul_periodicFib2 {a b : R} {G : ℕ → R}
    (hG : IsPeriodicFibLike2 a b G) {n : ℕ} (hn : 1 ≤ n) :
    G n = G 1 * periodicFib2 a b n + G 0 * periodicFib2 b a (n - 1) := by
  rw [hG.eq_periodicFibLike2 n, periodicFibLike2_eq_add_mul_periodicFib2 (G 0) (G 1) a b hn]; simp

private theorem periodicFib2_even_odd_swap_aux (a b : R) (m : ℕ) :
    a * periodicFib2 b a (2 * m) = b * periodicFib2 a b (2 * m) ∧
      periodicFib2 a b (2 * m + 1) = periodicFib2 b a (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ihe, iho⟩
    have he2 : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    have ho3 : Odd (2 * k + 3) := ⟨k + 1, by ring⟩
    have hev : a * periodicFib2 b a (2 * (k + 1)) = b * periodicFib2 a b (2 * (k + 1)) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, periodicFib2_even b a (by omega) he2,
        periodicFib2_even a b (by omega) he2]
      simp only [show 2 * k + 2 - 1 = 2 * k + 1 by omega, show 2 * k + 2 - 2 = 2 * k by omega]
      calc
        a * (b * periodicFib2 b a (2 * k + 1) + periodicFib2 b a (2 * k))
          = b * a * periodicFib2 b a (2 * k + 1) + a * periodicFib2 b a (2 * k) := by ring
        _ = b * a * periodicFib2 a b (2 * k + 1) + b * periodicFib2 a b (2 * k) := by
          rw [← iho, ihe]
        _ = b * (a * periodicFib2 a b (2 * k + 1) + periodicFib2 a b (2 * k)) := by ring
    refine ⟨hev, ?_⟩
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, periodicFib2_odd a b (by omega) ho3,
      periodicFib2_odd b a (by omega) ho3]
    simp only [show 2 * k + 3 - 1 = 2 * (k + 1) by omega, show 2 * k + 3 - 2 = 2 * k + 1 by omega,
      hev, iho]

/-- Even-index parameter-scaling relation `a * F_{2m}^{(b,a)} = b * F_{2m}^{(a,b)}`. -/
theorem mul_periodicFib2_two_mul_swap (a b : R) (m : ℕ) :
    a * periodicFib2 b a (2 * m) = b * periodicFib2 a b (2 * m) :=
  (periodicFib2_even_odd_swap_aux a b m).1

/-- Odd-index parameter symmetry: `F_n^{(a,b)} = F_n^{(b,a)}` for every odd `n`. -/
theorem periodicFib2_odd_swap (a b : R) {n : ℕ} (hn : Odd n) :
    periodicFib2 a b n = periodicFib2 b a n := by
  rcases hn with ⟨m, rfl⟩; exact (periodicFib2_even_odd_swap_aux a b m).2

end CommSemiring2

section Field2

variable {K : Type*} [Field K]

/-- Parity-scaling identity `F_{n-1}^{(b,a)} = (b / a) ^ (n - 2 * (n / 2)) * F_{n-1}^{(a,b)}` over a
field when `a ≠ 0` and `1 ≤ n`. -/
theorem periodicFib2_swap_pred_eq_pow_div_mul {a : K} (b : K) (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    periodicFib2 b a (n - 1) = (b / a) ^ (n - 2 * (n / 2)) * periodicFib2 a b (n - 1) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 2 * m - 2 * ((2 * m) / 2) = 0 by omega, pow_zero, one_mul,
      periodicFib2_odd_swap b a ⟨m - 1, by omega⟩]
  · rw [show (2 * m + 1) - 2 * ((2 * m + 1) / 2) = 1 by omega, pow_one,
      show (2 * m + 1) - 1 = 2 * m by omega]
    apply mul_left_cancel₀ ha
    calc
      a * periodicFib2 b a (2 * m) = b * periodicFib2 a b (2 * m) :=
        mul_periodicFib2_two_mul_swap a b m
      _ = a * (b / a * periodicFib2 a b (2 * m)) := by field_simp [ha]

/-- Single-parameter-order basis expansion of `periodicFibLike2 A B a b n` (`a ≠ 0`, `1 ≤ n`). -/
theorem periodicFibLike2_eq_add_pow_div_mul (A B : K) {a : K} (b : K) (ha : a ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    periodicFibLike2 A B a b n =
      periodicFibLike2 A B a b 1 * periodicFib2 a b n +
        periodicFibLike2 A B a b 0 * (b / a) ^ (n - 2 * (n / 2)) * periodicFib2 a b (n - 1) := by
  rw [periodicFibLike2_eq_add_mul_periodicFib2 A B a b hn,
    periodicFib2_swap_pred_eq_pow_div_mul b ha hn, mul_assoc]

/-- Single-parameter-order basis expansion for `IsPeriodicFibLike2 a b G` (`a ≠ 0`, `1 ≤ n`). -/
theorem IsPeriodicFibLike2.eq_add_pow_div_mul {a b : K} {G : ℕ → K}
    (hG : IsPeriodicFibLike2 a b G) (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    G n = G 1 * periodicFib2 a b n +
      G 0 * (b / a) ^ (n - 2 * (n / 2)) * periodicFib2 a b (n - 1) := by
  rw [hG.eq_add_mul_periodicFib2 hn, periodicFib2_swap_pred_eq_pow_div_mul b ha hn, mul_assoc]

end Field2

/-! ### Decimated Horadam reduction, characteristic constant, and ratio convergence -/

section DecimatedCommRing

variable {R : Type*} [CommRing R]

/-- Constant-coefficient decimated recurrence `G (n + 4) = (a * b + 2) * G (n + 2) - G n`. -/
theorem IsPeriodicFibLike2.add_four {a b : R} {G : ℕ → R} (hG : IsPeriodicFibLike2 a b G)
    (n : ℕ) : G (n + 4) = (a * b + 2) * G (n + 2) - G n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h2 : G (2 * k + 2) = a * G (2 * k + 1) + G (2 * k) := by
      simpa [show Even (2 * k + 2) from ⟨k + 1, by ring⟩,
        show 2 * k + 2 - 1 = 2 * k + 1 by omega] using hG (2 * k + 2) (by omega)
    have h3 : G (2 * k + 3) = b * G (2 * k + 2) + G (2 * k + 1) := by
      simpa [Nat.not_even_iff_odd.mpr (⟨k + 1, by ring⟩ : Odd (2 * k + 3)),
        show 2 * k + 3 - 1 = 2 * k + 2 by omega, show 2 * k + 3 - 2 = 2 * k + 1 by omega] using
        hG (2 * k + 3) (by omega)
    have h4 : G (2 * k + 4) = a * G (2 * k + 3) + G (2 * k + 2) := by
      simpa [show Even (2 * k + 4) from ⟨k + 2, by ring⟩,
        show 2 * k + 4 - 1 = 2 * k + 3 by omega, show 2 * k + 4 - 2 = 2 * k + 2 by omega] using
        hG (2 * k + 4) (by omega)
    linear_combination h4 + a * h3 - h2
  · have h2 : G (2 * k + 1 + 2) = b * G (2 * k + 2) + G (2 * k + 1) := by
      simpa [Nat.not_even_iff_odd.mpr (⟨k + 1, by ring⟩ : Odd (2 * k + 1 + 2)),
        show 2 * k + 1 + 2 - 1 = 2 * k + 2 by omega] using hG (2 * k + 1 + 2) (by omega)
    have h3 : G (2 * k + 1 + 3) = a * G (2 * k + 1 + 2) + G (2 * k + 2) := by
      simpa [show Even (2 * k + 1 + 3) from ⟨k + 2, by ring⟩,
        show 2 * k + 1 + 3 - 1 = 2 * k + 1 + 2 by omega,
        show 2 * k + 1 + 3 - 2 = 2 * k + 2 by omega] using hG (2 * k + 1 + 3) (by omega)
    have h4 : G (2 * k + 1 + 4) = b * G (2 * k + 1 + 3) + G (2 * k + 1 + 2) := by
      simpa [Nat.not_even_iff_odd.mpr (⟨k + 2, by ring⟩ : Odd (2 * k + 1 + 4)),
        show 2 * k + 1 + 4 - 1 = 2 * k + 1 + 3 by omega,
        show 2 * k + 1 + 4 - 2 = 2 * k + 1 + 2 by omega] using hG (2 * k + 1 + 4) (by omega)
    linear_combination h4 + b * h3 - h2

/-- Decimated two-step recurrence for `periodicFibLike2`. -/
theorem periodicFibLike2_add_four (A B a b : R) (n : ℕ) :
    periodicFibLike2 A B a b (n + 4) =
      (a * b + 2) * periodicFibLike2 A B a b (n + 2) - periodicFibLike2 A B a b n :=
  (isPeriodicFibLike2_periodicFibLike2 A B a b).add_four n

/-- Decimated two-step recurrence for `periodicFib2`. -/
theorem periodicFib2_add_four (a b : R) (n : ℕ) :
    periodicFib2 a b (n + 4) = (a * b + 2) * periodicFib2 a b (n + 2) - periodicFib2 a b n :=
  (isPeriodicFibLike2_periodicFib2 a b).add_four n

/-- Even-index terms of `periodicFib2 a b` equal `a` times `horadam 0 1 (a * b + 2) (-1)`. -/
theorem periodicFib2_two_mul_eq_horadam (a b : R) (n : ℕ) :
    periodicFib2 a b (2 * n) = a * LinearRecurrence.horadam 0 1 (a * b + 2) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [show 2 * 1 = 2 from rfl, periodicFib2_two]; simp
  | more k ih0 ih1 =>
    rw [show 2 * (k + 2) = 2 * k + 4 by ring, periodicFib2_add_four,
      show 2 * k + 2 = 2 * (k + 1) by ring, ih0, ih1, LinearRecurrence.horadam_add_two]; ring

/-- Odd-index terms of `periodicFib2 a b` equal consecutive differences of
`horadam 0 1 (a * b + 2) (-1)`. -/
theorem periodicFib2_two_mul_add_one_eq_horadam (a b : R) (n : ℕ) :
    periodicFib2 a b (2 * n + 1) =
      LinearRecurrence.horadam 0 1 (a * b + 2) (-1) (n + 1) -
        LinearRecurrence.horadam 0 1 (a * b + 2) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [show 2 * 1 + 1 = 3 from rfl, periodicFib2_three]; simp; ring
  | more k ih0 ih1 =>
    rw [show 2 * (k + 2) + 1 = (2 * k + 1) + 4 by ring, periodicFib2_add_four,
      show (2 * k + 1) + 2 = 2 * (k + 1) + 1 by ring, ih0, ih1,
      LinearRecurrence.horadam_add_two 0 1 (a * b + 2) (-1) (k + 1),
      LinearRecurrence.horadam_add_two 0 1 (a * b + 2) (-1) k]; ring

end DecimatedCommRing

section Convergence

open Filter

/-- Asymptotic constant `α(a, b) = (a * b + √((a * b) ^ 2 + 4 * (a * b))) / 2`. -/
noncomputable def periodicFibConst (a b : ℝ) : ℝ :=
  (a * b + Real.sqrt ((a * b) ^ 2 + 4 * (a * b))) / 2
/-- Definitional formula for `periodicFibConst`. -/
theorem periodicFibConst_def (a b : ℝ) :
    periodicFibConst a b = (a * b + Real.sqrt ((a * b) ^ 2 + 4 * (a * b))) / 2 := rfl
/-- Symmetry of `periodicFibConst` in its two parameters. -/
theorem periodicFibConst_comm (a b : ℝ) : periodicFibConst a b = periodicFibConst b a := by
  simp only [periodicFibConst_def, mul_comm a b]
/-- Strict positivity of `periodicFibConst a b` whenever `0 < a * b`. -/
theorem periodicFibConst_pos_of_mul_pos {a b : ℝ} (hab : 0 < a * b) :
    0 < periodicFibConst a b := by
  rw [periodicFibConst_def]
  linarith [Real.sqrt_pos.mpr (show 0 < (a * b) ^ 2 + 4 * (a * b) by positivity)]
/-- Strict positivity of `periodicFibConst a b` for `0 < a` and `0 < b`. -/
theorem periodicFibConst_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < periodicFibConst a b :=
  periodicFibConst_pos_of_mul_pos (mul_pos ha hb)
/-- Defining quadratic relation `α ^ 2 = a * b * (α + 1)` when `0 ≤ a * b`. -/
theorem periodicFibConst_sq {a b : ℝ} (hab : 0 ≤ a * b) :
    periodicFibConst a b ^ 2 = a * b * (periodicFibConst a b + 1) := by
  rw [periodicFibConst_def]
  nlinarith [Real.sq_sqrt (show 0 ≤ (a * b) ^ 2 + 4 * (a * b) by positivity)]
/-- For `0 < a`, `periodicFibConst a a / a = (a + √(a ^ 2 + 4)) / 2`. -/
theorem periodicFibConst_self_div {a : ℝ} (ha : 0 < a) :
    periodicFibConst a a / a = (a + Real.sqrt (a ^ 2 + 4)) / 2 := by
  rw [periodicFibConst_def, show (a * a) ^ 2 + 4 * (a * a) = a ^ 2 * (a ^ 2 + 4) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]; field_simp [ha.ne']

private noncomputable def decimatedLucas (a b : ℝ) (n : ℕ) : ℝ :=
  LinearRecurrence.horadam 0 1 (a * b + 2) (-1) n

private theorem decimatedLucas_eq_geom {a b : ℝ} (hab : 0 < a * b) (n : ℕ) :
    decimatedLucas a b (n + 1) =
      (periodicFibConst a b + 1) ^ n *
        ((1 - (((periodicFibConst a b + 1)⁻¹ / (periodicFibConst a b + 1)) ^ (n + 1))) /
          (1 - (periodicFibConst a b + 1)⁻¹ / (periodicFibConst a b + 1))) := by
  let α := periodicFibConst a b
  let φ : ℝ := α + 1
  have hφ1 : 1 < φ := by linarith [periodicFibConst_pos_of_mul_pos hab]
  have hφ0 : φ ≠ 0 := by linarith
  have hne : φ ≠ φ⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hφ1]
  have hsum : φ + φ⁻¹ = a * b + 2 := by
    apply mul_left_cancel₀ hφ0
    have hsq : α ^ 2 = a * b * (α + 1) := periodicFibConst_sq hab.le
    calc
      φ * (φ + φ⁻¹) = (α + 1) ^ 2 + 1 := by simp [φ, mul_add, sq, mul_inv_cancel₀ hφ0]
      _ = a * b * (α + 1) + 2 * α + 2 := by linear_combination hsq
      _ = φ * (a * b + 2) := by ring
  have h := LinearRecurrence.horadam_zero_one_eq_pow_mul_geom_div hφ0 hne n
  rwa [hsum, show -(φ * φ⁻¹) = -1 by simp [mul_inv_cancel₀ hφ0]] at h

private theorem decimatedLucas_pos {a b : ℝ} (hab : 0 < a * b) {n : ℕ} (hn : 1 ≤ n) :
    0 < decimatedLucas a b n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [decimatedLucas_eq_geom hab m]
  let φ : ℝ := periodicFibConst a b + 1
  have hφ1 : 1 < φ := by linarith [periodicFibConst_pos_of_mul_pos hab]
  have hφ0 : 0 < φ := by linarith
  have hq1 : φ⁻¹ / φ < 1 := (div_lt_one hφ0).mpr (lt_trans (inv_lt_one_of_one_lt₀ hφ1) hφ1)
  have hqp : (φ⁻¹ / φ) ^ (m + 1) < 1 := pow_lt_one₀ (by positivity) hq1 (by omega)
  exact mul_pos (pow_pos hφ0 m) (div_pos (by linarith) (by linarith))

private theorem geom_inv_ratio_step {φ q : ℝ} (hφ : φ ≠ 0) (h1q : 1 - q ≠ 0) (n : ℕ)
    (h1qn : 1 - q ^ (n + 2) ≠ 0) :
    φ⁻¹ * ((1 - q ^ (n + 1)) / (1 - q ^ (n + 2))) =
      (φ ^ n * ((1 - q ^ (n + 1)) / (1 - q))) /
        (φ ^ (n + 1) * ((1 - q ^ (n + 2)) / (1 - q))) := by
  have hφn : φ ^ n ≠ 0 := pow_ne_zero n hφ
  rw [pow_succ φ n, inv_eq_one_div]; field_simp [hφ, hφn, h1q, h1qn]

private theorem tendsto_decimatedLucas_pred_div {a b : ℝ} (hab : 0 < a * b) :
    Tendsto (fun n ↦ decimatedLucas a b (n - 1) / decimatedLucas a b n) atTop
      (nhds (periodicFibConst a b + 1)⁻¹) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  let φ : ℝ := periodicFibConst a b + 1
  have hφ1 : 1 < φ := by linarith [periodicFibConst_pos_of_mul_pos hab]
  have hφ0 : 0 < φ := by linarith
  let q : ℝ := φ⁻¹ / φ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hφ0).mpr (lt_trans (inv_lt_one_of_one_lt₀ hφ1) hφ1)
  have hq_lim := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hnum : Tendsto (fun n : ℕ ↦ 1 - q ^ (n + 1)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (hq_lim.comp (tendsto_add_atTop_nat 1))
  have hden : Tendsto (fun n : ℕ ↦ 1 - q ^ (n + 2)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (hq_lim.comp (tendsto_add_atTop_nat 2))
  have hlim : Tendsto (fun n : ℕ ↦ φ⁻¹ * ((1 - q ^ (n + 1)) / (1 - q ^ (n + 2)))) atTop
      (nhds φ⁻¹) := by simpa using tendsto_const_nhds.mul (hnum.div hden (by norm_num))
  refine hlim.congr fun n ↦ ?_
  change φ⁻¹ * ((1 - q ^ (n + 1)) / (1 - q ^ (n + 2))) =
    decimatedLucas a b (n + 1) / decimatedLucas a b (n + 2)
  rw [decimatedLucas_eq_geom hab n, decimatedLucas_eq_geom hab (n + 1)]
  exact geom_inv_ratio_step hφ0.ne' (by linarith) n
    (by linarith [pow_lt_one₀ hq0 hq1 (n := n + 2) (by omega)])

private theorem tendsto_nat_of_even_odd {α : Type*} {f : ℕ → α} {l : Filter α}
    (heven : Tendsto (fun k ↦ f (2 * k)) atTop l)
    (hodd : Tendsto (fun k ↦ f (2 * k + 1)) atTop l) : Tendsto f atTop l := by
  rw [Filter.tendsto_atTop'] at heven hodd ⊢
  intro s hs
  obtain ⟨N₁, hN₁⟩ := heven s hs; obtain ⟨N₂, hN₂⟩ := hodd s hs
  refine ⟨max (2 * N₁) (2 * N₂ + 1), fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN₁ k (by omega)
  · exact hN₂ k (by omega)

private theorem periodicFibLike2_even_eq_decimatedLucas (A B a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    periodicFibLike2 A B a b (2 * n) =
      (a * B + A) * decimatedLucas a b n - A * decimatedLucas a b (n - 1) := by
  have hUba : ∀ k, decimatedLucas b a k = decimatedLucas a b k := fun k ↦ by
    simp [decimatedLucas, mul_comm b a]
  rw [periodicFibLike2_eq_add_mul_periodicFib2 A B a b (by omega), periodicFibLike2_zero,
    periodicFibLike2_one, periodicFib2_two_mul_eq_horadam,
    show 2 * n - 1 = 2 * (n - 1) + 1 by omega, periodicFib2_two_mul_add_one_eq_horadam,
    show (n - 1) + 1 = n by omega]
  change B * (a * decimatedLucas a b n) + A * (decimatedLucas b a n - decimatedLucas b a (n - 1))
    = (a * B + A) * decimatedLucas a b n - A * decimatedLucas a b (n - 1)
  rw [hUba n, hUba (n - 1)]; ring

private theorem periodicFibLike2_odd_succ_eq_decimatedLucas (A B a b : ℝ) (n : ℕ) :
    periodicFibLike2 A B a b (2 * n + 1) =
      B * decimatedLucas a b (n + 1) + (b * A - B) * decimatedLucas a b n := by
  have hUba : decimatedLucas b a n = decimatedLucas a b n := by simp [decimatedLucas, mul_comm b a]
  rw [periodicFibLike2_eq_add_mul_periodicFib2 A B a b (by omega), periodicFibLike2_zero,
    periodicFibLike2_one, periodicFib2_two_mul_add_one_eq_horadam,
    show (2 * n + 1) - 1 = 2 * n by omega, periodicFib2_two_mul_eq_horadam]
  change B * (decimatedLucas a b (n + 1) - decimatedLucas a b n) + A * (b * decimatedLucas b a n)
    = B * decimatedLucas a b (n + 1) + (b * A - B) * decimatedLucas a b n
  rw [hUba]; ring

private theorem tendsto_linear_div_decimatedLucas {a b c₁ c₂ c₃ c₄ L : ℝ} (hab : 0 < a * b)
    (hden : c₃ + c₄ * (periodicFibConst a b + 1)⁻¹ ≠ 0)
    (hL : (c₁ + c₂ * (periodicFibConst a b + 1)⁻¹) /
      (c₃ + c₄ * (periodicFibConst a b + 1)⁻¹) = L) :
    Tendsto (fun n ↦ (c₁ * decimatedLucas a b n + c₂ * decimatedLucas a b (n - 1)) /
        (c₃ * decimatedLucas a b n + c₄ * decimatedLucas a b (n - 1)))
      atTop (nhds L) := by
  have hpred := tendsto_decimatedLucas_pred_div hab
  have hnum_lim : Tendsto (fun n ↦ c₁ + c₂ * (decimatedLucas a b (n - 1) / decimatedLucas a b n))
      atTop (nhds (c₁ + c₂ * (periodicFibConst a b + 1)⁻¹)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hpred)
  have hden_lim : Tendsto (fun n ↦ c₃ + c₄ * (decimatedLucas a b (n - 1) / decimatedLucas a b n))
      atTop (nhds (c₃ + c₄ * (periodicFibConst a b + 1)⁻¹)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hpred)
  have hquot := hnum_lim.div hden_lim hden
  rw [hL] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hUn : decimatedLucas a b n ≠ 0 := (decimatedLucas_pos hab hn).ne'
  change (c₁ + c₂ * (decimatedLucas a b (n - 1) / decimatedLucas a b n)) /
      (c₃ + c₄ * (decimatedLucas a b (n - 1) / decimatedLucas a b n)) =
    (c₁ * decimatedLucas a b n + c₂ * decimatedLucas a b (n - 1)) /
      (c₃ * decimatedLucas a b n + c₄ * decimatedLucas a b (n - 1))
  rw [show c₁ * decimatedLucas a b n + c₂ * decimatedLucas a b (n - 1) =
      (c₁ + c₂ * (decimatedLucas a b (n - 1) / decimatedLucas a b n)) * decimatedLucas a b n by
        field_simp [hUn],
    show c₃ * decimatedLucas a b n + c₄ * decimatedLucas a b (n - 1) =
      (c₃ + c₄ * (decimatedLucas a b (n - 1) / decimatedLucas a b n)) * decimatedLucas a b n by
        field_simp [hUn],
    mul_div_mul_right _ _ hUn]

/-- Sharp limit `G_{2n}^{(a,b)} / G_{2n-1}^{(a,b)} → periodicFibConst a b / b` for `0 < a`,
`0 < b`, `0 ≤ A`, `0 ≤ B`, and `A ≠ 0 ∨ B ≠ 0`. -/
theorem tendsto_periodicFibLike2_even_div_odd {A B a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A ≠ 0 ∨ B ≠ 0) :
    Tendsto (fun n ↦ periodicFibLike2 A B a b (2 * n) / periodicFibLike2 A B a b (2 * n - 1))
      atTop (nhds (periodicFibConst a b / b)) := by
  have hab : 0 < a * b := mul_pos ha hb
  let α := periodicFibConst a b
  have hα : 0 < α := periodicFibConst_pos ha hb
  let φ : ℝ := α + 1
  have hφ0 : 0 < φ := by linarith
  have hden_pos : 0 < B + (b * A - B) * φ⁻¹ := by
    have hpos : 0 < α * B + b * A := by
      rcases hAB with hA0 | hB0
      · nlinarith [lt_of_le_of_ne hA (Ne.symm hA0)]
      · nlinarith [lt_of_le_of_ne hB (Ne.symm hB0)]
    rw [show B + (b * A - B) * φ⁻¹ = (α * B + b * A) / φ by field_simp [hφ0.ne']; ring]
    exact div_pos hpos hφ0
  have hlim := tendsto_linear_div_decimatedLucas (c₁ := a * B + A) (c₂ := -A) (c₃ := B)
    (c₄ := b * A - B) (L := α / b) hab hden_pos.ne' (by
      have hsq : α ^ 2 = a * b * (α + 1) := periodicFibConst_sq hab.le
      rw [div_eq_div_iff hden_pos.ne' hb.ne', inv_eq_one_div]
      field_simp [show periodicFibConst a b + 1 ≠ 0 from hφ0.ne']
      linear_combination -B * hsq)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hodd_eq : periodicFibLike2 A B a b (2 * n - 1) =
      B * decimatedLucas a b n + (b * A - B) * decimatedLucas a b (n - 1) := by
    simpa [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, show (n - 1) + 1 = n by omega] using
      periodicFibLike2_odd_succ_eq_decimatedLucas A B a b (n - 1)
  rw [periodicFibLike2_even_eq_decimatedLucas A B a b hn, hodd_eq]
  congr 1; ring

/-- Sharp limit `G_{2n+1}^{(a,b)} / G_{2n}^{(a,b)} → periodicFibConst a b / a` for `0 < a`,
`0 < b`, `0 ≤ A`, `0 ≤ B`, and `A ≠ 0 ∨ B ≠ 0`. -/
theorem tendsto_periodicFibLike2_odd_div_even {A B a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A ≠ 0 ∨ B ≠ 0) :
    Tendsto (fun n ↦ periodicFibLike2 A B a b (2 * n + 1) / periodicFibLike2 A B a b (2 * n))
      atTop (nhds (periodicFibConst a b / a)) := by
  have hab : 0 < a * b := mul_pos ha hb
  let α := periodicFibConst a b
  have hα : 0 < α := periodicFibConst_pos ha hb
  let φ : ℝ := α + 1
  have hφ0 : 0 < φ := by linarith
  have hden_pos : 0 < (a * B + A) + (-A) * φ⁻¹ := by
    have hpos : 0 < a * φ * B + α * A := by
      rcases hAB with hA0 | hB0
      · nlinarith [lt_of_le_of_ne hA (Ne.symm hA0), mul_pos ha hφ0]
      · nlinarith [lt_of_le_of_ne hB (Ne.symm hB0), mul_pos ha hφ0]
    rw [show (a * B + A) + (-A) * φ⁻¹ = (a * φ * B + α * A) / φ by field_simp [hφ0.ne']; ring]
    exact div_pos hpos hφ0
  have hlim := tendsto_linear_div_decimatedLucas (c₁ := (a * b + 1) * B + b * A) (c₂ := -B)
    (c₃ := a * B + A) (c₄ := -A) (L := α / a) hab hden_pos.ne' (by
      have hsq : α ^ 2 = a * b * (α + 1) := periodicFibConst_sq hab.le
      rw [div_eq_div_iff hden_pos.ne' ha.ne', inv_eq_one_div]
      field_simp [show periodicFibConst a b + 1 ≠ 0 from hφ0.ne']
      linear_combination -(a * B + A) * hsq)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hrec : decimatedLucas a b (n + 1) =
      (a * b + 2) * decimatedLucas a b n - decimatedLucas a b (n - 1) := by
    have h := LinearRecurrence.horadam_add_two 0 1 (a * b + 2) (-1) (n - 1)
    rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h
    change decimatedLucas a b (n + 1) =
      (a * b + 2) * decimatedLucas a b n + (-1) * decimatedLucas a b (n - 1) at h
    linear_combination h
  rw [periodicFibLike2_odd_succ_eq_decimatedLucas A B a b n, hrec,
    periodicFibLike2_even_eq_decimatedLucas A B a b hn]
  congr 1 <;> ring

private theorem periodicFibLike2_add_two_pos {A B a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A ≠ 0 ∨ B ≠ 0) (m : ℕ) :
    0 < periodicFibLike2 A B a b (m + 2) := by
  have h2 : 0 < periodicFibLike2 A B a b 2 := by
    rw [periodicFibLike2_two]
    rcases hAB with hA0 | hB0
    · nlinarith [lt_of_le_of_ne hA (Ne.symm hA0)]
    · nlinarith [lt_of_le_of_ne hB (Ne.symm hB0)]
  have h3 : 0 < periodicFibLike2 A B a b 3 := by
    rw [periodicFibLike2_three]
    rcases hAB with hA0 | hB0
    · nlinarith [lt_of_le_of_ne hA (Ne.symm hA0), mul_pos ha hb]
    · nlinarith [lt_of_le_of_ne hB (Ne.symm hB0), mul_pos ha hb]
  induction m using Nat.twoStepInduction with
  | zero => exact h2 | one => exact h3
  | more k ih0 ih1 =>
    change 0 < periodicFibLike2 A B a b ((k + 2) + 2); rw [periodicFibLike2_add_two]
    have hc : 0 < (if Even ((k + 2) + 2) then a else b) := by split_ifs <;> assumption
    nlinarith

/-- Two-step ratio limit `G_{n+2}^{(a,b)} / G_n^{(a,b)} → periodicFibConst a b + 1`. -/
theorem tendsto_periodicFibLike2_add_two_div {A B a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A ≠ 0 ∨ B ≠ 0) :
    Tendsto (fun n ↦ periodicFibLike2 A B a b (n + 2) / periodicFibLike2 A B a b n)
      atTop (nhds (periodicFibConst a b + 1)) := by
  have hprod : (periodicFibConst a b / b) * (periodicFibConst a b / a) =
      periodicFibConst a b + 1 := by
    have hsq := periodicFibConst_sq (mul_pos ha hb).le; field_simp [ha.ne', hb.ne']; linarith
  have heven_step := (tendsto_periodicFibLike2_even_div_odd ha hb hA hB hAB).comp
    (tendsto_add_atTop_nat 1)
  have hodd_step := tendsto_periodicFibLike2_odd_div_even ha hb hA hB hAB
  refine tendsto_nat_of_even_odd ?_ ?_
  · have hm := heven_step.mul hodd_step; rw [hprod] at hm; refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    have hpos : periodicFibLike2 A B a b (2 * k + 1) ≠ 0 := by
      simpa [show 2 * k - 1 + 2 = 2 * k + 1 by omega] using
        (periodicFibLike2_add_two_pos ha hb hA hB hAB (2 * k - 1)).ne'
    dsimp only [Function.comp_def]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
    field_simp [hpos]
  · have hm := (hodd_step.comp (tendsto_add_atTop_nat 1)).mul heven_step
    rw [mul_comm (periodicFibConst a b / a), hprod] at hm; refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    have hpos : periodicFibLike2 A B a b (2 * k + 2) ≠ 0 :=
      (periodicFibLike2_add_two_pos ha hb hA hB hAB (2 * k)).ne'
    dsimp only [Function.comp_def]
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, show 2 * (k + 1) = 2 * k + 2 by ring,
      show 2 * k + 2 - 1 = 2 * k + 1 by omega]
    field_simp [hpos]

/-- Even-over-odd consecutive ratio limit `F_{2n}^{(a,b)} / F_{2n-1}^{(a,b)} → α / b`. -/
theorem tendsto_periodicFib2_even_div_odd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n ↦ periodicFib2 a b (2 * n) / periodicFib2 a b (2 * n - 1))
      atTop (nhds (periodicFibConst a b / b)) := by
  simpa using tendsto_periodicFibLike2_even_div_odd (A := 0) (B := 1) ha hb le_rfl zero_le_one
    (Or.inr one_ne_zero)
/-- Odd-over-even consecutive ratio limit `F_{2n+1}^{(a,b)} / F_{2n}^{(a,b)} → α / a`. -/
theorem tendsto_periodicFib2_odd_div_even {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n ↦ periodicFib2 a b (2 * n + 1) / periodicFib2 a b (2 * n))
      atTop (nhds (periodicFibConst a b / a)) := by
  simpa using tendsto_periodicFibLike2_odd_div_even (A := 0) (B := 1) ha hb le_rfl zero_le_one
    (Or.inr one_ne_zero)
/-- Two-step ratio limit `F_{n+2}^{(a,b)} / F_n^{(a,b)} → α + 1`. -/
theorem tendsto_periodicFib2_add_two_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n ↦ periodicFib2 a b (n + 2) / periodicFib2 a b n)
      atTop (nhds (periodicFibConst a b + 1)) := by
  simpa using tendsto_periodicFibLike2_add_two_div (A := 0) (B := 1) ha hb le_rfl zero_le_one
    (Or.inr one_ne_zero)

/-- Equal-parameter consecutive ratio limit `G_{n+1}^{(a,a)} / G_n^{(a,a)} → (a + √(a ^ 2 + 4)) / 2`
for `0 < a`, `0 ≤ A`, `0 ≤ B`, and `A ≠ 0 ∨ B ≠ 0`. -/
theorem tendsto_periodicFibLike2_self_succ_div {A B a : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A ≠ 0 ∨ B ≠ 0) :
    Tendsto (fun n ↦ periodicFibLike2 A B a a (n + 1) / periodicFibLike2 A B a a n)
      atTop (nhds ((a + Real.sqrt (a ^ 2 + 4)) / 2)) := by
  rw [← periodicFibConst_self_div ha]
  refine tendsto_nat_of_even_odd (tendsto_periodicFibLike2_odd_div_even ha ha hA hB hAB) ?_
  refine ((tendsto_periodicFibLike2_even_div_odd ha ha hA hB hAB).comp
    (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, show (2 * k + 1) + 1 - 1 = 2 * k + 1 by omega]
/-- Equal-parameter consecutive ratio limit
`F_{n+1}^{(a,a)} / F_n^{(a,a)} → (a + √(a ^ 2 + 4)) / 2` for `0 < a`. -/
theorem tendsto_periodicFib2_self_succ_div {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n ↦ periodicFib2 a a (n + 1) / periodicFib2 a a n)
      atTop (nhds ((a + Real.sqrt (a ^ 2 + 4)) / 2)) := by
  simpa using tendsto_periodicFibLike2_self_succ_div (A := 0) (B := 1) ha le_rfl zero_le_one
    (Or.inr one_ne_zero)
/-- Concrete specialization of the equal-parameter limit at `A = 2, B = 3, a = 1 / 10`. -/
theorem tendsto_periodicFibLike2_example_one_tenth :
    Tendsto (fun n ↦ periodicFibLike2 (2 : ℝ) 3 (1 / 10) (1 / 10) (n + 1) /
        periodicFibLike2 (2 : ℝ) 3 (1 / 10) (1 / 10) n)
      atTop (nhds (((1 / 10 : ℝ) + Real.sqrt ((1 / 10 : ℝ) ^ 2 + 4)) / 2)) :=
  tendsto_periodicFibLike2_self_succ_div (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))

/-- When `0 < a`, `0 < b`, `a ≠ b`, `0 ≤ A`, `0 ≤ B`, and `A ≠ 0 ∨ B ≠ 0`, the ratio
`G_{n+1}^{(a,b)} / G_n^{(a,b)}` of successive terms of `periodicFibLike2` does not converge. -/
theorem not_exists_tendsto_periodicFibLike2_succ_div {A B a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A ≠ 0 ∨ B ≠ 0) :
    ¬ ∃ L : ℝ,
      Tendsto (fun n ↦ periodicFibLike2 A B a b (n + 1) / periodicFibLike2 A B a b n)
        atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have h2m : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun k hk ↦ by omega⟩
  have h2m1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun k hk ↦ by omega⟩
  have heq1 : L = periodicFibConst a b / a :=
    tendsto_nhds_unique (hL.comp h2m) (tendsto_periodicFibLike2_odd_div_even ha hb hA hB hAB)
  have h2 : Tendsto
      (fun k ↦ periodicFibLike2 A B a b (2 * (k + 1)) / periodicFibLike2 A B a b (2 * (k + 1) - 1))
      atTop (nhds L) := (hL.comp h2m1).congr fun k ↦ by
    dsimp only [Function.comp_def]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega]
  have heq2 : L = periodicFibConst a b / b :=
    tendsto_nhds_unique h2
      ((tendsto_periodicFibLike2_even_div_odd ha hb hA hB hAB).comp (tendsto_add_atTop_nat 1))
  have hdiv : periodicFibConst a b / a = periodicFibConst a b / b := heq1.symm.trans heq2
  rw [div_eq_div_iff ha.ne' hb.ne'] at hdiv
  exact hab (mul_left_cancel₀ (periodicFibConst_pos ha hb).ne' hdiv).symm
/-- When `0 < a`, `0 < b`, and `a ≠ b`, `F_{n+1}^{(a,b)} / F_n^{(a,b)}` does not converge in `ℝ`. -/
theorem not_exists_tendsto_periodicFib2_succ_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    ¬ ∃ L : ℝ, Tendsto (fun n ↦ periodicFib2 a b (n + 1) / periodicFib2 a b n) atTop (nhds L) := by
  simpa using not_exists_tendsto_periodicFibLike2_succ_div (A := 0) (B := 1) ha hb hab le_rfl
    zero_le_one (Or.inr one_ne_zero)

/-- Concrete counterexample at `(A, B, a, b) = (2, 3, 1 / 5, 3 / 10)` disproving convergence of
`G_{2n}^{(0.2, 0.3)} / G_{2n-1}^{(0.2, 0.3)}` to `α / (1 / 5)`. -/
theorem not_tendsto_periodicFibLike2_example_even_div_odd_swapped :
    ¬ Tendsto (fun n ↦ periodicFibLike2 2 3 (1 / 5) (3 / 10) (2 * n) /
        periodicFibLike2 2 3 (1 / 5) (3 / 10) (2 * n - 1))
      atTop (nhds (periodicFibConst (1 / 5) (3 / 10) / (1 / 5))) := fun hbad ↦ by
  have heq := tendsto_nhds_unique hbad (tendsto_periodicFibLike2_even_div_odd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)))
  linarith [periodicFibConst_pos (a := 1 / 5) (b := 3 / 10) (by norm_num) (by norm_num)]
/-- Concrete counterexample at `(A, B, a, b) = (2, 3, 1 / 5, 3 / 10)` disproving convergence of
`G_{2n+1}^{(0.2, 0.3)} / G_{2n}^{(0.2, 0.3)}` to `α / (3 / 10)`. -/
theorem not_tendsto_periodicFibLike2_example_odd_div_even_swapped :
    ¬ Tendsto (fun n ↦ periodicFibLike2 2 3 (1 / 5) (3 / 10) (2 * n + 1) /
        periodicFibLike2 2 3 (1 / 5) (3 / 10) (2 * n))
      atTop (nhds (periodicFibConst (1 / 5) (3 / 10) / (3 / 10))) := fun hbad ↦ by
  have heq := tendsto_nhds_unique hbad (tendsto_periodicFibLike2_odd_div_even
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)))
  linarith [periodicFibConst_pos (a := 1 / 5) (b := 3 / 10) (by norm_num) (by norm_num)]

/-! ### Real-subscript floor extension -/

/-- Real-subscript floor extension `G_{⌊x⌋₊}^{(a,b)}` of `periodicFibLike2` on `ℝ`. -/
noncomputable def periodicFibLike2Floor (A B a b x : ℝ) : ℝ := periodicFibLike2 A B a b ⌊x⌋₊

/-- Definitional formula for `periodicFibLike2Floor`. -/
theorem periodicFibLike2Floor_def (A B a b x : ℝ) :
    periodicFibLike2Floor A B a b x = periodicFibLike2 A B a b ⌊x⌋₊ := rfl
/-- Evaluation of `periodicFibLike2Floor` at `x = 0`. -/
@[simp, grind =] theorem periodicFibLike2Floor_zero (A B a b : ℝ) :
    periodicFibLike2Floor A B a b 0 = A := by simp [periodicFibLike2Floor_def]
/-- Evaluation of `periodicFibLike2Floor` at `x = 1`. -/
@[simp, grind =] theorem periodicFibLike2Floor_one (A B a b : ℝ) :
    periodicFibLike2Floor A B a b 1 = B := by simp [periodicFibLike2Floor_def]
/-- Agreement of `periodicFibLike2Floor` with `periodicFibLike2` at `(n : ℝ)`. -/
@[simp, grind =] theorem periodicFibLike2Floor_natCast (A B a b : ℝ) (n : ℕ) :
    periodicFibLike2Floor A B a b (n : ℝ) = periodicFibLike2 A B a b n := by
  simp [periodicFibLike2Floor_def]

/-- Piecewise recurrence for `periodicFibLike2Floor` for all real `x ≥ 2`. -/
theorem periodicFibLike2Floor_of_two_le (A B a b : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    periodicFibLike2Floor A B a b x =
      (if Even ⌊x⌋₊ then a else b) * periodicFibLike2Floor A B a b (x - 1) +
        periodicFibLike2Floor A B a b (x - 2) := by
  simp only [periodicFibLike2Floor_def]
  have hfl : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; exact hx)
  have h1 : ⌊x - 1⌋₊ = ⌊x⌋₊ - 1 := by simp
  have h2 : ⌊x - 2⌋₊ = ⌊x⌋₊ - 2 := by
    rw [show x - 2 = (x - 1) - 1 by ring, Nat.floor_sub_one, h1]; omega
  rw [h1, h2]; exact isPeriodicFibLike2_periodicFibLike2 A B a b ⌊x⌋₊ hfl

/-- Even-floor branch of the recurrence for `periodicFibLike2Floor` (`2 ≤ x`). -/
theorem periodicFibLike2Floor_of_even (A B a b : ℝ) {x : ℝ} (hx : 2 ≤ x) (he : Even ⌊x⌋₊) :
    periodicFibLike2Floor A B a b x =
      a * periodicFibLike2Floor A B a b (x - 1) + periodicFibLike2Floor A B a b (x - 2) := by
  rw [periodicFibLike2Floor_of_two_le A B a b hx]; simp [he]
/-- Odd-floor branch of the recurrence for `periodicFibLike2Floor` (`2 ≤ x`). -/
theorem periodicFibLike2Floor_of_odd (A B a b : ℝ) {x : ℝ} (hx : 2 ≤ x) (ho : Odd ⌊x⌋₊) :
    periodicFibLike2Floor A B a b x =
      b * periodicFibLike2Floor A B a b (x - 1) + periodicFibLike2Floor A B a b (x - 2) := by
  rw [periodicFibLike2Floor_of_two_le A B a b hx]; simp [Nat.not_even_iff_odd.mpr ho]

/-- Basis representation of `periodicFibLike2Floor A B a b x` for `1 ≤ x`. -/
theorem periodicFibLike2Floor_eq_add_mul_periodicFib2 (A B a b : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    periodicFibLike2Floor A B a b x =
      B * periodicFib2 a b ⌊x⌋₊ + A * periodicFib2 b a (⌊x⌋₊ - 1) := by
  have hfl : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hx)
  simpa [periodicFibLike2Floor_def] using periodicFibLike2_eq_add_mul_periodicFib2 A B a b hfl

private theorem tendsto_natFloor_atTop : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop :=
  tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℝ), fun _ hx ↦ Nat.le_floor hx⟩

/-- Real-variable limit `G_{2⌊x⌋₊}^{(a,b)} / G_{2⌊x⌋₊ - 1}^{(a,b)} → periodicFibConst a b / b`. -/
theorem tendsto_periodicFibLike2_two_mul_floor_div {A B a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A ≠ 0 ∨ B ≠ 0) :
    Tendsto
      (fun x : ℝ ↦ periodicFibLike2 A B a b (2 * ⌊x⌋₊) / periodicFibLike2 A B a b (2 * ⌊x⌋₊ - 1))
      atTop (nhds (periodicFibConst a b / b)) :=
  (tendsto_periodicFibLike2_even_div_odd ha hb hA hB hAB).comp tendsto_natFloor_atTop
/-- Real-variable limit `G_{2⌊x⌋₊ + 1}^{(a,b)} / G_{2⌊x⌋₊}^{(a,b)} → periodicFibConst a b / a`. -/
theorem tendsto_periodicFibLike2_two_mul_floor_add_one_div {A B a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A ≠ 0 ∨ B ≠ 0) :
    Tendsto
      (fun x : ℝ ↦ periodicFibLike2 A B a b (2 * ⌊x⌋₊ + 1) / periodicFibLike2 A B a b (2 * ⌊x⌋₊))
      atTop (nhds (periodicFibConst a b / a)) :=
  (tendsto_periodicFibLike2_odd_div_even ha hb hA hB hAB).comp tendsto_natFloor_atTop
/-- Real-variable limit `G_{⌊x⌋₊ + 2}^{(a,b)} / G_{⌊x⌋₊}^{(a,b)} → periodicFibConst a b + 1`. -/
theorem tendsto_periodicFibLike2_floor_add_two_div {A B a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A ≠ 0 ∨ B ≠ 0) :
    Tendsto
      (fun x : ℝ ↦ periodicFibLike2 A B a b (⌊x⌋₊ + 2) / periodicFibLike2 A B a b ⌊x⌋₊)
      atTop (nhds (periodicFibConst a b + 1)) :=
  (tendsto_periodicFibLike2_add_two_div ha hb hA hB hAB).comp tendsto_natFloor_atTop

end Convergence

/-! ### `3`-periodic ternary Tribonacci and general `k`-periodic `k`-nary Fibonacci sequences -/

section ParameterShifts

variable {R : Type*}

/-- Cyclic `1`-based parameter shift `(k; j)` sending `(a 1, ..., a k)` to
`(a (j + 1), ..., a k, a 1, ..., a j)`. -/
def shiftParams (k j : ℕ) (a : ℕ → R) : ℕ → R := fun i ↦ a (((i - 1 + j) % k) + 1)
/-- Definitional formula for `shiftParams`. -/
theorem shiftParams_def (k j : ℕ) (a : ℕ → R) :
    shiftParams k j a = fun i ↦ a (((i - 1 + j) % k) + 1) := rfl
/-- Pointwise evaluation of `shiftParams`. -/
@[simp, grind =] theorem shiftParams_apply (k j : ℕ) (a : ℕ → R) (i : ℕ) :
    shiftParams k j a i = a (((i - 1 + j) % k) + 1) := rfl
/-- Iterating `shiftParams` composes shifts additively. -/
@[simp, grind =] theorem shiftParams_shiftParams (k j₁ j₂ : ℕ) (a : ℕ → R) :
    shiftParams k j₁ (shiftParams k j₂ a) = shiftParams k (j₁ + j₂) a := by
  ext i; simp only [shiftParams_apply, Nat.add_sub_cancel, Nat.mod_add_mod, add_assoc]
/-- Evaluating `shiftParams k 0 a i` for `1 ≤ i ≤ k` recovers `a i`. -/
theorem shiftParams_zero_apply {k i : ℕ} (a : ℕ → R) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    shiftParams k 0 a i = a i := by
  simp only [shiftParams_apply, add_zero]; rw [Nat.mod_eq_of_lt (by omega)]; congr 1; omega

end ParameterShifts

section SemiringK

variable {R : Type*} [Semiring R]

/-- The `3`-periodic ternary Tribonacci sequence `T_n^{(a,b,c)}` over a semiring `R`. -/
def periodicTrib3 (a b c : R) : ℕ → R
  | 0 => 0 | 1 => 0 | 2 => 1
  | n + 3 =>
    (if (n + 3) % 3 = 0 then a else if (n + 3) % 3 = 1 then b else c) *
      periodicTrib3 a b c (n + 2) +
    periodicTrib3 a b c (n + 1) + periodicTrib3 a b c n

/-- Recursive unfolding equation for `periodicTrib3`. -/
theorem periodicTrib3_def (a b c : R) (n : ℕ) :
    periodicTrib3 a b c n = match n with
      | 0 => 0 | 1 => 0 | 2 => 1
      | n + 3 =>
        (if (n + 3) % 3 = 0 then a else if (n + 3) % 3 = 1 then b else c) *
          periodicTrib3 a b c (n + 2) +
        periodicTrib3 a b c (n + 1) + periodicTrib3 a b c n := by
  cases n with
  | zero => rfl
  | succ n => cases n with | zero => rfl | succ n => cases n <;> rfl

/-- Initial value `T_0^{(a,b,c)} = 0`. -/
@[simp, grind =] theorem periodicTrib3_zero (a b c : R) : periodicTrib3 a b c 0 = 0 := rfl
/-- Initial value `T_1^{(a,b,c)} = 0`. -/
@[simp, grind =] theorem periodicTrib3_one (a b c : R) : periodicTrib3 a b c 1 = 0 := rfl
/-- Initial value `T_2^{(a,b,c)} = 1`. -/
@[simp, grind =] theorem periodicTrib3_two (a b c : R) : periodicTrib3 a b c 2 = 1 := rfl
/-- Three-step recurrence step for `periodicTrib3` at index `n + 3`. -/
@[simp, grind =] theorem periodicTrib3_add_three (a b c : R) (n : ℕ) :
    periodicTrib3 a b c (n + 3) =
      (if (n + 3) % 3 = 0 then a else if (n + 3) % 3 = 1 then b else c) *
        periodicTrib3 a b c (n + 2) +
      periodicTrib3 a b c (n + 1) + periodicTrib3 a b c n := rfl

/-- Recurrence equation for `periodicTrib3` for `n ≥ 3`. -/
theorem periodicTrib3_of_three_le (a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    periodicTrib3 a b c n =
      (if n % 3 = 0 then a else if n % 3 = 1 then b else c) * periodicTrib3 a b c (n - 1) +
      periodicTrib3 a b c (n - 2) + periodicTrib3 a b c (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; rfl

/-- The `3`-periodic ternary Tribonacci-like sequence `U_n^{(a,b,c)}` starting from `u0, u1, u2`. -/
def periodicTribLike3 (u0 u1 u2 a b c : R) : ℕ → R
  | 0 => u0 | 1 => u1 | 2 => u2
  | n + 3 =>
    (if (n + 3) % 3 = 0 then a else if (n + 3) % 3 = 1 then b else c) *
      periodicTribLike3 u0 u1 u2 a b c (n + 2) +
    periodicTribLike3 u0 u1 u2 a b c (n + 1) + periodicTribLike3 u0 u1 u2 a b c n

/-- Recursive unfolding equation for `periodicTribLike3`. -/
theorem periodicTribLike3_def (u0 u1 u2 a b c : R) (n : ℕ) :
    periodicTribLike3 u0 u1 u2 a b c n = match n with
      | 0 => u0 | 1 => u1 | 2 => u2
      | n + 3 =>
        (if (n + 3) % 3 = 0 then a else if (n + 3) % 3 = 1 then b else c) *
          periodicTribLike3 u0 u1 u2 a b c (n + 2) +
        periodicTribLike3 u0 u1 u2 a b c (n + 1) + periodicTribLike3 u0 u1 u2 a b c n := by
  cases n with
  | zero => rfl
  | succ n => cases n with | zero => rfl | succ n => cases n <;> rfl

/-- Initial value `U_0^{(a,b,c)} = u0`. -/
@[simp, grind =] theorem periodicTribLike3_zero (u0 u1 u2 a b c : R) :
    periodicTribLike3 u0 u1 u2 a b c 0 = u0 := rfl
/-- Initial value `U_1^{(a,b,c)} = u1`. -/
@[simp, grind =] theorem periodicTribLike3_one (u0 u1 u2 a b c : R) :
    periodicTribLike3 u0 u1 u2 a b c 1 = u1 := rfl
/-- Initial value `U_2^{(a,b,c)} = u2`. -/
@[simp, grind =] theorem periodicTribLike3_two (u0 u1 u2 a b c : R) :
    periodicTribLike3 u0 u1 u2 a b c 2 = u2 := rfl
/-- Three-step recurrence step for `periodicTribLike3` at index `n + 3`. -/
@[simp, grind =] theorem periodicTribLike3_add_three (u0 u1 u2 a b c : R) (n : ℕ) :
    periodicTribLike3 u0 u1 u2 a b c (n + 3) =
      (if (n + 3) % 3 = 0 then a else if (n + 3) % 3 = 1 then b else c) *
        periodicTribLike3 u0 u1 u2 a b c (n + 2) +
      periodicTribLike3 u0 u1 u2 a b c (n + 1) + periodicTribLike3 u0 u1 u2 a b c n := rfl

/-- Recurrence equation for `periodicTribLike3` for `n ≥ 3`. -/
theorem periodicTribLike3_of_three_le (u0 u1 u2 a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    periodicTribLike3 u0 u1 u2 a b c n =
      (if n % 3 = 0 then a else if n % 3 = 1 then b else c) *
        periodicTribLike3 u0 u1 u2 a b c (n - 1) +
      periodicTribLike3 u0 u1 u2 a b c (n - 2) + periodicTribLike3 u0 u1 u2 a b c (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; rfl

/-- With initial conditions `(0, 0, 1)`, `periodicTribLike3` reduces to `periodicTrib3`. -/
@[simp, grind =] theorem periodicTribLike3_zero_zero_one_eq_periodicTrib3 (a b c : R) (n : ℕ) :
    periodicTribLike3 0 0 1 a b c n = periodicTrib3 a b c n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 => rfl
    | k + 3 =>
      rw [periodicTribLike3_add_three, periodicTrib3_add_three, ih (k + 2) (by omega),
        ih (k + 1) (by omega), ih k (by omega)]

/-- The general `k`-periodic `k`-nary Fibonacci sequence `\mathfrak{F}_n^{(k)}` over a semiring `R`
using `1`-based parameters `a 1, ..., a k` (`0` for `k = 0`). -/
def periodicKFib (k : ℕ) (a : ℕ → R) (n : ℕ) : R :=
  if _ : k = 0 then 0
  else if n + 1 < k then 0
  else if _ : n + 1 = k then 1
  else
    a ((n % k) + 1) * periodicKFib k a (n - 1) +
      ∑ j ∈ (Finset.Icc 2 k).attach, periodicKFib k a (n - j.1)
termination_by n
decreasing_by
  · omega
  · have := Finset.mem_Icc.mp j.2; omega

/-- Unfolding equation for `periodicKFib`. -/
theorem periodicKFib_def (k : ℕ) (a : ℕ → R) (n : ℕ) :
    periodicKFib k a n =
      if k = 0 then 0 else if n + 1 < k then 0 else if n + 1 = k then 1
      else a ((n % k) + 1) * periodicKFib k a (n - 1) +
        ∑ j ∈ Finset.Icc 2 k, periodicKFib k a (n - j) := by
  rw [periodicKFib]
  by_cases hk : k = 0
  · simp [hk]
  · by_cases hlt : n + 1 < k
    · simp [hk, hlt]
    · by_cases heq : n + 1 = k
      · simp [hk, heq]
      · simp only [hk, hlt, heq, ↓reduceDIte, ↓reduceIte]
        congr 1; exact Finset.sum_attach (Finset.Icc 2 k) fun j ↦ periodicKFib k a (n - j)

/-- At `k = 0`, `periodicKFib 0 a n = 0`. -/
@[simp, grind =] theorem periodicKFib_zero_left (a : ℕ → R) (n : ℕ) : periodicKFib 0 a n = 0 := by
  rw [periodicKFib_def]; simp
/-- For `n + 1 < k`, `periodicKFib k a n = 0`. -/
@[simp, grind =] theorem periodicKFib_of_lt (a : ℕ → R) {k n : ℕ} (hn : n + 1 < k) :
    periodicKFib k a n = 0 := by rw [periodicKFib_def]; simp [show k ≠ 0 by omega, hn]
/-- At `n = k - 1` (`1 ≤ k`), `periodicKFib k a (k - 1) = 1`. -/
theorem periodicKFib_pred (a : ℕ → R) {k : ℕ} (hk : 1 ≤ k) : periodicKFib k a (k - 1) = 1 := by
  rw [periodicKFib_def]; simp [show k ≠ 0 by omega, show k - 1 + 1 = k by omega]
/-- Recurrence equation for `periodicKFib` when `1 ≤ k` and `k ≤ n`. -/
theorem periodicKFib_of_le (a : ℕ → R) {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    periodicKFib k a n =
      a ((n % k) + 1) * periodicKFib k a (n - 1) +
        ∑ j ∈ Finset.Icc 2 k, periodicKFib k a (n - j) := by
  rw [periodicKFib_def]
  simp [show k ≠ 0 by omega, show ¬ (n + 1 < k) by omega, show ¬ (n + 1 = k) by omega]

/-- The general `k`-periodic `k`-nary Fibonacci-like sequence `\mathfrak{G}_n^{(k)}` with initial
values `g 0, ..., g (k - 1)` and `1`-based parameters `a 1, ..., a k` (`0` for `k = 0`). -/
def periodicKFibLike (k : ℕ) (g a : ℕ → R) (n : ℕ) : R :=
  if _ : k = 0 then 0
  else if _ : n < k then g n
  else
    a ((n % k) + 1) * periodicKFibLike k g a (n - 1) +
      ∑ j ∈ (Finset.Icc 2 k).attach, periodicKFibLike k g a (n - j.1)
termination_by n
decreasing_by
  · omega
  · have := Finset.mem_Icc.mp j.2; omega

/-- Unfolding equation for `periodicKFibLike`. -/
theorem periodicKFibLike_def (k : ℕ) (g a : ℕ → R) (n : ℕ) :
    periodicKFibLike k g a n =
      if k = 0 then 0 else if n < k then g n
      else a ((n % k) + 1) * periodicKFibLike k g a (n - 1) +
        ∑ j ∈ Finset.Icc 2 k, periodicKFibLike k g a (n - j) := by
  rw [periodicKFibLike]
  by_cases hk : k = 0
  · simp [hk]
  · by_cases hlt : n < k
    · simp [hk, hlt]
    · simp only [hk, hlt, ↓reduceDIte, ↓reduceIte]
      congr 1; exact Finset.sum_attach (Finset.Icc 2 k) fun j ↦ periodicKFibLike k g a (n - j)

/-- At `k = 0`, `periodicKFibLike 0 g a n = 0`. -/
@[simp, grind =] theorem periodicKFibLike_zero_left (g a : ℕ → R) (n : ℕ) :
    periodicKFibLike 0 g a n = 0 := by rw [periodicKFibLike_def]; simp
/-- For `n < k`, `periodicKFibLike k g a n = g n`. -/
@[simp, grind =] theorem periodicKFibLike_of_lt (g a : ℕ → R) {k n : ℕ} (hn : n < k) :
    periodicKFibLike k g a n = g n := by rw [periodicKFibLike_def]; simp [show k ≠ 0 by omega, hn]
/-- Recurrence equation for `periodicKFibLike` when `1 ≤ k` and `k ≤ n`. -/
theorem periodicKFibLike_of_le (g a : ℕ → R) {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    periodicKFibLike k g a n =
      a ((n % k) + 1) * periodicKFibLike k g a (n - 1) +
        ∑ j ∈ Finset.Icc 2 k, periodicKFibLike k g a (n - j) := by
  rw [periodicKFibLike_def]; simp [show k ≠ 0 by omega, show ¬ (n < k) by omega]

/-- Predicate characterizing sequences satisfying the `k`-periodic `k`-nary recurrence (`n ≥ k`). -/
def IsPeriodicKFibLike (k : ℕ) (a G : ℕ → R) : Prop :=
  ∀ n, k ≤ n → G n = a ((n % k) + 1) * G (n - 1) + ∑ j ∈ Finset.Icc 2 k, G (n - j)
/-- Definitional unfolding of `IsPeriodicKFibLike`. -/
theorem IsPeriodicKFibLike_def (k : ℕ) (a G : ℕ → R) :
    IsPeriodicKFibLike k a G =
      ∀ n, k ≤ n → G n = a ((n % k) + 1) * G (n - 1) + ∑ j ∈ Finset.Icc 2 k, G (n - j) := rfl
/-- Logical equivalence characterization of `IsPeriodicKFibLike`. -/
@[simp, grind =] theorem isPeriodicKFibLike_iff (k : ℕ) (a G : ℕ → R) :
    IsPeriodicKFibLike k a G ↔
      ∀ n, k ≤ n → G n = a ((n % k) + 1) * G (n - 1) + ∑ j ∈ Finset.Icc 2 k, G (n - j) :=
  Iff.rfl

/-- For `1 ≤ k`, every `G` satisfying `IsPeriodicKFibLike k a G` agrees with `periodicKFibLike`. -/
theorem IsPeriodicKFibLike.eq_periodicKFibLike {k : ℕ} {a G : ℕ → R} (hk : 1 ≤ k)
    (hG : IsPeriodicKFibLike k a G) (n : ℕ) : G n = periodicKFibLike k G a n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : m < k
    · rw [periodicKFibLike_of_lt G a hlt]
    · rw [hG m (by omega), periodicKFibLike_of_le G a hk (by omega), ih (m - 1) (by omega)]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ ih (m - j) (by have := (Finset.mem_Icc.mp hj).1; omega)

private def basisInit (r : ℕ) : ℕ → R := fun i ↦ if i = r then 1 else 0

private theorem periodicKFibLike_congr {k : ℕ} {g₁ g₂ a₁ a₂ : ℕ → R}
    (hg : ∀ i < k, g₁ i = g₂ i) (ha : ∀ i, 1 ≤ i → i ≤ k → a₁ i = a₂ i) (n : ℕ) :
    periodicKFibLike k g₁ a₁ n = periodicKFibLike k g₂ a₂ n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [periodicKFibLike_def k g₁ a₁ m, periodicKFibLike_def k g₂ a₂ m]
    split_ifs with hk0 hlt
    · rfl
    · exact hg m hlt
    · have hmod : m % k < k := Nat.mod_lt m (by omega)
      rw [ha ((m % k) + 1) (by omega) (by omega), ih (m - 1) (by omega)]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ ih (m - j) (by have := (Finset.mem_Icc.mp hj).1; omega)

private theorem periodicKFib_eq_periodicKFibLike_basis {k : ℕ} (hk : 1 ≤ k) (a : ℕ → R) (n : ℕ) :
    periodicKFib k a n = periodicKFibLike k (basisInit (k - 1)) a n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : m < k
    · rw [periodicKFibLike_of_lt _ a hlt]
      by_cases heq : m = k - 1
      · subst heq; simp [basisInit, periodicKFib_pred a hk]
      · rw [periodicKFib_of_lt a (by omega)]; simp [basisInit, heq]
    · rw [periodicKFib_of_le a hk (by omega), periodicKFibLike_of_le _ a hk (by omega),
        ih (m - 1) (by omega)]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ ih (m - j) (by have := (Finset.mem_Icc.mp hj).1; omega)

/-- Semiring homomorphisms preserve `periodicKFibLike`. -/
theorem map_periodicKFibLike {S : Type*} [Semiring S] (f : R →+* S) (k : ℕ) (g a : ℕ → R)
    (n : ℕ) :
    f (periodicKFibLike k g a n) = periodicKFibLike k (fun i ↦ f (g i)) (fun i ↦ f (a i)) n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [periodicKFibLike_def k g a m, periodicKFibLike_def k (fun i ↦ f (g i)) (fun i ↦ f (a i)) m]
    split_ifs
    · simp
    · rfl
    · rename_i hk0 hlt
      rw [map_add, map_mul, map_sum, ih (m - 1) (by omega)]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ ih (m - j) (by have := (Finset.mem_Icc.mp hj).1; omega)

/-- Semiring homomorphisms preserve `periodicKFib`. -/
theorem map_periodicKFib {S : Type*} [Semiring S] (f : R →+* S) (k : ℕ) (a : ℕ → R) (n : ℕ) :
    f (periodicKFib k a n) = periodicKFib k (fun i ↦ f (a i)) n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [periodicKFib_eq_periodicKFibLike_basis hk, map_periodicKFibLike,
      periodicKFib_eq_periodicKFibLike_basis hk]
    refine periodicKFibLike_congr (fun i _ ↦ ?_) (fun _ _ _ ↦ rfl) n
    by_cases h : i = k - 1 <;> simp [basisInit, h]

private theorem periodicKFibLike_zero_init (k : ℕ) (a : ℕ → R) (n : ℕ) :
    periodicKFibLike k (fun _ ↦ (0 : R)) a n = 0 := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [periodicKFibLike_def]
    split_ifs with hk0 hlt
    · rfl
    · rfl
    · rw [ih (m - 1) (by omega), mul_zero, zero_add]
      exact Finset.sum_eq_zero fun j hj ↦ ih (m - j) (by have := (Finset.mem_Icc.mp hj).1; omega)

private theorem periodicKFibLike_add_init (k : ℕ) (g₁ g₂ a : ℕ → R) (n : ℕ) :
    periodicKFibLike k (fun i ↦ g₁ i + g₂ i) a n =
      periodicKFibLike k g₁ a n + periodicKFibLike k g₂ a n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [periodicKFibLike_def k (fun i ↦ g₁ i + g₂ i) a m, periodicKFibLike_def k g₁ a m,
      periodicKFibLike_def k g₂ a m]
    split_ifs with hk0 hlt
    · simp
    · rfl
    · rw [ih (m - 1) (by omega), mul_add]
      have hsum : (∑ j ∈ Finset.Icc 2 k, periodicKFibLike k (fun i ↦ g₁ i + g₂ i) a (m - j)) =
          (∑ j ∈ Finset.Icc 2 k, periodicKFibLike k g₁ a (m - j)) +
            (∑ j ∈ Finset.Icc 2 k, periodicKFibLike k g₂ a (m - j)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦
          ih (m - j) (by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [hsum]; abel

private theorem periodicKFibLike_succ_eq_shift {k : ℕ} (hk : 1 ≤ k) (g a : ℕ → R) (n : ℕ) :
    periodicKFibLike k g a (n + 1) =
      periodicKFibLike k (fun i ↦ periodicKFibLike k g a (i + 1)) (shiftParams k 1 a) n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : m < k
    · rw [periodicKFibLike_of_lt _ _ hlt]
    · rw [periodicKFibLike_of_le (n := m + 1) g a hk (by omega),
        periodicKFibLike_of_le (n := m) _ _ hk (by omega)]
      have hmod : shiftParams k 1 a ((m % k) + 1) = a (((m + 1) % k) + 1) := by
        simp only [shiftParams_apply, Nat.add_sub_cancel, Nat.mod_add_mod]
      rw [hmod, ← ih (m - 1) (by omega), show m - 1 + 1 = m by omega]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj2, hjk⟩
      rw [← ih (m - j) (by omega), show m - j + 1 = m + 1 - j by omega]

private theorem periodicKFibLike_basisInit_k {k r : ℕ} (hk : 2 ≤ k) (hr : r < k - 1)
    (a : ℕ → R) : periodicKFibLike k (basisInit (R := R) r) a k = 1 := by
  rw [periodicKFibLike_of_le _ a (by omega) le_rfl, periodicKFibLike_of_lt _ a (by omega)]
  simp only [basisInit, show k - 1 ≠ r by omega, ↓reduceIte, mul_zero, zero_add]
  rw [Finset.sum_eq_single (k - r)]
  · rw [periodicKFibLike_of_lt _ a (by omega)]; simp [basisInit, show k - (k - r) = r by omega]
  · intro j hj hjne
    rcases Finset.mem_Icc.mp hj with ⟨hj2, _⟩
    rw [periodicKFibLike_of_lt _ a (by omega)]; simp [basisInit, show k - j ≠ r by omega]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot

private theorem periodicKFibLike_basisInit_succ {k r : ℕ} (hk : 2 ≤ k) (hr : r < k - 1)
    (a : ℕ → R) {i : ℕ} (hi : i < k) :
    periodicKFibLike k (basisInit (R := R) r) a (i + 1) =
      (if r = 0 then 0 else basisInit (r - 1) i) + basisInit (k - 1) i := by
  by_cases hik : i + 1 < k
  · rw [periodicKFibLike_of_lt _ a hik]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp [basisInit, show i ≠ k - 1 by omega]
    · simp [basisInit, show i ≠ k - 1 by omega, hr0.ne', show (i + 1 = r) ↔ (i = r - 1) by omega]
  · obtain rfl : i = k - 1 := by omega
    rw [show k - 1 + 1 = k by omega, periodicKFibLike_basisInit_k hk hr a]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp [basisInit]
    · simp [basisInit, hr0.ne', show k - 1 ≠ r - 1 by omega]

private theorem periodicKFibLike_basisInit_eq_sum {k r : ℕ} (hk : 2 ≤ k) (hr : r < k - 1) :
    ∀ (a : ℕ → R) (n : ℕ), r + 1 ≤ n →
      periodicKFibLike k (basisInit (R := R) r) a n =
        ∑ j ∈ Finset.Icc 0 r, periodicKFib k (shiftParams k (j + 1) a) (n - 1 - j) := by
  induction r with
  | zero =>
    intro a n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [periodicKFibLike_succ_eq_shift (by omega) _ a m,
      periodicKFibLike_congr (g₂ := basisInit (k - 1))
        (fun i hi ↦ by simpa using periodicKFibLike_basisInit_succ hk hr a hi) (fun _ _ _ ↦ rfl) m,
      ← periodicKFib_eq_periodicKFibLike_basis (by omega)]; simp
  | succ r' ih =>
    intro a n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [periodicKFibLike_succ_eq_shift (by omega) _ a m,
      periodicKFibLike_congr (g₂ := fun i ↦ basisInit r' i + basisInit (k - 1) i)
        (fun i hi ↦ by simpa using periodicKFibLike_basisInit_succ hk hr a hi) (fun _ _ _ ↦ rfl) m,
      periodicKFibLike_add_init, ← periodicKFib_eq_periodicKFibLike_basis (by omega),
      ih (by omega) (shiftParams k 1 a) m (by omega)]
    have hbij : (∑ j ∈ Finset.Icc 0 r',
        periodicKFib k (shiftParams k (j + 1) (shiftParams k 1 a)) (m - 1 - j)) =
        ∑ j ∈ Finset.Icc 1 (r' + 1), periodicKFib k (shiftParams k (j + 1) a) (m - j) := by
      refine Finset.sum_nbij (· + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by dsimp only at h; omega)
        (fun j hj ↦ ?_) (fun j _ ↦ ?_)
      · rcases Finset.mem_Icc.mp hj with ⟨h0, h1⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_Icc.mp hj with ⟨h0, h1⟩
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · rw [shiftParams_shiftParams, show m - (j + 1) = m - 1 - j by omega]
    rw [hbij, add_comm, show Finset.Icc 0 (r' + 1) = insert 0 (Finset.Icc 1 (r' + 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    simp

/-- Specialization bridge identifying `periodicKFibLike 2` with `periodicFibLike2`. -/
theorem periodicKFibLike_two_eq_periodicFibLike2 (A B a b : R) (n : ℕ) :
    periodicKFibLike 2 (fun i ↦ if i = 0 then A else B) (fun i ↦ if i = 1 then a else b) n =
      periodicFibLike2 A B a b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [periodicKFibLike_of_le _ _ (by omega) (by omega), periodicFibLike2_add_two]
    simp only [Finset.Icc_self, Finset.sum_singleton, show m + 2 - 2 = m by omega,
      show m + 2 - 1 = m + 1 by omega, ih0, ih1, Nat.even_iff]
    by_cases h : (m + 2) % 2 = 0 <;> simp [h]

/-- Specialization bridge identifying `periodicKFib 2` with `periodicFib2`. -/
theorem periodicKFib_two_eq_periodicFib2 (a b : R) (n : ℕ) :
    periodicKFib 2 (fun i ↦ if i = 1 then a else b) n = periodicFib2 a b n := by
  rw [periodicKFib_eq_periodicKFibLike_basis (by omega),
    ← periodicFibLike2_zero_one_eq_periodicFib2, ← periodicKFibLike_two_eq_periodicFibLike2]
  refine periodicKFibLike_congr (fun i hi ↦ ?_) (fun _ _ _ ↦ rfl) n
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [basisInit]

/-- Specialization bridge identifying `periodicKFibLike 3` with `periodicTribLike3`. -/
theorem periodicKFibLike_three_eq_periodicTribLike3 (u0 u1 u2 a b c : R) (n : ℕ) :
    periodicKFibLike 3 (fun i ↦ if i = 0 then u0 else if i = 1 then u1 else u2)
      (fun i ↦ if i = 1 then a else if i = 2 then b else c) n =
      periodicTribLike3 u0 u1 u2 a b c n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 => simp
    | k + 3 =>
      rw [periodicKFibLike_of_le _ _ (by omega) (by omega), periodicTribLike3_add_three,
        show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide)]
      simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
        show k + 3 - 3 = k by omega, ih (k + 2) (by omega), ih (k + 1) (by omega),
        ih k (by omega), ← add_assoc]
      rcases (show (k + 3) % 3 = 0 ∨ (k + 3) % 3 = 1 ∨ (k + 3) % 3 = 2 by omega) with
        h | h | h <;> simp [h]

/-- Specialization bridge identifying `periodicKFib 3` with `periodicTrib3`. -/
theorem periodicKFib_three_eq_periodicTrib3 (a b c : R) (n : ℕ) :
    periodicKFib 3 (fun i ↦ if i = 1 then a else if i = 2 then b else c) n =
      periodicTrib3 a b c n := by
  rw [periodicKFib_eq_periodicKFibLike_basis (by omega),
    ← periodicTribLike3_zero_zero_one_eq_periodicTrib3,
    ← periodicKFibLike_three_eq_periodicTribLike3]
  refine periodicKFibLike_congr (fun i hi ↦ ?_) (fun _ _ _ ↦ rfl) n
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [basisInit]

end SemiringK

section CommSemiringK

variable {R : Type*} [CommSemiring R]

private theorem periodicKFibLike_mul_init (k : ℕ) (c : R) (g a : ℕ → R) (n : ℕ) :
    periodicKFibLike k (fun i ↦ c * g i) a n = c * periodicKFibLike k g a n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [periodicKFibLike_def k (fun i ↦ c * g i) a m, periodicKFibLike_def k g a m]
    split_ifs with hk0 hlt
    · simp
    · rfl
    · rw [ih (m - 1) (by omega)]
      have hsum : (∑ j ∈ Finset.Icc 2 k, periodicKFibLike k (fun i ↦ c * g i) a (m - j)) =
          c * ∑ j ∈ Finset.Icc 2 k, periodicKFibLike k g a (m - j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦
          ih (m - j) (by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [hsum]; ring

private theorem periodicKFibLike_sum_init (k : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℕ → R)
    (a : ℕ → R) (n : ℕ) :
    periodicKFibLike k (fun i ↦ ∑ r ∈ s, f r i) a n =
      ∑ r ∈ s, periodicKFibLike k (f r) a n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using periodicKFibLike_zero_init (R := R) k a n
  | @insert x s' hx ihs =>
    have hfun : (fun i ↦ ∑ r ∈ insert x s', f r i) = fun i ↦ f x i + ∑ r ∈ s', f r i := by
      ext i; exact Finset.sum_insert hx
    rw [hfun, periodicKFibLike_add_init, Finset.sum_insert hx, ihs]

/-- General basis decomposition of `periodicKFibLike k g a n` for `2 ≤ k` and `k - 1 ≤ n` in terms
of `periodicKFib` evaluated at cyclic parameter shifts `shiftParams k j a`. -/
theorem periodicKFibLike_eq_sum_periodicKFib_of_pred_le {k : ℕ} (hk : 2 ≤ k) (g a : ℕ → R)
    {n : ℕ} (hn : k - 1 ≤ n) :
    periodicKFibLike k g a n =
      g 0 * periodicKFib k (shiftParams k 1 a) (n - 1) +
      (∑ m ∈ Finset.range (k - 2),
        g (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
          periodicKFib k (shiftParams k (j + 1) a) (n - 1 - j)) +
      g (k - 1) * periodicKFib k a n := by
  have hdecomp : periodicKFibLike k g a n =
      periodicKFibLike k (fun i ↦ ∑ r ∈ Finset.range k, g r * basisInit r i) a n := by
    refine periodicKFibLike_congr (fun i hi ↦ ?_) (fun _ _ _ ↦ rfl) n
    rw [Finset.sum_eq_single i]
    · simp [basisInit]
    · intro r _ hne; simp [basisInit, hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  rw [hdecomp, periodicKFibLike_sum_init]
  have hlin : (∑ r ∈ Finset.range k, periodicKFibLike k (fun i ↦ g r * basisInit r i) a n) =
      ∑ r ∈ Finset.range k, g r * periodicKFibLike k (basisInit r) a n :=
    Finset.sum_congr rfl fun r _ ↦ periodicKFibLike_mul_init k (g r) (basisInit r) a n
  have hr1 : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
  have hr2 : Finset.range (k - 1) = Finset.range ((k - 2) + 1) := by congr 1; omega
  rw [hlin, hr1, Finset.sum_range_succ, ← periodicKFib_eq_periodicKFibLike_basis (by omega)]
  congr 1
  rw [hr2, Finset.sum_range_succ']
  have h0 := periodicKFibLike_basisInit_eq_sum (R := R) hk (r := 0) (by omega) a n (by omega)
  simp only [Finset.Icc_self, Finset.sum_singleton, zero_add, tsub_zero] at h0
  rw [h0, add_comm]; congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m < k - 2 := Finset.mem_range.mp hm
  rw [periodicKFibLike_basisInit_eq_sum hk (by omega) a n (by omega)]

/-- General basis decomposition of `periodicKFibLike k g a n` for `2 ≤ k` and `k ≤ n`. -/
theorem periodicKFibLike_eq_sum_periodicKFib {k : ℕ} (hk : 2 ≤ k) (g a : ℕ → R) {n : ℕ}
    (hn : k ≤ n) :
    periodicKFibLike k g a n =
      g 0 * periodicKFib k (shiftParams k 1 a) (n - 1) +
      (∑ m ∈ Finset.range (k - 2),
        g (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
          periodicKFib k (shiftParams k (j + 1) a) (n - 1 - j)) +
      g (k - 1) * periodicKFib k a n :=
  periodicKFibLike_eq_sum_periodicKFib_of_pred_le hk g a (by omega)

/-- General basis decomposition for any `G` satisfying `IsPeriodicKFibLike k a G` (`2 ≤ k`,
`k - 1 ≤ n`). -/
theorem IsPeriodicKFibLike.eq_sum_periodicKFib_of_pred_le {k : ℕ} (hk : 2 ≤ k) {a G : ℕ → R}
    (hG : IsPeriodicKFibLike k a G) {n : ℕ} (hn : k - 1 ≤ n) :
    G n =
      G 0 * periodicKFib k (shiftParams k 1 a) (n - 1) +
      (∑ m ∈ Finset.range (k - 2),
        G (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
          periodicKFib k (shiftParams k (j + 1) a) (n - 1 - j)) +
      G (k - 1) * periodicKFib k a n := by
  rw [hG.eq_periodicKFibLike (by omega) n,
    periodicKFibLike_eq_sum_periodicKFib_of_pred_le hk G a hn]

/-- General basis decomposition for any `G` satisfying `IsPeriodicKFibLike k a G` (`2 ≤ k`,
`k ≤ n`). -/
theorem IsPeriodicKFibLike.eq_sum_periodicKFib {k : ℕ} (hk : 2 ≤ k) {a G : ℕ → R}
    (hG : IsPeriodicKFibLike k a G) {n : ℕ} (hn : k ≤ n) :
    G n =
      G 0 * periodicKFib k (shiftParams k 1 a) (n - 1) +
      (∑ m ∈ Finset.range (k - 2),
        G (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
          periodicKFib k (shiftParams k (j + 1) a) (n - 1 - j)) +
      G (k - 1) * periodicKFib k a n :=
  hG.eq_sum_periodicKFib_of_pred_le hk (by omega)

/-- Basis decomposition of `periodicTribLike3` (`2 ≤ n`) in terms of `periodicTrib3` at cyclic
permutations of `(a, b, c)`. -/
theorem periodicTribLike3_eq_add_mul_periodicTrib3 (u0 u1 u2 a b c : R) {n : ℕ} (hn : 2 ≤ n) :
    periodicTribLike3 u0 u1 u2 a b c n =
      u0 * periodicTrib3 b c a (n - 1) +
        u1 * (periodicTrib3 b c a (n - 1) + periodicTrib3 c a b (n - 2)) +
        u2 * periodicTrib3 a b c n := by
  let p : ℕ → R := fun i ↦ if i = 1 then a else if i = 2 then b else c
  rw [← periodicKFibLike_three_eq_periodicTribLike3,
    periodicKFibLike_eq_sum_periodicKFib_of_pred_le (by omega) _ p (by omega)]
  have hs : ∀ (q : ℕ → R) (x y z : R), q 1 = x → q 2 = y → q 3 = z →
      ∀ m, periodicKFib 3 q m = periodicTrib3 x y z m := fun q x y z h1 h2 h3 m ↦ by
    rw [periodicKFib_eq_periodicKFibLike_basis (by omega), ← periodicKFib_three_eq_periodicTrib3,
      periodicKFib_eq_periodicKFibLike_basis (by omega)]
    refine periodicKFibLike_congr (fun _ _ ↦ rfl) (fun i hi1 hi3 ↦ ?_) m
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> simp [h1, h2, h3]
  rw [show 3 - 2 = 1 from rfl, show 3 - 1 = 2 from rfl, Finset.range_one, Finset.sum_singleton,
    zero_add, show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide)]
  simp only [zero_add, tsub_zero, hs (shiftParams 3 1 p) b c a (by simp [p]) (by simp [p])
      (by simp [p]), hs (shiftParams 3 2 p) c a b (by simp [p]) (by simp [p]) (by simp [p]), p,
    periodicKFib_three_eq_periodicTrib3, show n - 1 - 1 = n - 2 by omega]
  simp

end CommSemiringK

end Papers.arxiv_1503_05305
