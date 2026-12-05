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
# Higher-Order Fibonacci, Fibonacci-Like, and Horadam Sequences

This module formalizes under standard Lean axioms the algebraic recurrence theory of
higher-order Fibonacci, Fibonacci-like, Horadam, and Horadam-like sequences from Sections 1 and 2
of Jerico B. Bacani and Julius Fergy T. Rabago, *"On Generalized Fibonacci Numbers"*
(`arXiv:1503.05305v1`).

Starting from the canonical basis expansion of second-order Fibonacci-type recurrences and its
specialization to Lucas numbers, we define the `k`-generalized Fibonacci (`k`-nacci) sequence
`kGenFib`, general `k`-generalized Fibonacci-like sequences `kGenFibLike` (`IsKGenFibLike`), the
weighted `k`-generalized Horadam sequence `kHoradam`, and `k`-generalized Horadam-like sequences
`kHoradamLike` (`IsKHoradamLike`). Using the companion-shift action on initial windows, we prove
the canonical basis expansion expressing every `k`-Horadam-like sequence in terms of `kHoradam`
and deduce the `k`-Fibonacci basis expansion for `k`-Fibonacci-like sequences over arbitrary
semirings, together with positivity, monotonicity, initial power-of-two regimes, concrete table
evaluations for Fibonacci, Tribonacci, Tetranacci, and Pentanacci numbers, and a bridge to
`LinearRecurrence` and its characteristic polynomial.

## Main declarations

* `Papers.arxiv_1503_05305.fib_basis_expansion`,
  `Papers.arxiv_1503_05305.horadam_lucas_eq_two_mul_fib_add_fib`,
  `Papers.arxiv_1503_05305.lucasV_one_neg_one_eq_two_mul_fib_add_fib`: canonical two-term
  Fibonacci basis expansion for second-order sequences and `L_n = 2 F_{n - 1} + F_n`.
* `Papers.arxiv_1503_05305.kGenFib`, `Papers.arxiv_1503_05305.kGenFib_succ_add`,
  `Papers.arxiv_1503_05305.kGenFib_eq_fib`, `Papers.arxiv_1503_05305.kGenFib_eq_two_pow`,
  `Papers.arxiv_1503_05305.kGenFib_two_mul_sub_one`, `Papers.arxiv_1503_05305.kGenFib_two_mul`,
  `Papers.arxiv_1503_05305.kGenFib_pos`, `Papers.arxiv_1503_05305.kGenFib_mono`:
  the `k`-generalized Fibonacci sequence, its two-term telescoping recurrence, powers-of-two
  initial regime, positivity, monotonicity, and Fibonacci/Tribonacci/Tetranacci/Pentanacci tables.
* `Papers.arxiv_1503_05305.kGenFibLike`, `Papers.arxiv_1503_05305.IsKGenFibLike`,
  `Papers.arxiv_1503_05305.shiftFibInit`, `Papers.arxiv_1503_05305.kGenFibLike_succ`,
  `Papers.arxiv_1503_05305.IsKGenFibLike.pos_of_ge`: `k`-generalized Fibonacci-like sequences,
  functoriality, linearity, companion shift, and strict positivity on `ℕ`.
* `Papers.arxiv_1503_05305.kHoradam`, `Papers.arxiv_1503_05305.kHoradamLike`,
  `Papers.arxiv_1503_05305.IsKHoradamLike`, `Papers.arxiv_1503_05305.shiftHoradamInit`,
  `Papers.arxiv_1503_05305.kHoradamLike_succ`,
  `Papers.arxiv_1503_05305.kHoradam_ones_eq_kGenFib`,
  `Papers.arxiv_1503_05305.kHoradamLike_ones_eq_kGenFibLike`,
  `Papers.arxiv_1503_05305.kHoradam_two_eq_horadam`,
  `Papers.arxiv_1503_05305.kHoradamLike_two_eq_horadam`,
  `Papers.arxiv_1503_05305.kHoradam_pos`, `Papers.arxiv_1503_05305.kHoradamLike_pos`:
  `k`-generalized Horadam and Horadam-like sequences, specializations at unit weights and order
  two, companion shift, and strict positivity.
* `Papers.arxiv_1503_05305.eq_sum_kGenFib_of_rec`,
  `Papers.arxiv_1503_05305.IsKGenFibLike.eq_sum_kGenFib`,
  `Papers.arxiv_1503_05305.eq_sum_kHoradam_of_rec`,
  `Papers.arxiv_1503_05305.IsKHoradamLike.eq_sum_kHoradam`: canonical basis expansions of
  `k`-Fibonacci-like sequences in terms of `kGenFib` and of `k`-Horadam-like sequences in terms of
  `kHoradam`.
* `Papers.arxiv_1503_05305.kHoradamRecurrence`,
  `Papers.arxiv_1503_05305.isSolution_kHoradamRecurrence_kHoradam`,
  `Papers.arxiv_1503_05305.isSolution_kHoradamRecurrence_kHoradamLike`,
  `Papers.arxiv_1503_05305.charPoly_kHoradamRecurrence`: realization as a `LinearRecurrence`
  and explicit characteristic polynomial formula.

## Source correspondence

* `arXiv:1503.05305v1`, Section 1: Eqs. (1)--(2) and `L_n = 2 F_{n - 1} + F_n`
  (`fib_succ_eq_add_pred`, `fib_basis_expansion`, `horadam_lucas_eq_two_mul_fib_add_fib`,
  `lucasV_one_neg_one_eq_two_mul_fib_add_fib`).
* `arXiv:1503.05305v1`, Section 2: Definition 2.1 (Eqs. (3)--(4)) and `k = 2, 3, 4, 5` table
  (`kGenFib`, `kGenFibLike`, `IsKGenFibLike`, `kGenFib_eq_fib`, `kGenFib_two_table`,
  `kGenFib_three_table`, `kGenFib_four_table`, `kGenFib_five_table`); Theorem 2.2 (Eq. (5))
  (`eq_sum_kGenFib_of_rec`, `eq_sum_kGenFib_of_rec_of_le`, `kGenFibLike_eq_sum_kGenFib`,
  `IsKGenFibLike.eq_sum_kGenFib`); Definition 2.4 (Eq. (6)) (`kHoradam`, `kHoradamLike`,
  `IsKHoradamLike`, `kHoradam_two_eq_horadam`, `kHoradamLike_two_eq_horadam`,
  `kHoradam_ones_eq_kGenFib`, `kHoradamLike_ones_eq_kGenFibLike`); Theorem 2.5 (Eq. (7))
  (`eq_sum_kHoradam_of_rec`, `eq_sum_kHoradam_of_rec_of_pred_le`, `kHoradamLike_eq_sum_kHoradam`,
  `IsKHoradamLike.eq_sum_kHoradam`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1503_05305

/-! ### Classical Fibonacci and Lucas basis expansions -/

/-- For `n ≥ 1`, `Nat.fib (n + 1) = Nat.fib n + Nat.fib (n - 1)`. -/
theorem fib_succ_eq_add_pred {n : ℕ} (hn : 1 ≤ n) :
    Nat.fib (n + 1) = Nat.fib n + Nat.fib (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Nat.fib_add_two, add_comm]

/-- Canonical basis expansion for second-order Fibonacci-type recurrences over any semiring `R`:
if `S n = S (n - 1) + S (n - 2)` for all `n ≥ 2`, then
`S n = S 1 * (Nat.fib n : R) + S 0 * (Nat.fib (n - 1) : R)` for all `n ≥ 1`. -/
theorem fib_basis_expansion {R : Type*} [Semiring R] {S : ℕ → R}
    (hS : ∀ n, 2 ≤ n → S n = S (n - 1) + S (n - 2)) {n : ℕ} (hn : 1 ≤ n) :
    S n = S 1 * (Nat.fib n : R) + S 0 * (Nat.fib (n - 1) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rw [hS 2 (le_refl 2)]; simp
  | more m ih0 ih1 =>
    have hfib1 : (Nat.fib (m + 2) : R) + (Nat.fib (m + 1) : R) = (Nat.fib (m + 3) : R) := by
      rw [← Nat.cast_add, add_comm, ← Nat.fib_add_two]
    have hfib0 : (Nat.fib (m + 1) : R) + (Nat.fib m : R) = (Nat.fib (m + 2) : R) := by
      rw [← Nat.cast_add, add_comm, ← Nat.fib_add_two]
    have hrec : S (m + 3) = S (m + 2) + S (m + 1) := hS (m + 3) (by omega)
    have ih1' : S (m + 2) = S 1 * (Nat.fib (m + 2) : R) + S 0 * (Nat.fib (m + 1) : R) := ih1
    have ih0' : S (m + 1) = S 1 * (Nat.fib (m + 1) : R) + S 0 * (Nat.fib m : R) := ih0
    rw [hrec, ih1', ih0']
    calc
      (S 1 * (Nat.fib (m + 2) : R) + S 0 * (Nat.fib (m + 1) : R)) +
          (S 1 * (Nat.fib (m + 1) : R) + S 0 * (Nat.fib m : R)) =
          S 1 * ((Nat.fib (m + 2) : R) + (Nat.fib (m + 1) : R)) +
            S 0 * ((Nat.fib (m + 1) : R) + (Nat.fib m : R)) := by
        simp only [mul_add, add_assoc, add_left_comm]
      _ = S 1 * (Nat.fib (m + 3) : R) + S 0 * (Nat.fib (m + 3 - 1) : R) := by rw [hfib1, hfib0]; rfl

/-- Expansion of the Lucas sequence `LinearRecurrence.horadam 2 1 1 1` in the canonical Fibonacci
basis over any semiring `R`: `L_n = 2 * F_{n - 1} + F_n` for all `n ≥ 1`. -/
theorem horadam_lucas_eq_two_mul_fib_add_fib {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    LinearRecurrence.horadam (2 : R) 1 1 1 n = 2 * (Nat.fib (n - 1) : R) + (Nat.fib n : R) := by
  have hrec : ∀ m, 2 ≤ m → LinearRecurrence.horadam (2 : R) 1 1 1 m =
      LinearRecurrence.horadam (2 : R) 1 1 1 (m - 1) +
        LinearRecurrence.horadam (2 : R) 1 1 1 (m - 2) := by
    intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp
  rw [fib_basis_expansion hrec hn, LinearRecurrence.horadam_zero, LinearRecurrence.horadam_one,
    one_mul, add_comm]

/-- Expansion of `LinearRecurrence.lucasV 1 (-1)` in terms of `Nat.fib` over any commutative ring
`R`: `V_n(1, -1) = 2 * F_{n - 1} + F_n` for all `n ≥ 1`. -/
theorem lucasV_one_neg_one_eq_two_mul_fib_add_fib {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    LinearRecurrence.lucasV (1 : R) (-1) n = 2 * (Nat.fib (n - 1) : R) + (Nat.fib n : R) := by
  rw [← LinearRecurrence.horadam_two_eq_lucasV, horadam_lucas_eq_two_mul_fib_add_fib hn]

/-! ### `k`-generalized Fibonacci (`k`-nacci) numbers -/

/-- The `k`-generalized Fibonacci (`k`-step Fibonacci or `k`-nacci) sequence `F_n^{(k)}`, defined
by `0` when `k = 0` or `n + 1 < k`, `1` when `n + 1 = k`, and
`∑ i ∈ Finset.Icc 1 k, kGenFib k (n - i)` for `1 ≤ k ≤ n`. -/
def kGenFib (k n : ℕ) : ℕ :=
  if _hk : k = 0 then 0 else if _hlt : n + 1 < k then 0 else if _heq : n + 1 = k then 1
  else ∑ i ∈ (Finset.Icc 1 k).attach, kGenFib k (n - i.1)
termination_by n
decreasing_by have := Finset.mem_Icc.mp i.2; omega

/-- Explicit recursive unfolding formula for `kGenFib`. -/
theorem kGenFib_def (k n : ℕ) :
    kGenFib k n = if k = 0 then 0 else if n + 1 < k then 0 else if n + 1 = k then 1
      else ∑ i ∈ Finset.Icc 1 k, kGenFib k (n - i) := by
  rw [kGenFib.eq_def]
  split_ifs <;> [rfl; rfl; rfl; exact Finset.sum_attach (Finset.Icc 1 k) fun i ↦ kGenFib k (n - i)]

/-- At degenerate order `k = 0`, `kGenFib 0 n = 0`. -/
@[simp] theorem kGenFib_zero_left (n : ℕ) : kGenFib 0 n = 0 := by rw [kGenFib_def]; simp

/-- Below index `k - 1` (`n + 1 < k`), `kGenFib k n = 0`. -/
@[simp, grind =] theorem kGenFib_of_lt {k n : ℕ} (hn : n + 1 < k) : kGenFib k n = 0 := by
  rw [kGenFib_def]; simp [show k ≠ 0 by omega, hn]

/-- Below index `k - 1`, `kGenFib k n = 0`. -/
theorem kGenFib_eq_zero_of_lt_pred {k n : ℕ} (hn : n < k - 1) : kGenFib k n = 0 :=
  kGenFib_of_lt (by omega)

/-- When `n + 1 = k`, `kGenFib k n = 1`. -/
theorem kGenFib_of_add_one_eq {k n : ℕ} (hn : n + 1 = k) : kGenFib k n = 1 := by
  rw [kGenFib_def]; simp [show k ≠ 0 by omega, hn]

/-- At the peak initial index `k - 1` (for `1 ≤ k`), `kGenFib k (k - 1) = 1`. -/
@[simp, grind =] theorem kGenFib_pred {k : ℕ} (hk : 1 ≤ k) : kGenFib k (k - 1) = 1 :=
  kGenFib_of_add_one_eq (by omega)

/-- Order-`k` recurrence relation for `kGenFib` (`1 ≤ k ≤ n`). -/
theorem kGenFib_rec {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    kGenFib k n = ∑ i ∈ Finset.Icc 1 k, kGenFib k (n - i) := by
  rw [kGenFib_def]
  simp [show k ≠ 0 by omega, show ¬ (n + 1 < k) by omega, show ¬ (n + 1 = k) by omega]

/-- For `k ≥ 2`, the `k`-th `k`-generalized Fibonacci number equals `1`. -/
@[simp] theorem kGenFib_k {k : ℕ} (hk : 2 ≤ k) : kGenFib k k = 1 := by
  rw [kGenFib_rec (by omega) (le_refl k), ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1), kGenFib_pred (by omega),
    Finset.sum_eq_zero (fun i hi ↦ kGenFib_of_lt (by rw [Finset.mem_Ico] at hi; omega)), add_zero]

/-- Two-term telescoping identity for `kGenFib`: for `1 ≤ k ≤ n`,
`kGenFib k (n + 1) + kGenFib k (n - k) = 2 * kGenFib k n`. -/
theorem kGenFib_succ_add {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    kGenFib k (n + 1) + kGenFib k (n - k) = 2 * kGenFib k n := by
  have hrec1 : kGenFib k (n + 1) =
      kGenFib k n + ∑ i ∈ Finset.Ico 2 (k + 1), kGenFib k (n + 1 - i) := by
    rw [kGenFib_rec hk (by omega), ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1), Nat.add_sub_cancel]
  have hrec0 : kGenFib k n =
      (∑ j ∈ Finset.Ico 1 k, kGenFib k (n - j)) + kGenFib k (n - k) := by
    rw [kGenFib_rec hk hn, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hk]
  have hshift : ∑ i ∈ Finset.Ico 2 (k + 1), kGenFib k (n + 1 - i) =
      ∑ j ∈ Finset.Ico 1 k, kGenFib k (n - j) := by
    rw [← Finset.sum_Ico_add' (fun i ↦ kGenFib k (n + 1 - i)) 1 k 1]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_add_right]
  omega

/-- Subtracted two-term recurrence for `kGenFib`: for `1 ≤ k ≤ n`,
`kGenFib k (n + 1) = 2 * kGenFib k n - kGenFib k (n - k)`. -/
theorem kGenFib_succ_eq_two_mul_sub {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    kGenFib k (n + 1) = 2 * kGenFib k n - kGenFib k (n - k) := by
  have := kGenFib_succ_add hk hn; omega

/-- At order `k = 2`, `kGenFib 2` coincides identically with `Nat.fib`. -/
theorem kGenFib_eq_fib (n : ℕ) : kGenFib 2 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => exact kGenFib_of_add_one_eq rfl
  | more m ih0 ih1 =>
    rw [kGenFib_rec (by omega) (by omega : 2 ≤ m + 2), show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), Nat.add_sub_cancel_right, show m + 2 - 1 = m + 1 by omega,
      ih0, ih1, Nat.fib_add_two, add_comm]

/-- On the entire window `k ≤ n ≤ 2 * k - 1` (for `2 ≤ k`), `kGenFib k n = 2 ^ (n - k)`. -/
theorem kGenFib_eq_two_pow_of_le_two_mul_sub_one {k n : ℕ} (hk : 2 ≤ k) (hlo : k ≤ n)
    (hhi : n ≤ 2 * k - 1) : kGenFib k n = 2 ^ (n - k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo; clear hlo; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => rw [Nat.add_zero, pow_zero, kGenFib_k hk]
  | succ d ih =>
    have hstep := kGenFib_succ_add (by omega : 1 ≤ k) (Nat.le_add_right k d)
    rw [kGenFib_of_lt (by omega : k + d - k + 1 < k), add_zero, ih (by omega), ← pow_succ'] at hstep
    rwa [← add_assoc]

/-- On the window `k ≤ n ≤ 2 * k - 2` (for `2 ≤ k`), `kGenFib k n = 2 ^ (n - k)`. -/
theorem kGenFib_eq_two_pow {k n : ℕ} (hk : 2 ≤ k) (hlo : k ≤ n) (hhi : n ≤ 2 * k - 2) :
    kGenFib k n = 2 ^ (n - k) := kGenFib_eq_two_pow_of_le_two_mul_sub_one hk hlo (by omega)

/-- At index `2 * k - 1` (for `2 ≤ k`), `kGenFib k (2 * k - 1) = 2 ^ (k - 1)`. -/
theorem kGenFib_two_mul_sub_one {k : ℕ} (hk : 2 ≤ k) : kGenFib k (2 * k - 1) = 2 ^ (k - 1) := by
  rw [kGenFib_eq_two_pow_of_le_two_mul_sub_one hk (by omega) (le_refl _)]; congr 1; omega

/-- At index `2 * k` (for `2 ≤ k`), `kGenFib k (2 * k) = 2 ^ k - 1`. -/
theorem kGenFib_two_mul {k : ℕ} (hk : 2 ≤ k) : kGenFib k (2 * k) = 2 ^ k - 1 := by
  have hstep := kGenFib_succ_add (by omega : 1 ≤ k) (by omega : k ≤ 2 * k - 1)
  rw [show 2 * k - 1 + 1 = 2 * k by omega, show 2 * k - 1 - k = k - 1 by omega,
    kGenFib_pred (by omega), kGenFib_two_mul_sub_one hk] at hstep
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  omega

/-- Strict positivity of `kGenFib`: for `2 ≤ k` and `k - 1 ≤ n`, `0 < kGenFib k n`. -/
theorem kGenFib_pos {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n) : 0 < kGenFib k n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction d with
  | zero => rw [Nat.add_zero, kGenFib_pred (by omega)]; exact Nat.zero_lt_one
  | succ d ih =>
    rw [← add_assoc, kGenFib_rec (by omega) (by omega)]
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    have hle := Finset.single_le_sum (f := fun i ↦ kGenFib k (k - 1 + d + 1 - i))
      (fun _ _ ↦ Nat.zero_le _) hmem
    rw [Nat.add_sub_cancel] at hle; exact lt_of_lt_of_le ih hle

/-- Monotonicity of `kGenFib k` on `k - 1 ≤ m ≤ n` when `2 ≤ k`. -/
theorem kGenFib_mono {k m n : ℕ} (hk : 2 ≤ k) (hm : k - 1 ≤ m) (hmn : m ≤ n) :
    kGenFib k m ≤ kGenFib k n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ih ?_
    rw [← add_assoc, kGenFib_rec (by omega) (by omega : k ≤ m + d + 1)]
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using Finset.single_le_sum
      (f := fun i ↦ kGenFib k (m + d + 1 - i)) (fun _ _ ↦ Nat.zero_le _) hmem

/-- For `2 ≤ k`, `kGenFib k` is monotone on all of `ℕ`. -/
theorem monotone_kGenFib {k : ℕ} (hk : 2 ≤ k) : Monotone (kGenFib k) :=
  monotone_nat_of_le_succ fun n ↦ by
    by_cases hn : k - 1 ≤ n
    · exact kGenFib_mono hk hn (Nat.le_succ n)
    · rw [kGenFib_of_lt (by omega)]; exact Nat.zero_le _

private theorem kGenFib_eval {k n : ℕ} (hk : 1 ≤ k) (hn : k < n) :
    kGenFib k n = 2 * kGenFib k (n - 1) - kGenFib k (n - 1 - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  simpa using kGenFib_succ_eq_two_mul_sub hk (by omega)

/-- Initial ten terms of the Fibonacci sequence `kGenFib 2`. -/
theorem kGenFib_two_table :
    List.map (kGenFib 2) (List.range 10) = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34] := by
  simp (discharger := omega) [List.range_succ, kGenFib_of_lt, kGenFib_of_add_one_eq, kGenFib_k,
    kGenFib_eval]

/-- Initial eleven terms of the Tribonacci sequence `kGenFib 3`. -/
theorem kGenFib_three_table :
    List.map (kGenFib 3) (List.range 11) = [0, 0, 1, 1, 2, 4, 7, 13, 24, 44, 81] := by
  simp (discharger := omega) [List.range_succ, kGenFib_of_lt, kGenFib_of_add_one_eq, kGenFib_k,
    kGenFib_eval]

/-- Initial twelve terms of the Tetranacci sequence `kGenFib 4`. -/
theorem kGenFib_four_table :
    List.map (kGenFib 4) (List.range 12) = [0, 0, 0, 1, 1, 2, 4, 8, 15, 29, 56, 108] := by
  simp (discharger := omega) [List.range_succ, kGenFib_of_lt, kGenFib_of_add_one_eq, kGenFib_k,
    kGenFib_eval]

/-- Initial thirteen terms of the Pentanacci sequence `kGenFib 5`. -/
theorem kGenFib_five_table :
    List.map (kGenFib 5) (List.range 13) = [0, 0, 0, 0, 1, 1, 2, 4, 8, 16, 31, 61, 120] := by
  simp (discharger := omega) [List.range_succ, kGenFib_of_lt, kGenFib_of_add_one_eq, kGenFib_k,
    kGenFib_eval]

/-! ### `k`-generalized Fibonacci-like sequences -/

/-- The `k`-generalized Fibonacci-like sequence over an additive commutative monoid `R` generated
by initial values `g : ℕ → R`: `g n` for `n < k`, and
`∑ i ∈ Finset.Icc 1 k, kGenFibLike k g (n - i)` for `k ≤ n`. -/
def kGenFibLike {R : Type*} [AddCommMonoid R] (k : ℕ) (g : ℕ → R) (n : ℕ) : R :=
  if _hn : n < k then g n else ∑ i ∈ (Finset.Icc 1 k).attach, kGenFibLike k g (n - i.1)
termination_by n
decreasing_by have := Finset.mem_Icc.mp i.2; omega

/-- Explicit recursive unfolding equation for `kGenFibLike`. -/
theorem kGenFibLike_def {R : Type*} [AddCommMonoid R] (k : ℕ) (g : ℕ → R) (n : ℕ) :
    kGenFibLike k g n = if n < k then g n else ∑ i ∈ Finset.Icc 1 k, kGenFibLike k g (n - i) := by
  rw [kGenFibLike.eq_def]
  split_ifs <;> [rfl; exact Finset.sum_attach (Finset.Icc 1 k) fun i ↦ kGenFibLike k g (n - i)]

/-- At degenerate order `k = 0`, `kGenFibLike 0 g n = 0`. -/
@[simp] theorem kGenFibLike_zero_left {R : Type*} [AddCommMonoid R] (g : ℕ → R) (n : ℕ) :
    kGenFibLike 0 g n = 0 := by rw [kGenFibLike_def]; simp

/-- On the initial window `n < k`, `kGenFibLike k g n = g n`. -/
@[simp, grind =] theorem kGenFibLike_of_lt {R : Type*} [AddCommMonoid R] {k : ℕ} (g : ℕ → R)
    {n : ℕ} (hn : n < k) : kGenFibLike k g n = g n := by rw [kGenFibLike_def]; simp [hn]

/-- Order-`k` recurrence for `kGenFibLike` (`k ≤ n`). -/
theorem kGenFibLike_rec {R : Type*} [AddCommMonoid R] {k : ℕ} (g : ℕ → R) {n : ℕ} (hn : k ≤ n) :
    kGenFibLike k g n = ∑ i ∈ Finset.Icc 1 k, kGenFibLike k g (n - i) := by
  rw [kGenFibLike_def]; simp [not_lt.mpr hn]

/-- Congruence of `kGenFibLike` with respect to agreement on `i < k`. -/
theorem kGenFibLike_congr {R : Type*} [AddCommMonoid R] {k : ℕ} {g₁ g₂ : ℕ → R}
    (hg : ∀ i < k, g₁ i = g₂ i) (n : ℕ) : kGenFibLike k g₁ n = kGenFibLike k g₂ n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · rw [kGenFibLike_of_lt g₁ hn, kGenFibLike_of_lt g₂ hn, hg n hn]
    · rw [kGenFibLike_rec g₁ (not_lt.mp hn), kGenFibLike_rec g₂ (not_lt.mp hn)]
      exact Finset.sum_congr rfl fun i hi ↦ ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)

/-- Uniqueness of solutions to the `k`-Fibonacci recurrence. -/
theorem eq_kGenFibLike_of_rec {R : Type*} [AddCommMonoid R] {k : ℕ} {G : ℕ → R}
    (hrec : ∀ n, k ≤ n → G n = ∑ i ∈ Finset.Icc 1 k, G (n - i)) (n : ℕ) :
    G n = kGenFibLike k G n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · exact (kGenFibLike_of_lt G hn).symm
    · rw [hrec n (not_lt.mp hn), kGenFibLike_rec G (not_lt.mp hn)]
      exact Finset.sum_congr rfl fun i hi ↦ ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)

/-- Functoriality of `kGenFibLike` under additive monoid homomorphisms. -/
theorem map_kGenFibLike {R S F : Type*} [AddCommMonoid R] [AddCommMonoid S] [FunLike F R S]
    [AddMonoidHomClass F R S] (f : F) (k : ℕ) (g : ℕ → R) (n : ℕ) :
    f (kGenFibLike k g n) = kGenFibLike k (f ∘ g) n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · simp [hn]
    · rw [kGenFibLike_rec g (not_lt.mp hn), map_sum, kGenFibLike_rec (f ∘ g) (not_lt.mp hn)]
      exact Finset.sum_congr rfl fun i hi ↦ ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)

/-- With zero initial conditions, `kGenFibLike` is identically zero. -/
@[simp] theorem kGenFibLike_zero {R : Type*} [AddCommMonoid R] (k n : ℕ) :
    kGenFibLike k (0 : ℕ → R) n = 0 := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · simp [hn]
    · rw [kGenFibLike_rec 0 (not_lt.mp hn)]
      exact Finset.sum_eq_zero fun i hi ↦ ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)

/-- Additivity of `kGenFibLike` with respect to initial conditions. -/
theorem kGenFibLike_add {R : Type*} [AddCommMonoid R] (k : ℕ) (g₁ g₂ : ℕ → R) (n : ℕ) :
    kGenFibLike k (fun i ↦ g₁ i + g₂ i) n = kGenFibLike k g₁ n + kGenFibLike k g₂ n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · simp [hn]
    · rw [kGenFibLike_rec _ (not_lt.mp hn), kGenFibLike_rec g₁ (not_lt.mp hn),
        kGenFibLike_rec g₂ (not_lt.mp hn), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)

/-- Scalar-multiplication linearity of `kGenFibLike` over any module. -/
theorem kGenFibLike_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (k : ℕ) (c : R) (g : ℕ → M) (n : ℕ) :
    kGenFibLike k (fun i ↦ c • g i) n = c • kGenFibLike k g n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · simp [hn]
    · rw [kGenFibLike_rec _ (not_lt.mp hn), kGenFibLike_rec g (not_lt.mp hn), Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)

/-- Companion-shift action on initial windows for `kGenFibLike`. -/
def shiftFibInit {R : Type*} [AddCommMonoid R] (k : ℕ) (g : ℕ → R) (i : ℕ) : R :=
  if i + 1 < k then g (i + 1) else ∑ j ∈ Finset.Icc 1 k, g (k - j)

/-- Definitional formula for `shiftFibInit`. -/
theorem shiftFibInit_def {R : Type*} [AddCommMonoid R] (k : ℕ) (g : ℕ → R) (i : ℕ) :
    shiftFibInit k g i = if i + 1 < k then g (i + 1) else ∑ j ∈ Finset.Icc 1 k, g (k - j) := rfl

/-- Below `k - 1`, `shiftFibInit k g i = g (i + 1)`. -/
@[simp, grind =] theorem shiftFibInit_of_lt {R : Type*} [AddCommMonoid R] {k : ℕ} (g : ℕ → R)
    {i : ℕ} (hi : i + 1 < k) : shiftFibInit k g i = g (i + 1) := by simp [shiftFibInit_def, hi]

/-- For `¬ (i + 1 < k)`, `shiftFibInit k g i = ∑ j ∈ Finset.Icc 1 k, g (k - j)`. -/
theorem shiftFibInit_of_not_lt {R : Type*} [AddCommMonoid R] {k : ℕ} (g : ℕ → R) {i : ℕ}
    (hi : ¬ (i + 1 < k)) : shiftFibInit k g i = ∑ j ∈ Finset.Icc 1 k, g (k - j) := by
  simp [shiftFibInit_def, hi]

/-- At index `k - 1` (for `1 ≤ k`), `shiftFibInit k g (k - 1) = ∑ j ∈ Finset.Icc 1 k, g (k - j)`. -/
@[simp] theorem shiftFibInit_pred {R : Type*} [AddCommMonoid R] {k : ℕ} (g : ℕ → R) (hk : 1 ≤ k) :
    shiftFibInit k g (k - 1) = ∑ j ∈ Finset.Icc 1 k, g (k - j) :=
  shiftFibInit_of_not_lt g (by omega)

/-- Companion-shift identity for `kGenFibLike`: shifting by one index applies `shiftFibInit`. -/
theorem kGenFibLike_succ {R : Type*} [AddCommMonoid R] (k : ℕ) (g : ℕ → R) (n : ℕ) :
    kGenFibLike k g (n + 1) = kGenFibLike k (shiftFibInit k g) n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · rw [kGenFibLike_of_lt (shiftFibInit k g) hn]
      by_cases h1 : n + 1 < k
      · rw [kGenFibLike_of_lt g h1, shiftFibInit_of_lt g h1]
      · rw [show n + 1 = k by omega, kGenFibLike_rec g (le_refl k), shiftFibInit_of_not_lt g h1]
        exact Finset.sum_congr rfl fun j hj ↦
          kGenFibLike_of_lt g (by have := Finset.mem_Icc.mp hj; omega)
    · rw [kGenFibLike_rec g (by omega : k ≤ n + 1), kGenFibLike_rec (shiftFibInit k g) (by omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_Icc.mp hj
      rw [show n + 1 - j = (n - j) + 1 by omega]; exact ih (n - j) (by omega)

/-- Predicate characterizing a `k`-generalized Fibonacci-like sequence `G : ℕ → R`. -/
def IsKGenFibLike {R : Type*} [AddCommMonoid R] (k : ℕ) (G : ℕ → R) : Prop :=
  (∀ n, k ≤ n → G n = ∑ i ∈ Finset.Icc 1 k, G (n - i)) ∧ ∃ n < k, G n ≠ 0

/-- Definitional unfolding of `IsKGenFibLike`. -/
theorem isKGenFibLike_def {R : Type*} [AddCommMonoid R] (k : ℕ) (G : ℕ → R) :
    IsKGenFibLike k G =
      ((∀ n, k ≤ n → G n = ∑ i ∈ Finset.Icc 1 k, G (n - i)) ∧ ∃ n < k, G n ≠ 0) := rfl

/-- Logical characterization of `IsKGenFibLike`. -/
@[simp, grind =] theorem isKGenFibLike_iff {R : Type*} [AddCommMonoid R] (k : ℕ) (G : ℕ → R) :
    IsKGenFibLike k G ↔
      (∀ n, k ≤ n → G n = ∑ i ∈ Finset.Icc 1 k, G (n - i)) ∧ ∃ n < k, G n ≠ 0 := Iff.rfl

/-- Recurrence relation extracted from `IsKGenFibLike`. -/
theorem IsKGenFibLike.rec_eq {R : Type*} [AddCommMonoid R] {k : ℕ} {G : ℕ → R}
    (hG : IsKGenFibLike k G) {n : ℕ} (hn : k ≤ n) : G n = ∑ i ∈ Finset.Icc 1 k, G (n - i) :=
  hG.1 n hn

/-- Existence of a nonzero initial term extracted from `IsKGenFibLike`. -/
theorem IsKGenFibLike.exists_lt_ne_zero {R : Type*} [AddCommMonoid R] {k : ℕ} {G : ℕ → R}
    (hG : IsKGenFibLike k G) : ∃ n < k, G n ≠ 0 := hG.2

/-- Every sequence satisfying `IsKGenFibLike k G` equals `kGenFibLike k G`. -/
theorem IsKGenFibLike.eq_kGenFibLike {R : Type*} [AddCommMonoid R] {k : ℕ} {G : ℕ → R}
    (hG : IsKGenFibLike k G) (n : ℕ) : G n = kGenFibLike k G n := eq_kGenFibLike_of_rec hG.1 n

/-- `kGenFibLike k g` satisfies `IsKGenFibLike k` whenever `g` has a nonzero entry below `k`. -/
theorem isKGenFibLike_kGenFibLike {R : Type*} [AddCommMonoid R] {k : ℕ} {g : ℕ → R}
    (hg : ∃ n < k, g n ≠ 0) : IsKGenFibLike k (kGenFibLike k g) := by
  obtain ⟨i, hi, hne⟩ := hg
  exact ⟨fun n hn ↦ kGenFibLike_rec g hn, i, hi, by rwa [kGenFibLike_of_lt g hi]⟩

/-- For `2 ≤ k`, `kGenFib k` is itself a `k`-generalized Fibonacci-like sequence. -/
theorem isKGenFibLike_kGenFib {k : ℕ} (hk : 2 ≤ k) : IsKGenFibLike k (kGenFib k) :=
  ⟨fun _ hn ↦ kGenFib_rec (by omega) hn, k - 1, by omega, by rw [kGenFib_pred (by omega)]; decide⟩

/-- Monotonicity of a `ℕ`-valued `k`-generalized Fibonacci-like sequence from index `k` onward. -/
theorem IsKGenFibLike.mono_of_ge {k : ℕ} {G : ℕ → ℕ} (hk : 2 ≤ k) (hG : IsKGenFibLike k G)
    {m n : ℕ} (hm : k ≤ m) (hmn : m ≤ n) : G m ≤ G n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ih ?_; rw [← add_assoc, hG.rec_eq (by omega : k ≤ m + d + 1)]
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      Finset.single_le_sum (f := fun i ↦ G (m + d + 1 - i)) (fun _ _ ↦ Nat.zero_le _) hmem

/-- Every `ℕ`-valued `k`-generalized Fibonacci-like sequence (`2 ≤ k`) is strictly positive for
all `n ≥ k`. -/
theorem IsKGenFibLike.pos_of_ge {k : ℕ} {G : ℕ → ℕ} (hk : 2 ≤ k) (hG : IsKGenFibLike k G)
    {n : ℕ} (hn : k ≤ n) : 0 < G n := by
  refine lt_of_lt_of_le ?_ (hG.mono_of_ge hk (le_refl k) hn)
  obtain ⟨i₀, hi₀, hne⟩ := hG.exists_lt_ne_zero; rw [hG.rec_eq (le_refl k)]
  have hle := Finset.single_le_sum (f := fun i ↦ G (k - i)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : k - i₀ ∈ Finset.Icc 1 k)
  rw [show k - (k - i₀) = i₀ by omega] at hle
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hne) hle

/-- Strict positivity of `kGenFibLike k g n` on `ℕ` for `2 ≤ k`, nonzero initial window, `k ≤ n`. -/
theorem kGenFibLike_pos {k : ℕ} {g : ℕ → ℕ} (hk : 2 ≤ k) (hg : ∃ i < k, g i ≠ 0) {n : ℕ}
    (hn : k ≤ n) : 0 < kGenFibLike k g n := (isKGenFibLike_kGenFibLike hg).pos_of_ge hk hn

/-! ### `k`-generalized Horadam and Horadam-like sequences -/

/-- The `k`-generalized Horadam sequence `U_n^{(k)}(0, ..., 1; q_1, ..., q_k)` over a semiring `R`
with 1-indexed recurrence weights `q : ℕ → R`. -/
def kHoradam {R : Type*} [Semiring R] (k : ℕ) (q : ℕ → R) (n : ℕ) : R :=
  if _hk : k = 0 then 0 else if _hlt : n + 1 < k then 0 else if _heq : n + 1 = k then 1
  else ∑ i ∈ (Finset.Icc 1 k).attach, q i.1 * kHoradam k q (n - i.1)
termination_by n
decreasing_by have := Finset.mem_Icc.mp i.2; omega

/-- Explicit recursive unfolding formula for `kHoradam`. -/
theorem kHoradam_def {R : Type*} [Semiring R] (k : ℕ) (q : ℕ → R) (n : ℕ) :
    kHoradam k q n = if k = 0 then 0 else if n + 1 < k then 0 else if n + 1 = k then 1
      else ∑ i ∈ Finset.Icc 1 k, q i * kHoradam k q (n - i) := by
  rw [kHoradam.eq_def]
  split_ifs <;>
    [rfl; rfl; rfl; exact Finset.sum_attach (Finset.Icc 1 k) fun i ↦ q i * kHoradam k q (n - i)]

/-- At degenerate order `k = 0`, `kHoradam 0 q n = 0`. -/
@[simp] theorem kHoradam_zero_left {R : Type*} [Semiring R] (q : ℕ → R) (n : ℕ) :
    kHoradam 0 q n = 0 := by rw [kHoradam_def]; simp

/-- Below index `k - 1` (`n + 1 < k`), `kHoradam k q n = 0`. -/
@[simp, grind =] theorem kHoradam_of_lt {R : Type*} [Semiring R] {k : ℕ} {q : ℕ → R} {n : ℕ}
    (hn : n + 1 < k) : kHoradam k q n = 0 := by rw [kHoradam_def]; simp [show k ≠ 0 by omega, hn]

/-- Below index `k - 1`, `kHoradam k q n = 0`. -/
theorem kHoradam_eq_zero_of_lt_pred {R : Type*} [Semiring R] {k : ℕ} {q : ℕ → R} {n : ℕ}
    (hn : n < k - 1) : kHoradam k q n = 0 := kHoradam_of_lt (by omega)

/-- When `n + 1 = k`, `kHoradam k q n = 1`. -/
theorem kHoradam_of_add_one_eq {R : Type*} [Semiring R] {k : ℕ} {q : ℕ → R} {n : ℕ}
    (hn : n + 1 = k) : kHoradam k q n = 1 := by rw [kHoradam_def]; simp [show k ≠ 0 by omega, hn]

/-- At index `k - 1` (for `1 ≤ k`), `kHoradam k q (k - 1) = 1`. -/
@[simp, grind =] theorem kHoradam_pred {R : Type*} [Semiring R] {k : ℕ} {q : ℕ → R} (hk : 1 ≤ k) :
    kHoradam k q (k - 1) = 1 := kHoradam_of_add_one_eq (by omega)

/-- Order-`k` weighted recurrence relation for `kHoradam` (`1 ≤ k ≤ n`). -/
theorem kHoradam_rec {R : Type*} [Semiring R] {k : ℕ} {q : ℕ → R} {n : ℕ} (hk : 1 ≤ k)
    (hn : k ≤ n) : kHoradam k q n = ∑ i ∈ Finset.Icc 1 k, q i * kHoradam k q (n - i) := by
  rw [kHoradam_def]
  simp [show k ≠ 0 by omega, show ¬ (n + 1 < k) by omega, show ¬ (n + 1 = k) by omega]

/-- For `2 ≤ k`, the `k`-th `k`-generalized Horadam term equals `q 1`. -/
@[simp] theorem kHoradam_k {R : Type*} [Semiring R] {k : ℕ} {q : ℕ → R} (hk : 2 ≤ k) :
    kHoradam k q k = q 1 := by
  rw [kHoradam_rec (by omega) (le_refl k), ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1), kHoradam_pred (by omega), mul_one,
    Finset.sum_eq_zero (fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; rw [kHoradam_of_lt (by omega), mul_zero]), add_zero]

/-- Congruence of `kHoradam` when weight functions agree on `1 ≤ i ≤ k`. -/
theorem kHoradam_congr {R : Type*} [Semiring R] {k : ℕ} {q₁ q₂ : ℕ → R}
    (hq : ∀ i ∈ Finset.Icc 1 k, q₁ i = q₂ i) (n : ℕ) : kHoradam k q₁ n = kHoradam k q₂ n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hlt : n + 1 < k
      · simp [hlt]
      · by_cases heq : n + 1 = k
        · rw [kHoradam_of_add_one_eq heq, kHoradam_of_add_one_eq heq]
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          rw [kHoradam_rec hk1 (by omega), kHoradam_rec hk1 (by omega)]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [hq i hi, ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)]

/-- Functoriality of `kHoradam` under semiring homomorphisms. -/
theorem map_kHoradam {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k : ℕ) (q : ℕ → R)
    (n : ℕ) : f (kHoradam k q n) = kHoradam k (f ∘ q) n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hlt : n + 1 < k
      · simp [hlt]
      · by_cases heq : n + 1 = k
        · rw [kHoradam_of_add_one_eq heq, kHoradam_of_add_one_eq heq, map_one]
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          rw [kHoradam_rec hk1 (by omega), map_sum, kHoradam_rec hk1 (by omega)]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [map_mul, Function.comp_apply, ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)]

/-- The `k`-generalized Horadam-like sequence `V_n^{(k)}(a_0, ..., a_{k - 1}; q_1, ..., q_k)` over
a semiring `R`. -/
def kHoradamLike {R : Type*} [Semiring R] (k : ℕ) (a q : ℕ → R) (n : ℕ) : R :=
  if _hn : n < k then a n else ∑ i ∈ (Finset.Icc 1 k).attach, q i.1 * kHoradamLike k a q (n - i.1)
termination_by n
decreasing_by have := Finset.mem_Icc.mp i.2; omega

/-- Explicit recursive unfolding equation for `kHoradamLike`. -/
theorem kHoradamLike_def {R : Type*} [Semiring R] (k : ℕ) (a q : ℕ → R) (n : ℕ) :
    kHoradamLike k a q n =
      if n < k then a n else ∑ i ∈ Finset.Icc 1 k, q i * kHoradamLike k a q (n - i) := by
  rw [kHoradamLike.eq_def]
  split_ifs <;>
    [rfl; exact Finset.sum_attach (Finset.Icc 1 k) fun i ↦ q i * kHoradamLike k a q (n - i)]

/-- At degenerate order `k = 0`, `kHoradamLike 0 a q n = 0`. -/
@[simp] theorem kHoradamLike_zero_left {R : Type*} [Semiring R] (a q : ℕ → R) (n : ℕ) :
    kHoradamLike 0 a q n = 0 := by rw [kHoradamLike_def]; simp

/-- On the initial window `n < k`, `kHoradamLike k a q n = a n`. -/
@[simp, grind =] theorem kHoradamLike_of_lt {R : Type*} [Semiring R] {k : ℕ} (a q : ℕ → R) {n : ℕ}
    (hn : n < k) : kHoradamLike k a q n = a n := by rw [kHoradamLike_def]; simp [hn]

/-- Order-`k` weighted recurrence for `kHoradamLike` (`k ≤ n`). -/
theorem kHoradamLike_rec {R : Type*} [Semiring R] {k : ℕ} (a q : ℕ → R) {n : ℕ} (hn : k ≤ n) :
    kHoradamLike k a q n = ∑ i ∈ Finset.Icc 1 k, q i * kHoradamLike k a q (n - i) := by
  rw [kHoradamLike_def]; simp [not_lt.mpr hn]

/-- Congruence of `kHoradamLike` under initial-window and weight agreement. -/
theorem kHoradamLike_congr {R : Type*} [Semiring R] {k : ℕ} {a₁ a₂ q₁ q₂ : ℕ → R}
    (ha : ∀ i < k, a₁ i = a₂ i) (hq : ∀ i ∈ Finset.Icc 1 k, q₁ i = q₂ i) (n : ℕ) :
    kHoradamLike k a₁ q₁ n = kHoradamLike k a₂ q₂ n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · rw [kHoradamLike_of_lt a₁ q₁ hn, kHoradamLike_of_lt a₂ q₂ hn, ha n hn]
    · rw [kHoradamLike_rec a₁ q₁ (not_lt.mp hn), kHoradamLike_rec a₂ q₂ (not_lt.mp hn)]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hq i hi, ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)]

/-- Uniqueness of solutions to the `k`-Horadam recurrence. -/
theorem eq_kHoradamLike_of_rec {R : Type*} [Semiring R] {k : ℕ} {q V : ℕ → R}
    (hrec : ∀ n, k ≤ n → V n = ∑ i ∈ Finset.Icc 1 k, q i * V (n - i)) (n : ℕ) :
    V n = kHoradamLike k V q n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · exact (kHoradamLike_of_lt V q hn).symm
    · rw [hrec n (not_lt.mp hn), kHoradamLike_rec V q (not_lt.mp hn)]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)]

/-- Functoriality of `kHoradamLike` under semiring homomorphisms. -/
theorem map_kHoradamLike {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k : ℕ)
    (a q : ℕ → R) (n : ℕ) :
    f (kHoradamLike k a q n) = kHoradamLike k (f ∘ a) (f ∘ q) n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · simp [hn]
    · rw [kHoradamLike_rec a q (not_lt.mp hn), map_sum,
        kHoradamLike_rec (f ∘ a) (f ∘ q) (not_lt.mp hn)]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [map_mul, Function.comp_apply, ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)]

/-- With zero initial conditions, `kHoradamLike` vanishes identically. -/
@[simp] theorem kHoradamLike_zero {R : Type*} [Semiring R] (k : ℕ) (q : ℕ → R) (n : ℕ) :
    kHoradamLike k (0 : ℕ → R) q n = 0 := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · simp [hn]
    · rw [kHoradamLike_rec 0 q (not_lt.mp hn)]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [ih (n - i) (by have := Finset.mem_Icc.mp hi; omega), mul_zero]

/-- Additivity of `kHoradamLike` in the initial tuple `a`. -/
theorem kHoradamLike_add {R : Type*} [Semiring R] (k : ℕ) (a₁ a₂ q : ℕ → R) (n : ℕ) :
    kHoradamLike k (fun i ↦ a₁ i + a₂ i) q n =
      kHoradamLike k a₁ q n + kHoradamLike k a₂ q n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · simp [hn]
    · rw [kHoradamLike_rec _ q (not_lt.mp hn), kHoradamLike_rec a₁ q (not_lt.mp hn),
        kHoradamLike_rec a₂ q (not_lt.mp hn), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [ih (n - i) (by have := Finset.mem_Icc.mp hi; omega), mul_add]

/-- Finite-sum linearity of `kHoradamLike` in the initial tuple `a`. -/
theorem kHoradamLike_sum {R ι : Type*} [Semiring R] (k : ℕ) (s : Finset ι) (f : ι → ℕ → R)
    (q : ℕ → R) (n : ℕ) :
    kHoradamLike k (fun i ↦ ∑ x ∈ s, f x i) q n = ∑ x ∈ s, kHoradamLike k (f x) q n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact kHoradamLike_zero k q n
  | insert x s hxs ih => simp_rw [Finset.sum_insert hxs]; rw [kHoradamLike_add, ih]

/-- Right-multiplication linearity of `kHoradamLike` in `a` over any semiring `R`. -/
theorem kHoradamLike_mul_right {R : Type*} [Semiring R] (k : ℕ) (a q : ℕ → R) (c : R) (n : ℕ) :
    kHoradamLike k (fun i ↦ a i * c) q n = kHoradamLike k a q n * c := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · simp [hn]
    · rw [kHoradamLike_rec _ q (not_lt.mp hn), kHoradamLike_rec a q (not_lt.mp hn), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [ih (n - i) (by have := Finset.mem_Icc.mp hi; omega), mul_assoc]

/-- Left-multiplication linearity of `kHoradamLike` in `a` over a commutative semiring `R`. -/
theorem kHoradamLike_mul_left {R : Type*} [CommSemiring R] (k : ℕ) (c : R) (a q : ℕ → R) (n : ℕ) :
    kHoradamLike k (fun i ↦ c * a i) q n = c * kHoradamLike k a q n := by
  simp_rw [mul_comm c]; exact kHoradamLike_mul_right k a q c n

/-- Scalar-multiplication linearity of `kHoradamLike` in `a` over a commutative semiring `R`. -/
theorem kHoradamLike_smul {R : Type*} [CommSemiring R] (k : ℕ) (c : R) (a q : ℕ → R) (n : ℕ) :
    kHoradamLike k (c • a) q n = c • kHoradamLike k a q n := kHoradamLike_mul_left k c a q n

/-- Companion-shift action on initial windows for `kHoradamLike`. -/
def shiftHoradamInit {R : Type*} [Semiring R] (k : ℕ) (a q : ℕ → R) (i : ℕ) : R :=
  if i + 1 < k then a (i + 1) else ∑ j ∈ Finset.Icc 1 k, q j * a (k - j)

/-- Definitional formula for `shiftHoradamInit`. -/
theorem shiftHoradamInit_def {R : Type*} [Semiring R] (k : ℕ) (a q : ℕ → R) (i : ℕ) :
    shiftHoradamInit k a q i =
      if i + 1 < k then a (i + 1) else ∑ j ∈ Finset.Icc 1 k, q j * a (k - j) := rfl

/-- Below `k - 1`, `shiftHoradamInit k a q i = a (i + 1)`. -/
@[simp, grind =] theorem shiftHoradamInit_of_lt {R : Type*} [Semiring R] {k : ℕ} (a q : ℕ → R)
    {i : ℕ} (hi : i + 1 < k) : shiftHoradamInit k a q i = a (i + 1) := by
  simp [shiftHoradamInit_def, hi]

/-- For `¬ (i + 1 < k)`, `shiftHoradamInit k a q i = ∑ j ∈ Finset.Icc 1 k, q j * a (k - j)`. -/
theorem shiftHoradamInit_of_not_lt {R : Type*} [Semiring R] {k : ℕ} (a q : ℕ → R) {i : ℕ}
    (hi : ¬ (i + 1 < k)) : shiftHoradamInit k a q i = ∑ j ∈ Finset.Icc 1 k, q j * a (k - j) := by
  simp [shiftHoradamInit_def, hi]

/-- At index `k - 1` (for `1 ≤ k`), `shiftHoradamInit k a q (k - 1)` evaluates the weighted sum. -/
@[simp] theorem shiftHoradamInit_pred {R : Type*} [Semiring R] {k : ℕ} (a q : ℕ → R) (hk : 1 ≤ k) :
    shiftHoradamInit k a q (k - 1) = ∑ j ∈ Finset.Icc 1 k, q j * a (k - j) :=
  shiftHoradamInit_of_not_lt a q (by omega)

/-- Companion-shift identity for `kHoradamLike`. -/
theorem kHoradamLike_succ {R : Type*} [Semiring R] (k : ℕ) (a q : ℕ → R) (n : ℕ) :
    kHoradamLike k a q (n + 1) = kHoradamLike k (shiftHoradamInit k a q) q n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · rw [kHoradamLike_of_lt (shiftHoradamInit k a q) q hn]
      by_cases h1 : n + 1 < k
      · rw [kHoradamLike_of_lt a q h1, shiftHoradamInit_of_lt a q h1]
      · rw [show n + 1 = k by omega, kHoradamLike_rec a q (le_refl k),
          shiftHoradamInit_of_not_lt a q h1]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [kHoradamLike_of_lt a q (by have := Finset.mem_Icc.mp hj; omega)]
    · rw [kHoradamLike_rec a q (by omega : k ≤ n + 1),
        kHoradamLike_rec (shiftHoradamInit k a q) q (by omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_Icc.mp hj
      rw [show n + 1 - j = (n - j) + 1 by omega, ih (n - j) (by omega)]

/-- Predicate characterizing a `k`-generalized Horadam-like sequence `V : ℕ → R` with weights
`q`. -/
def IsKHoradamLike {R : Type*} [Semiring R] (k : ℕ) (q V : ℕ → R) : Prop :=
  (∀ n, k ≤ n → V n = ∑ i ∈ Finset.Icc 1 k, q i * V (n - i)) ∧ ∃ i < k, V i ≠ 0

/-- Definitional unfolding of `IsKHoradamLike`. -/
theorem isKHoradamLike_def {R : Type*} [Semiring R] (k : ℕ) (q V : ℕ → R) :
    IsKHoradamLike k q V =
      ((∀ n, k ≤ n → V n = ∑ i ∈ Finset.Icc 1 k, q i * V (n - i)) ∧ ∃ i < k, V i ≠ 0) := rfl

/-- Logical characterization of `IsKHoradamLike`. -/
@[simp, grind =] theorem isKHoradamLike_iff {R : Type*} [Semiring R] (k : ℕ) (q V : ℕ → R) :
    IsKHoradamLike k q V ↔
      (∀ n, k ≤ n → V n = ∑ i ∈ Finset.Icc 1 k, q i * V (n - i)) ∧ ∃ i < k, V i ≠ 0 := Iff.rfl

/-- Recurrence relation extracted from `IsKHoradamLike`. -/
theorem IsKHoradamLike.rec_eq {R : Type*} [Semiring R] {k : ℕ} {q V : ℕ → R}
    (hV : IsKHoradamLike k q V) {n : ℕ} (hn : k ≤ n) :
    V n = ∑ i ∈ Finset.Icc 1 k, q i * V (n - i) := hV.1 n hn

/-- Existence of a nonzero initial value extracted from `IsKHoradamLike`. -/
theorem IsKHoradamLike.exists_lt_ne_zero {R : Type*} [Semiring R] {k : ℕ} {q V : ℕ → R}
    (hV : IsKHoradamLike k q V) : ∃ i < k, V i ≠ 0 := hV.2

/-- Every sequence satisfying `IsKHoradamLike k q V` coincides with `kHoradamLike k V q`. -/
theorem IsKHoradamLike.eq_kHoradamLike {R : Type*} [Semiring R] {k : ℕ} {q V : ℕ → R}
    (hV : IsKHoradamLike k q V) (n : ℕ) : V n = kHoradamLike k V q n :=
  eq_kHoradamLike_of_rec hV.1 n

/-- `kHoradamLike k a q` satisfies `IsKHoradamLike k q` whenever `a` has a nonzero entry below
`k`. -/
theorem isKHoradamLike_kHoradamLike {R : Type*} [Semiring R] {k : ℕ} {a q : ℕ → R}
    (ha : ∃ i < k, a i ≠ 0) : IsKHoradamLike k q (kHoradamLike k a q) := by
  obtain ⟨i, hi, hne⟩ := ha
  exact ⟨fun n hn ↦ kHoradamLike_rec a q hn, i, hi, by rwa [kHoradamLike_of_lt a q hi]⟩

/-- Over any nontrivial semiring `R` and `1 ≤ k`, `kHoradam k q` satisfies `IsKHoradamLike k q`. -/
theorem isKHoradamLike_kHoradam {R : Type*} [Semiring R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k)
    (q : ℕ → R) : IsKHoradamLike k q (kHoradam k q) :=
  ⟨fun _ hn ↦ kHoradam_rec hk hn, k - 1, by omega, by simp [kHoradam_pred hk]⟩

/-! ### Specializations at unit weights and order two, plus positivity on `ℕ` -/

/-- With unit weights `q = fun _ ↦ 1`, `kHoradam` equals the natural-number cast of `kGenFib`. -/
theorem kHoradam_ones_eq_kGenFib {R : Type*} [Semiring R] (k n : ℕ) :
    kHoradam k (fun _ ↦ (1 : R)) n = (kGenFib k n : R) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hlt : n + 1 < k
      · simp [hlt]
      · by_cases heq : n + 1 = k
        · rw [kHoradam_of_add_one_eq heq, kGenFib_of_add_one_eq heq, Nat.cast_one]
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          rw [kHoradam_rec hk1 (by omega), kGenFib_rec hk1 (by omega), Nat.cast_sum]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [one_mul, ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)]

/-- On `ℕ`, `kHoradam` at unit weights equals `kGenFib`. -/
theorem kHoradam_ones_nat (k n : ℕ) : kHoradam k (fun _ ↦ 1) n = kGenFib k n := by
  simpa using kHoradam_ones_eq_kGenFib (R := ℕ) k n

/-- With unit weights `q = fun _ ↦ 1`, `kHoradamLike` reduces to `kGenFibLike`. -/
theorem kHoradamLike_ones_eq_kGenFibLike {R : Type*} [Semiring R] (k : ℕ) (a : ℕ → R) (n : ℕ) :
    kHoradamLike k a (fun _ ↦ (1 : R)) n = kGenFibLike k a n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hn : n < k
    · simp [hn]
    · rw [kHoradamLike_rec a _ (not_lt.mp hn), kGenFibLike_rec a (not_lt.mp hn)]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [one_mul, ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)]

/-- At unit weights `q = fun _ ↦ 1`, `IsKHoradamLike` is equivalent to `IsKGenFibLike`. -/
theorem isKHoradamLike_ones_iff {R : Type*} [Semiring R] (k : ℕ) (G : ℕ → R) :
    IsKHoradamLike k (fun _ ↦ (1 : R)) G ↔ IsKGenFibLike k G := by
  simp [isKHoradamLike_iff, isKGenFibLike_iff]

/-- At order `k = 2`, `kHoradam 2 q` coincides with `LinearRecurrence.horadam 0 1 (q 1) (q 2)`. -/
theorem kHoradam_two_eq_horadam {R : Type*} [Semiring R] (q : ℕ → R) (n : ℕ) :
    kHoradam 2 q n = LinearRecurrence.horadam 0 1 (q 1) (q 2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => exact kHoradam_of_add_one_eq rfl
  | more m ih0 ih1 =>
    rw [kHoradam_rec (by omega) (by omega : 2 ≤ m + 2), show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), Nat.add_sub_cancel_right, show m + 2 - 1 = m + 1 by omega,
      ih0, ih1, LinearRecurrence.horadam_add_two]

/-- At order `k = 2`, `kHoradamLike 2 a q` coincides with
`LinearRecurrence.horadam (a 0) (a 1) (q 1) (q 2)`. -/
theorem kHoradamLike_two_eq_horadam {R : Type*} [Semiring R] (a q : ℕ → R) (n : ℕ) :
    kHoradamLike 2 a q n = LinearRecurrence.horadam (a 0) (a 1) (q 1) (q 2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [kHoradamLike_rec a q (by omega : 2 ≤ m + 2), show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), Nat.add_sub_cancel_right, show m + 2 - 1 = m + 1 by omega,
      ih0, ih1, LinearRecurrence.horadam_add_two]

/-- Strict positivity of `kHoradam k q n` on `ℕ` when `2 ≤ k`, `1 ≤ q i` (`1 ≤ i ≤ k`), and
`k - 1 ≤ n`. -/
theorem kHoradam_pos {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k) (hq : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ q i)
    {n : ℕ} (hn : k - 1 ≤ n) : 0 < kHoradam k q n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction d with
  | zero => rw [Nat.add_zero, kHoradam_pred (by omega)]; exact Nat.zero_lt_one
  | succ d ih =>
    rw [← add_assoc, kHoradam_rec (by omega) (by omega : k ≤ k - 1 + d + 1)]
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    have hle := Finset.single_le_sum (f := fun i ↦ q i * kHoradam k q (k - 1 + d + 1 - i))
      (fun _ _ ↦ Nat.zero_le _) hmem
    rw [Nat.add_sub_cancel] at hle
    exact lt_of_lt_of_le (Nat.mul_pos (hq 1 (le_refl 1) (by omega)) ih) hle

/-- Monotonicity of `kHoradam k q` on `ℕ` for `k - 1 ≤ m ≤ n` when `2 ≤ k` and `1 ≤ q i` for
`1 ≤ i ≤ k`. -/
theorem kHoradam_mono {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k) (hq : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ q i)
    {m n : ℕ} (hm : k - 1 ≤ m) (hmn : m ≤ n) : kHoradam k q m ≤ kHoradam k q n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ih ?_; rw [← add_assoc, kHoradam_rec (by omega) (by omega : k ≤ m + d + 1)]
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    have hle := Finset.single_le_sum (f := fun i ↦ q i * kHoradam k q (m + d + 1 - i))
      (fun _ _ ↦ Nat.zero_le _) hmem
    rw [Nat.add_sub_cancel] at hle
    exact le_trans (Nat.le_mul_of_pos_left _ (hq 1 (le_refl 1) (by omega))) hle

/-- Monotonicity of a `ℕ`-valued `k`-Horadam-like sequence from index `k` onward when `1 ≤ q i`
for `1 ≤ i ≤ k`. -/
theorem IsKHoradamLike.mono_of_ge {k : ℕ} {q V : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ q i) (hV : IsKHoradamLike k q V) {m n : ℕ} (hm : k ≤ m)
    (hmn : m ≤ n) : V m ≤ V n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ih ?_; rw [← add_assoc, hV.rec_eq (by omega : k ≤ m + d + 1)]
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    have hle := Finset.single_le_sum (f := fun i ↦ q i * V (m + d + 1 - i))
      (fun _ _ ↦ Nat.zero_le _) hmem
    rw [Nat.add_sub_cancel] at hle
    exact le_trans (Nat.le_mul_of_pos_left _ (hq 1 (le_refl 1) (by omega))) hle

/-- Strict positivity of any `ℕ`-valued `k`-Horadam-like sequence (`2 ≤ k`) for all `n ≥ k` when
`1 ≤ q i` for `1 ≤ i ≤ k`. -/
theorem IsKHoradamLike.pos_of_ge {k : ℕ} {q V : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ q i) (hV : IsKHoradamLike k q V) {n : ℕ} (hn : k ≤ n) :
    0 < V n := by
  refine lt_of_lt_of_le ?_ (hV.mono_of_ge hk hq (le_refl k) hn)
  obtain ⟨i₀, hi₀, hne⟩ := hV.exists_lt_ne_zero; rw [hV.rec_eq (le_refl k)]
  have hle := Finset.single_le_sum (f := fun i ↦ q i * V (k - i)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : k - i₀ ∈ Finset.Icc 1 k)
  rw [show k - (k - i₀) = i₀ by omega] at hle
  exact lt_of_lt_of_le
    (Nat.mul_pos (hq (k - i₀) (by omega) (by omega)) (Nat.pos_of_ne_zero hne)) hle

/-- Strict positivity of `kHoradamLike k a q n` on `ℕ` when `2 ≤ k`, `1 ≤ q i` (`1 ≤ i ≤ k`),
`a` has a nonzero entry below `k`, and `k ≤ n`. -/
theorem kHoradamLike_pos {k : ℕ} {a q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ q i) (ha : ∃ i < k, a i ≠ 0) {n : ℕ} (hn : k ≤ n) :
    0 < kHoradamLike k a q n := (isKHoradamLike_kHoradamLike ha).pos_of_ge hk hq hn

/-- Monotonicity of `kHoradamLike k a q` on `ℕ` for `k ≤ m ≤ n` when `2 ≤ k` and `1 ≤ q i` for
`1 ≤ i ≤ k`. -/
theorem kHoradamLike_mono {k : ℕ} {a q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ q i) {m n : ℕ} (hm : k ≤ m) (hmn : m ≤ n) :
    kHoradamLike k a q m ≤ kHoradamLike k a q n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ih ?_; rw [← add_assoc, kHoradamLike_rec a q (by omega : k ≤ m + d + 1)]
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    have hle := Finset.single_le_sum (f := fun i ↦ q i * kHoradamLike k a q (m + d + 1 - i))
      (fun _ _ ↦ Nat.zero_le _) hmem
    rw [Nat.add_sub_cancel] at hle
    exact le_trans (Nat.le_mul_of_pos_left _ (hq 1 (le_refl 1) (by omega))) hle

/-! ### Canonical basis expansions via companion shift -/

private def basisInit {R : Type*} [Semiring R] (r i : ℕ) : R := if i = r then 1 else 0

private theorem kHoradamLike_basisInit_pred {R : Type*} [Semiring R] {k : ℕ} (hk : 1 ≤ k)
    (q : ℕ → R) (n : ℕ) : kHoradamLike k (basisInit (k - 1)) q n = kHoradam k q n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    by_cases hlt : n + 1 < k
    · rw [kHoradam_of_lt hlt, kHoradamLike_of_lt _ q (by omega)]
      simp [basisInit, show n ≠ k - 1 by omega]
    · by_cases heq : n + 1 = k
      · rw [kHoradam_of_add_one_eq heq, kHoradamLike_of_lt _ q (by omega)]
        simp [basisInit, show n = k - 1 by omega]
      · rw [kHoradamLike_rec _ q (by omega), kHoradam_rec hk (by omega)]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)]

private theorem shiftHoradamInit_basisInit_zero {R : Type*} [Semiring R] {k : ℕ} (q : ℕ → R)
    {i : ℕ} (hi : i < k) : shiftHoradamInit k (basisInit 0) q i = basisInit (k - 1) i * q k := by
  by_cases h1 : i + 1 < k
  · rw [shiftHoradamInit_of_lt _ q h1]; simp [basisInit, show i ≠ k - 1 by omega]
  · rw [shiftHoradamInit_of_not_lt _ q h1]
    have hsum : ∑ j ∈ Finset.Icc 1 k, q j * (basisInit 0 (k - j) : R) = q k := by
      rw [Finset.sum_eq_single k]
      · simp [basisInit]
      · intro j hj _; simp [basisInit, show k - j ≠ 0 by have := Finset.mem_Icc.mp hj; omega]
      · exact fun hkmem ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_refl k⟩) hkmem
    rw [hsum]; simp [basisInit, show i = k - 1 by omega]

private theorem shiftHoradamInit_basisInit_succ {R : Type*} [Semiring R] {k r : ℕ}
    (hr : r + 1 ≤ k - 2) (q : ℕ → R) {i : ℕ} (hi : i < k) :
    shiftHoradamInit k (basisInit (r + 1)) q i =
      basisInit r i + basisInit (k - 1) i * q (k - (r + 1)) := by
  by_cases h1 : i + 1 < k
  · rw [shiftHoradamInit_of_lt _ q h1]; simp [basisInit, show i ≠ k - 1 by omega]
  · rw [shiftHoradamInit_of_not_lt _ q h1]
    have hsum : ∑ j ∈ Finset.Icc 1 k, q j * (basisInit (r + 1) (k - j) : R) =
        q (k - (r + 1)) := by
      rw [Finset.sum_eq_single (k - (r + 1))]
      · simp [basisInit, show k - (k - (r + 1)) = r + 1 by omega]
      · intro j hj _; simp [basisInit, show k - j ≠ r + 1 by have := Finset.mem_Icc.mp hj; omega]
      · exact fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
    rw [hsum]; simp [basisInit, show i = k - 1 by omega, show k - 1 ≠ r by omega]

private theorem kHoradamLike_basisInit_zero {R : Type*} [Semiring R] {k : ℕ} (hk : 1 ≤ k)
    (q : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    kHoradamLike k (basisInit 0) q n = kHoradam k q (n - 1) * q k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, kHoradamLike_succ,
    kHoradamLike_congr (fun i hi ↦ shiftHoradamInit_basisInit_zero q hi) (fun _ _ ↦ rfl),
    kHoradamLike_mul_right, kHoradamLike_basisInit_pred hk]

private theorem kHoradamLike_basisInit_eq_sum {R : Type*} [Semiring R] {k r : ℕ} (hk : 2 ≤ k)
    (hr : r ≤ k - 2) (q : ℕ → R) {n : ℕ} (hn : r + 1 ≤ n) :
    kHoradamLike k (basisInit r) q n =
      ∑ j ∈ Finset.Icc 0 r, kHoradam k q (n - 1 - j) * q (k - r + j) := by
  induction r generalizing n with
  | zero =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero, Nat.sub_zero, Nat.add_zero]
    exact kHoradamLike_basisInit_zero (by omega) q hn
  | succ r ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [Nat.add_sub_cancel, kHoradamLike_succ,
      kHoradamLike_congr (fun i hi ↦ shiftHoradamInit_basisInit_succ hr q hi) (fun _ _ ↦ rfl),
      kHoradamLike_add, kHoradamLike_mul_right, kHoradamLike_basisInit_pred (by omega),
      ih (by omega) (by omega : r + 1 ≤ m)]
    have hrhs : ∑ j ∈ Finset.Icc 0 (r + 1), kHoradam k q (m - j) * q (k - (r + 1) + j) =
        kHoradam k q m * q (k - (r + 1)) +
          ∑ j ∈ Finset.Icc 0 r, kHoradam k q (m - 1 - j) * q (k - r + j) := by
      rw [← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r + 1 + 1), Nat.sub_zero, Nat.add_zero,
        ← Finset.sum_Ico_add' (fun j ↦ kHoradam k q (m - j) * q (k - (r + 1) + j)) 0 (r + 1) 1,
        Finset.Ico_add_one_right_eq_Icc]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; congr 2 <;> omega
    rw [hrhs, add_comm]

/-- Right-linear canonical basis expansion over any (not necessarily commutative) semiring `R`:
every sequence `V` solving `V n = ∑ i ∈ Finset.Icc 1 k, q i * V (n - i)` (`2 ≤ k`) decomposes for
all `n ≥ k - 1` in terms of `kHoradam k q`. -/
theorem eq_sum_kHoradam_mul_of_rec {R : Type*} [Semiring R] {k : ℕ} (hk : 2 ≤ k) {q V : ℕ → R}
    (hrec : ∀ n, k ≤ n → V n = ∑ i ∈ Finset.Icc 1 k, q i * V (n - i)) {n : ℕ}
    (hn : k - 1 ≤ n) :
    V n = (kHoradam k q (n - 1) * q k) * V 0 +
      (∑ m ∈ Finset.range (k - 2),
        (∑ j ∈ Finset.Icc 0 (m + 1), kHoradam k q (n - 1 - j) * q (k - (m + 1) + j)) *
          V (m + 1)) +
      kHoradam k q n * V (k - 1) := by
  have hexpand : ∀ i < k, V i = ∑ r ∈ Finset.range k, (basisInit r i : R) * V r := fun i hi ↦ by
    rw [Finset.sum_eq_single i]
    · simp [basisInit]
    · exact fun r _ hri ↦ by simp [basisInit, hri.symm]
    · exact fun himem ↦ absurd (Finset.mem_range.mpr hi) himem
  rw [eq_kHoradamLike_of_rec hrec n, kHoradamLike_congr hexpand (fun _ _ ↦ rfl), kHoradamLike_sum]
  simp_rw [kHoradamLike_mul_right]
  have hsplit : ∑ r ∈ Finset.range k, kHoradamLike k (basisInit r) q n * V r =
      kHoradamLike k (basisInit 0) q n * V 0 +
        (∑ m ∈ Finset.range (k - 2), kHoradamLike k (basisInit (m + 1)) q n * V (m + 1)) +
        kHoradamLike k (basisInit (k - 1)) q n * V (k - 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2 + d - 2 = d by omega, show 2 + d - 1 = d + 1 by omega,
      show 2 + d = d + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ',
      add_comm _ (_ * V 0)]
  rw [hsplit, kHoradamLike_basisInit_zero (by omega) q (by omega),
    kHoradamLike_basisInit_pred (by omega)]
  congr 2; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [kHoradamLike_basisInit_eq_sum hk (by omega) q (by omega)]

/-- Basis expansion of any solution `V` to the `k`-Horadam recurrence over a commutative semiring
`R`, valid for all `n ≥ k - 1`. -/
theorem eq_sum_kHoradam_of_rec_of_pred_le {R : Type*} [CommSemiring R] {k : ℕ} (hk : 2 ≤ k)
    {q V : ℕ → R} (hrec : ∀ n, k ≤ n → V n = ∑ i ∈ Finset.Icc 1 k, q i * V (n - i)) {n : ℕ}
    (hn : k - 1 ≤ n) :
    V n = q k * V 0 * kHoradam k q (n - 1) +
      (∑ m ∈ Finset.range (k - 2), V (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
        q (k - (m + 1) + j) * kHoradam k q (n - 1 - j)) +
      V (k - 1) * kHoradam k q n := by
  rw [eq_sum_kHoradam_mul_of_rec hk hrec hn]
  have h0 : (kHoradam k q (n - 1) * q k) * V 0 = q k * V 0 * kHoradam k q (n - 1) := by ring
  rw [h0, mul_comm (kHoradam k q n) (V (k - 1))]
  congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Basis expansion of any solution `V` to the `k`-Horadam recurrence over a commutative semiring
`R` for all `n ≥ k`. -/
theorem eq_sum_kHoradam_of_rec {R : Type*} [CommSemiring R] {k : ℕ} (hk : 2 ≤ k) {q V : ℕ → R}
    (hrec : ∀ n, k ≤ n → V n = ∑ i ∈ Finset.Icc 1 k, q i * V (n - i)) {n : ℕ} (hn : k ≤ n) :
    V n = q k * V 0 * kHoradam k q (n - 1) +
      (∑ m ∈ Finset.range (k - 2), V (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
        q (k - (m + 1) + j) * kHoradam k q (n - 1 - j)) +
      V (k - 1) * kHoradam k q n :=
  eq_sum_kHoradam_of_rec_of_pred_le hk hrec (by omega)

/-- Basis expansion of `kHoradamLike k a q n` in terms of `kHoradam k q` over a commutative
semiring `R` for all `n ≥ k - 1`. -/
theorem kHoradamLike_eq_sum_kHoradam_of_pred_le {R : Type*} [CommSemiring R] {k : ℕ} (hk : 2 ≤ k)
    (a q : ℕ → R) {n : ℕ} (hn : k - 1 ≤ n) :
    kHoradamLike k a q n = q k * a 0 * kHoradam k q (n - 1) +
      (∑ m ∈ Finset.range (k - 2), a (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
        q (k - (m + 1) + j) * kHoradam k q (n - 1 - j)) +
      a (k - 1) * kHoradam k q n := by
  rw [eq_sum_kHoradam_of_rec_of_pred_le hk (fun _ h ↦ kHoradamLike_rec a q h) hn,
    kHoradamLike_of_lt a q (by omega), kHoradamLike_of_lt a q (by omega)]
  congr 2; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm; rw [kHoradamLike_of_lt a q (by omega)]

/-- Basis expansion of `kHoradamLike k a q n` in terms of `kHoradam k q` over a commutative
semiring `R` for all `n ≥ k`. -/
theorem kHoradamLike_eq_sum_kHoradam {R : Type*} [CommSemiring R] {k : ℕ} (hk : 2 ≤ k)
    (a q : ℕ → R) {n : ℕ} (hn : k ≤ n) :
    kHoradamLike k a q n = q k * a 0 * kHoradam k q (n - 1) +
      (∑ m ∈ Finset.range (k - 2), a (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
        q (k - (m + 1) + j) * kHoradam k q (n - 1 - j)) +
      a (k - 1) * kHoradam k q n :=
  kHoradamLike_eq_sum_kHoradam_of_pred_le hk a q (by omega)

/-- Basis expansion of a `ℕ`-valued `k`-Horadam-like sequence `V` in terms of `kHoradam k q` for
all `n ≥ k - 1`. -/
theorem IsKHoradamLike.eq_sum_kHoradam_of_pred_le {k : ℕ} {q V : ℕ → ℕ} (hk : 2 ≤ k)
    (hV : IsKHoradamLike k q V) {n : ℕ} (hn : k - 1 ≤ n) :
    V n = q k * V 0 * kHoradam k q (n - 1) +
      (∑ m ∈ Finset.range (k - 2), V (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
        q (k - (m + 1) + j) * kHoradam k q (n - 1 - j)) +
      V (k - 1) * kHoradam k q n :=
  eq_sum_kHoradam_of_rec_of_pred_le hk hV.1 hn

/-- Basis expansion of a `ℕ`-valued `k`-Horadam-like sequence `V` in terms of `kHoradam k q` for
all `n ≥ k`. -/
theorem IsKHoradamLike.eq_sum_kHoradam {k : ℕ} {q V : ℕ → ℕ} (hk : 2 ≤ k)
    (hV : IsKHoradamLike k q V) {n : ℕ} (hn : k ≤ n) :
    V n = q k * V 0 * kHoradam k q (n - 1) +
      (∑ m ∈ Finset.range (k - 2), V (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
        q (k - (m + 1) + j) * kHoradam k q (n - 1 - j)) +
      V (k - 1) * kHoradam k q n :=
  hV.eq_sum_kHoradam_of_pred_le hk (by omega)

/-- Canonical `k`-Fibonacci basis expansion over any (not necessarily commutative) semiring `R`:
every sequence `G` satisfying `G n = ∑ i ∈ Finset.Icc 1 k, G (n - i)` (`2 ≤ k`) decomposes for
all `n ≥ k - 1` in terms of `kGenFib k`. -/
theorem eq_sum_kGenFib_of_rec {R : Type*} [Semiring R] {k : ℕ} (hk : 2 ≤ k) {G : ℕ → R}
    (hrec : ∀ n, k ≤ n → G n = ∑ i ∈ Finset.Icc 1 k, G (n - i)) {n : ℕ} (hn : k - 1 ≤ n) :
    G n = G 0 * (kGenFib k (n - 1) : R) +
      (∑ m ∈ Finset.range (k - 2),
        G (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1), (kGenFib k (n - 1 - j) : R)) +
      G (k - 1) * (kGenFib k n : R) := by
  have hrec' : ∀ m, k ≤ m → G m = ∑ i ∈ Finset.Icc 1 k, (1 : R) * G (m - i) := fun m hm ↦ by
    simpa using hrec m hm
  rw [eq_sum_kHoradam_mul_of_rec hk hrec' hn]
  simp_rw [kHoradam_ones_eq_kGenFib, mul_one]
  rw [(Nat.cast_commute (kGenFib k (n - 1)) (G 0)).eq,
    (Nat.cast_commute (kGenFib k n) (G (k - 1))).eq]
  congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Nat.cast_sum, (Nat.cast_commute _ (G (m + 1))).eq, Nat.cast_sum]

/-- Canonical `k`-Fibonacci basis expansion over any semiring `R` for all `n ≥ k`. -/
theorem eq_sum_kGenFib_of_rec_of_le {R : Type*} [Semiring R] {k : ℕ} (hk : 2 ≤ k) {G : ℕ → R}
    (hrec : ∀ n, k ≤ n → G n = ∑ i ∈ Finset.Icc 1 k, G (n - i)) {n : ℕ} (hn : k ≤ n) :
    G n = G 0 * (kGenFib k (n - 1) : R) +
      (∑ m ∈ Finset.range (k - 2),
        G (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1), (kGenFib k (n - 1 - j) : R)) +
      G (k - 1) * (kGenFib k n : R) :=
  eq_sum_kGenFib_of_rec hk hrec (by omega)

/-- Basis expansion of `kGenFibLike k g n` in terms of `kGenFib k` over any semiring `R` for all
`n ≥ k - 1`. -/
theorem kGenFibLike_eq_sum_kGenFib {R : Type*} [Semiring R] {k : ℕ} (hk : 2 ≤ k) (g : ℕ → R)
    {n : ℕ} (hn : k - 1 ≤ n) :
    kGenFibLike k g n = g 0 * (kGenFib k (n - 1) : R) +
      (∑ m ∈ Finset.range (k - 2),
        g (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1), (kGenFib k (n - 1 - j) : R)) +
      g (k - 1) * (kGenFib k n : R) := by
  rw [eq_sum_kGenFib_of_rec hk (fun _ h ↦ kGenFibLike_rec g h) hn,
    kGenFibLike_of_lt g (by omega), kGenFibLike_of_lt g (by omega)]
  congr 2; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm; rw [kGenFibLike_of_lt g (by omega)]

/-- Basis expansion of a `ℕ`-valued `k`-Fibonacci-like sequence `G` in terms of `kGenFib k` for
all `n ≥ k - 1`. -/
theorem IsKGenFibLike.eq_sum_kGenFib_of_pred_le {k : ℕ} {G : ℕ → ℕ} (hk : 2 ≤ k)
    (hG : IsKGenFibLike k G) {n : ℕ} (hn : k - 1 ≤ n) :
    G n = G 0 * kGenFib k (n - 1) +
      (∑ m ∈ Finset.range (k - 2), G (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1), kGenFib k (n - 1 - j)) +
      G (k - 1) * kGenFib k n := by
  simpa using eq_sum_kGenFib_of_rec (R := ℕ) hk hG.1 hn

/-- Basis expansion of a `ℕ`-valued `k`-Fibonacci-like sequence `G` in terms of `kGenFib k` for
all `n ≥ k`. -/
theorem IsKGenFibLike.eq_sum_kGenFib {k : ℕ} {G : ℕ → ℕ} (hk : 2 ≤ k) (hG : IsKGenFibLike k G)
    {n : ℕ} (hn : k ≤ n) :
    G n = G 0 * kGenFib k (n - 1) +
      (∑ m ∈ Finset.range (k - 2), G (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1), kGenFib k (n - 1 - j)) +
      G (k - 1) * kGenFib k n :=
  hG.eq_sum_kGenFib_of_pred_le hk (by omega)

/-! ### Realization via `LinearRecurrence` and characteristic polynomial -/

/-- The order-`k` `LinearRecurrence R` associated to 1-indexed Horadam weights `q_1, ..., q_k`,
with `i`-th recurrence coefficient `q (k - i)` for `i : Fin k`. -/
def kHoradamRecurrence {R : Type*} [CommSemiring R] (k : ℕ) (q : ℕ → R) : LinearRecurrence R :=
  ⟨k, fun i ↦ q (k - i.1)⟩

/-- Structure constructor equation for `kHoradamRecurrence`. -/
theorem kHoradamRecurrence_def {R : Type*} [CommSemiring R] (k : ℕ) (q : ℕ → R) :
    kHoradamRecurrence k q = ⟨k, fun i ↦ q (k - i.1)⟩ := rfl

/-- The order of `kHoradamRecurrence k q` is `k`. -/
@[simp, grind =] theorem kHoradamRecurrence_order {R : Type*} [CommSemiring R] (k : ℕ)
    (q : ℕ → R) : (kHoradamRecurrence k q).order = k := rfl

/-- Coordinate formula for the coefficients of `kHoradamRecurrence k q`. -/
@[simp, grind =] theorem kHoradamRecurrence_coeffs {R : Type*} [CommSemiring R] (k : ℕ)
    (q : ℕ → R) (i : Fin k) : (kHoradamRecurrence k q).coeffs i = q (k - i.1) := rfl

private theorem sum_fin_rev_eq_sum_Icc {M : Type*} [AddCommMonoid M] (k : ℕ) (F : ℕ → ℕ → M) :
    (∑ i : Fin k, F (k - i.1) i.1) = ∑ j ∈ Finset.Icc 1 k, F j (k - j) := by
  refine Finset.sum_bij (fun (i : Fin k) _ ↦ k - i.1) ?_ ?_ ?_ ?_
  · exact fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact fun i₁ _ i₂ _ h ↦ by ext; omega
  · intro j hj; have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    exact ⟨⟨k - j, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · exact fun i _ ↦ by congr 1; omega

/-- Equivalence between `LinearRecurrence.IsSolution` for `kHoradamRecurrence k q` and the
1-indexed order-`k` recurrence `u n = ∑ i ∈ Finset.Icc 1 k, q i * u (n - i)` for all `k ≤ n`. -/
theorem isSolution_kHoradamRecurrence_iff {R : Type*} [CommSemiring R] {k : ℕ} {q u : ℕ → R} :
    (kHoradamRecurrence k q).IsSolution u ↔
      ∀ n, k ≤ n → u n = ∑ i ∈ Finset.Icc 1 k, q i * u (n - i) := by
  have hsum : ∀ m, (∑ i : Fin k, q (k - i.1) * u (m + i.1)) =
      ∑ j ∈ Finset.Icc 1 k, q j * u (m + k - j) := fun m ↦ by
    rw [sum_fin_rev_eq_sum_Icc k (fun a b ↦ q a * u (m + b))]
    exact Finset.sum_congr rfl fun j hj ↦ by have ⟨_, hj2⟩ := Finset.mem_Icc.mp hj; congr 2; omega
  refine ⟨fun hsol n hn ↦ ?_, fun hrec m ↦ (hrec (m + k) (Nat.le_add_left k m)).trans (hsum m).symm⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (hsol m).trans (hsum m)

/-- For `1 ≤ k`, `kHoradam k q` solves `kHoradamRecurrence k q`. -/
theorem isSolution_kHoradamRecurrence_kHoradam {R : Type*} [CommSemiring R] {k : ℕ} (hk : 1 ≤ k)
    (q : ℕ → R) : (kHoradamRecurrence k q).IsSolution (kHoradam k q) :=
  isSolution_kHoradamRecurrence_iff.mpr fun _ hn ↦ kHoradam_rec hk hn

/-- `kHoradamLike k a q` solves `kHoradamRecurrence k q`. -/
theorem isSolution_kHoradamRecurrence_kHoradamLike {R : Type*} [CommSemiring R] (k : ℕ)
    (a q : ℕ → R) : (kHoradamRecurrence k q).IsSolution (kHoradamLike k a q) :=
  isSolution_kHoradamRecurrence_iff.mpr fun _ hn ↦ kHoradamLike_rec a q hn

/-- For `1 ≤ k`, the cast of `kGenFib k` solves `kHoradamRecurrence k (fun _ ↦ 1)`. -/
theorem isSolution_kHoradamRecurrence_kGenFib {R : Type*} [CommSemiring R] {k : ℕ} (hk : 1 ≤ k) :
    (kHoradamRecurrence k (fun _ ↦ (1 : R))).IsSolution (fun n ↦ (kGenFib k n : R)) := by
  rw [← funext (kHoradam_ones_eq_kGenFib (R := R) k)]
  exact isSolution_kHoradamRecurrence_kHoradam hk (fun _ ↦ (1 : R))

/-- `kGenFibLike k g` solves `kHoradamRecurrence k (fun _ ↦ 1)`. -/
theorem isSolution_kHoradamRecurrence_kGenFibLike {R : Type*} [CommSemiring R] (k : ℕ)
    (g : ℕ → R) : (kHoradamRecurrence k (fun _ ↦ (1 : R))).IsSolution (kGenFibLike k g) := by
  rw [← funext (kHoradamLike_ones_eq_kGenFibLike (R := R) k g)]
  exact isSolution_kHoradamRecurrence_kHoradamLike k g (fun _ ↦ (1 : R))

/-- Characteristic polynomial of `kHoradamRecurrence k q` over any commutative ring `R`:
`X ^ k - ∑ i ∈ Finset.Icc 1 k, C (q i) * X ^ (k - i)`. -/
theorem charPoly_kHoradamRecurrence {R : Type*} [CommRing R] (k : ℕ) (q : ℕ → R) :
    (kHoradamRecurrence k q).charPoly =
      Polynomial.X ^ k - ∑ i ∈ Finset.Icc 1 k, Polynomial.C (q i) * Polynomial.X ^ (k - i) := by
  change Polynomial.monomial k 1 - ∑ i : Fin k, Polynomial.monomial i.1 (q (k - i.1)) = _
  rw [Polynomial.monomial_one_right_eq_X_pow]
  congr 1; rw [sum_fin_rev_eq_sum_Icc k (fun a b ↦ Polynomial.monomial b (q a))]
  exact Finset.sum_congr rfl fun j _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm

end Papers.arxiv_1503_05305
