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

public import Papers.arxiv_1503_05305.Convergence
public import Papers.arxiv_1503_05305.PeriodicFibonacci

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dresden's Simplified Binet and Nearest-Integer Formulas for `k`-Fibonacci-Like Sequences

This module formalizes under standard Lean axioms Dresden's simplified Binet formula and
nearest-integer rounding formula for `k`-generalized Fibonacci numbers (`kGenFib`), their canonical
basis extensions to `k`-generalized Fibonacci-like sequences (`kGenFibLike`, `IsKGenFibLike`), and
the unit-parameter specialization bridge from `k`-periodic `k`-nary Fibonacci sequences
(`periodicKFib`, `periodicKFibLike`) in Section 2 of Jerico B. Bacani and Julius Fergy T. Rabago,
*"On Generalized Fibonacci Numbers"* (`arXiv:1503.05305v1`, Remark 2.3 and Remark 2.13).

Starting from `(X - 1) * kFibCharPoly k = X ^ (k + 1) - 2 * X ^ k + 1`, we prove that every complex
root of `kFibCharPoly k` (`2 ≤ k`) is simple, express `(p'(z))⁻¹` via
`dresdenCoeff k z = (z - 1) / (2 + (k + 1) * (z - 2))`, and establish Dresden's exact root-sum
formula for `kGenFib k n` at all `n : ℕ` via Lagrange partial fractions. Bounding the subdominant
open-unit-disk root sum together with the initial regimes `n < 2 * k - 1` yields
`|F_n^{(k)} - A(k) * α ^ (n - k + 1)| < 1 / 2` for all `n : ℕ` (`α = kFibConst k`), giving the
nearest-integer rounding formula for `kGenFib` and `kGenFibLike`. Finally, we verify that
`periodicKFib` and `periodicKFibLike` at unit parameters coincide with `kGenFib` and `kGenFibLike`.

## Main declarations

* `Papers.arxiv_1503_05305.dresdenCoeff`, `Papers.arxiv_1503_05305.dresdenRealCoeff`,
  `Papers.arxiv_1503_05305.dresdenRound`,
  `Papers.arxiv_1503_05305.dresdenRound_eq_of_abs_sub_lt_half`: complex and real Dresden
  prefactors `(z - 1) / (2 + (k + 1) * (z - 2))` and nearest-integer rounding `⌊x + 1 / 2⌋`.
* `Papers.arxiv_1503_05305.eval_derivative_kFibCharPoly_ne_zero`,
  `Papers.arxiv_1503_05305.nodup_roots_kFibCharPoly`,
  `Papers.arxiv_1503_05305.card_roots_toFinset_kFibCharPoly`,
  `Papers.arxiv_1503_05305.pow_div_eval_derivative_kFibCharPoly`: simplicity of all complex roots
  of `kFibCharPoly k` (`2 ≤ k`) and derivative-to-`dresdenCoeff` identity.
* `Papers.arxiv_1503_05305.kGenFib_eq_sum_dresdenCoeff`,
  `Papers.arxiv_1503_05305.eq_sum_dresdenCoeff_of_rec`,
  `Papers.arxiv_1503_05305.kGenFibLike_eq_sum_dresdenCoeff`,
  `Papers.arxiv_1503_05305.IsKGenFibLike.eq_sum_dresdenCoeff`,
  `Papers.arxiv_1503_05305.remark_2_3_first_formula_counterexample`: Dresden's simplified Binet
  formula for `kGenFib`, repaired basis expansion for `k`-Fibonacci-like sequences, and
  counterexample to the unshifted exponents at `k = 3`.
* `Papers.arxiv_1503_05305.abs_kGenFib_sub_dresdenRealCoeff_mul_zpow_lt_half`,
  `Papers.arxiv_1503_05305.dresdenRound_kFibConst_eq_kGenFib`,
  `Papers.arxiv_1503_05305.eq_sum_dresdenRound_of_rec`,
  `Papers.arxiv_1503_05305.kGenFibLike_eq_sum_dresdenRound`,
  `Papers.arxiv_1503_05305.IsKGenFibLike.eq_sum_dresdenRound`,
  `Papers.arxiv_1503_05305.remark_2_3_second_formula_counterexample`: `< 1 / 2` error bound and
  nearest-integer formula for `kGenFib`, repaired rounding expansion for `k`-Fibonacci-like
  sequences, and counterexample to the root-summed rounding expression at `k = 2`.
* `Papers.arxiv_1503_05305.periodicKFib_ones_eq_kGenFib`,
  `Papers.arxiv_1503_05305.periodicKFibLike_ones_eq_kGenFibLike`,
  `Papers.arxiv_1503_05305.periodicFib2_ones_eq_fib`,
  `Papers.arxiv_1503_05305.periodicTrib3_ones_eq_kGenFib_three`: unit-parameter bridges
  specializing `k`-periodic recurrences to `kGenFib` and `kGenFibLike`.

## Source correspondence

* `arXiv:1503.05305v1`, Section 2, Remark 2.3 (lines 213--229) and Dresden [2]:
  `dresdenCoeff`, `dresdenRealCoeff`, `dresdenRound`, `kGenFib_eq_sum_dresdenCoeff`,
  `eq_sum_dresdenCoeff_of_rec`, `IsKGenFibLike.eq_sum_dresdenCoeff`,
  `abs_kGenFib_sub_dresdenRealCoeff_mul_zpow_lt_half`, `dresdenRound_kFibConst_eq_kGenFib`,
  `eq_sum_dresdenRound_of_rec`, `IsKGenFibLike.eq_sum_dresdenRound`,
  `remark_2_3_first_formula_counterexample`, `remark_2_3_second_formula_counterexample`.
* `arXiv:1503.05305v1`, Section 2, Remark 2.13 (lines 519--536) at unit parameters `a_i = 1`:
  `periodicKFib_ones_eq_kGenFib`, `periodicKFibLike_ones_eq_kGenFibLike`,
  `periodicFib2_ones_eq_fib`, `periodicTrib3_ones_eq_kGenFib_three`.

## Formalization notes

* In `arXiv:1503.05305v1`, Section 2, Remark 2.3 (lines 216--218 and 223--225), Dresden's formulas
  (stated under Dresden's indexing convention `F_1^{(k)} = 1`) are substituted into Theorem 2.2
  without shifting by `k - 2` to match Definition 2.1's convention `F_{k - 1}^{(k)} = 1`
  (`F_n^{\mathrm{BR}} = F_{n - k + 2}^{\mathrm{Dresden}}`). For `k = 2` the shift `k - 2` vanishes,
  whereas for `k ≥ 3` the exponents `n - 2`, `n - 2 - j`, and `n - 1` shift the terms forward by
  `k - 2` indices (`remark_2_3_first_formula_counterexample` at `k = 3`, `n = 3`); replacing them
  with `n - k`, `n - k - j`, and `n - k + 1` gives the exact identity
  (`IsKGenFibLike.eq_sum_dresdenCoeff`).
* In the second displayed formula of Remark 2.3 (`arXiv:1503.05305v1`, lines 223--225), the outer
  summation `∑_{i=1}^k` over the characteristic roots `α_i` is retained around
  `Round[A(k) α_i^{...}]`, whereas Dresden's Theorem 2 rounds the single dominant positive-root term
  `A(k) α^{...}` with no sum over `i`. Even at `k = 2` (where both characteristic roots are real
  and `k - 2 = 0`), summing `Round[A(2) α_i^{n - 2}]` over both roots yields `2` rather than `1`
  for `G_0^{(2)} = 1, G_1^{(2)} = 0` at `n = 2` (`remark_2_3_second_formula_counterexample`);
  evaluating `dresdenRound` at the single positive root `kFibConst k` with exponents `n - k`,
  `n - k - j`, and `n - k + 1` gives the exact integer formula
  (`IsKGenFibLike.eq_sum_dresdenRound`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_1503_05305

/-! ### Dresden prefactors and nearest-integer rounding -/

/-- Complex Dresden prefactor `(z - 1) / (2 + (k + 1) * (z - 2))` associated to a root `z` of the
order-`k` `k`-Fibonacci characteristic polynomial. -/
noncomputable def dresdenCoeff (k : ℕ) (z : ℂ) : ℂ :=
  (z - 1) / (2 + (k + 1 : ℂ) * (z - 2))

/-- Definitional formula for `dresdenCoeff`. -/
theorem dresdenCoeff_def (k : ℕ) (z : ℂ) :
    dresdenCoeff k z = (z - 1) / (2 + (k + 1 : ℂ) * (z - 2)) := by rfl

/-- Real Dresden prefactor `(x - 1) / (2 + (k + 1) * (x - 2))` at a real point `x`. -/
noncomputable def dresdenRealCoeff (k : ℕ) (x : ℝ) : ℝ :=
  (x - 1) / (2 + (k + 1 : ℝ) * (x - 2))

/-- Definitional formula for `dresdenRealCoeff`. -/
theorem dresdenRealCoeff_def (k : ℕ) (x : ℝ) :
    dresdenRealCoeff k x = (x - 1) / (2 + (k + 1 : ℝ) * (x - 2)) := by rfl

/-- Coercing `dresdenRealCoeff k x` to `ℂ` yields `dresdenCoeff k (x : ℂ)`. -/
@[simp, grind =] theorem ofReal_dresdenRealCoeff (k : ℕ) (x : ℝ) :
    (dresdenRealCoeff k x : ℂ) = dresdenCoeff k (x : ℂ) := by
  simp [dresdenRealCoeff_def, dresdenCoeff_def]

/-- Nearest-integer rounding function `⌊x + 1 / 2⌋` mapping `ℝ` to `ℤ`. -/
noncomputable def dresdenRound (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

/-- Definitional formula for `dresdenRound`. -/
theorem dresdenRound_def (x : ℝ) : dresdenRound x = ⌊x + 1 / 2⌋ := by rfl

/-- Characterization of `dresdenRound x = m` by half-open interval bounds. -/
@[simp] theorem dresdenRound_eq_iff {x : ℝ} {m : ℤ} :
    dresdenRound x = m ↔ (m : ℝ) ≤ x + 1 / 2 ∧ x + 1 / 2 < (m : ℝ) + 1 := by
  rw [dresdenRound_def, Int.floor_eq_iff]

/-- Whenever `|(m : ℝ) - x| < 1 / 2`, nearest-integer rounding `dresdenRound x` equals `m`. -/
theorem dresdenRound_eq_of_abs_sub_lt_half {x : ℝ} {m : ℤ} (h : |(m : ℝ) - x| < 1 / 2) :
    dresdenRound x = m := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  rw [dresdenRound_eq_iff]
  constructor <;> linarith

/-! ### Separability and derivative identity for `kFibCharPoly` -/

/-- Every complex root `z` of `kFibCharPoly k` (`2 ≤ k`) satisfies `z ^ k * (2 - z) = 1`. -/
theorem pow_mul_two_sub_eq_one_of_isRoot_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kFibCharPoly (R := ℂ) k).IsRoot z) : z ^ k * (2 - z) = 1 := by
  have h := congrArg (Polynomial.eval z) (X_sub_one_mul_kFibCharPoly (R := ℂ) (by omega : 1 ≤ k))
  rw [Polynomial.eval_mul, hz.eq_zero, mul_zero] at h
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, pow_succ] at h
  linear_combination h

/-- Every complex root `z` of `kFibCharPoly k` (`2 ≤ k`) is nonzero. -/
theorem ne_zero_of_isRoot_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kFibCharPoly (R := ℂ) k).IsRoot z) : z ≠ 0 := by
  intro rfl
  have h := pow_mul_two_sub_eq_one_of_isRoot_kFibCharPoly hk hz
  rw [zero_pow (by omega : k ≠ 0), zero_mul] at h
  exact zero_ne_one h

/-- Every complex root `z` of `kFibCharPoly k` (`2 ≤ k`) is distinct from `1`. -/
theorem ne_one_of_isRoot_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kFibCharPoly (R := ℂ) k).IsRoot z) : z ≠ 1 := by
  intro rfl
  have heval : (kFibCharPoly (R := ℂ) k).eval 1 = 0 := hz.eq_zero
  rw [eval_kFibCharPoly] at heval
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one] at heval
  have hcast : (1 : ℝ) - (k : ℝ) = 0 := by exact_mod_cast congrArg Complex.re heval
  linarith [show (2 : ℝ) ≤ (k : ℝ) from Nat.ofNat_le_cast.mpr hk]

/-- Every complex root `z` of `kFibCharPoly k` (`2 ≤ k`) is distinct from `2`. -/
theorem ne_two_of_isRoot_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kFibCharPoly (R := ℂ) k).IsRoot z) : z ≠ 2 := by
  intro rfl
  have h := pow_mul_two_sub_eq_one_of_isRoot_kFibCharPoly hk hz
  rw [sub_self, mul_zero] at h
  exact zero_ne_one h

/-- At any root `z` of `kFibCharPoly k` (`2 ≤ k`),
`(z - 1) * (kFibCharPoly k).derivative.eval z = z ^ (k - 1) * (2 + (k + 1) * (z - 2))`. -/
theorem sub_one_mul_eval_derivative_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kFibCharPoly (R := ℂ) k).IsRoot z) :
    (z - 1) * (kFibCharPoly (R := ℂ) k).derivative.eval z =
      z ^ (k - 1) * (2 + (k + 1 : ℂ) * (z - 2)) := by
  have htel := X_sub_one_mul_kFibCharPoly (R := ℂ) (by omega : 1 ≤ k)
  rw [show (2 : ℂ[X]) = Polynomial.C 2 from rfl] at htel
  have hderiv := congrArg (fun P : ℂ[X] ↦ P.derivative.eval z) htel
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_C,
    Polynomial.derivative_X_pow, sub_zero, add_zero, zero_mul, one_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, hz.eq_zero, zero_add, Nat.add_sub_cancel] at hderiv
  have hpow : z ^ k = z ^ (k - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [hderiv, hpow]
  push_cast
  ring

private theorem mul_two_pow_mul_two_ne_succ_pow {k : ℕ} (hk : 2 ≤ k) :
    (2 * k) ^ k * 2 ≠ (k + 1) ^ (k + 1) := by
  intro heq
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hp_lhs : p ∣ (2 * k) ^ k * 2 :=
    dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_right hpk 2) (by omega : k ≠ 0)) 2
  rw [heq] at hp_lhs
  exact hp.not_dvd_one ((Nat.dvd_add_right hpk).mp (hp.dvd_of_dvd_pow hp_lhs))

/-- For `2 ≤ k` and any complex root `z` of `kFibCharPoly k`, the Dresden denominator
`2 + (k + 1) * (z - 2)` is nonzero. -/
theorem two_add_succ_mul_sub_two_ne_zero_of_isRoot_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kFibCharPoly (R := ℂ) k).IsRoot z) :
    2 + (k + 1 : ℂ) * (z - 2) ≠ 0 := by
  intro hden
  have hkz : (k + 1 : ℂ) * z = (2 * k : ℂ) := by linear_combination hden
  have hsub : (k + 1 : ℂ) * (2 - z) = 2 := by linear_combination -hkz
  have hroot := pow_mul_two_sub_eq_one_of_isRoot_kFibCharPoly hk hz
  have hpoly : ((k + 1 : ℂ) * z) ^ k * ((k + 1 : ℂ) * (2 - z)) =
      (k + 1 : ℂ) ^ (k + 1) * (z ^ k * (2 - z)) := by rw [mul_pow, pow_succ]; ring
  rw [hkz, hsub, hroot, mul_one] at hpoly
  exact mul_two_pow_mul_two_ne_succ_pow hk (by exact_mod_cast hpoly)

/-- Every complex root of `kFibCharPoly k` (`2 ≤ k`) is simple: the derivative does not vanish at
`z`. -/
theorem eval_derivative_kFibCharPoly_ne_zero {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kFibCharPoly (R := ℂ) k).IsRoot z) :
    (kFibCharPoly (R := ℂ) k).derivative.eval z ≠ 0 := by
  intro h0
  have hid := sub_one_mul_eval_derivative_kFibCharPoly hk hz
  rw [h0, mul_zero] at hid
  exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_isRoot_kFibCharPoly hk hz))
    (two_add_succ_mul_sub_two_ne_zero_of_isRoot_kFibCharPoly hk hz) hid.symm

/-- For `2 ≤ k`, any root `z` of `kFibCharPoly k`, and any `n : ℕ`,
`z ^ n / (kFibCharPoly k).derivative.eval z = dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) + 1)`. -/
theorem pow_div_eval_derivative_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kFibCharPoly (R := ℂ) k).IsRoot z) (n : ℕ) :
    z ^ n / (kFibCharPoly (R := ℂ) k).derivative.eval z =
      dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) + 1) := by
  have hz0 : z ≠ 0 := ne_zero_of_isRoot_kFibCharPoly hk hz
  have hden : 2 + (k + 1 : ℂ) * (z - 2) ≠ 0 :=
    two_add_succ_mul_sub_two_ne_zero_of_isRoot_kFibCharPoly hk hz
  have hp' : (kFibCharPoly (R := ℂ) k).derivative.eval z ≠ 0 :=
    eval_derivative_kFibCharPoly_ne_zero hk hz
  have hid := sub_one_mul_eval_derivative_kFibCharPoly hk hz
  have hzpow : z ^ ((n : ℤ) - (k : ℤ) + 1) * z ^ (k - 1) = z ^ n := by
    rw [← zpow_natCast z (k - 1), ← zpow_add₀ hz0,
      show (n : ℤ) - (k : ℤ) + 1 + ((k - 1 : ℕ) : ℤ) = (n : ℤ) by omega, zpow_natCast]
  rw [dresdenCoeff_def, div_eq_iff hp', eq_comm]
  apply mul_left_cancel₀ hden
  calc (2 + (k + 1 : ℂ) * (z - 2)) *
        ((z - 1) / (2 + (k + 1 : ℂ) * (z - 2)) * z ^ ((n : ℤ) - (k : ℤ) + 1) *
          (kFibCharPoly (R := ℂ) k).derivative.eval z)
      = z ^ ((n : ℤ) - (k : ℤ) + 1) *
          ((z - 1) * (kFibCharPoly (R := ℂ) k).derivative.eval z) := by field_simp [hden]
    _ = (z ^ ((n : ℤ) - (k : ℤ) + 1) * z ^ (k - 1)) * (2 + (k + 1 : ℂ) * (z - 2)) := by
        rw [hid]; ring
    _ = (2 + (k + 1 : ℂ) * (z - 2)) * z ^ n := by rw [hzpow, mul_comm]

/-- Reciprocal derivative formula at a root `z` of `kFibCharPoly k` (`2 ≤ k`). -/
theorem inv_eval_derivative_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kFibCharPoly (R := ℂ) k).IsRoot z) :
    ((kFibCharPoly (R := ℂ) k).derivative.eval z)⁻¹ =
      dresdenCoeff k z * z ^ (-(k : ℤ) + 1) := by
  have h := pow_div_eval_derivative_kFibCharPoly hk hz 0
  rwa [pow_zero, one_div, Nat.cast_zero, zero_sub] at h

/-- All complex roots of `kFibCharPoly k` (`2 ≤ k`) have multiplicity at most `1`, so the root
multiset has no duplicates. -/
theorem nodup_roots_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    (kFibCharPoly (R := ℂ) k).roots.Nodup := by
  set p : ℂ[X] := kFibCharPoly (R := ℂ) k
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra! hgt
  have hdvd : (Polynomial.X - Polynomial.C z) ^ 2 ∣ p :=
    dvd_trans (pow_dvd_pow (Polynomial.X - Polynomial.C z) (by omega : 2 ≤ p.rootMultiplicity z))
      (Polynomial.pow_rootMultiplicity_dvd p z)
  obtain ⟨q, hq⟩ := hdvd
  have hz_root : p.IsRoot z := by rw [Polynomial.IsRoot.def, hq]; simp
  have hderiv_zero : p.derivative.eval z = 0 := by
    rw [hq, sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
      Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
    simp
  exact eval_derivative_kFibCharPoly_ne_zero hk hz_root hderiv_zero

/-- For `2 ≤ k`, `kFibCharPoly (R := ℂ) k` has exactly `k` distinct complex roots. -/
@[simp] theorem card_roots_toFinset_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    (kFibCharPoly (R := ℂ) k).roots.toFinset.card = k := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots_kFibCharPoly hk),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_kFibCharPoly]

/-- Linear factorization of `kFibCharPoly (R := ℂ) k` (`2 ≤ k`) over its finset of complex roots. -/
theorem prod_X_sub_C_roots_toFinset_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    (∏ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset, (Polynomial.X - Polynomial.C z)) =
      kFibCharPoly (R := ℂ) k := by
  set p : ℂ[X] := kFibCharPoly (R := ℂ) k
  have hmult := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_kFibCharPoly (R := ℂ) k) IsAlgClosed.card_roots_eq_natDegree
  change ((p.roots.dedup).map fun z ↦ Polynomial.X - Polynomial.C z).prod = p
  rw [Multiset.dedup_eq_self.mpr (nodup_roots_kFibCharPoly hk), hmult]

/-! ### Lagrange partial fractions, Dresden's Binet formula, and Remark 2.3 first formula -/

private noncomputable def lagrangeCofactor (S : Finset ℂ) (z : ℂ) : ℂ[X] :=
  ∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)

private theorem monic_lagrangeCofactor (S : Finset ℂ) (z : ℂ) :
    (lagrangeCofactor S z).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w

private theorem natDegree_lagrangeCofactor {S : Finset ℂ} {z : ℂ} (hz : z ∈ S) :
    (lagrangeCofactor S z).natDegree = S.card - 1 := by
  rw [lagrangeCofactor, Polynomial.natDegree_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w]
  simp [Finset.card_erase_of_mem hz]

private theorem eval_lagrangeCofactor_of_ne {S : Finset ℂ} {z u : ℂ} (hu : u ∈ S) (hne : u ≠ z) :
    (lagrangeCofactor S z).eval u = 0 := by
  rw [lagrangeCofactor, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hu⟩) (by simp)

private theorem eval_derivative_eq_eval_lagrangeCofactor {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset) :
    (kFibCharPoly (R := ℂ) k).derivative.eval z =
      (lagrangeCofactor (kFibCharPoly (R := ℂ) k).roots.toFinset z).eval z := by
  set S := (kFibCharPoly (R := ℂ) k).roots.toFinset
  have hfac : kFibCharPoly (R := ℂ) k =
      (Polynomial.X - Polynomial.C z) * lagrangeCofactor S z := by
    rw [← prod_X_sub_C_roots_toFinset_kFibCharPoly hk, lagrangeCofactor,
      Finset.mul_prod_erase S (fun w ↦ Polynomial.X - Polynomial.C w) hz]
  rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
  simp

/-- Euler–Lagrange partial-fraction vanishing and normalization identity for the roots of
`kFibCharPoly k` (`2 ≤ k`): for `m < k`,
`∑ z ∈ roots, z ^ m / p'(z) = 1` when `m = k - 1` and `0` otherwise. -/
theorem sum_pow_div_eval_derivative_kFibCharPoly_of_lt {k m : ℕ} (hk : 2 ≤ k) (hm : m < k) :
    (∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
      z ^ m / (kFibCharPoly (R := ℂ) k).derivative.eval z) =
      if m = k - 1 then 1 else 0 := by
  set p : ℂ[X] := kFibCharPoly (R := ℂ) k
  set S : Finset ℂ := p.roots.toFinset
  have hp_ne : p ≠ 0 := (monic_kFibCharPoly k).ne_zero
  have hS_card : S.card = k := card_roots_toFinset_kFibCharPoly hk
  let Q : ℂ[X] := ∑ z ∈ S, Polynomial.C (z ^ m / p.derivative.eval z) * lagrangeCofactor S z
  have hQ_deg : Q.natDegree ≤ k - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun z hz ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_lagrangeCofactor hz, hS_card]
  have hQ_eval : ∀ u ∈ S, Q.eval u = u ^ m := fun u hu ↦ by
    have hu_root : p.IsRoot u := (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hu)
    have hp'u : p.derivative.eval u ≠ 0 := eval_derivative_kFibCharPoly_ne_zero hk hu_root
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single u]
    · rw [← eval_derivative_eq_eval_lagrangeCofactor hk hu, div_mul_cancel₀ _ hp'u]
    · exact fun _ _ hzu ↦ by rw [eval_lagrangeCofactor_of_ne hu hzu.symm, mul_zero]
    · exact fun hnot ↦ absurd hu hnot
  have hQ_eq : Q = Polynomial.X ^ m := by
    by_contra hne
    set R : ℂ[X] := Q - Polynomial.X ^ m
    have hR_ne : R ≠ 0 := sub_ne_zero.mpr hne
    have hR_deg : R.natDegree ≤ k - 1 := by
      refine (Polynomial.natDegree_sub_le Q (Polynomial.X ^ m)).trans ?_
      rw [Polynomial.natDegree_X_pow]; omega
    have hsub : S ⊆ R.roots.toFinset := fun u hu ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
      simp [R, hQ_eval u hu]
    have hcard_le : k ≤ k - 1 := calc
      k = S.card := hS_card.symm
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
      _ ≤ k - 1 := hR_deg
    omega
  have hcoeff := congrArg (fun P : ℂ[X] ↦ P.coeff (k - 1)) hQ_eq
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] at hcoeff
  have hlhs : (∑ z ∈ S, z ^ m / p.derivative.eval z * (lagrangeCofactor S z).coeff (k - 1)) =
      ∑ z ∈ S, z ^ m / p.derivative.eval z := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hdeg_z : (lagrangeCofactor S z).natDegree = k - 1 := by
      rw [natDegree_lagrangeCofactor hz, hS_card]
    rw [← hdeg_z, Polynomial.coeff_natDegree, (monic_lagrangeCofactor S z).leadingCoeff, mul_one]
  rw [hlhs, Polynomial.coeff_X_pow] at hcoeff
  simpa [eq_comm] using hcoeff

private theorem kGenFib_eq_sum_pow_div_derivative {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (kGenFib k n : ℂ) =
      ∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
        z ^ n / (kFibCharPoly (R := ℂ) k).derivative.eval z := by
  set p : ℂ[X] := kFibCharPoly (R := ℂ) k
  set S : Finset ℂ := p.roots.toFinset
  have hp_ne : p ≠ 0 := (monic_kFibCharPoly k).ne_zero
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < k
    · rw [sum_pow_div_eval_derivative_kFibCharPoly_of_lt hk hlt]
      by_cases heq : n = k - 1
      · subst heq; simp [kGenFib_pred (by omega : 1 ≤ k)]
      · simp [heq, kGenFib_of_lt (by omega : n + 1 < k)]
    · have hle : k ≤ n := not_lt.mp hlt
      rw [kGenFib_rec (by omega : 1 ≤ k) hle, Nat.cast_sum]
      have hrec_term : ∀ z ∈ S, z ^ n / p.derivative.eval z =
          ∑ i ∈ Finset.Icc 1 k, z ^ (n - i) / p.derivative.eval z := fun z hz ↦ by
        have hz_root : p.IsRoot z := (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hz)
        have heval := hz_root.eq_zero
        rw [eval_kFibCharPoly, sub_eq_zero] at heval
        have hzn : z ^ n = ∑ i ∈ Finset.Icc 1 k, z ^ (n - i) := by
          calc z ^ n = z ^ (n - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
            _ = z ^ (n - k) * ∑ i ∈ Finset.Icc 1 k, z ^ (k - i) := by rw [heval]
            _ = ∑ i ∈ Finset.Icc 1 k, z ^ (n - i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hik := (Finset.mem_Icc.mp hi).2
              rw [← pow_add, show n - k + (k - i) = n - i by omega]
        rw [hzn, Finset.sum_div]
      calc (∑ i ∈ Finset.Icc 1 k, (kGenFib k (n - i) : ℂ))
          = ∑ i ∈ Finset.Icc 1 k, ∑ z ∈ S, z ^ (n - i) / p.derivative.eval z :=
            Finset.sum_congr rfl fun i hi ↦ ih (n - i) (by have := Finset.mem_Icc.mp hi; omega)
        _ = ∑ z ∈ S, ∑ i ∈ Finset.Icc 1 k, z ^ (n - i) / p.derivative.eval z := Finset.sum_comm
        _ = ∑ z ∈ S, z ^ n / p.derivative.eval z :=
            Finset.sum_congr rfl fun z hz ↦ (hrec_term z hz).symm

/-- Dresden's simplified Binet formula for the `k`-generalized Fibonacci sequence (`2 ≤ k`): for
every `n : ℕ`,
`F_n^{(k)} = ∑_{z ∈ roots} ((z - 1) / (2 + (k + 1) * (z - 2))) * z ^ (n - k + 1)`. -/
theorem kGenFib_eq_sum_dresdenCoeff {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (kGenFib k n : ℂ) =
      ∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
        dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) + 1) := by
  have hp_ne : kFibCharPoly (R := ℂ) k ≠ 0 := (monic_kFibCharPoly k).ne_zero
  rw [kGenFib_eq_sum_pow_div_derivative hk n]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  exact pow_div_eval_derivative_kFibCharPoly hk
    ((Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hz)) n

/-- Explicit Dresden-type root-sum expansion for any complex sequence `G` solving the order-`k`
`k`-Fibonacci recurrence (`2 ≤ k`, `k ≤ n`). -/
theorem eq_sum_dresdenCoeff_of_rec {k : ℕ} (hk : 2 ≤ k) {G : ℕ → ℂ}
    (hrec : ∀ n, k ≤ n → G n = ∑ i ∈ Finset.Icc 1 k, G (n - i)) {n : ℕ} (hn : k ≤ n) :
    G n =
      G 0 * (∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
          dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ))) +
        (∑ m ∈ Finset.range (k - 2),
          G (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
            ∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
              dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) - (j : ℤ))) +
        G (k - 1) * (∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
          dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) + 1)) := by
  rw [eq_sum_kGenFib_of_rec_of_le hk hrec hn, kGenFib_eq_sum_dresdenCoeff hk (n - 1),
    kGenFib_eq_sum_dresdenCoeff hk n,
    show ((n - 1 : ℕ) : ℤ) - (k : ℤ) + 1 = (n : ℤ) - (k : ℤ) by omega]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < k - 2 := Finset.mem_range.mp hm
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2
  rw [kGenFib_eq_sum_dresdenCoeff hk (n - 1 - j),
    show ((n - 1 - j : ℕ) : ℤ) - (k : ℤ) + 1 = (n : ℤ) - (k : ℤ) - (j : ℤ) by omega]

/-- Explicit Dresden-type root-sum expansion for `kGenFibLike k g n` over `ℂ` (`2 ≤ k`, `k ≤ n`). -/
theorem kGenFibLike_eq_sum_dresdenCoeff {k : ℕ} (hk : 2 ≤ k) (g : ℕ → ℂ) {n : ℕ} (hn : k ≤ n) :
    kGenFibLike k g n =
      g 0 * (∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
          dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ))) +
        (∑ m ∈ Finset.range (k - 2),
          g (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
            ∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
              dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) - (j : ℤ))) +
        g (k - 1) * (∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
          dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) + 1)) := by
  rw [eq_sum_dresdenCoeff_of_rec hk (fun _ h ↦ kGenFibLike_rec g h) hn,
    kGenFibLike_of_lt g (by omega), kGenFibLike_of_lt g (by omega)]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < k - 2 := Finset.mem_range.mp hm
  rw [kGenFibLike_of_lt g (by omega)]

/-- Explicit Dresden-type root-sum expansion for any `ℕ`-valued `k`-generalized Fibonacci-like
sequence `G` (`2 ≤ k`, `k ≤ n`), using the shifted exponents `n - k`, `n - k - j`, and
`n - k + 1`. -/
theorem IsKGenFibLike.eq_sum_dresdenCoeff {k : ℕ} {G : ℕ → ℕ} (hk : 2 ≤ k) (hG : IsKGenFibLike k G)
    {n : ℕ} (hn : k ≤ n) :
    (G n : ℂ) =
      (G 0 : ℂ) * (∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
          dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ))) +
        (∑ m ∈ Finset.range (k - 2),
          (G (m + 1) : ℂ) * ∑ j ∈ Finset.Icc 0 (m + 1),
            ∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
              dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) - (j : ℤ))) +
        (G (k - 1) : ℂ) * (∑ z ∈ (kFibCharPoly (R := ℂ) k).roots.toFinset,
          dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) + 1)) :=
  eq_sum_dresdenCoeff_of_rec hk
    (fun m hm ↦ by simpa using congrArg (Nat.cast (R := ℂ)) (hG.rec_eq hm)) hn

/-- Counterexample to the unshifted exponents `n - 2`, `n - 2 - j`, and `n - 1` for `k ≥ 3`:
for `k = 3`, `G = kGenFib 3`, and `n = 3`, `IsKGenFibLike 3 G` and `3 ≤ 3` hold with
`(G 3 : ℂ) = 1`, whereas the unshifted root-sum expression evaluates to `2 ≠ (G 3 : ℂ)`. -/
theorem remark_2_3_first_formula_counterexample :
    let G : ℕ → ℕ := kGenFib 3
    let S : Finset ℂ := (kFibCharPoly (R := ℂ) 3).roots.toFinset
    let unshifted : ℂ :=
      (G 0 : ℂ) * (∑ z ∈ S, dresdenCoeff 3 z * z ^ ((3 : ℤ) - 2)) +
        (∑ m ∈ Finset.range (3 - 2),
          (G (m + 1) : ℂ) * ∑ j ∈ Finset.Icc 0 (m + 1),
            ∑ z ∈ S, dresdenCoeff 3 z * z ^ ((3 : ℤ) - 2 - (j : ℤ))) +
        (G (3 - 1) : ℂ) * (∑ z ∈ S, dresdenCoeff 3 z * z ^ ((3 : ℤ) - 1))
    IsKGenFibLike 3 G ∧ 3 ≤ 3 ∧ (G 3 : ℂ) = 1 ∧ unshifted = 2 ∧ (G 3 : ℂ) ≠ unshifted := by
  intro G S unshifted
  have hG3 : (G 3 : ℂ) = 1 := by simp [G]
  have hG0 : G 0 = 0 := kGenFib_of_lt (by omega)
  have hG1 : G 1 = 0 := kGenFib_of_lt (by omega)
  have hG2 : G 2 = 1 := kGenFib_pred (by omega)
  have hsum4 : (∑ z ∈ S, dresdenCoeff 3 z * z ^ ((3 : ℤ) - 1)) = 2 := by
    have h4 := (kGenFib_eq_sum_dresdenCoeff (by omega : 2 ≤ 3) 4).symm
    have hk4 : kGenFib 3 4 = 2 := by
      rw [kGenFib_eq_two_pow_of_le_two_mul_sub_one (by omega : 2 ≤ 3) (by omega) (by omega)]
      norm_num
    simpa [S, hk4] using h4
  have hun : unshifted = 2 := by
    change (G 0 : ℂ) * _ + (∑ m ∈ Finset.range 1, (G (m + 1) : ℂ) * _) +
      (G 2 : ℂ) * (∑ z ∈ S, dresdenCoeff 3 z * z ^ ((3 : ℤ) - 1)) = 2
    rw [Finset.range_one, Finset.sum_singleton, zero_add, hG0, hG1, hG2, hsum4]; norm_num
  exact ⟨isKGenFibLike_kGenFib (by omega), le_rfl, hG3, hun, by rw [hG3, hun]; norm_num⟩

/-! ### Error bounds and Dresden's nearest-integer rounding formula -/

private theorem two_mul_lt_two_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k < 2 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => decide
  | succ d ih =>
    have hpow : 4 ≤ 2 ^ (3 + d) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 2 ≤ 3 + d)
    have hstep := ih (Nat.le_add_right 3 d)
    rw [← add_assoc, pow_succ']
    omega

private theorem add_one_le_two_pow_pred {k : ℕ} (hk : 3 ≤ k) : k + 1 ≤ 2 ^ (k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => decide
  | succ d ih =>
    have hstep := ih (Nat.le_add_right 3 d)
    rw [show 3 + d - 1 = 2 + d by omega] at hstep
    rw [show 3 + (d + 1) - 1 = (2 + d) + 1 by omega, pow_succ']
    have hpow : 1 ≤ 2 ^ (2 + d) := Nat.one_le_pow _ _ (by omega)
    omega

private theorem four_mul_le_two_pow_succ : ∀ s : ℕ, 4 * s ≤ 2 ^ (s + 1)
  | 0 => by decide
  | 1 => by decide
  | s + 2 => by
    have ih := four_mul_le_two_pow_succ (s + 1)
    change 4 * (s + 1) ≤ 2 ^ (s + 2) at ih
    have hpow : 4 ≤ 2 ^ (s + 2) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 2 ≤ s + 2)
    rw [show s + 2 + 1 = (s + 2) + 1 from rfl, pow_succ']
    omega

private theorem sixteen_mul_succ_le_five_mul_two_pow {k : ℕ} (hk : 4 ≤ k) :
    16 * (k + 1) ≤ 5 * 2 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => decide
  | succ d ih =>
    have hstep := ih (Nat.le_add_right 4 d)
    have hpow : 16 ≤ 2 ^ (4 + d) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 4 ≤ 4 + d)
    rw [← add_assoc, pow_succ']
    omega

private theorem two_mul_mul_succ_le_three_mul_two_pow {k : ℕ} (hk : 4 ≤ k) :
    2 * k * (k + 1) ≤ 3 * 2 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => decide
  | succ d ih =>
    have hstep := ih (Nat.le_add_right 4 d)
    have hlin := sixteen_mul_succ_le_five_mul_two_pow (Nat.le_add_right 4 d)
    calc 2 * (4 + (d + 1)) * (4 + (d + 1) + 1)
        = 2 * (4 + d) * (4 + d + 1) + 4 * (4 + d + 1) := by ring
      _ ≤ 3 * 2 ^ (4 + d) + 3 * 2 ^ (4 + d) := by omega
      _ = 3 * 2 ^ (4 + (d + 1)) := by rw [← add_assoc, pow_succ']; ring

private theorem two_sub_inv_two_pow_pred_lt_kFibConst {k : ℕ} (hk : 3 ≤ k) :
    2 - 1 / (2 : ℝ) ^ (k - 1) < kFibConst k := by
  set x₀ : ℝ := 2 - 1 / (2 : ℝ) ^ (k - 1)
  have hpow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    have : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 2 ≤ k - 1)
    exact_mod_cast this
  have hx₀_gt1 : 1 < x₀ := by
    have : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hpow_ge4
    linarith [show x₀ = 2 - 1 / (2 : ℝ) ^ (k - 1) from rfl]
  have hx₀_lt2 : x₀ < 2 := by
    have : 0 < 1 / (2 : ℝ) ^ (k - 1) := by positivity
    linarith [show x₀ = 2 - 1 / (2 : ℝ) ^ (k - 1) from rfl]
  have hpk : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hx₀_eq : x₀ = 2 * (1 - 1 / (2 : ℝ) ^ k) := by
    dsimp [x₀]; rw [hpk]; field_simp
  have hbern : 1 - (k : ℝ) / (2 : ℝ) ^ k ≤ (1 - 1 / (2 : ℝ) ^ k) ^ k := by
    have ha : (-2 : ℝ) ≤ -(1 / (2 : ℝ) ^ k) := by
      have : 1 / (2 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_pow k 2 (by omega)) (by positivity)
      linarith
    have hb := one_add_mul_le_pow (a := -(1 / (2 : ℝ) ^ k)) ha k
    linarith [show 1 + (k : ℝ) * -(1 / (2 : ℝ) ^ k) = 1 - (k : ℝ) / (2 : ℝ) ^ k by ring,
      show (1 + -(1 / (2 : ℝ) ^ k)) ^ k = (1 - 1 / (2 : ℝ) ^ k) ^ k by ring]
  have hk_lt_half : (k : ℝ) / (2 : ℝ) ^ k < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hcast : (2 : ℝ) * (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast two_mul_lt_two_pow hk
    linarith
  have hg_gt1 : 1 < x₀ ^ k * (2 - x₀) := by
    have h2sub : 2 - x₀ = 1 / (2 : ℝ) ^ (k - 1) := by dsimp [x₀]; ring
    have hpk_div : (2 : ℝ) ^ k * (1 / (2 : ℝ) ^ (k - 1)) = 2 := by rw [hpk]; field_simp
    have hprod : x₀ ^ k * (2 - x₀) = 2 * (1 - 1 / (2 : ℝ) ^ k) ^ k := by
      rw [h2sub, hx₀_eq, mul_pow]
      calc (2 : ℝ) ^ k * (1 - 1 / (2 : ℝ) ^ k) ^ k * (1 / (2 : ℝ) ^ (k - 1))
          = ((2 : ℝ) ^ k * (1 / (2 : ℝ) ^ (k - 1))) * (1 - 1 / (2 : ℝ) ^ k) ^ k := by ring
        _ = 2 * (1 - 1 / (2 : ℝ) ^ k) ^ k := by rw [hpk_div]
    rw [hprod]; linarith
  set f : ℝ[X] := kFibCharPoly (R := ℝ) k
  have htel_x₀ := congrArg (Polynomial.eval x₀)
    (X_sub_one_mul_kFibCharPoly (R := ℝ) (by omega : 1 ≤ k))
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, pow_succ] at htel_x₀
  have hf_x₀_neg : f.eval x₀ < 0 := by
    have hmul_neg : (x₀ - 1) * f.eval x₀ < 0 := by
      change (x₀ - 1) * (kFibCharPoly (R := ℝ) k).eval x₀ < 0; linarith
    nlinarith
  have htel_2 := congrArg (Polynomial.eval (2 : ℝ))
    (X_sub_one_mul_kFibCharPoly (R := ℝ) (by omega : 1 ≤ k))
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, pow_succ] at htel_2
  have hf_2_pos : 0 < f.eval 2 := by change 0 < (kFibCharPoly (R := ℝ) k).eval 2; linarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Ioo hx₀_lt2.le f.continuous.continuousOn
    ⟨hf_x₀_neg, hf_2_pos⟩
  rw [← eq_kFibConst_of_pos_of_isRoot ((zero_lt_one.trans hx₀_gt1).trans hr_mem.1) hr_root]
  exact hr_mem.1

private theorem kFibConst_two_bounds :
    kFibConst 2 ^ 2 = kFibConst 2 + 1 ∧ (3 : ℝ) / 2 < kFibConst 2 ∧
      kFibConst 2 < 5 / 3 ∧ (14 : ℝ) / 9 < kFibConst 2 := by
  set α := kFibConst 2
  have hα_gt1 : 1 < α := one_lt_kFibConst (by omega)
  have hroot := (isRoot_kFibConst (by omega : 2 ≤ 2)).eq_zero
  rw [eval_kFibCharPoly, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    at hroot
  have hsq : α ^ 2 = α + 1 := by linear_combination hroot
  have h5 : (2 * α - 1) ^ 2 = 5 := by linear_combination 4 * hsq
  have hlt_53 : α < 5 / 3 := by
    have : (6 * α - 3) ^ 2 < 7 ^ 2 := by linear_combination 9 * h5
    nlinarith
  have hgt_149 : (14 : ℝ) / 9 < α := by
    have : (19 : ℝ) ^ 2 < (18 * α - 9) ^ 2 := by linear_combination -81 * h5
    nlinarith
  exact ⟨hsq, by nlinarith, hlt_53, hgt_149⟩

private theorem succ_mul_two_sub_kFibConst_lt_one {k : ℕ} (hk : 3 ≤ k) :
    (k + 1 : ℝ) * (2 - kFibConst k) < 1 := by
  have hε : 2 - kFibConst k < 1 / (2 : ℝ) ^ (k - 1) := by
    linarith [two_sub_inv_two_pow_pred_lt_kFibConst hk]
  have hle : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by exact_mod_cast add_one_le_two_pow_pred hk
  calc (k + 1 : ℝ) * (2 - kFibConst k)
      < (k + 1 : ℝ) * (1 / (2 : ℝ) ^ (k - 1)) := mul_lt_mul_of_pos_left hε (by positivity)
    _ ≤ (2 : ℝ) ^ (k - 1) * (1 / (2 : ℝ) ^ (k - 1)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 := by field_simp

private theorem dresdenDenom_kFibConst_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < 2 + (k + 1 : ℝ) * (kFibConst k - 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num; linarith [kFibConst_two_bounds.2.1]
  · linarith [succ_mul_two_sub_kFibConst_lt_one hk3]

/-- For `2 ≤ k`, the real Dresden prefactor `dresdenRealCoeff k (kFibConst k)` is strictly
positive. -/
theorem dresdenRealCoeff_kFibConst_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < dresdenRealCoeff k (kFibConst k) := by
  rw [dresdenRealCoeff_def]
  exact div_pos (sub_pos.mpr (one_lt_kFibConst hk)) (dresdenDenom_kFibConst_pos hk)

/-- For `2 ≤ k`, `1 / 2 < dresdenRealCoeff k (kFibConst k)`. -/
theorem half_lt_dresdenRealCoeff_kFibConst {k : ℕ} (hk : 2 ≤ k) :
    1 / 2 < dresdenRealCoeff k (kFibConst k) := by
  rw [dresdenRealCoeff_def, div_lt_div_iff₀ (by norm_num) (dresdenDenom_kFibConst_pos hk)]
  nlinarith [kFibConst_lt_two hk, show (2 : ℝ) ≤ (k : ℝ) from Nat.ofNat_le_cast.mpr hk]

/-- For `2 ≤ k`, `dresdenRealCoeff k (kFibConst k) < 1`. -/
theorem dresdenRealCoeff_kFibConst_lt_one {k : ℕ} (hk : 2 ≤ k) :
    dresdenRealCoeff k (kFibConst k) < 1 := by
  rw [dresdenRealCoeff_def, div_lt_one (dresdenDenom_kFibConst_pos hk)]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num; linarith [kFibConst_two_bounds.2.1]
  · linarith [sub_pos.mpr (kFibConst_lt_two hk), succ_mul_two_sub_kFibConst_lt_one hk3]

private theorem dresdenRealCoeff_div_kFibConst_lt_half {k : ℕ} (hk : 2 ≤ k) :
    dresdenRealCoeff k (kFibConst k) / kFibConst k < 1 / 2 := by
  have hα_pos : 0 < kFibConst k := kFibConst_pos hk
  have hden_pos : 0 < 2 + (k + 1 : ℝ) * (kFibConst k - 2) := dresdenDenom_kFibConst_pos hk
  rw [dresdenRealCoeff_def, div_div, div_lt_div_iff₀ (mul_pos hden_pos hα_pos) (by norm_num)]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · obtain ⟨hsq, _, hlt_53, _⟩ := kFibConst_two_bounds
    norm_num; nlinarith
  · set ε : ℝ := 2 - kFibConst k
    have hε_pos : 0 < ε := sub_pos.mpr (kFibConst_lt_two hk)
    have h_lt1 : (k + 1 : ℝ) * ε < 1 := succ_mul_two_sub_kFibConst_lt_one hk3
    have hα_eq : kFibConst k = 2 - ε := by dsimp [ε]; ring
    rw [hα_eq]
    have hsq_pos : 0 < (k + 1 : ℝ) * ε ^ 2 := by positivity
    nlinarith

private theorem one_sub_pow_le_quadratic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, (1 - x) ^ n ≤ 1 - (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2
  | 0 => by simp
  | 1 => by simp
  | n + 1 => by
    have ih := one_sub_pow_le_quadratic hx0 hx1 n
    have hmul : (1 - x) ^ (n + 1) ≤
        (1 - x) * (1 - (n : ℝ) * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih (by linarith)
    have hnonneg : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 3 := by
      rcases n with _ | n'
      · simp
      · have hsub : (↑(n' + 1) : ℝ) - 1 = (n' : ℝ) := by push_cast; ring
        rw [hsub]; positivity
    push_cast
    linarith

private theorem abs_sub_lt_half_of_lt_pred {k n : ℕ} (hk : 2 ≤ k) (hn : n + 1 < k) :
    |(kGenFib k n : ℝ) -
        dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ ((n : ℤ) - (k : ℤ) + 1)| < 1 / 2 := by
  set α := kFibConst k
  set A := dresdenRealCoeff k α
  have hα_pos : 0 < α := kFibConst_pos hk
  have hA_pos : 0 < A := dresdenRealCoeff_kFibConst_pos hk
  have hzpow_le : α ^ ((n : ℤ) - (k : ℤ) + 1) ≤ α⁻¹ := by
    simpa only [zpow_neg_one] using
      zpow_le_zpow_right₀ (one_lt_kFibConst hk).le (by omega : (n : ℤ) - (k : ℤ) + 1 ≤ -1)
  rw [kGenFib_of_lt hn, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_pos (mul_pos hA_pos (zpow_pos hα_pos _))]
  calc A * α ^ ((n : ℤ) - (k : ℤ) + 1)
      ≤ A * α⁻¹ := mul_le_mul_of_nonneg_left hzpow_le hA_pos.le
    _ = A / α := (div_eq_mul_inv A α).symm
    _ < 1 / 2 := dresdenRealCoeff_div_kFibConst_lt_half hk

private theorem abs_sub_lt_half_of_eq_pred {k : ℕ} (hk : 2 ≤ k) :
    |(kGenFib k (k - 1) : ℝ) -
        dresdenRealCoeff k (kFibConst k) *
          (kFibConst k) ^ (((k - 1 : ℕ) : ℤ) - (k : ℤ) + 1)| < 1 / 2 := by
  rw [kGenFib_pred (by omega : 1 ≤ k), Nat.cast_one,
    show ((k - 1 : ℕ) : ℤ) - (k : ℤ) + 1 = 0 by omega, zpow_zero, mul_one, abs_lt]
  exact ⟨by linarith [dresdenRealCoeff_kFibConst_lt_one hk],
    by linarith [half_lt_dresdenRealCoeff_kFibConst hk]⟩

private theorem abs_sub_lt_half_middle_window {k n : ℕ} (hk : 2 ≤ k) (hlo : k ≤ n)
    (hhi : n ≤ 2 * k - 2) :
    |(kGenFib k n : ℝ) -
        dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ ((n : ℤ) - (k : ℤ) + 1)| < 1 / 2 := by
  set α := kFibConst k
  set A := dresdenRealCoeff k α
  have hfib : (kGenFib k n : ℝ) = (2 : ℝ) ^ (n - k) := by
    rw [kGenFib_eq_two_pow_of_le_two_mul_sub_one hk hlo (by omega), Nat.cast_pow, Nat.cast_ofNat]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · obtain rfl : n = 2 := by omega
    obtain ⟨hsq, hgt_32, hlt_53, hgt_149⟩ := kFibConst_two_bounds
    have hden_eq : 2 + (2 + 1 : ℝ) * (α - 2) = 3 * α - 4 := by ring
    have hAα : A * α = 1 / (3 * α - 4) := by
      dsimp [A]; rw [dresdenRealCoeff_def]; push_cast
      rw [hden_eq, div_mul_eq_mul_div]; congr 1; linear_combination hsq
    have hlo_2 : 1 < 1 / (3 * α - 4) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hhi_2 : 1 / (3 * α - 4) < 3 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    rw [hfib]; norm_num; rw [hAα, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hk3' : 3 ≤ k := hk3
    set m : ℕ := n - k + 1
    have hm1 : 1 ≤ m := by omega
    have hmk : m ≤ k - 1 := by omega
    rw [hfib, show n - k = m - 1 by omega, show (n : ℤ) - (k : ℤ) + 1 = (m : ℤ) by omega,
      zpow_natCast]
    set P : ℝ := (2 : ℝ) ^ (m - 1)
    have hP_pos : 0 < P := by positivity
    have h2m : (2 : ℝ) ^ m = 2 * P := by
      dsimp [P]; rw [← pow_succ', Nat.sub_add_cancel hm1]
    set ε : ℝ := 2 - α
    have hε_pos : 0 < ε := sub_pos.mpr (kFibConst_lt_two hk)
    have hε_lt1 : ε < 1 := by linarith [one_lt_kFibConst hk]
    have hε_bound : ε < 1 / (2 : ℝ) ^ (k - 1) := by
      dsimp [ε, α]; linarith [two_sub_inv_two_pow_pred_lt_kFibConst hk3']
    have hden_pos : 0 < 2 - (k + 1 : ℝ) * ε := by
      dsimp [ε, α]; linarith [succ_mul_two_sub_kFibConst_lt_one hk3']
    have hA_eq : A = (1 - ε) / (2 - (k + 1 : ℝ) * ε) := by
      dsimp [A, ε]; rw [dresdenRealCoeff_def]; congr 1 <;> ring
    have hα_pow : α ^ m = 2 * P * (1 - ε / 2) ^ m := by
      have hα_eq : α = 2 * (1 - ε / 2) := by dsimp [ε]; ring
      rw [hα_eq, mul_pow, h2m]
    have hlo_bound : P < A * α ^ m := by
      have hbern : 1 - (m : ℝ) * (ε / 2) ≤ (1 - ε / 2) ^ m := by
        have hb := one_add_mul_le_pow (a := -(ε / 2)) (by linarith) m
        linarith [show 1 + (m : ℝ) * -(ε / 2) = 1 - (m : ℝ) * (ε / 2) by ring,
          show (1 + -(ε / 2)) ^ m = (1 - ε / 2) ^ m by ring]
      have hm_le : (m : ℝ) + 2 ≤ (k + 1 : ℝ) := by exact_mod_cast (show m + 2 ≤ k + 1 by omega)
      have hm_eps2 : 0 < (m : ℝ) * ε ^ 2 := by
        have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
        positivity
      have hineq : 2 - (k + 1 : ℝ) * ε < 2 * (1 - ε) * (1 - ε / 2) ^ m := by
        have h1 : 2 * (1 - ε) * (1 - (m : ℝ) * (ε / 2)) ≤ 2 * (1 - ε) * (1 - ε / 2) ^ m :=
          mul_le_mul_of_nonneg_left hbern (by linarith)
        nlinarith
      rw [hA_eq, hα_pow, div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
      nlinarith
    have hhi_bound : A * α ^ m < P + 1 / 2 := by
      have h1e : 1 - ε < (1 - ε / 2) ^ 2 := by nlinarith
      have hstep1 : (1 - ε) * (1 - ε / 2) ^ m < (1 - ε / 2) ^ (m + 2) := by
        calc (1 - ε) * (1 - ε / 2) ^ m
            < (1 - ε / 2) ^ 2 * (1 - ε / 2) ^ m :=
              mul_lt_mul_of_pos_right h1e (pow_pos (by linarith) m)
          _ = (1 - ε / 2) ^ (m + 2) := by rw [← pow_add, add_comm]
      have hquad := one_sub_pow_le_quadratic (x := ε / 2) (by linarith) (by linarith) (m + 2)
      push_cast at hquad
      set s : ℕ := k - 1 - m
      have hP_eps : P * ε < 1 / (2 : ℝ) ^ (s + 1) := by
        have hp_prod : P * (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ (k - 1) := by
          dsimp [P]; rw [← pow_add, show (m - 1) + (s + 1) = k - 1 by omega]
        rw [lt_div_iff₀ (by positivity)]
        calc P * ε * (2 : ℝ) ^ (s + 1)
            = (2 : ℝ) ^ (k - 1) * ε := by rw [← hp_prod]; ring
          _ < (2 : ℝ) ^ (k - 1) * (1 / (2 : ℝ) ^ (k - 1)) :=
              mul_lt_mul_of_pos_left hε_bound (by positivity)
          _ = 1 := by field_simp
      have htermA : P * (s : ℝ) * ε ≤ 1 / 4 := by
        have hs_nat : (4 : ℝ) * (s : ℝ) ≤ (2 : ℝ) ^ (s + 1) := by
          exact_mod_cast four_mul_le_two_pow_succ s
        have h1 : P * (s : ℝ) * ε ≤ (s : ℝ) / (2 : ℝ) ^ (s + 1) := by
          calc P * (s : ℝ) * ε = (s : ℝ) * (P * ε) := by ring
            _ ≤ (s : ℝ) * (1 / (2 : ℝ) ^ (s + 1)) :=
                mul_le_mul_of_nonneg_left hP_eps.le (Nat.cast_nonneg s)
            _ = (s : ℝ) / (2 : ℝ) ^ (s + 1) := mul_one_div _ _
        exact h1.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
      have hsum_le1 :
          P * ((k : ℝ) - 1 - (m : ℝ)) * ε + (k + 1 : ℝ) * ε / 2 +
            P * ((m : ℝ) + 2) * ((m : ℝ) + 1) * ε ^ 2 / 4 ≤ 1 := by
        have hs_cast : (k : ℝ) - 1 - (m : ℝ) = (s : ℝ) := by
          have hcast : (s : ℝ) + (m : ℝ) + 1 = (k : ℝ) := by
            exact_mod_cast (show s + m + 1 = k by omega)
          linarith
        rw [hs_cast]
        rcases eq_or_lt_of_le hk3' with rfl | hk4
        · have hε4 : ε < 1 / 4 := by norm_num at hε_bound; linarith
          rcases (show m = 1 ∨ m = 2 by omega) with hmeq | hmeq
          · have hs1 : s = 1 := by omega
            have hP1 : P = 1 := by simp [P, hmeq]
            rw [hmeq, hs1, hP1]; norm_num at hε4 ⊢; nlinarith
          · have hs0 : s = 0 := by omega
            have hP2 : P = 2 := by simp [P, hmeq]
            rw [hmeq, hs0, hP2]; norm_num at hε4 ⊢; nlinarith
        · have hpk : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
          have htermB : (k + 1 : ℝ) * ε / 2 < 5 / 16 := by
            have hk_ineq : (16 : ℝ) * ((k : ℝ) + 1) ≤ 5 * (2 : ℝ) ^ k := by
              exact_mod_cast sixteen_mul_succ_le_five_mul_two_pow hk4
            have h1 : (k + 1 : ℝ) * ε / 2 < (k + 1 : ℝ) / (2 * (2 : ℝ) ^ (k - 1)) := by
              have := mul_lt_mul_of_pos_left hε_bound (by positivity : (0 : ℝ) < k + 1)
              linarith [show (k + 1 : ℝ) * (1 / (2 : ℝ) ^ (k - 1)) / 2 =
                (k + 1 : ℝ) / (2 * (2 : ℝ) ^ (k - 1)) by ring]
            exact h1.trans_le
              (by rw [← hpk, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
          have htermC : P * ((m : ℝ) + 2) * ((m : ℝ) + 1) * ε ^ 2 / 4 < 3 / 8 := by
            have hPe_half : P * ε < 1 / 2 := hP_eps.trans_le (div_le_div_of_nonneg_left zero_le_one
              (by norm_num) (by exact_mod_cast Nat.le_self_pow (by omega : s + 1 ≠ 0) 2))
            have hprod_m : ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ ((k : ℝ) + 1) * (k : ℝ) :=
              mul_le_mul (by exact_mod_cast (show m + 2 ≤ k + 1 by omega))
                (by exact_mod_cast (show m + 1 ≤ k by omega)) (by positivity) (by positivity)
            have hk_quad : (2 : ℝ) * (k : ℝ) * ((k : ℝ) + 1) ≤ 3 * (2 : ℝ) ^ k := by
              exact_mod_cast two_mul_mul_succ_le_three_mul_two_pow hk4
            have hstepA : (P * ε) * (((m : ℝ) + 2) * ((m : ℝ) + 1)) ≤
                (1 / 2) * (((k : ℝ) + 1) * (k : ℝ)) :=
              mul_le_mul hPe_half.le hprod_m (by positivity) (by norm_num)
            have hstepB : ((P * ε) * (((m : ℝ) + 2) * ((m : ℝ) + 1))) * ε <
                ((1 / 2) * (((k : ℝ) + 1) * (k : ℝ))) * (1 / (2 : ℝ) ^ (k - 1)) :=
              mul_lt_mul_of_pos_of_nonneg hstepA hε_bound (by positivity) (by positivity)
            calc P * ((m : ℝ) + 2) * ((m : ℝ) + 1) * ε ^ 2 / 4
                = (((P * ε) * (((m : ℝ) + 2) * ((m : ℝ) + 1))) * ε) / 4 := by ring
              _ < (((1 / 2) * (((k : ℝ) + 1) * (k : ℝ))) * (1 / (2 : ℝ) ^ (k - 1))) / 4 := by
                  linarith
              _ = (2 * (k : ℝ) * ((k : ℝ) + 1)) / (8 * (2 : ℝ) ^ k) := by rw [hpk]; ring
              _ ≤ (3 * (2 : ℝ) ^ k) / (8 * (2 : ℝ) ^ k) :=
                  div_le_div_of_nonneg_right hk_quad (by positivity)
              _ = 3 / 8 := by field_simp
          linarith
      rw [hA_eq, hα_pow, div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      have h1 : (1 - ε) * (2 * P * (1 - ε / 2) ^ m) < 2 * P * (1 - ε / 2) ^ (m + 2) := by
        calc (1 - ε) * (2 * P * (1 - ε / 2) ^ m)
            = 2 * P * ((1 - ε) * (1 - ε / 2) ^ m) := by ring
          _ < 2 * P * (1 - ε / 2) ^ (m + 2) := mul_lt_mul_of_pos_left hstep1 (by positivity)
      have h2 : 2 * P * (1 - ε / 2) ^ (m + 2) ≤
          2 * P * (1 - ((m : ℝ) + 2) * (ε / 2) +
            ((m : ℝ) + 2) * (((m : ℝ) + 2) - 1) / 2 * (ε / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hquad (by positivity)
      linarith [show 2 * P * (1 - ((m : ℝ) + 2) * (ε / 2) +
            ((m : ℝ) + 2) * (((m : ℝ) + 2) - 1) / 2 * (ε / 2) ^ 2) =
          2 * P - P * ((m : ℝ) + 2) * ε +
            P * ((m : ℝ) + 2) * ((m : ℝ) + 1) * ε ^ 2 / 4 by ring,
        show (P + 1 / 2) * (2 - (k + 1 : ℝ) * ε) =
          2 * P + 1 - P * (k + 1 : ℝ) * ε - (k + 1 : ℝ) * ε / 2 by ring]
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩

private theorem unit_disk_dresden_sq_bound {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    4 * ((k : ℝ) - 1) ^ 2 * ‖z - 1‖ ^ 2 <
      ‖(k + 1 : ℂ) * z - 2 * (k : ℂ)‖ ^ 2 * ‖2 - z‖ ^ 2 := by
  have hz_sq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    nlinarith
  set v : ℝ := 1 - (z.re ^ 2 + z.im ^ 2)
  set t : ℝ := (z.re - 1) ^ 2 + z.im ^ 2
  set c : ℝ := (k : ℝ) - 2
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have ht : 0 ≤ t := by positivity
  have hc : 0 ≤ c := by
    dsimp [c]; linarith [show (2 : ℝ) ≤ (k : ℝ) from Nat.ofNat_le_cast.mpr hk]
  have hn1 : ‖z - 1‖ ^ 2 = t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [t]; ring
  have hn2 : ‖2 - z‖ ^ 2 = 1 + 2 * t + v := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [t, v]; ring
  have hn3 : ‖(k + 1 : ℂ) * z - 2 * (k : ℂ)‖ ^ 2 =
      (c + 1) ^ 2 + 2 * (c + 2) * (c + 3) * t + (c + 1) * (c + 3) * v := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [t, v, c]; ring
  rw [hn1, hn2, hn3, show (k : ℝ) - 1 = c + 1 by dsimp [c]; ring]
  have hid :
      ((c + 1) ^ 2 + 2 * (c + 2) * (c + 3) * t + (c + 1) * (c + 3) * v) * (1 + 2 * t + v) -
        4 * (c + 1) ^ 2 * t =
      (c + 1) ^ 2 + (6 * c + 10) * t + (c + 1) * (2 * c + 4) * v +
        4 * (c + 2) * (c + 3) * t ^ 2 + (4 * c ^ 2 + 18 * c + 18) * t * v +
        (c + 1) * (c + 3) * v ^ 2 := by ring
  have hpos : 0 < (c + 1) ^ 2 + (6 * c + 10) * t + (c + 1) * (2 * c + 4) * v +
      4 * (c + 2) * (c + 3) * t ^ 2 + (4 * c ^ 2 + 18 * c + 18) * t * v +
      (c + 1) * (c + 3) * v ^ 2 := by positivity
  linarith

private theorem abs_sub_lt_half_of_two_mul_sub_one_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k - 1 ≤ n) :
    |(kGenFib k n : ℝ) -
        dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ ((n : ℤ) - (k : ℤ) + 1)| < 1 / 2 := by
  set α : ℝ := kFibConst k
  set p : ℂ[X] := kFibCharPoly (R := ℂ) k
  set S : Finset ℂ := p.roots.toFinset
  have hp_ne : p ≠ 0 := (monic_kFibCharPoly k).ne_zero
  have hα_root_C : p.IsRoot (α : ℂ) := by
    rw [Polynomial.IsRoot.def, show p = (kFibCharPoly (R := ℝ) k).map Complex.ofRealHom by
      simp [p]]
    change Polynomial.eval (Complex.ofRealHom α)
      ((kFibCharPoly (R := ℝ) k).map Complex.ofRealHom) = 0
    rw [Polynomial.eval_map_apply, (isRoot_kFibConst hk).eq_zero, map_zero]
  have hα_mem : (α : ℂ) ∈ S :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hα_root_C)
  set d : ℕ := n - (k - 1)
  have hkd : k ≤ d := by omega
  have hexp : (n : ℤ) - (k : ℤ) + 1 = (d : ℤ) := by omega
  have hdiff_C :
      (((kGenFib k n : ℝ) - dresdenRealCoeff k α * α ^ ((n : ℤ) - (k : ℤ) + 1) : ℝ) : ℂ) =
        ∑ z ∈ S.erase (α : ℂ), dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) + 1) := by
    have hsum := kGenFib_eq_sum_dresdenCoeff hk n
    rw [← Finset.add_sum_erase S _ hα_mem] at hsum
    push_cast; rw [ofReal_dresdenRealCoeff, hsum]; ring
  have habs_le :
      |(kGenFib k n : ℝ) - dresdenRealCoeff k α * α ^ ((n : ℤ) - (k : ℤ) + 1)| ≤
        ∑ z ∈ S.erase (α : ℂ), ‖dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) + 1)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_C]
    exact norm_sum_le _ _
  have hcard_erase : (S.erase (α : ℂ)).card = k - 1 := by
    rw [Finset.card_erase_of_mem hα_mem, card_roots_toFinset_kFibCharPoly hk]
  have hterm_lt : ∀ z ∈ S.erase (α : ℂ),
      ‖dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) + 1)‖ < 1 / (2 * ((k : ℝ) - 1)) := by
    intro z hz
    obtain ⟨hz_ne_α, hz_S⟩ := Finset.mem_erase.mp hz
    have hz_root : p.IsRoot z := (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hz_S)
    have hz_lt1 : ‖z‖ < 1 := norm_lt_one_of_isRoot_kFibCharPoly hk hz_root hz_ne_α
    have hnorm_prod : ‖z‖ ^ k * ‖2 - z‖ = 1 := by
      have := congrArg norm (pow_mul_two_sub_eq_one_of_isRoot_kFibCharPoly hk hz_root)
      rwa [norm_mul, norm_pow, norm_one] at this
    have h2z_pos : 0 < ‖2 - z‖ := by
      by_contra! hle
      rw [le_antisymm hle (norm_nonneg _), mul_zero] at hnorm_prod
      exact zero_ne_one hnorm_prod
    have hzd_le : ‖z ^ ((n : ℤ) - (k : ℤ) + 1)‖ ≤ 1 / ‖2 - z‖ := by
      rw [hexp, zpow_natCast, norm_pow, ← (eq_div_iff h2z_pos.ne').mpr hnorm_prod]
      exact pow_le_pow_of_le_one (norm_nonneg z) hz_lt1.le hkd
    have hsq := unit_disk_dresden_sq_bound hk hz_lt1.le
    have hden_eq : 2 + (k + 1 : ℂ) * (z - 2) = (k + 1 : ℂ) * z - 2 * (k : ℂ) := by ring
    have hden_pos : 0 < ‖(k + 1 : ℂ) * z - 2 * (k : ℂ)‖ :=
      norm_pos_iff.mpr
        (hden_eq ▸ two_add_succ_mul_sub_two_ne_zero_of_isRoot_kFibCharPoly hk hz_root)
    have hk1_pos : 0 < (k : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ (k : ℝ) from Nat.ofNat_le_cast.mpr hk]
    have hprod_gt :
        2 * ((k : ℝ) - 1) * ‖z - 1‖ < ‖(k + 1 : ℂ) * z - 2 * (k : ℂ)‖ * ‖2 - z‖ := by
      have hsq' : (2 * ((k : ℝ) - 1) * ‖z - 1‖) ^ 2 <
          (‖(k + 1 : ℂ) * z - 2 * (k : ℂ)‖ * ‖2 - z‖) ^ 2 := by
        calc (2 * ((k : ℝ) - 1) * ‖z - 1‖) ^ 2
            = 4 * ((k : ℝ) - 1) ^ 2 * ‖z - 1‖ ^ 2 := by ring
          _ < ‖(k + 1 : ℂ) * z - 2 * (k : ℂ)‖ ^ 2 * ‖2 - z‖ ^ 2 := hsq
          _ = (‖(k + 1 : ℂ) * z - 2 * (k : ℂ)‖ * ‖2 - z‖) ^ 2 := by ring
      nlinarith [mul_pos hden_pos h2z_pos, norm_nonneg (z - 1)]
    rw [dresdenCoeff_def, hden_eq, norm_mul, norm_div]
    calc (‖z - 1‖ / ‖(k + 1 : ℂ) * z - 2 * (k : ℂ)‖) * ‖z ^ ((n : ℤ) - (k : ℤ) + 1)‖
        ≤ (‖z - 1‖ / ‖(k + 1 : ℂ) * z - 2 * (k : ℂ)‖) * (1 / ‖2 - z‖) :=
          mul_le_mul_of_nonneg_left hzd_le (by positivity)
      _ = ‖z - 1‖ / (‖(k + 1 : ℂ) * z - 2 * (k : ℂ)‖ * ‖2 - z‖) := by ring
      _ < 1 / (2 * ((k : ℝ) - 1)) := by
          rw [div_lt_div_iff₀ (mul_pos hden_pos h2z_pos) (by positivity)]; linarith
  refine habs_le.trans_lt ?_
  calc (∑ z ∈ S.erase (α : ℂ), ‖dresdenCoeff k z * z ^ ((n : ℤ) - (k : ℤ) + 1)‖)
      < ∑ _z ∈ S.erase (α : ℂ), (1 / (2 * ((k : ℝ) - 1))) :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hterm_lt
    _ = ((k - 1 : ℕ) : ℝ) * (1 / (2 * ((k : ℝ) - 1))) := by
        rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
    _ = 1 / 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
          linarith [show (2 : ℝ) ≤ (k : ℝ) from Nat.ofNat_le_cast.mpr hk]
        field_simp [hk1_ne]

/-- Uniform `< 1 / 2` approximation of `kGenFib k n` by its single dominant real term
`dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ (n - k + 1)` for all `2 ≤ k` and `n : ℕ`. -/
theorem abs_kGenFib_sub_dresdenRealCoeff_mul_zpow_lt_half {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    |(kGenFib k n : ℝ) -
        dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ ((n : ℤ) - (k : ℤ) + 1)| < 1 / 2 := by
  by_cases hlt : n + 1 < k
  · exact abs_sub_lt_half_of_lt_pred hk hlt
  · by_cases heq : n = k - 1
    · subst heq; exact abs_sub_lt_half_of_eq_pred hk
    · by_cases hmid : n ≤ 2 * k - 2
      · exact abs_sub_lt_half_middle_window hk (by omega) hmid
      · exact abs_sub_lt_half_of_two_mul_sub_one_le hk (by omega)

/-- Dresden's nearest-integer rounding formula for `k`-generalized Fibonacci numbers (`2 ≤ k`):
for every `n : ℕ`,
`dresdenRound (dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ (n - k + 1)) = kGenFib k n`. -/
theorem dresdenRound_kFibConst_eq_kGenFib {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    dresdenRound (dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ ((n : ℤ) - (k : ℤ) + 1)) =
      (kGenFib k n : ℤ) :=
  dresdenRound_eq_of_abs_sub_lt_half
    (by simpa using abs_kGenFib_sub_dresdenRealCoeff_mul_zpow_lt_half hk n)

/-- Nearest-integer rounding expansion for any integer sequence `G` solving the order-`k`
`k`-Fibonacci recurrence (`2 ≤ k`, `k ≤ n`), evaluated at the unique positive root `kFibConst k`
with exponents `n - k`, `n - k - j`, and `n - k + 1`. -/
theorem eq_sum_dresdenRound_of_rec {k : ℕ} (hk : 2 ≤ k) {G : ℕ → ℤ}
    (hrec : ∀ n, k ≤ n → G n = ∑ i ∈ Finset.Icc 1 k, G (n - i)) {n : ℕ} (hn : k ≤ n) :
    G n =
      G 0 * dresdenRound (dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ ((n : ℤ) - (k : ℤ))) +
        (∑ m ∈ Finset.range (k - 2),
          G (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
            dresdenRound (dresdenRealCoeff k (kFibConst k) *
              (kFibConst k) ^ ((n : ℤ) - (k : ℤ) - (j : ℤ)))) +
        G (k - 1) * dresdenRound (dresdenRealCoeff k (kFibConst k) *
          (kFibConst k) ^ ((n : ℤ) - (k : ℤ) + 1)) := by
  rw [eq_sum_kGenFib_of_rec_of_le hk hrec hn, ← dresdenRound_kFibConst_eq_kGenFib hk (n - 1),
    ← dresdenRound_kFibConst_eq_kGenFib hk n,
    show ((n - 1 : ℕ) : ℤ) - (k : ℤ) + 1 = (n : ℤ) - (k : ℤ) by omega]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < k - 2 := Finset.mem_range.mp hm
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2
  rw [← dresdenRound_kFibConst_eq_kGenFib hk (n - 1 - j),
    show ((n - 1 - j : ℕ) : ℤ) - (k : ℤ) + 1 = (n : ℤ) - (k : ℤ) - (j : ℤ) by omega]

/-- Nearest-integer rounding expansion for `kGenFibLike k g n` over `ℤ` (`2 ≤ k`, `k ≤ n`). -/
theorem kGenFibLike_eq_sum_dresdenRound {k : ℕ} (hk : 2 ≤ k) (g : ℕ → ℤ) {n : ℕ} (hn : k ≤ n) :
    kGenFibLike k g n =
      g 0 * dresdenRound (dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ ((n : ℤ) - (k : ℤ))) +
        (∑ m ∈ Finset.range (k - 2),
          g (m + 1) * ∑ j ∈ Finset.Icc 0 (m + 1),
            dresdenRound (dresdenRealCoeff k (kFibConst k) *
              (kFibConst k) ^ ((n : ℤ) - (k : ℤ) - (j : ℤ)))) +
        g (k - 1) * dresdenRound (dresdenRealCoeff k (kFibConst k) *
          (kFibConst k) ^ ((n : ℤ) - (k : ℤ) + 1)) := by
  rw [eq_sum_dresdenRound_of_rec hk (fun _ h ↦ kGenFibLike_rec g h) hn,
    kGenFibLike_of_lt g (by omega), kGenFibLike_of_lt g (by omega)]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < k - 2 := Finset.mem_range.mp hm
  rw [kGenFibLike_of_lt g (by omega)]

/-- Nearest-integer rounding expansion for any `ℕ`-valued `k`-generalized Fibonacci-like sequence
`G` (`2 ≤ k`, `k ≤ n`), evaluated at `kFibConst k` with exponents `n - k`, `n - k - j`, and
`n - k + 1`. -/
theorem IsKGenFibLike.eq_sum_dresdenRound {k : ℕ} {G : ℕ → ℕ} (hk : 2 ≤ k) (hG : IsKGenFibLike k G)
    {n : ℕ} (hn : k ≤ n) :
    (G n : ℤ) =
      (G 0 : ℤ) * dresdenRound
          (dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ ((n : ℤ) - (k : ℤ))) +
        (∑ m ∈ Finset.range (k - 2),
          (G (m + 1) : ℤ) * ∑ j ∈ Finset.Icc 0 (m + 1),
            dresdenRound (dresdenRealCoeff k (kFibConst k) *
              (kFibConst k) ^ ((n : ℤ) - (k : ℤ) - (j : ℤ)))) +
        (G (k - 1) : ℤ) * dresdenRound
          (dresdenRealCoeff k (kFibConst k) * (kFibConst k) ^ ((n : ℤ) - (k : ℤ) + 1)) :=
  eq_sum_dresdenRound_of_rec hk
    (fun m hm ↦ by simpa using congrArg (Nat.cast (R := ℤ)) (hG.rec_eq hm)) hn

/-- Counterexample to retaining an outer root summation `∑_{i=1}^k` around `dresdenRound`: at
`k = 2`, both roots of `kFibCharPoly (R := ℝ) 2` are real (`card = 2`), and for initial values
`g = (1, 0)` at `n = 2`, `G = kGenFibLike 2 g` satisfies `IsKGenFibLike 2 G` and `(G 2 : ℤ) = 1`,
whereas summing `dresdenRound (A(2) * r ^ (2 - 2))` over the two real roots evaluates to
`2 ≠ (G 2 : ℤ)`. -/
theorem remark_2_3_second_formula_counterexample :
    let g : ℕ → ℕ := fun i ↦ if i = 0 then 1 else 0
    let G : ℕ → ℕ := kGenFibLike 2 g
    let R₂ : Finset ℝ := (kFibCharPoly (R := ℝ) 2).roots.toFinset
    let rootSummed : ℤ :=
      (G 0 : ℤ) * (∑ r ∈ R₂,
          dresdenRound (dresdenRealCoeff 2 (kFibConst 2) * r ^ ((2 : ℤ) - 2))) +
        (∑ m ∈ Finset.range (2 - 2),
          (G (m + 1) : ℤ) * ∑ j ∈ Finset.Icc 0 (m + 1),
            ∑ r ∈ R₂,
              dresdenRound (dresdenRealCoeff 2 (kFibConst 2) * r ^ ((2 : ℤ) - 2 - (j : ℤ)))) +
        (G (2 - 1) : ℤ) * (∑ r ∈ R₂,
          dresdenRound (dresdenRealCoeff 2 (kFibConst 2) * r ^ ((2 : ℤ) - 1)))
    IsKGenFibLike 2 G ∧ 2 ≤ 2 ∧ R₂.card = 2 ∧ (G 2 : ℤ) = 1 ∧
      rootSummed = 2 ∧ (G 2 : ℤ) ≠ rootSummed := by
  intro g G R₂ rootSummed
  have hg_ne : ∃ i < 2, g i ≠ 0 := ⟨0, by omega, by simp [g]⟩
  have hG0 : G 0 = 1 := by simp [G, g]
  have hG1 : G 1 = 0 := by simp [G, g]
  have hG2 : (G 2 : ℤ) = 1 := by
    have : G 2 = 1 := by
      dsimp [G]
      rw [kGenFibLike_rec g (le_refl 2), show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.sum_pair (by decide)]
      simp [g]
    simp [this]
  set φ : ℝ := kFibConst 2
  obtain ⟨hφ_sq, hφ_gt32, _, _⟩ := kFibConst_two_bounds
  have hfac : kFibCharPoly (R := ℝ) 2 =
      (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C (1 - φ)) := by
    rw [kFibCharPoly_def, kHoradamCharPoly_def, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    have hprod_φ : φ * (1 - φ) = -1 := by linear_combination -hφ_sq
    have hC : Polynomial.C φ * Polynomial.C (1 - φ) = (-1 : ℝ[X]) := by
      rw [← map_mul, hprod_φ, map_neg, map_one]
    have hsum_C : Polynomial.C φ + Polynomial.C (1 - φ) = (1 : ℝ[X]) := by
      rw [← map_add]; norm_num
    simp only [Nat.sub_self, pow_zero, show 2 - 1 = 1 from rfl, pow_one, map_one, one_mul, mul_one]
    linear_combination Polynomial.X * hsum_C - hC
  have hR₂_eq : R₂ = {φ, 1 - φ} := by
    dsimp [R₂]
    rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    ext x; simp
  have hR₂_card : R₂.card = 2 := by rw [hR₂_eq, Finset.card_pair (by linarith)]
  have hround_one : dresdenRound (dresdenRealCoeff 2 (kFibConst 2)) = 1 := by
    simpa [kGenFib_pred (by omega : 1 ≤ 2)] using
      dresdenRound_kFibConst_eq_kGenFib (by omega : 2 ≤ 2) 1
  have hsum_val : rootSummed = 2 := by
    change (G 0 : ℤ) * _ + (∑ m ∈ Finset.range 0, _) + (G 1 : ℤ) * _ = 2
    rw [hG0, hG1]; simp [hround_one, hR₂_card]
  exact ⟨isKGenFibLike_kGenFibLike hg_ne, le_rfl, hR₂_card, hG2, hsum_val,
    by rw [hG2, hsum_val]; decide⟩

/-! ### Unit-parameter bridges from `periodicKFib` / `periodicKFibLike` to `kGenFib` -/

/-- Shifting a constant parameter function by `shiftParams` leaves it unchanged. -/
@[simp] theorem shiftParams_const {R : Type*} (k j : ℕ) (c : R) :
    shiftParams k j (fun _ ↦ c) = fun _ ↦ c := by
  ext _; simp

/-- At unit parameters `fun _ ↦ 1`, the `k`-periodic `k`-nary Fibonacci sequence `periodicKFib`
coincides with the `k`-generalized Fibonacci sequence `kGenFib` over any semiring `R`. -/
@[simp, grind =] theorem periodicKFib_ones_eq_kGenFib {R : Type*} [Semiring R] (k n : ℕ) :
    periodicKFib k (fun _ ↦ (1 : R)) n = (kGenFib k n : R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · induction n using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hlt : m + 1 < k
      · simp [hlt]
      · by_cases heq : m + 1 = k
        · obtain rfl : m = k - 1 := by omega
          rw [periodicKFib_pred _ hk, kGenFib_pred hk, Nat.cast_one]
        · have hle : k ≤ m := by omega
          rw [periodicKFib_of_le _ hk hle, one_mul, kGenFib_rec hk hle, Nat.cast_sum,
            ih (m - 1) (by omega)]
          have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ ih (m - j) (by have := Finset.mem_Icc.mp hj; omega)

/-- At unit parameters `fun _ ↦ 1`, the `k`-periodic `k`-nary Fibonacci-like sequence
`periodicKFibLike k g (fun _ ↦ 1)` coincides with `kGenFibLike k g` over any semiring `R`. -/
@[simp, grind =] theorem periodicKFibLike_ones_eq_kGenFibLike {R : Type*} [Semiring R] (k : ℕ)
    (g : ℕ → R) (n : ℕ) :
    periodicKFibLike k g (fun _ ↦ (1 : R)) n = kGenFibLike k g n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · induction n using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hlt : m < k
      · simp [hlt]
      · have hle : k ≤ m := not_lt.mp hlt
        rw [periodicKFibLike_of_le _ _ hk hle, one_mul, kGenFibLike_rec g hle,
          ih (m - 1) (by omega)]
        have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        congr 1
        exact Finset.sum_congr rfl fun j hj ↦ ih (m - j) (by have := Finset.mem_Icc.mp hj; omega)

/-- For `1 ≤ k`, `IsPeriodicKFibLike k (fun _ ↦ 1) G` is equivalent to the order-`k` `k`-Fibonacci
recurrence over any semiring `R`. -/
theorem isPeriodicKFibLike_ones_iff {R : Type*} [Semiring R] {k : ℕ} (hk : 1 ≤ k) (G : ℕ → R) :
    IsPeriodicKFibLike k (fun _ ↦ (1 : R)) G ↔
      ∀ n, k ≤ n → G n = ∑ i ∈ Finset.Icc 1 k, G (n - i) := by
  rw [isPeriodicKFibLike_iff]
  have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp [hsplit]

/-- At unit parameters `(1, 1)`, the `2`-periodic Fibonacci sequence `periodicFib2` coincides with
`Nat.fib` over any semiring `R`. -/
@[simp] theorem periodicFib2_ones_eq_fib {R : Type*} [Semiring R] (n : ℕ) :
    periodicFib2 (1 : R) 1 n = (Nat.fib n : R) := by
  have h2 := periodicKFib_two_eq_periodicFib2 (1 : R) 1 n
  simp only [ite_self] at h2
  rw [← h2, periodicKFib_ones_eq_kGenFib, kGenFib_eq_fib]

/-- At unit parameters `(1, 1, 1)`, the `3`-periodic ternary Tribonacci sequence `periodicTrib3`
coincides with `kGenFib 3` over any semiring `R`. -/
@[simp] theorem periodicTrib3_ones_eq_kGenFib_three {R : Type*} [Semiring R] (n : ℕ) :
    periodicTrib3 (1 : R) 1 1 n = (kGenFib 3 n : R) := by
  have h3 := periodicKFib_three_eq_periodicTrib3 (1 : R) 1 1 n
  simp only [ite_self] at h3
  rw [← h3, periodicKFib_ones_eq_kGenFib]

end Papers.arxiv_1503_05305
