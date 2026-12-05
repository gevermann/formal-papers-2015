module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Savin, "About special elements in
   quaternion algebras over finite fields", arXiv:1510.00318 (submitted 2015-10-01, updated
   2016-03-30), https://arxiv.org/abs/1510.00318. Original paper copyright (c) 2015 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_1510_00318.Defs

/-!
# Generalized Fibonacci–Lucas Quaternions over Finite Fields (`arXiv:1510.00318`)

Norm formula and zero-divisor characterizations for generalized Fibonacci–Lucas quaternions
`genFibLucasQuat (ZMod r) p q n` over finite prime fields `ZMod r`, following Section 3 of
Diana Savin, *About special elements in quaternion algebras over finite fields*
(`arXiv:1510.00318`, `main.tex`, lines 272–418):

- **Norm formula (`Proposition 3.1`)**: over `ℤ` and any commutative ring `R`,
  `normSq (genFibLucasQuat R p q n)` equals
  `3 * p ^ 2 * fib (2 * n + 1) + 15 * q ^ 2 * fib (2 * n + 3) +`
  `6 * p * q * (fib (2 * n + 1) + fib (2 * n + 3))` (with `ℤ`/`ℕ` casts),
  yielding the prime-modulus zero-divisor criterion in `ℍ[ZMod r]`.
- **Small primes (`Propositions 3.2–3.4`)**: explicit modular classifications of zero-divisor
  generalized Fibonacci–Lucas quaternions in `ℍ[ZMod 2]`, universal zero-divisor behavior in
  `ℍ[ZMod 3]`, and the six-case classification in `ℍ[ZMod 5]`.
- **General primes `r = p ≠ q` and `r = q ≠ p` above `5` (`Theorems 3.1–3.2`)**: exact
  entry-point characterizations in both integer odd-multiple form and rational-equality form.

## Main declarations

- `Papers.arxiv_1510_00318.normSq_genFibLucasQuat_int`,
  `Papers.arxiv_1510_00318.normSq_genFibLucasQuat`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_iff`
- `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_iff_of_mod_zero_one`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_iff_of_mod_one_zero`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_of_mod_zero_zero`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_iff_of_mod_one_one`
- `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_three_not_mem_nonZeroDivisors`
- `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_of_mod_zero`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_of_modEq`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_of_add_mod_zero`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_mod_one`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_mod_three`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_of_q_mod_zero`
- `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_left_iff_exists_odd_mul`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_left_iff_rat`
- `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_right_iff_exists_odd_mul`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_right_iff_rat`

## Source correspondence

- Section 3, Proposition 3.1 (`main.tex`, lines 296–309):
  `Papers.arxiv_1510_00318.normSq_genFibLucasQuat_int`,
  `Papers.arxiv_1510_00318.normSq_genFibLucasQuat`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_iff`.
- Section 3, Proposition 3.2 (`main.tex`, lines 311–322):
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_iff_of_mod_zero_one`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_iff_of_mod_one_zero`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_of_mod_zero_zero`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_iff_of_mod_one_one`.
- Section 3, Proposition 3.3 (`main.tex`, lines 324–327):
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_three_not_mem_nonZeroDivisors`.
- Section 3, Proposition 3.4 (`main.tex`, lines 329–401):
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_of_mod_zero`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_of_modEq`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_of_add_mod_zero`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_mod_one`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_mod_three`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_of_q_mod_zero`.
- Section 3, Theorem 3.1 (`main.tex`, lines 405–409):
  `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_left_iff_exists_odd_mul`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_left_iff_rat`.
- Section 3, Theorem 3.2 (`main.tex`, lines 413–418):
  `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_right_iff_exists_odd_mul`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_not_mem_nonZeroDivisors_right_iff_rat`.

## Formalization notes

All results in this file hold for all `n : ℕ` (including `n = 0`); in Theorems 3.1–3.2, when
`fibEntryPoint` is even, neither side of the equivalence holds.
-/

public section

open scoped Quaternion
open Quaternion

namespace Papers.arxiv_1510_00318

/-! ### 1. Norm formula for generalized Fibonacci–Lucas quaternions -/

section NormFormula

/-- Integer norm of the `n`-th generalized Fibonacci–Lucas quaternion `genFibLucasQuat ℤ p q n`
for arbitrary `p q : ℤ` and `n : ℕ`. -/
theorem normSq_genFibLucasQuat_int (p q : ℤ) (n : ℕ) :
    (genFibLucasQuat ℤ p q n).normSq =
      3 * p ^ 2 * (Nat.fib (2 * n + 1) : ℤ) + 15 * q ^ 2 * (Nat.fib (2 * n + 3) : ℤ) +
        6 * p * q * ((Nat.fib (2 * n + 1) : ℤ) + (Nat.fib (2 * n + 3) : ℤ)) := by
  rw [normSq_def', re_genFibLucasQuat, imI_genFibLucasQuat, imJ_genFibLucasQuat,
    imK_genFibLucasQuat]
  cases n with
  | zero =>
    have hf3 : Nat.fib 3 = 2 := by decide
    simp [genFibLucas_zero, genFibLucas_succ, hf3]
    ring
  | succ m =>
    rw [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl,
      show m + 1 + 3 = m + 4 from rfl]
    have hf1 :
        (Nat.fib m : ℤ) ^ 2 + (Nat.fib (m + 1) : ℤ) ^ 2 +
            ((Nat.fib (m + 2) : ℤ) ^ 2 + (Nat.fib (m + 3) : ℤ) ^ 2) =
          3 * (Nat.fib (2 * (m + 1) + 1) : ℤ) := by
      have ha : (Nat.fib m : ℤ) ^ 2 + (Nat.fib (m + 1) : ℤ) ^ 2 = (Nat.fib (2 * m + 1) : ℤ) := by
        exact_mod_cast fib_sq_add_fib_succ_sq m
      have hb :
          (Nat.fib (m + 2) : ℤ) ^ 2 + (Nat.fib (m + 3) : ℤ) ^ 2 = (Nat.fib (2 * m + 5) : ℤ) := by
        exact_mod_cast fib_sq_add_fib_succ_sq (m + 2)
      have hc :
          (Nat.fib (2 * m + 1) : ℤ) + (Nat.fib (2 * m + 5) : ℤ) =
            3 * (Nat.fib (2 * (m + 1) + 1) : ℤ) := by
        exact_mod_cast fib_add_fib_add_four (2 * m + 1)
      linear_combination ha + hb + hc
    have hl1 :
        (Nat.lucas (m + 1) : ℤ) ^ 2 + (Nat.lucas (m + 2) : ℤ) ^ 2 +
            ((Nat.lucas (m + 3) : ℤ) ^ 2 + (Nat.lucas (m + 4) : ℤ) ^ 2) =
          15 * (Nat.fib (2 * (m + 1) + 3) : ℤ) := by
      have ha :
          (Nat.lucas (m + 1) : ℤ) ^ 2 + (Nat.lucas (m + 2) : ℤ) ^ 2 =
            5 * (Nat.fib (2 * m + 3) : ℤ) := by
        exact_mod_cast lucas_sq_add_lucas_succ_sq (m + 1)
      have hb :
          (Nat.lucas (m + 3) : ℤ) ^ 2 + (Nat.lucas (m + 4) : ℤ) ^ 2 =
            5 * (Nat.fib (2 * m + 7) : ℤ) := by
        exact_mod_cast lucas_sq_add_lucas_succ_sq (m + 3)
      have hc :
          (Nat.fib (2 * m + 3) : ℤ) + (Nat.fib (2 * m + 7) : ℤ) =
            3 * (Nat.fib (2 * (m + 1) + 3) : ℤ) := by
        exact_mod_cast fib_add_fib_add_four (2 * m + 3)
      linear_combination ha + hb + 5 * hc
    have hfl :
        (Nat.fib m : ℤ) * (Nat.lucas (m + 1) : ℤ) +
            (Nat.fib (m + 1) : ℤ) * (Nat.lucas (m + 2) : ℤ) +
            (Nat.fib (m + 2) : ℤ) * (Nat.lucas (m + 3) : ℤ) +
            (Nat.fib (m + 3) : ℤ) * (Nat.lucas (m + 4) : ℤ) =
          3 * ((Nat.fib (2 * (m + 1) + 1) : ℤ) + (Nat.fib (2 * (m + 1) + 3) : ℤ)) := by
      have hm0 := fib_mul_lucas_add m 1
      have hm1 := fib_mul_lucas_add (m + 1) 1
      have hm2 := fib_mul_lucas_add (m + 2) 1
      have hm3 := fib_mul_lucas_add (m + 3) 1
      have hc1 :
          (Nat.fib (2 * m + 1) : ℤ) + (Nat.fib (2 * m + 5) : ℤ) =
            3 * (Nat.fib (2 * (m + 1) + 1) : ℤ) := by
        exact_mod_cast fib_add_fib_add_four (2 * m + 1)
      have hc2 :
          (Nat.fib (2 * m + 3) : ℤ) + (Nat.fib (2 * m + 7) : ℤ) =
            3 * (Nat.fib (2 * (m + 1) + 3) : ℤ) := by
        exact_mod_cast fib_add_fib_add_four (2 * m + 3)
      have hp1 : (-1 : ℤ) ^ (m + 2) = -((-1 : ℤ) ^ (m + 1)) := by rw [pow_succ]; ring
      have hp2 : (-1 : ℤ) ^ (m + 3) = (-1 : ℤ) ^ (m + 1) := by
        rw [show m + 3 = m + 1 + 2 by omega, pow_add]; ring
      have hp3 : (-1 : ℤ) ^ (m + 4) = -((-1 : ℤ) ^ (m + 1)) := by
        rw [show m + 4 = m + 1 + 3 by omega, pow_add]; ring
      rw [hm0, hm1, hm2, hm3]
      simp only [Nat.fib_one, Nat.cast_one, mul_one]
      rw [hp1, hp2, hp3]
      linear_combination hc1 + hc2
    simp only [genFibLucas_succ, Int.cast_id]
    linear_combination p ^ 2 * hf1 + q ^ 2 * hl1 + 2 * p * q * hfl

/-- Over any commutative ring `R`, the reduced norm of `genFibLucasQuat R p q n` equals the
explicit Fibonacci–Lucas quadratic form in `p`, `q`, `Nat.fib (2 * n + 1)`, and
`Nat.fib (2 * n + 3)`. -/
theorem normSq_genFibLucasQuat (R : Type*) [CommRing R] (p q : ℤ) (n : ℕ) :
    (genFibLucasQuat R p q n).normSq =
      (3 * p ^ 2 * Nat.fib (2 * n + 1) + 15 * q ^ 2 * Nat.fib (2 * n + 3) +
        6 * p * q * (Nat.fib (2 * n + 1) + Nat.fib (2 * n + 3)) : R) := by
  have hcast := congrArg (Int.cast (R := R)) (normSq_genFibLucasQuat_int p q n)
  rw [normSq_def', re_genFibLucasQuat, imI_genFibLucasQuat, imJ_genFibLucasQuat,
    imK_genFibLucasQuat] at hcast ⊢
  push_cast at hcast ⊢
  exact hcast

/-- Over `ZMod r` for any prime `r`, `genFibLucasQuat (ZMod r) p q n` fails to lie in
`nonZeroDivisors ℍ[ZMod r]` if and only if its integer norm formula vanishes in `ZMod r`. -/
theorem genFibLucasQuat_not_mem_nonZeroDivisors_iff {r : ℕ} [Fact r.Prime] (p q : ℤ) (n : ℕ) :
    genFibLucasQuat (ZMod r) p q n ∉ nonZeroDivisors ℍ[ZMod r] ↔
      ((3 * p ^ 2 * (Nat.fib (2 * n + 1) : ℤ) + 15 * q ^ 2 * (Nat.fib (2 * n + 3) : ℤ) +
        6 * p * q * ((Nat.fib (2 * n + 1) : ℤ) + (Nat.fib (2 * n + 3) : ℤ)) : ℤ) : ZMod r) = 0 := by
  rw [not_mem_nonZeroDivisors_iff_normSq_eq_zero, normSq_genFibLucasQuat]
  push_cast
  rfl

end NormFormula

/-! ### 2. Small primes `r = 2`, `r = 3`, and `r = 5` -/

section SmallPrimes

private lemma intCast_eq_of_modEq {r : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD r]) :
    (a : ZMod r) = (b : ZMod r) :=
  (ZMod.intCast_eq_intCast_iff a b r).mpr h

private lemma fib_add_two_zmod (r k : ℕ) :
    (Nat.fib (k + 2) : ZMod r) = (Nat.fib k : ZMod r) + (Nat.fib (k + 1) : ZMod r) := by
  have h := congrArg (Nat.cast (R := ZMod r)) (Nat.fib_add_two (n := k))
  push_cast at h
  exact h

/-- Modulo `2`, when `p ≡ 0 [ZMOD 2]` and `q ≡ 1 [ZMOD 2]`, `genFibLucasQuat (ZMod 2) p q n` is a
zero divisor in `ℍ[ZMod 2]` if and only if `n % 3 = 0`. -/
theorem genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_iff_of_mod_zero_one {p q : ℤ}
    (hp : p ≡ 0 [ZMOD 2]) (hq : q ≡ 1 [ZMOD 2]) (n : ℕ) :
    genFibLucasQuat (ZMod 2) p q n ∉ nonZeroDivisors ℍ[ZMod 2] ↔ n % 3 = 0 := by
  have hp0 : (p : ZMod 2) = 0 := by simpa using intCast_eq_of_modEq hp
  have hq1 : (q : ZMod 2) = 1 := by simpa using intCast_eq_of_modEq hq
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_iff]
  push_cast
  rw [hp0, hq1]
  have h15 : (15 : ZMod 2) = 1 := by decide
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    one_pow, h15, mul_one, one_mul, zero_add, add_zero]
  rw [ZMod.natCast_eq_zero_iff, two_dvd_fib_iff]
  omega

/-- Modulo `2`, when `p ≡ 1 [ZMOD 2]` and `q ≡ 0 [ZMOD 2]`, `genFibLucasQuat (ZMod 2) p q n` is a
zero divisor in `ℍ[ZMod 2]` if and only if `n % 3 = 1`. -/
theorem genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_iff_of_mod_one_zero {p q : ℤ}
    (hp : p ≡ 1 [ZMOD 2]) (hq : q ≡ 0 [ZMOD 2]) (n : ℕ) :
    genFibLucasQuat (ZMod 2) p q n ∉ nonZeroDivisors ℍ[ZMod 2] ↔ n % 3 = 1 := by
  have hp1 : (p : ZMod 2) = 1 := by simpa using intCast_eq_of_modEq hp
  have hq0 : (q : ZMod 2) = 0 := by simpa using intCast_eq_of_modEq hq
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_iff]
  push_cast
  rw [hp1, hq0]
  have h3 : (3 : ZMod 2) = 1 := by decide
  simp only [one_pow, mul_one, h3, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, add_zero]
  rw [ZMod.natCast_eq_zero_iff, two_dvd_fib_iff]
  omega

/-- Modulo `2`, when `p ≡ 0 [ZMOD 2]` and `q ≡ 0 [ZMOD 2]`, every `genFibLucasQuat (ZMod 2) p q n`
is a zero divisor in `ℍ[ZMod 2]`. -/
theorem genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_of_mod_zero_zero {p q : ℤ}
    (hp : p ≡ 0 [ZMOD 2]) (hq : q ≡ 0 [ZMOD 2]) (n : ℕ) :
    genFibLucasQuat (ZMod 2) p q n ∉ nonZeroDivisors ℍ[ZMod 2] := by
  have hp0 : (p : ZMod 2) = 0 := by simpa using intCast_eq_of_modEq hp
  have hq0 : (q : ZMod 2) = 0 := by simpa using intCast_eq_of_modEq hq
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_iff]
  push_cast
  rw [hp0, hq0]
  simp

/-- Modulo `2`, when `p ≡ 1 [ZMOD 2]` and `q ≡ 1 [ZMOD 2]`, `genFibLucasQuat (ZMod 2) p q n` is a
zero divisor in `ℍ[ZMod 2]` if and only if `n % 3 = 2`. -/
theorem genFibLucasQuat_zmod_two_not_mem_nonZeroDivisors_iff_of_mod_one_one {p q : ℤ}
    (hp : p ≡ 1 [ZMOD 2]) (hq : q ≡ 1 [ZMOD 2]) (n : ℕ) :
    genFibLucasQuat (ZMod 2) p q n ∉ nonZeroDivisors ℍ[ZMod 2] ↔ n % 3 = 2 := by
  have hp1 : (p : ZMod 2) = 1 := by simpa using intCast_eq_of_modEq hp
  have hq1 : (q : ZMod 2) = 1 := by simpa using intCast_eq_of_modEq hq
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_iff]
  push_cast
  rw [hp1, hq1]
  have h3 : (3 : ZMod 2) = 1 := by decide
  have h15 : (15 : ZMod 2) = 1 := by decide
  have h6 : (6 : ZMod 2) = 0 := by decide
  rw [h3, h15, h6]
  have hl :
      (1 * 1 ^ 2 * (Nat.fib (2 * n + 1) : ZMod 2) + 1 * 1 ^ 2 * (Nat.fib (2 * n + 3) : ZMod 2) +
          0 * 1 * 1 * ((Nat.fib (2 * n + 1) : ZMod 2) + (Nat.fib (2 * n + 3) : ZMod 2))) =
        (Nat.lucas (2 * n + 2) : ZMod 2) := by
    have hfl := congrArg (Nat.cast (R := ZMod 2)) (fib_add_fib_add_two (2 * n + 1))
    push_cast at hfl
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by omega, show 2 * n + 1 + 1 = 2 * n + 2 by omega] at hfl
    linear_combination hfl
  rw [hl, ZMod.natCast_eq_zero_iff, two_dvd_lucas_iff]
  omega

/-- Over `ZMod 3`, every generalized Fibonacci–Lucas quaternion `genFibLucasQuat (ZMod 3) p q n`
is a zero divisor in `ℍ[ZMod 3]`. -/
theorem genFibLucasQuat_zmod_three_not_mem_nonZeroDivisors (p q : ℤ) (n : ℕ) :
    genFibLucasQuat (ZMod 3) p q n ∉ nonZeroDivisors ℍ[ZMod 3] := by
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_iff]
  push_cast
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h15 : (15 : ZMod 3) = 0 := by decide
  have h6 : (6 : ZMod 3) = 0 := by decide
  simp [h3, h15, h6]

private local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma zmod_five_ne_zero_of_not_dvd {p : ℤ} (hp : ¬ (5 : ℤ) ∣ p) :
    (p : ZMod 5) ≠ 0 := by
  intro h
  exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd p 5).mp h)

private lemma genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_linear {p q : ℤ}
    (hp : ¬ (5 : ℤ) ∣ p) (n : ℕ) :
    genFibLucasQuat (ZMod 5) p q n ∉ nonZeroDivisors ℍ[ZMod 5] ↔
      (3 * (p : ZMod 5) + 2 * (q : ZMod 5)) * (Nat.fib (2 * n + 1) : ZMod 5) +
        (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5) = 0 := by
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_iff]
  push_cast
  have hf3 : (Nat.fib (2 * n + 3) : ZMod 5) =
      (Nat.fib (2 * n + 1) : ZMod 5) + (Nat.fib (2 * n + 2) : ZMod 5) :=
    fib_add_two_zmod 5 (2 * n + 1)
  have h15 : (15 : ZMod 5) = 0 := by decide
  have h6 : (6 : ZMod 5) = 1 := by decide
  have h12 : (12 : ZMod 5) = 2 := by decide
  have heq :
      (3 * (p : ZMod 5) ^ 2 * (Nat.fib (2 * n + 1) : ZMod 5) +
          15 * (q : ZMod 5) ^ 2 * (Nat.fib (2 * n + 3) : ZMod 5) +
          6 * (p : ZMod 5) * (q : ZMod 5) *
            ((Nat.fib (2 * n + 1) : ZMod 5) + (Nat.fib (2 * n + 3) : ZMod 5))) =
        (p : ZMod 5) *
          ((3 * (p : ZMod 5) + 2 * (q : ZMod 5)) * (Nat.fib (2 * n + 1) : ZMod 5) +
            (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5)) := by
    rw [hf3, h15]
    calc
      3 * (p : ZMod 5) ^ 2 * (Nat.fib (2 * n + 1) : ZMod 5) +
          0 * (q : ZMod 5) ^ 2 * ((Nat.fib (2 * n + 1) : ZMod 5) + (Nat.fib (2 * n + 2) : ZMod 5)) +
          6 * (p : ZMod 5) * (q : ZMod 5) *
            ((Nat.fib (2 * n + 1) : ZMod 5) +
              ((Nat.fib (2 * n + 1) : ZMod 5) + (Nat.fib (2 * n + 2) : ZMod 5)))
        = (p : ZMod 5) *
            ((3 * (p : ZMod 5) + 12 * (q : ZMod 5)) * (Nat.fib (2 * n + 1) : ZMod 5) +
              6 * (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5)) := by ring
      _ = (p : ZMod 5) *
            ((3 * (p : ZMod 5) + 2 * (q : ZMod 5)) * (Nat.fib (2 * n + 1) : ZMod 5) +
              (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5)) := by
          rw [h12, h6, one_mul]
  rw [heq, mul_eq_zero, or_iff_right (zmod_five_ne_zero_of_not_dvd hp)]

private lemma zmod_five_mul_fib_eq_zero_iff {c : ZMod 5} (hc : c ≠ 0) (k : ℕ) :
    c * (Nat.fib k : ZMod 5) = 0 ↔ k % 5 = 0 := by
  rw [mul_eq_zero, or_iff_right hc, ZMod.natCast_eq_zero_iff, five_dvd_fib_iff]

/-- Modulo `5`, if `p ≡ 0 [ZMOD 5]`, every `genFibLucasQuat (ZMod 5) p q n` is a zero divisor in
`ℍ[ZMod 5]`. -/
theorem genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_of_mod_zero {p : ℤ}
    (hp : p ≡ 0 [ZMOD 5]) (q : ℤ) (n : ℕ) :
    genFibLucasQuat (ZMod 5) p q n ∉ nonZeroDivisors ℍ[ZMod 5] := by
  have hp0 : (p : ZMod 5) = 0 := by simpa using intCast_eq_of_modEq hp
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_iff]
  push_cast
  rw [hp0]
  have h15 : (15 : ZMod 5) = 0 := by decide
  simp [h15]

/-- Modulo `5`, if `¬ 5 ∣ p` and `p ≡ q [ZMOD 5]`, `genFibLucasQuat (ZMod 5) p q n` is a zero
divisor in `ℍ[ZMod 5]` if and only if `n % 5 = 4`. -/
theorem genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_of_modEq {p q : ℤ}
    (hp : ¬ (5 : ℤ) ∣ p) (hpq : p ≡ q [ZMOD 5]) (n : ℕ) :
    genFibLucasQuat (ZMod 5) p q n ∉ nonZeroDivisors ℍ[ZMod 5] ↔ n % 5 = 4 := by
  have hpq' : (p : ZMod 5) = (q : ZMod 5) := intCast_eq_of_modEq hpq
  have hq_ne : (q : ZMod 5) ≠ 0 := by
    rw [← hpq']
    exact zmod_five_ne_zero_of_not_dvd hp
  rw [genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_linear hp, hpq']
  have h5 : (5 : ZMod 5) = 0 := by decide
  have heq :
      (3 * (q : ZMod 5) + 2 * (q : ZMod 5)) * (Nat.fib (2 * n + 1) : ZMod 5) +
          (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5) =
        (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5) := by
    calc
      (3 * (q : ZMod 5) + 2 * (q : ZMod 5)) * (Nat.fib (2 * n + 1) : ZMod 5) +
          (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5)
        = (5 : ZMod 5) * (q : ZMod 5) * (Nat.fib (2 * n + 1) : ZMod 5) +
            (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5) := by ring
      _ = (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5) := by rw [h5]; ring
  rw [heq, zmod_five_mul_fib_eq_zero_iff hq_ne]
  omega

/-- Modulo `5`, if `¬ 5 ∣ p` and `p + q ≡ 0 [ZMOD 5]`, `genFibLucasQuat (ZMod 5) p q n` is a zero
divisor in `ℍ[ZMod 5]` if and only if `n % 5 = 0`. -/
theorem genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_of_add_mod_zero {p q : ℤ}
    (hp : ¬ (5 : ℤ) ∣ p) (hpq : p + q ≡ 0 [ZMOD 5]) (n : ℕ) :
    genFibLucasQuat (ZMod 5) p q n ∉ nonZeroDivisors ℍ[ZMod 5] ↔ n % 5 = 0 := by
  have hpq' : (p : ZMod 5) + (q : ZMod 5) = 0 := by
    simpa using intCast_eq_of_modEq hpq
  have hqp : (q : ZMod 5) = -(p : ZMod 5) := eq_neg_of_add_eq_zero_right hpq'
  have hnegp_ne : -(p : ZMod 5) ≠ 0 := neg_ne_zero.mpr (zmod_five_ne_zero_of_not_dvd hp)
  rw [genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_linear hp, hqp]
  have hf2 : (Nat.fib (2 * n + 2) : ZMod 5) =
      (Nat.fib (2 * n) : ZMod 5) + (Nat.fib (2 * n + 1) : ZMod 5) :=
    fib_add_two_zmod 5 (2 * n)
  have heq :
      (3 * (p : ZMod 5) + 2 * -(p : ZMod 5)) * (Nat.fib (2 * n + 1) : ZMod 5) +
          -(p : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5) =
        -(p : ZMod 5) * (Nat.fib (2 * n) : ZMod 5) := by
    rw [hf2]
    ring
  rw [heq, zmod_five_mul_fib_eq_zero_iff hnegp_ne]
  omega

private lemma zmod_five_pair_aux {p q : ℤ} {a b c : ZMod 5}
    (hp : p ≡ (a.val : ℤ) [ZMOD 5]) (hq : q ≡ (b.val : ℤ) [ZMOD 5])
    (ha : a ≠ 0) (hb : b ≠ 0) (hrel : 3 * a + 2 * b = c * b) :
    ¬ (5 : ℤ) ∣ p ∧ (q : ZMod 5) ≠ 0 ∧
      3 * (p : ZMod 5) + 2 * (q : ZMod 5) = c * (q : ZMod 5) := by
  have hp' : (p : ZMod 5) = a := by simpa using intCast_eq_of_modEq hp
  have hq' : (q : ZMod 5) = b := by simpa using intCast_eq_of_modEq hq
  refine ⟨fun hd ↦ ?_, by rwa [hq'], by rw [hp', hq', hrel]⟩
  have h0 : (p : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd p 5).mpr hd
  rw [hp'] at h0
  exact ha h0

/-- Modulo `5`, for `(p, q) mod 5 ∈ {(1, 2), (3, 1), (2, 4), (4, 3)}`,
`genFibLucasQuat (ZMod 5) p q n` is a zero divisor in `ℍ[ZMod 5]` if and only if `n % 5 = 1`. -/
theorem genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_mod_one {p q : ℤ}
    (h : (p ≡ 1 [ZMOD 5] ∧ q ≡ 2 [ZMOD 5]) ∨ (p ≡ 3 [ZMOD 5] ∧ q ≡ 1 [ZMOD 5]) ∨
      (p ≡ 2 [ZMOD 5] ∧ q ≡ 4 [ZMOD 5]) ∨ (p ≡ 4 [ZMOD 5] ∧ q ≡ 3 [ZMOD 5])) (n : ℕ) :
    genFibLucasQuat (ZMod 5) p q n ∉ nonZeroDivisors ℍ[ZMod 5] ↔ n % 5 = 1 := by
  have hlin : ¬ (5 : ℤ) ∣ p ∧ (q : ZMod 5) ≠ 0 ∧
      3 * (p : ZMod 5) + 2 * (q : ZMod 5) = (1 : ZMod 5) * (q : ZMod 5) := by
    rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact zmod_five_pair_aux (a := 1) (b := 2) hp hq (by decide) (by decide) (by decide)
    · exact zmod_five_pair_aux (a := 3) (b := 1) hp hq (by decide) (by decide) (by decide)
    · exact zmod_five_pair_aux (a := 2) (b := 4) hp hq (by decide) (by decide) (by decide)
    · exact zmod_five_pair_aux (a := 4) (b := 3) hp hq (by decide) (by decide) (by decide)
  obtain ⟨hp_ndvd, hq_ne, hrel⟩ := hlin
  rw [genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_linear hp_ndvd, hrel, one_mul]
  have hf3 : (Nat.fib (2 * n + 3) : ZMod 5) =
      (Nat.fib (2 * n + 1) : ZMod 5) + (Nat.fib (2 * n + 2) : ZMod 5) :=
    fib_add_two_zmod 5 (2 * n + 1)
  have heq :
      (q : ZMod 5) * (Nat.fib (2 * n + 1) : ZMod 5) +
          (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5) =
        (q : ZMod 5) * (Nat.fib (2 * n + 3) : ZMod 5) := by
    rw [hf3]
    ring
  rw [heq, zmod_five_mul_fib_eq_zero_iff hq_ne]
  omega

/-- Modulo `5`, for `(p, q) mod 5 ∈ {(2, 1), (3, 4), (4, 2), (1, 3)}`,
`genFibLucasQuat (ZMod 5) p q n` is a zero divisor in `ℍ[ZMod 5]` if and only if `n % 5 = 3`. -/
theorem genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_mod_three {p q : ℤ}
    (h : (p ≡ 2 [ZMOD 5] ∧ q ≡ 1 [ZMOD 5]) ∨ (p ≡ 3 [ZMOD 5] ∧ q ≡ 4 [ZMOD 5]) ∨
      (p ≡ 4 [ZMOD 5] ∧ q ≡ 2 [ZMOD 5]) ∨ (p ≡ 1 [ZMOD 5] ∧ q ≡ 3 [ZMOD 5])) (n : ℕ) :
    genFibLucasQuat (ZMod 5) p q n ∉ nonZeroDivisors ℍ[ZMod 5] ↔ n % 5 = 3 := by
  have hlin : ¬ (5 : ℤ) ∣ p ∧ (q : ZMod 5) ≠ 0 ∧
      3 * (p : ZMod 5) + 2 * (q : ZMod 5) = (3 : ZMod 5) * (q : ZMod 5) := by
    rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact zmod_five_pair_aux (a := 2) (b := 1) hp hq (by decide) (by decide) (by decide)
    · exact zmod_five_pair_aux (a := 3) (b := 4) hp hq (by decide) (by decide) (by decide)
    · exact zmod_five_pair_aux (a := 4) (b := 2) hp hq (by decide) (by decide) (by decide)
    · exact zmod_five_pair_aux (a := 1) (b := 3) hp hq (by decide) (by decide) (by decide)
  obtain ⟨hp_ndvd, hq_ne, hrel⟩ := hlin
  have h3q_ne : (3 : ZMod 5) * (q : ZMod 5) ≠ 0 := mul_ne_zero (by decide) hq_ne
  rw [genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_linear hp_ndvd, hrel]
  have hf3 : (Nat.fib (2 * n + 3) : ZMod 5) =
      (Nat.fib (2 * n + 1) : ZMod 5) + (Nat.fib (2 * n + 2) : ZMod 5) :=
    fib_add_two_zmod 5 (2 * n + 1)
  have hf4 : (Nat.fib (2 * n + 4) : ZMod 5) =
      (Nat.fib (2 * n + 2) : ZMod 5) + (Nat.fib (2 * n + 3) : ZMod 5) :=
    fib_add_two_zmod 5 (2 * n + 2)
  have h6 : (6 : ZMod 5) = 1 := by decide
  have heq :
      (3 : ZMod 5) * (q : ZMod 5) * (Nat.fib (2 * n + 1) : ZMod 5) +
          (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5) =
        ((3 : ZMod 5) * (q : ZMod 5)) * (Nat.fib (2 * n + 4) : ZMod 5) := by
    rw [hf4, hf3]
    calc
      (3 : ZMod 5) * (q : ZMod 5) * (Nat.fib (2 * n + 1) : ZMod 5) +
          (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5)
        = (3 : ZMod 5) * (q : ZMod 5) * (Nat.fib (2 * n + 1) : ZMod 5) +
            (6 : ZMod 5) * (q : ZMod 5) * (Nat.fib (2 * n + 2) : ZMod 5) := by rw [h6]; ring
      _ = (3 : ZMod 5) * (q : ZMod 5) *
            ((Nat.fib (2 * n + 2) : ZMod 5) +
              ((Nat.fib (2 * n + 1) : ZMod 5) + (Nat.fib (2 * n + 2) : ZMod 5))) := by ring
  rw [heq, zmod_five_mul_fib_eq_zero_iff h3q_ne]
  omega

/-- Modulo `5`, if `¬ 5 ∣ p` and `q ≡ 0 [ZMOD 5]`, `genFibLucasQuat (ZMod 5) p q n` is a zero
divisor in `ℍ[ZMod 5]` if and only if `n % 5 = 2`. -/
theorem genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_of_q_mod_zero {p q : ℤ}
    (hp : ¬ (5 : ℤ) ∣ p) (hq : q ≡ 0 [ZMOD 5]) (n : ℕ) :
    genFibLucasQuat (ZMod 5) p q n ∉ nonZeroDivisors ℍ[ZMod 5] ↔ n % 5 = 2 := by
  have hq0 : (q : ZMod 5) = 0 := by simpa using intCast_eq_of_modEq hq
  have h3p_ne : (3 : ZMod 5) * (p : ZMod 5) ≠ 0 :=
    mul_ne_zero (by decide) (zmod_five_ne_zero_of_not_dvd hp)
  rw [genFibLucasQuat_zmod_five_not_mem_nonZeroDivisors_iff_linear hp, hq0]
  simp only [mul_zero, add_zero, zero_mul]
  rw [zmod_five_mul_fib_eq_zero_iff h3p_ne]
  omega

end SmallPrimes

/-! ### 3. General primes `r = p ≠ q` and `r = q ≠ p` with `r > 5` -/

section GeneralPrimes

private lemma dvd_iff_exists_odd_mul_of_mod_two {z m : ℕ} (hm : m % 2 = 1) :
    z ∣ m ↔ ∃ l : ℕ, m = (2 * l + 1) * z := by
  constructor
  · rintro ⟨k, rfl⟩
    have hk : k % 2 = 1 := by
      by_contra h
      have hk0 : k % 2 = 0 := by omega
      have hmul : (z * k) % 2 = 0 := by
        rw [Nat.mul_mod, hk0, mul_zero, Nat.zero_mod]
      omega
    set l := k / 2
    have hk_eq : k = 2 * l + 1 := by omega
    exact ⟨l, by rw [mul_comm, hk_eq]⟩
  · rintro ⟨l, rfl⟩
    exact dvd_mul_left z (2 * l + 1)

private lemma zmod_natCast_prime_ne_zero {r a : ℕ} [Fact r.Prime] (ha : a.Prime)
    (hra : r ≠ a) : (a : ZMod r) ≠ 0 := by
  intro h
  have hd : r ∣ a := (ZMod.natCast_eq_zero_iff a r).mp h
  rcases ha.eq_one_or_self_of_dvd r hd with h1 | heq
  · exact (Fact.out : r.Prime).ne_one h1
  · exact hra heq

private lemma zmod_natCast_ne_zero_of_lt {r a : ℕ} [Fact r.Prime] (ha0 : 0 < a) (har : a < r) :
    (a : ZMod r) ≠ 0 := by
  intro h
  have hd : r ∣ a := (ZMod.natCast_eq_zero_iff a r).mp h
  have hle : r ≤ a := Nat.le_of_dvd ha0 hd
  omega

/-- For distinct primes `p, q` with `5 < p`, `genFibLucasQuat (ZMod p) p q n` is a zero divisor
in `ℍ[ZMod p]` if and only if `2 * n + 3 = (2 * l + 1) * fibEntryPoint p` for some `l : ℕ`. -/
theorem genFibLucasQuat_not_mem_nonZeroDivisors_left_iff_exists_odd_mul {p q : ℕ}
    [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) (hp5 : 5 < p) (n : ℕ) :
    genFibLucasQuat (ZMod p) p q n ∉ nonZeroDivisors ℍ[ZMod p] ↔
      ∃ l : ℕ, 2 * n + 3 = (2 * l + 1) * fibEntryPoint p := by
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_iff]
  push_cast
  rw [ZMod.natCast_self]
  have h15 : (15 : ZMod p) ≠ 0 := by
    have h3 : (3 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 3) (by decide) (by omega)
    have h5 : (5 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 5) (by decide) hp5
    simpa [show (15 : ZMod p) = 3 * 5 by norm_num] using mul_ne_zero h3 h5
  have hq_ne : (q : ZMod p) ≠ 0 := zmod_natCast_prime_ne_zero hq hpq
  have hcoeff : (15 : ZMod p) * (q : ZMod p) ^ 2 ≠ 0 := mul_ne_zero h15 (pow_ne_zero 2 hq_ne)
  have heq :
      (3 * (0 : ZMod p) ^ 2 * (Nat.fib (2 * n + 1) : ZMod p) +
          15 * (q : ZMod p) ^ 2 * (Nat.fib (2 * n + 3) : ZMod p) +
          6 * (0 : ZMod p) * (q : ZMod p) *
            ((Nat.fib (2 * n + 1) : ZMod p) + (Nat.fib (2 * n + 3) : ZMod p))) =
        (15 * (q : ZMod p) ^ 2) * (Nat.fib (2 * n + 3) : ZMod p) := by
    ring
  rw [heq, mul_eq_zero, or_iff_right hcoeff, ZMod.natCast_eq_zero_iff,
    prime_dvd_fib_iff Fact.out (2 * n + 3),
    dvd_iff_exists_odd_mul_of_mod_two (by omega : (2 * n + 3) % 2 = 1)]

/-- Rational-equality form for distinct primes `p, q` with `5 < p`:
`genFibLucasQuat (ZMod p) p q n` is a zero divisor in `ℍ[ZMod p]` if and only if
`(n : ℚ) = ((2 * (l : ℚ) + 1) * (fibEntryPoint p : ℚ) - 1) / 2 - 1` for some `l : ℕ`. -/
theorem genFibLucasQuat_not_mem_nonZeroDivisors_left_iff_rat {p q : ℕ}
    [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) (hp5 : 5 < p) (n : ℕ) :
    genFibLucasQuat (ZMod p) p q n ∉ nonZeroDivisors ℍ[ZMod p] ↔
      ∃ l : ℕ, (n : ℚ) = ((2 * (l : ℚ) + 1) * (fibEntryPoint p : ℚ) - 1) / 2 - 1 := by
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_left_iff_exists_odd_mul hq hpq hp5 n]
  refine exists_congr fun l ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hq' : 2 * (n : ℚ) + 3 = (2 * (l : ℚ) + 1) * (fibEntryPoint p : ℚ) := by
      exact_mod_cast h
    rw [← hq']
    ring
  · apply @Nat.cast_injective ℚ
    push_cast
    rw [h]
    ring

/-- For distinct primes `p, q` with `5 < q`, `genFibLucasQuat (ZMod q) p q n` is a zero divisor
in `ℍ[ZMod q]` if and only if `2 * n + 1 = (2 * l + 1) * fibEntryPoint q` for some `l : ℕ`. -/
theorem genFibLucasQuat_not_mem_nonZeroDivisors_right_iff_exists_odd_mul {p q : ℕ}
    (hp : p.Prime) [Fact q.Prime] (hpq : p ≠ q) (hq5 : 5 < q) (n : ℕ) :
    genFibLucasQuat (ZMod q) p q n ∉ nonZeroDivisors ℍ[ZMod q] ↔
      ∃ l : ℕ, 2 * n + 1 = (2 * l + 1) * fibEntryPoint q := by
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_iff]
  push_cast
  rw [ZMod.natCast_self]
  have h3 : (3 : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 3) (by decide) (by omega)
  have hp_ne : (p : ZMod q) ≠ 0 := zmod_natCast_prime_ne_zero hp hpq.symm
  have hcoeff : (3 : ZMod q) * (p : ZMod q) ^ 2 ≠ 0 := mul_ne_zero h3 (pow_ne_zero 2 hp_ne)
  have heq :
      (3 * (p : ZMod q) ^ 2 * (Nat.fib (2 * n + 1) : ZMod q) +
          15 * (0 : ZMod q) ^ 2 * (Nat.fib (2 * n + 3) : ZMod q) +
          6 * (p : ZMod q) * (0 : ZMod q) *
            ((Nat.fib (2 * n + 1) : ZMod q) + (Nat.fib (2 * n + 3) : ZMod q))) =
        (3 * (p : ZMod q) ^ 2) * (Nat.fib (2 * n + 1) : ZMod q) := by
    ring
  rw [heq, mul_eq_zero, or_iff_right hcoeff, ZMod.natCast_eq_zero_iff,
    prime_dvd_fib_iff Fact.out (2 * n + 1),
    dvd_iff_exists_odd_mul_of_mod_two (by omega : (2 * n + 1) % 2 = 1)]

/-- Rational-equality form for distinct primes `p, q` with `5 < q`:
`genFibLucasQuat (ZMod q) p q n` is a zero divisor in `ℍ[ZMod q]` if and only if
`(n : ℚ) = ((2 * (l : ℚ) + 1) * (fibEntryPoint q : ℚ) - 1) / 2` for some `l : ℕ`. -/
theorem genFibLucasQuat_not_mem_nonZeroDivisors_right_iff_rat {p q : ℕ}
    (hp : p.Prime) [Fact q.Prime] (hpq : p ≠ q) (hq5 : 5 < q) (n : ℕ) :
    genFibLucasQuat (ZMod q) p q n ∉ nonZeroDivisors ℍ[ZMod q] ↔
      ∃ l : ℕ, (n : ℚ) = ((2 * (l : ℚ) + 1) * (fibEntryPoint q : ℚ) - 1) / 2 := by
  rw [genFibLucasQuat_not_mem_nonZeroDivisors_right_iff_exists_odd_mul hp hpq hq5 n]
  refine exists_congr fun l ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hq' : 2 * (n : ℚ) + 1 = (2 * (l : ℚ) + 1) * (fibEntryPoint q : ℚ) := by
      exact_mod_cast h
    rw [← hq']
    ring
  · apply @Nat.cast_injective ℚ
    push_cast
    rw [h]
    ring

end GeneralPrimes

end Papers.arxiv_1510_00318
