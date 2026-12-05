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

public import Papers.arxiv_1510_00318.FibQuaternions

/-!
# Source Statement Discrepancies and Counterexamples (`arXiv:1510.00318`)

Formal counterexamples and formalization notes documenting two statement discrepancies in
Diana Savin, *About special elements in quaternion algebras over finite fields*
(`arXiv:1510.00318`, `main.tex`), constructed directly on the canonical quaternion ring
`ℍ[ZMod p]` and sequence definitions `fibQuat`, `fibEntryPoint`, and `pisanoPeriod`:

1. **Even entry points for primes `p > 5` (Theorem 2.2(ii), `main.tex`, lines 261–267;
   formalization note on Theorem 2.2(i))**: the paper states that for every prime `p > 5` there
   are `4` zero-divisor Fibonacci quaternions and `k(p) - 4` invertible Fibonacci quaternions in
   `ℍ[ZMod p]`, assuming in the proof that `z(p)` is always odd. At `p = 7`, however,
   `z(7) = 8` is even and `k(7) = 16`, so `2n + 3` is never divisible by `z(7)`. Consequently all
   `16` Fibonacci quaternions in `ℍ[ZMod 7]` are units (`0` zero divisors and `16 ≠ 16 - 4`
   units). More generally, whenever `p ≠ 3` is prime and `Even (fibEntryPoint p)`, zero Fibonacci
   quaternions are zero divisors. At `p = 7` and `l = 0`, truncated natural-number division also
   yields `((1 * fibEntryPoint 7 - 1) / 2 - 1) = 2` even though `fibQuat (ZMod 7) 2` is a unit,
   illustrating why exact multiplicative equality `2 * n + 3 = (2 * l + 1) * fibEntryPoint p` (or
   rational equality) is needed in Theorem 2.2(i).
2. **Characteristic `p = 2` (Section 2 introduction, `main.tex`, lines 214–215; Theorem 1.2 and
   Proposition 2.1(ii) proof, `main.tex`, lines 165–167 and 222)**: the Section 2 introduction
   states that `ℍ[ZMod p]` is isomorphic to `M_2(ZMod p)` for every prime `p`, and the proof of
   Proposition 2.1(ii) invokes Theorem 1.2 (`p^3 + p^2 - p` zero divisors) at `p = 2` to obtain
   `10` zero divisors. Over `ZMod 2`, `ℍ[ZMod 2]` is commutative and admits no ring isomorphism to
   `Matrix (Fin 2) (Fin 2) (ZMod 2)`, and has `8` zero divisors rather than `2^3 + 2^2 - 2 = 10`.

## Main declarations

- `Papers.arxiv_1510_00318.even_fibEntryPoint_seven`,
  `Papers.arxiv_1510_00318.fibQuat_mem_nonZeroDivisors_of_even_fibEntryPoint`,
  `Papers.arxiv_1510_00318.fibQuat_isUnit_of_even_fibEntryPoint`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_seven_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_seven_isUnit`,
  `Papers.arxiv_1510_00318.exists_prime_gt_five_theorem_two_two_ii_counterexample`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_seven_natDiv_hazard`
- `Papers.arxiv_1510_00318.exists_prime_not_ringEquiv_matrix`,
  `Papers.arxiv_1510_00318.exists_prime_not_card_zeroDivisors_formula`

## Source correspondence

- **Section 1, Theorem 1.2** (`main.tex`, lines 165–167) and **Section 2, Proposition 2.1(ii)
  proof** (`main.tex`, line 222):
  `Papers.arxiv_1510_00318.exists_prime_not_card_zeroDivisors_formula`.
- **Section 2 introduction** (`main.tex`, lines 214–215):
  `Papers.arxiv_1510_00318.exists_prime_not_ringEquiv_matrix`.
- **Section 2, Theorem 2.2(i)–(ii)** (`main.tex`, lines 261–267):
  `Papers.arxiv_1510_00318.even_fibEntryPoint_seven`,
  `Papers.arxiv_1510_00318.fibQuat_mem_nonZeroDivisors_of_even_fibEntryPoint`,
  `Papers.arxiv_1510_00318.fibQuat_isUnit_of_even_fibEntryPoint`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_seven_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_seven_isUnit`,
  `Papers.arxiv_1510_00318.exists_prime_gt_five_theorem_two_two_ii_counterexample`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_seven_natDiv_hazard`.

## Formalization notes

Two compiled-source statement discrepancies in `arXiv:1510.00318` are formalized here with
explicit witnesses on canonical carriers (`p = 7` for Theorem 2.2(ii), and `p = 2` for the
Section 2 matrix-ring remark and Proposition 2.1(ii) application of Theorem 1.2), alongside a
natural-number division witness note for Theorem 2.2(i).
-/

public section

open scoped Quaternion
open Quaternion

namespace Papers.arxiv_1510_00318

/-! ### 1. Even entry points and the counterexample at `p = 7` -/

section EvenEntryPointAndSeven

/-- The Fibonacci entry point `fibEntryPoint 7` is even. -/
theorem even_fibEntryPoint_seven : Even (fibEntryPoint 7) := by
  rw [fibEntryPoint_seven]
  exact ⟨4, rfl⟩

/-- Whenever `p ≠ 3` is a prime whose Fibonacci entry point `fibEntryPoint p` is even, every
Fibonacci quaternion `fibQuat (ZMod p) n` is a regular element of `ℍ[ZMod p]`. -/
theorem fibQuat_mem_nonZeroDivisors_of_even_fibEntryPoint {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    (heven : Even (fibEntryPoint p)) (n : ℕ) :
    fibQuat (ZMod p) n ∈ nonZeroDivisors ℍ[ZMod p] := by
  by_contra hnot
  rw [fibQuat_not_mem_nonZeroDivisors_iff_dvd hp3, prime_dvd_fib_iff Fact.out] at hnot
  obtain ⟨k, hk⟩ := heven
  have h2 : 2 ∣ 2 * n + 3 := dvd_trans ⟨k, by omega⟩ hnot
  omega

/-- Whenever `p ≠ 3` is a prime whose Fibonacci entry point `fibEntryPoint p` is even, every
Fibonacci quaternion `fibQuat (ZMod p) n` is a unit in `ℍ[ZMod p]`. -/
theorem fibQuat_isUnit_of_even_fibEntryPoint {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    (heven : Even (fibEntryPoint p)) (n : ℕ) :
    IsUnit (fibQuat (ZMod p) n) := by
  by_contra hnu
  exact (not_mem_nonZeroDivisors_iff_not_isUnit.mpr hnu)
    (fibQuat_mem_nonZeroDivisors_of_even_fibEntryPoint hp3 heven n)

/-- Every Fibonacci quaternion `fibQuat (ZMod 7) n` lies in `nonZeroDivisors ℍ[ZMod 7]`. -/
theorem fibQuat_zmod_seven_mem_nonZeroDivisors (n : ℕ) :
    fibQuat (ZMod 7) n ∈ nonZeroDivisors ℍ[ZMod 7] := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact fibQuat_mem_nonZeroDivisors_of_even_fibEntryPoint (by decide) even_fibEntryPoint_seven n

/-- Every Fibonacci quaternion `fibQuat (ZMod 7) n` is a unit in `ℍ[ZMod 7]`. -/
theorem fibQuat_zmod_seven_isUnit (n : ℕ) : IsUnit (fibQuat (ZMod 7) n) := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact fibQuat_isUnit_of_even_fibEntryPoint (by decide) even_fibEntryPoint_seven n

/-- Counterexample prime `p > 5` (`p = 7`) showing that `Set.range (fibQuat (ZMod p))` need not
have `4` zero divisors or `pisanoPeriod p - 4` units in `ℍ[ZMod p]`. -/
theorem exists_prime_gt_five_theorem_two_two_ii_counterexample :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      5 < p ∧
        Nat.card {q : Set.range (fibQuat (ZMod p)) // q.1 ∉ nonZeroDivisors ℍ[ZMod p]} ≠ 4 ∧
        Nat.card {q : Set.range (fibQuat (ZMod p)) // IsUnit q.1} ≠ pisanoPeriod p - 4 := by
  refine ⟨7, ⟨by decide⟩, by decide, ?_, ?_⟩
  · rw [natCard_range_fibQuat_seven_not_mem_nonZeroDivisors]
    decide
  · rw [natCard_range_fibQuat_seven_isUnit, pisanoPeriod_seven]
    decide

/-- Sharp witness at `p = 7` illustrating why exact multiplicative or rational equality is required
in the zero-divisor index formula: truncated natural-number division gives
`(1 * fibEntryPoint 7 - 1) / 2 - 1 = 2`, whereas `2 * 2 + 3 ≠ 1 * fibEntryPoint 7` and
`fibQuat (ZMod 7) 2 ∈ nonZeroDivisors ℍ[ZMod 7]`. -/
theorem fibQuat_zmod_seven_natDiv_hazard :
    (1 * fibEntryPoint 7 - 1) / 2 - 1 = 2 ∧
      2 * 2 + 3 ≠ 1 * fibEntryPoint 7 ∧
      fibQuat (ZMod 7) 2 ∈ nonZeroDivisors ℍ[ZMod 7] := by
  refine ⟨?_, ?_, fibQuat_zmod_seven_mem_nonZeroDivisors 2⟩
  · rw [fibEntryPoint_seven]
  · rw [fibEntryPoint_seven]
    decide

end EvenEntryPointAndSeven

/-! ### 2. Characteristic `p = 2` counterexamples -/

section CharacteristicTwo

/-- There exists a prime `p` (namely `p = 2`) for which `ℍ[ZMod p]` admits no ring isomorphism to
`Matrix (Fin 2) (Fin 2) (ZMod p)`. -/
theorem exists_prime_not_ringEquiv_matrix :
    ∃ (p : ℕ) (_ : Fact p.Prime), IsEmpty (ℍ[ZMod p] ≃+* Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  ⟨2, ⟨Nat.prime_two⟩, isEmpty_ringEquiv_matrix_zmod_two⟩

/-- There exists a prime `p` (namely `p = 2`) for which the zero-divisor count in `ℍ[ZMod p]`
differs from `p ^ 3 + p ^ 2 - p` (namely `8 ≠ 10`). -/
theorem exists_prime_not_card_zeroDivisors_formula :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      Nat.card {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} ≠ p ^ 3 + p ^ 2 - p := by
  refine ⟨2, ⟨Nat.prime_two⟩, ?_⟩
  rw [natCard_not_mem_nonZeroDivisors_hamilton_zmod_two]
  decide

end CharacteristicTwo

end Papers.arxiv_1510_00318
