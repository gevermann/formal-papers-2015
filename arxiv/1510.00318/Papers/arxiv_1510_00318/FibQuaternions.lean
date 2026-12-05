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

public import Papers.arxiv_1510_00318.QuaternionStructure
public import Papers.arxiv_1510_00318.SunCongruence

/-!
# Special Fibonacci Quaternions in `ℍ[ZMod p]` (`arXiv:1510.00318`)

Formalization of Section 2 of Diana Savin, *About special elements in quaternion algebras over
finite fields* (`arXiv:1510.00318`, `main.tex`, lines 211–268), determining the zero-divisor and
invertible Fibonacci quaternions in `ℍ[ZMod p]`:

- **Characteristic `p = 2`**: `fibQuat (ZMod 2) n` is a zero divisor iff `n % 3 = 0` and a unit
  iff `n % 3 ≠ 0`, yielding `1` zero-divisor Fibonacci quaternion `⟨0, 1, 1, 0⟩` (`i + j`) and `2`
  invertible Fibonacci quaternions `⟨1, 1, 0, 1⟩` (`1 + i + k`) and `⟨1, 0, 1, 1⟩` (`1 + j + k`).
- **Characteristic `p = 3`**: every `fibQuat (ZMod 3) n` is a zero divisor, giving `8` zero-divisor
  Fibonacci quaternions (explicitly enumerated for `n = 0..7`) and `0` units.
- **Characteristic `p = 5`**: `fibQuat (ZMod 5) n` is a zero divisor iff `n % 5 = 1` and a unit
  iff `n % 5 ≠ 1`, yielding `4` zero-divisor Fibonacci quaternions (`n = 1, 6, 11, 16`) and `16`
  invertible Fibonacci quaternions.
- **Primes `p ≡ 13, 17 (mod 20)`**: `fibQuat (ZMod p) n` is a zero divisor whenever
  `n = (p * (2 * l + 1) + 2 * l - 1) / 4 - 1` (`1 ≤ l`), proved via Sun–Sun's congruence.
- **General primes `p > 5`**: `fibQuat (ZMod p) n` is a zero divisor iff
  `2 * n + 3 = (2 * l + 1) * fibEntryPoint p`, equivalently as rational equality
  `(n : ℚ) = ((2 * (l : ℚ) + 1) * (fibEntryPoint p : ℚ) - 1) / 2 - 1`. In the range
  `Set.range (fibQuat (ZMod p))`, there are `4` zero-divisor and `pisanoPeriod p - 4` invertible
  Fibonacci quaternions when `Odd (fibEntryPoint p)` (e.g. `p = 13`), and `0` zero-divisor and
  `pisanoPeriod p` invertible Fibonacci quaternions when `Even (fibEntryPoint p)` (e.g. `p = 7`).

## Main declarations

- `Papers.arxiv_1510_00318.fibQuat_zmod_two_not_mem_nonZeroDivisors_iff`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_two_isUnit_iff`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_two_not_mem_nonZeroDivisors_eq`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_two_isUnit_mem`,
  `Papers.arxiv_1510_00318.mem_range_fibQuat_two_zeroDivisor`,
  `Papers.arxiv_1510_00318.mem_range_fibQuat_two_units`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_two_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_two_isUnit`
- `Papers.arxiv_1510_00318.fibQuat_zmod_three_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_three_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_three_isUnit`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_three_values`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_three_not_mem_nonZeroDivisors_mem`,
  `Papers.arxiv_1510_00318.mem_range_fibQuat_three_zeroDivisors`
- `Papers.arxiv_1510_00318.fibQuat_zmod_five_not_mem_nonZeroDivisors_iff`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_five_isUnit_iff`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_five_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_five_isUnit`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_five_zeroDivisor_values`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_five_not_mem_nonZeroDivisors_mem`,
  `Papers.arxiv_1510_00318.mem_range_fibQuat_five_zeroDivisors`
- `Papers.arxiv_1510_00318.four_dvd_mod_twenty_expr`,
  `Papers.arxiv_1510_00318.two_mul_add_three_mod_twenty_eq`,
  `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_of_mod_twenty`,
  `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_of_mod_twenty_rat`
- `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_iff_exists_odd_mul`,
  `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_iff_rat`,
  `Papers.arxiv_1510_00318.four_le_pisanoPeriod_of_odd_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_of_odd_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_isUnit_of_odd_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_of_even_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_isUnit_of_even_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_gt_five`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_isUnit_gt_five`
- `Papers.arxiv_1510_00318.fibEntryPoint_seven`, `Papers.arxiv_1510_00318.pisanoPeriod_seven`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_seven_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_seven_isUnit`,
  `Papers.arxiv_1510_00318.fibEntryPoint_thirteen`, `Papers.arxiv_1510_00318.pisanoPeriod_thirteen`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_thirteen_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_thirteen_isUnit`

## Source correspondence

- Section 2, Proposition 2.1 (`main.tex`, lines 218–227):
  `Papers.arxiv_1510_00318.fibQuat_zmod_two_not_mem_nonZeroDivisors_iff`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_two_isUnit_iff`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_two_not_mem_nonZeroDivisors_eq`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_two_isUnit_mem`,
  `Papers.arxiv_1510_00318.mem_range_fibQuat_two_zeroDivisor`,
  `Papers.arxiv_1510_00318.mem_range_fibQuat_two_units`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_two_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_two_isUnit`.
- Section 2, Proposition 2.2 (`main.tex`, lines 229–235):
  `Papers.arxiv_1510_00318.fibQuat_zmod_three_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_three_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_three_isUnit`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_three_values`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_three_not_mem_nonZeroDivisors_mem`,
  `Papers.arxiv_1510_00318.mem_range_fibQuat_three_zeroDivisors`.
- Section 2, Proposition 2.3 (`main.tex`, lines 237–247):
  `Papers.arxiv_1510_00318.fibQuat_zmod_five_not_mem_nonZeroDivisors_iff`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_five_isUnit_iff`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_five_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_five_isUnit`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_five_zeroDivisor_values`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_five_not_mem_nonZeroDivisors_mem`,
  `Papers.arxiv_1510_00318.mem_range_fibQuat_five_zeroDivisors`.
- Section 2, Theorem 2.1 (`main.tex`, lines 251–258):
  `Papers.arxiv_1510_00318.four_dvd_mod_twenty_expr`,
  `Papers.arxiv_1510_00318.two_mul_add_three_mod_twenty_eq`,
  `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_of_mod_twenty`,
  `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_of_mod_twenty_rat`.
- Section 2, Theorem 2.2 (`main.tex`, lines 261–267):
  `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_iff_exists_odd_mul`,
  `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_iff_rat`,
  `Papers.arxiv_1510_00318.four_le_pisanoPeriod_of_odd_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_of_odd_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_isUnit_of_odd_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_of_even_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_isUnit_of_even_fibEntryPoint`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_gt_five`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_isUnit_gt_five`.

## Formalization notes

- In `arXiv:1510.00318` (Section 2, Theorem 2.2(ii), lines 263 and 267), the paper states that
  `fibEntryPoint p` is odd for every prime `p > 5` and concludes that `ℍ[ZMod p]` always has `4`
  zero-divisor Fibonacci quaternions and `pisanoPeriod p - 4` invertible Fibonacci quaternions.
  In fact, `fibEntryPoint p` is even for many primes `p > 5` (starting at `p = 7`, where
  `fibEntryPoint 7 = 8` and `pisanoPeriod 7 = 16`), in which case `fibEntryPoint p` never divides
  `2 * n + 3`, so `ℍ[ZMod p]` has `0` zero-divisor Fibonacci quaternions and `pisanoPeriod p`
  invertible Fibonacci quaternions (`Papers.arxiv_1510_00318.natCard_range_fibQuat_seven_isUnit`
  and `Papers.arxiv_1510_00318.natCard_range_fibQuat_seven_not_mem_nonZeroDivisors`). Theorem
  2.2(i) remains valid for all `p > 5` because both sides of the equivalence are false when
  `fibEntryPoint p` is even.
- Minor typographic slips occur in the proofs of Propositions 2.2 and 2.3 (`main.tex`, lines 232
  and 241), where `ℍ_{ℤ₂}(-1,-1)` is printed instead of `ℍ_{ℤ₃}(-1,-1)` (order `81`) and
  `ℍ_{ℤ₅}(-1,-1)` (order `625`); the theorem statements themselves are unaffected.
-/

public section

open scoped Quaternion
open Quaternion

namespace Papers.arxiv_1510_00318

private lemma fibQuat_zmod_eq_mk (p : ℕ) (n : ℕ) (a b c d : ZMod p)
    (h0 : (Nat.fib n : ZMod p) = a) (h1 : (Nat.fib (n + 1) : ZMod p) = b)
    (h2 : (Nat.fib (n + 2) : ZMod p) = c) (h3 : (Nat.fib (n + 3) : ZMod p) = d) :
    fibQuat (ZMod p) n = ⟨a, b, c, d⟩ := by
  ext <;> simp only [re_fibQuat, imI_fibQuat, imJ_fibQuat, imK_fibQuat]
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma fibQuat_zmod_mod_eq_of_pisanoPeriod {p k : ℕ} (hp : 2 ≤ p)
    (hper : pisanoPeriod p = k) (n : ℕ) :
    fibQuat (ZMod p) n = fibQuat (ZMod p) (n % k) := by
  rw [← fibQuat_zmod_mod_pisanoPeriod hp n, hper]

/-! ### 1. Characteristic `p = 2` -/

section PrimeTwo

/-- Over `ZMod 2`, `fibQuat (ZMod 2) n` is a zero divisor if and only if `n % 3 = 0`. -/
theorem fibQuat_zmod_two_not_mem_nonZeroDivisors_iff (n : ℕ) :
    fibQuat (ZMod 2) n ∉ nonZeroDivisors ℍ[ZMod 2] ↔ n % 3 = 0 := by
  rw [fibQuat_not_mem_nonZeroDivisors_iff_dvd (by decide), two_dvd_fib_iff]
  omega

/-- Over `ZMod 2`, `fibQuat (ZMod 2) n` is a unit if and only if `n % 3 ≠ 0`. -/
theorem fibQuat_zmod_two_isUnit_iff (n : ℕ) :
    IsUnit (fibQuat (ZMod 2) n) ↔ n % 3 ≠ 0 := by
  rw [← not_iff_not, not_not, ← not_mem_nonZeroDivisors_iff_not_isUnit,
    fibQuat_zmod_two_not_mem_nonZeroDivisors_iff]

/-- Every zero-divisor Fibonacci quaternion in `ℍ[ZMod 2]` equals `⟨0, 1, 1, 0⟩` (`i + j`). -/
theorem fibQuat_zmod_two_not_mem_nonZeroDivisors_eq (q : Set.range (fibQuat (ZMod 2)))
    (hq : q.1 ∉ nonZeroDivisors ℍ[ZMod 2]) :
    q.1 = ⟨0, 1, 1, 0⟩ := by
  obtain ⟨n, hn⟩ := q.2
  rw [← hn] at hq ⊢
  have hmod : n % 3 = 0 := (fibQuat_zmod_two_not_mem_nonZeroDivisors_iff n).mp hq
  rw [fibQuat_zmod_mod_eq_of_pisanoPeriod (by decide) pisanoPeriod_two n, hmod]
  exact fibQuat_zmod_eq_mk 2 0 0 1 1 0 (by decide) (by decide) (by decide) (by decide)

/-- Every invertible Fibonacci quaternion in `ℍ[ZMod 2]` equals `⟨1, 1, 0, 1⟩` or
`⟨1, 0, 1, 1⟩`. -/
theorem fibQuat_zmod_two_isUnit_mem (q : Set.range (fibQuat (ZMod 2))) (hq : IsUnit q.1) :
    q.1 = ⟨1, 1, 0, 1⟩ ∨ q.1 = ⟨1, 0, 1, 1⟩ := by
  obtain ⟨n, hn⟩ := q.2
  rw [← hn] at hq ⊢
  have hne : n % 3 ≠ 0 := (fibQuat_zmod_two_isUnit_iff n).mp hq
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  rw [fibQuat_zmod_mod_eq_of_pisanoPeriod (by decide) pisanoPeriod_two n]
  interval_cases n % 3
  · exact absurd rfl hne
  · exact Or.inl (fibQuat_zmod_eq_mk 2 1 1 1 0 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (fibQuat_zmod_eq_mk 2 2 1 0 1 1 (by decide) (by decide) (by decide) (by decide))

/-- Witness that `⟨0, 1, 1, 0⟩` belongs to `Set.range (fibQuat (ZMod 2))` and is a zero
divisor in `ℍ[ZMod 2]`. -/
theorem mem_range_fibQuat_two_zeroDivisor :
    (⟨0, 1, 1, 0⟩ : ℍ[ZMod 2]) ∈ Set.range (fibQuat (ZMod 2)) ∧
      (⟨0, 1, 1, 0⟩ : ℍ[ZMod 2]) ∉ nonZeroDivisors ℍ[ZMod 2] := by
  have h0 : fibQuat (ZMod 2) 0 = ⟨0, 1, 1, 0⟩ :=
    fibQuat_zmod_eq_mk 2 0 0 1 1 0 (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨0, h0⟩, h0 ▸ (fibQuat_zmod_two_not_mem_nonZeroDivisors_iff 0).mpr (by decide)⟩

/-- Witnesses that `⟨1, 1, 0, 1⟩` and `⟨1, 0, 1, 1⟩` belong to `Set.range (fibQuat (ZMod 2))`
and are units in `ℍ[ZMod 2]`. -/
theorem mem_range_fibQuat_two_units :
    ((⟨1, 1, 0, 1⟩ : ℍ[ZMod 2]) ∈ Set.range (fibQuat (ZMod 2)) ∧
        IsUnit (⟨1, 1, 0, 1⟩ : ℍ[ZMod 2])) ∧
      ((⟨1, 0, 1, 1⟩ : ℍ[ZMod 2]) ∈ Set.range (fibQuat (ZMod 2)) ∧
        IsUnit (⟨1, 0, 1, 1⟩ : ℍ[ZMod 2])) := by
  have h1 : fibQuat (ZMod 2) 1 = ⟨1, 1, 0, 1⟩ :=
    fibQuat_zmod_eq_mk 2 1 1 1 0 1 (by decide) (by decide) (by decide) (by decide)
  have h2 : fibQuat (ZMod 2) 2 = ⟨1, 0, 1, 1⟩ :=
    fibQuat_zmod_eq_mk 2 2 1 0 1 1 (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨⟨1, h1⟩, h1 ▸ (fibQuat_zmod_two_isUnit_iff 1).mpr (by decide)⟩,
    ⟨⟨2, h2⟩, h2 ▸ (fibQuat_zmod_two_isUnit_iff 2).mpr (by decide)⟩⟩

/-- There is exactly `1` zero-divisor Fibonacci quaternion in `ℍ[ZMod 2]`. -/
theorem natCard_range_fibQuat_two_not_mem_nonZeroDivisors :
    Nat.card {q : Set.range (fibQuat (ZMod 2)) // q.1 ∉ nonZeroDivisors ℍ[ZMod 2]} = 1 := by
  rw [natCard_range_fibQuat_not_mem_nonZeroDivisors 2 (by decide), pisanoPeriod_two]
  have heq :
      {i : Fin 3 // fibQuat (ZMod 2) i.1 ∉ nonZeroDivisors ℍ[ZMod 2]} ≃
        {i : Fin 3 // i.1 % 3 = 0} :=
    Equiv.subtypeEquivRight fun i ↦ fibQuat_zmod_two_not_mem_nonZeroDivisors_iff i.1
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  decide

/-- There are exactly `2` invertible Fibonacci quaternions in `ℍ[ZMod 2]`. -/
theorem natCard_range_fibQuat_two_isUnit :
    Nat.card {q : Set.range (fibQuat (ZMod 2)) // IsUnit q.1} = 2 := by
  have hsum := natCard_range_fibQuat_not_mem_nonZeroDivisors_add_isUnit (p := 2)
  rw [natCard_range_fibQuat_two_not_mem_nonZeroDivisors, pisanoPeriod_two] at hsum
  omega

end PrimeTwo

/-! ### 2. Characteristic `p = 3` -/

section PrimeThree

/-- Over `ZMod 3`, every Fibonacci quaternion `fibQuat (ZMod 3) n` is a zero divisor. -/
theorem fibQuat_zmod_three_not_mem_nonZeroDivisors (n : ℕ) :
    fibQuat (ZMod 3) n ∉ nonZeroDivisors ℍ[ZMod 3] := by
  rw [fibQuat_not_mem_nonZeroDivisors_iff]
  have hcast : (3 * Nat.fib (2 * n + 3) : ZMod 3) = ((3 * Nat.fib (2 * n + 3) : ℕ) : ZMod 3) := by
    push_cast
    rfl
  rw [hcast, ZMod.natCast_eq_zero_iff]
  exact dvd_mul_right 3 _

/-- Explicit values of `fibQuat (ZMod 3) n` for `n = 0..7`. -/
theorem fibQuat_zmod_three_values :
    fibQuat (ZMod 3) 0 = ⟨0, 1, 1, 2⟩ ∧
      fibQuat (ZMod 3) 1 = ⟨1, 1, 2, 0⟩ ∧
      fibQuat (ZMod 3) 2 = ⟨1, 2, 0, 2⟩ ∧
      fibQuat (ZMod 3) 3 = ⟨2, 0, 2, 2⟩ ∧
      fibQuat (ZMod 3) 4 = ⟨0, 2, 2, 1⟩ ∧
      fibQuat (ZMod 3) 5 = ⟨2, 2, 1, 0⟩ ∧
      fibQuat (ZMod 3) 6 = ⟨2, 1, 0, 1⟩ ∧
      fibQuat (ZMod 3) 7 = ⟨1, 0, 1, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fibQuat_zmod_eq_mk 3 0 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
  · exact fibQuat_zmod_eq_mk 3 1 1 1 2 0 (by decide) (by decide) (by decide) (by decide)
  · exact fibQuat_zmod_eq_mk 3 2 1 2 0 2 (by decide) (by decide) (by decide) (by decide)
  · exact fibQuat_zmod_eq_mk 3 3 2 0 2 2 (by decide) (by decide) (by decide) (by decide)
  · exact fibQuat_zmod_eq_mk 3 4 0 2 2 1 (by decide) (by decide) (by decide) (by decide)
  · exact fibQuat_zmod_eq_mk 3 5 2 2 1 0 (by decide) (by decide) (by decide) (by decide)
  · exact fibQuat_zmod_eq_mk 3 6 2 1 0 1 (by decide) (by decide) (by decide) (by decide)
  · exact fibQuat_zmod_eq_mk 3 7 1 0 1 1 (by decide) (by decide) (by decide) (by decide)

/-- Every Fibonacci quaternion in `ℍ[ZMod 3]` equals one of the `8` explicit values
at `n = 0..7`. -/
theorem fibQuat_zmod_three_not_mem_nonZeroDivisors_mem (q : Set.range (fibQuat (ZMod 3))) :
    q.1 = ⟨0, 1, 1, 2⟩ ∨ q.1 = ⟨1, 1, 2, 0⟩ ∨ q.1 = ⟨1, 2, 0, 2⟩ ∨ q.1 = ⟨2, 0, 2, 2⟩ ∨
      q.1 = ⟨0, 2, 2, 1⟩ ∨ q.1 = ⟨2, 2, 1, 0⟩ ∨ q.1 = ⟨2, 1, 0, 1⟩ ∨ q.1 = ⟨1, 0, 1, 1⟩ := by
  obtain ⟨n, hn⟩ := q.2
  rw [← hn, fibQuat_zmod_mod_eq_of_pisanoPeriod (by decide) pisanoPeriod_three n]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := fibQuat_zmod_three_values
  interval_cases n % 8
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))))

/-- All `8` explicit elements from the period-`8` cycle lie in `Set.range (fibQuat (ZMod 3))` and
are zero divisors in `ℍ[ZMod 3]`. -/
theorem mem_range_fibQuat_three_zeroDivisors :
    ((⟨0, 1, 1, 2⟩ : ℍ[ZMod 3]) ∈ Set.range (fibQuat (ZMod 3)) ∧
        (⟨0, 1, 1, 2⟩ : ℍ[ZMod 3]) ∉ nonZeroDivisors ℍ[ZMod 3]) ∧
      ((⟨1, 1, 2, 0⟩ : ℍ[ZMod 3]) ∈ Set.range (fibQuat (ZMod 3)) ∧
        (⟨1, 1, 2, 0⟩ : ℍ[ZMod 3]) ∉ nonZeroDivisors ℍ[ZMod 3]) ∧
      ((⟨1, 2, 0, 2⟩ : ℍ[ZMod 3]) ∈ Set.range (fibQuat (ZMod 3)) ∧
        (⟨1, 2, 0, 2⟩ : ℍ[ZMod 3]) ∉ nonZeroDivisors ℍ[ZMod 3]) ∧
      ((⟨2, 0, 2, 2⟩ : ℍ[ZMod 3]) ∈ Set.range (fibQuat (ZMod 3)) ∧
        (⟨2, 0, 2, 2⟩ : ℍ[ZMod 3]) ∉ nonZeroDivisors ℍ[ZMod 3]) ∧
      ((⟨0, 2, 2, 1⟩ : ℍ[ZMod 3]) ∈ Set.range (fibQuat (ZMod 3)) ∧
        (⟨0, 2, 2, 1⟩ : ℍ[ZMod 3]) ∉ nonZeroDivisors ℍ[ZMod 3]) ∧
      ((⟨2, 2, 1, 0⟩ : ℍ[ZMod 3]) ∈ Set.range (fibQuat (ZMod 3)) ∧
        (⟨2, 2, 1, 0⟩ : ℍ[ZMod 3]) ∉ nonZeroDivisors ℍ[ZMod 3]) ∧
      ((⟨2, 1, 0, 1⟩ : ℍ[ZMod 3]) ∈ Set.range (fibQuat (ZMod 3)) ∧
        (⟨2, 1, 0, 1⟩ : ℍ[ZMod 3]) ∉ nonZeroDivisors ℍ[ZMod 3]) ∧
      ((⟨1, 0, 1, 1⟩ : ℍ[ZMod 3]) ∈ Set.range (fibQuat (ZMod 3)) ∧
        (⟨1, 0, 1, 1⟩ : ℍ[ZMod 3]) ∉ nonZeroDivisors ℍ[ZMod 3]) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := fibQuat_zmod_three_values
  refine ⟨⟨⟨0, h0⟩, h0 ▸ fibQuat_zmod_three_not_mem_nonZeroDivisors 0⟩,
    ⟨⟨1, h1⟩, h1 ▸ fibQuat_zmod_three_not_mem_nonZeroDivisors 1⟩,
    ⟨⟨2, h2⟩, h2 ▸ fibQuat_zmod_three_not_mem_nonZeroDivisors 2⟩,
    ⟨⟨3, h3⟩, h3 ▸ fibQuat_zmod_three_not_mem_nonZeroDivisors 3⟩,
    ⟨⟨4, h4⟩, h4 ▸ fibQuat_zmod_three_not_mem_nonZeroDivisors 4⟩,
    ⟨⟨5, h5⟩, h5 ▸ fibQuat_zmod_three_not_mem_nonZeroDivisors 5⟩,
    ⟨⟨6, h6⟩, h6 ▸ fibQuat_zmod_three_not_mem_nonZeroDivisors 6⟩,
    ⟨⟨7, h7⟩, h7 ▸ fibQuat_zmod_three_not_mem_nonZeroDivisors 7⟩⟩

/-- There are `8` zero-divisor Fibonacci quaternions in `ℍ[ZMod 3]`. -/
theorem natCard_range_fibQuat_three_not_mem_nonZeroDivisors :
    Nat.card {q : Set.range (fibQuat (ZMod 3)) // q.1 ∉ nonZeroDivisors ℍ[ZMod 3]} = 8 := by
  rw [natCard_range_fibQuat_not_mem_nonZeroDivisors 3 (by decide), pisanoPeriod_three]
  have heq :
      {i : Fin 8 // fibQuat (ZMod 3) i.1 ∉ nonZeroDivisors ℍ[ZMod 3]} ≃ Fin 8 :=
    Equiv.subtypeUnivEquiv fun i ↦ fibQuat_zmod_three_not_mem_nonZeroDivisors i.1
  rw [Nat.card_congr heq, Nat.card_fin]

/-- There are `0` invertible Fibonacci quaternions in `ℍ[ZMod 3]`. -/
theorem natCard_range_fibQuat_three_isUnit :
    Nat.card {q : Set.range (fibQuat (ZMod 3)) // IsUnit q.1} = 0 := by
  have hsum := natCard_range_fibQuat_not_mem_nonZeroDivisors_add_isUnit (p := 3)
  rw [natCard_range_fibQuat_three_not_mem_nonZeroDivisors, pisanoPeriod_three] at hsum
  omega

end PrimeThree

/-! ### 3. Characteristic `p = 5` -/

section PrimeFive

/-- Over `ZMod 5`, `fibQuat (ZMod 5) n` is a zero divisor if and only if `n % 5 = 1`. -/
theorem fibQuat_zmod_five_not_mem_nonZeroDivisors_iff (n : ℕ) :
    fibQuat (ZMod 5) n ∉ nonZeroDivisors ℍ[ZMod 5] ↔ n % 5 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [fibQuat_not_mem_nonZeroDivisors_iff_dvd (by decide), five_dvd_fib_iff]
  omega

/-- Over `ZMod 5`, `fibQuat (ZMod 5) n` is a unit if and only if `n % 5 ≠ 1`. -/
theorem fibQuat_zmod_five_isUnit_iff (n : ℕ) :
    IsUnit (fibQuat (ZMod 5) n) ↔ n % 5 ≠ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← not_iff_not, not_not, ← not_mem_nonZeroDivisors_iff_not_isUnit,
    fibQuat_zmod_five_not_mem_nonZeroDivisors_iff]

/-- Explicit values of the `4` zero-divisor Fibonacci quaternions in `ℍ[ZMod 5]`
(`n = 1, 6, 11, 16`). -/
theorem fibQuat_zmod_five_zeroDivisor_values :
    fibQuat (ZMod 5) 1 = ⟨1, 1, 2, 3⟩ ∧
      fibQuat (ZMod 5) 6 = ⟨3, 3, 1, 4⟩ ∧
      fibQuat (ZMod 5) 11 = ⟨4, 4, 3, 2⟩ ∧
      fibQuat (ZMod 5) 16 = ⟨2, 2, 4, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fibQuat_zmod_eq_mk 5 1 1 1 2 3 (by decide) (by decide) (by decide) (by decide)
  · exact fibQuat_zmod_eq_mk 5 6 3 3 1 4 (by decide) (by decide) (by decide) (by decide)
  · exact fibQuat_zmod_eq_mk 5 11 4 4 3 2 (by decide) (by decide) (by decide) (by decide)
  · exact fibQuat_zmod_eq_mk 5 16 2 2 4 1 (by decide) (by decide) (by decide) (by decide)

/-- Every zero-divisor Fibonacci quaternion in `ℍ[ZMod 5]` equals one of the `4` explicit elements
at `n = 1, 6, 11, 16`. -/
theorem fibQuat_zmod_five_not_mem_nonZeroDivisors_mem (q : Set.range (fibQuat (ZMod 5)))
    (hq : q.1 ∉ nonZeroDivisors ℍ[ZMod 5]) :
    q.1 = ⟨1, 1, 2, 3⟩ ∨ q.1 = ⟨3, 3, 1, 4⟩ ∨
      q.1 = ⟨4, 4, 3, 2⟩ ∨ q.1 = ⟨2, 2, 4, 1⟩ := by
  obtain ⟨n, hn⟩ := q.2
  rw [← hn] at hq ⊢
  have hmod5 : n % 5 = 1 := (fibQuat_zmod_five_not_mem_nonZeroDivisors_iff n).mp hq
  rw [fibQuat_zmod_mod_eq_of_pisanoPeriod (by decide) pisanoPeriod_five n]
  have hmod20 : n % 20 = 1 ∨ n % 20 = 6 ∨ n % 20 = 11 ∨ n % 20 = 16 := by omega
  obtain ⟨h1, h6, h11, h16⟩ := fibQuat_zmod_five_zeroDivisor_values
  rcases hmod20 with h | h | h | h
  · rw [h]; exact Or.inl h1
  · rw [h]; exact Or.inr (Or.inl h6)
  · rw [h]; exact Or.inr (Or.inr (Or.inl h11))
  · rw [h]; exact Or.inr (Or.inr (Or.inr h16))

/-- Witnesses that `⟨1, 1, 2, 3⟩`, `⟨3, 3, 1, 4⟩`, `⟨4, 4, 3, 2⟩`, and `⟨2, 2, 4, 1⟩` lie in
`Set.range (fibQuat (ZMod 5))` and are zero divisors in `ℍ[ZMod 5]`. -/
theorem mem_range_fibQuat_five_zeroDivisors :
    ((⟨1, 1, 2, 3⟩ : ℍ[ZMod 5]) ∈ Set.range (fibQuat (ZMod 5)) ∧
        (⟨1, 1, 2, 3⟩ : ℍ[ZMod 5]) ∉ nonZeroDivisors ℍ[ZMod 5]) ∧
      ((⟨3, 3, 1, 4⟩ : ℍ[ZMod 5]) ∈ Set.range (fibQuat (ZMod 5)) ∧
        (⟨3, 3, 1, 4⟩ : ℍ[ZMod 5]) ∉ nonZeroDivisors ℍ[ZMod 5]) ∧
      ((⟨4, 4, 3, 2⟩ : ℍ[ZMod 5]) ∈ Set.range (fibQuat (ZMod 5)) ∧
        (⟨4, 4, 3, 2⟩ : ℍ[ZMod 5]) ∉ nonZeroDivisors ℍ[ZMod 5]) ∧
      ((⟨2, 2, 4, 1⟩ : ℍ[ZMod 5]) ∈ Set.range (fibQuat (ZMod 5)) ∧
        (⟨2, 2, 4, 1⟩ : ℍ[ZMod 5]) ∉ nonZeroDivisors ℍ[ZMod 5]) := by
  obtain ⟨h1, h6, h11, h16⟩ := fibQuat_zmod_five_zeroDivisor_values
  refine ⟨⟨⟨1, h1⟩, h1 ▸ (fibQuat_zmod_five_not_mem_nonZeroDivisors_iff 1).mpr (by decide)⟩,
    ⟨⟨6, h6⟩, h6 ▸ (fibQuat_zmod_five_not_mem_nonZeroDivisors_iff 6).mpr (by decide)⟩,
    ⟨⟨11, h11⟩, h11 ▸ (fibQuat_zmod_five_not_mem_nonZeroDivisors_iff 11).mpr (by decide)⟩,
    ⟨⟨16, h16⟩, h16 ▸ (fibQuat_zmod_five_not_mem_nonZeroDivisors_iff 16).mpr (by decide)⟩⟩

/-- There are `4` zero-divisor Fibonacci quaternions in `ℍ[ZMod 5]`. -/
theorem natCard_range_fibQuat_five_not_mem_nonZeroDivisors :
    Nat.card {q : Set.range (fibQuat (ZMod 5)) // q.1 ∉ nonZeroDivisors ℍ[ZMod 5]} = 4 := by
  rw [natCard_range_fibQuat_not_mem_nonZeroDivisors 5 (by decide), pisanoPeriod_five]
  have heq :
      {i : Fin 20 // fibQuat (ZMod 5) i.1 ∉ nonZeroDivisors ℍ[ZMod 5]} ≃
        {i : Fin 20 // i.1 % 5 = 1} :=
    Equiv.subtypeEquivRight fun i ↦ fibQuat_zmod_five_not_mem_nonZeroDivisors_iff i.1
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  decide

/-- There are `16` invertible Fibonacci quaternions in `ℍ[ZMod 5]`. -/
theorem natCard_range_fibQuat_five_isUnit :
    Nat.card {q : Set.range (fibQuat (ZMod 5)) // IsUnit q.1} = 16 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsum := natCard_range_fibQuat_not_mem_nonZeroDivisors_add_isUnit (p := 5)
  rw [natCard_range_fibQuat_five_not_mem_nonZeroDivisors, pisanoPeriod_five] at hsum
  omega

end PrimeFive

/-! ### 4. Primes `p ≡ 13, 17 (mod 20)` -/

section ModTwenty

/-- When `p % 20 = 13 ∨ p % 20 = 17`, `4` divides `p * (2 * l + 1) + 2 * l - 1` for every
`l : ℕ`. -/
theorem four_dvd_mod_twenty_expr {p : ℕ} (hp20 : p % 20 = 13 ∨ p % 20 = 17) (l : ℕ) :
    4 ∣ p * (2 * l + 1) + 2 * l - 1 := by
  have hp4 : p % 4 = 1 := by omega
  set q := p / 4
  have hdiv : p = 4 * q + 1 := by omega
  have hp13 : 13 ≤ p := by omega
  refine ⟨2 * q * l + q + l, ?_⟩
  have h1 : p * (2 * l + 1) + 2 * l = 4 * (2 * q * l + q + l) + 1 := by
    rw [hdiv]
    ring
  omega

/-- Index identity `2 * ((p * (2 * l + 1) + 2 * l - 1) / 4 - 1) + 3 = (2 * l + 1) * ((p + 1) / 2)`
for `p ≡ 13, 17 (mod 20)` and `1 ≤ l`. -/
theorem two_mul_add_three_mod_twenty_eq {p : ℕ} (hp20 : p % 20 = 13 ∨ p % 20 = 17)
    {l : ℕ} (hl : 1 ≤ l) :
    2 * ((p * (2 * l + 1) + 2 * l - 1) / 4 - 1) + 3 = (2 * l + 1) * ((p + 1) / 2) := by
  obtain ⟨m, hm⟩ := four_dvd_mod_twenty_expr hp20 l
  have hdiv4 : (p * (2 * l + 1) + 2 * l - 1) / 4 = m := by omega
  have hp13 : 13 ≤ p := by omega
  have hge1 : 1 ≤ p * (2 * l + 1) + 2 * l := by nlinarith
  have h4m_add : 4 * m + 1 = p * (2 * l + 1) + 2 * l := by omega
  have h41 : 41 ≤ p * (2 * l + 1) + 2 * l := by nlinarith
  have hm_ge : 1 ≤ m := by omega
  set q := (p + 1) / 2
  have hp_even : p + 1 = 2 * q := by omega
  have hmul : 2 * (2 * (m - 1) + 3) = 2 * ((2 * l + 1) * q) := by
    calc
      2 * (2 * (m - 1) + 3) = 4 * m + 2 := by omega
      _ = p * (2 * l + 1) + 2 * l + 1 := by omega
      _ = (2 * l + 1) * (p + 1) := by ring
      _ = 2 * ((2 * l + 1) * q) := by rw [hp_even]; ring
  rw [hdiv4]
  omega

/-- For any prime `p` with `p % 20 = 13 ∨ p % 20 = 17` and `1 ≤ l`, the Fibonacci quaternion at
`(p * (2 * l + 1) + 2 * l - 1) / 4 - 1` is a zero divisor in `ℍ[ZMod p]`. -/
theorem fibQuat_not_mem_nonZeroDivisors_of_mod_twenty {p : ℕ} [Fact p.Prime]
    (hp20 : p % 20 = 13 ∨ p % 20 = 17) {l : ℕ} (hl : 1 ≤ l) :
    fibQuat (ZMod p) ((p * (2 * l + 1) + 2 * l - 1) / 4 - 1) ∉ nonZeroDivisors ℍ[ZMod p] := by
  have hp3 : p ≠ 3 := by omega
  rw [fibQuat_not_mem_nonZeroDivisors_iff_dvd hp3, two_mul_add_three_mod_twenty_eq hp20 hl]
  exact dvd_trans (dvd_fib_add_one_div_two_of_mod_twenty hp20)
    (fib_dvd_of_dvd (dvd_mul_left ((p + 1) / 2) (2 * l + 1)))

/-- Rational-equation variant: for any prime `p` with `p % 20 = 13 ∨ p % 20 = 17` and `1 ≤ l`, if
`(n : ℚ) = ((p : ℚ) * (2 * (l : ℚ) + 1) + 2 * (l : ℚ) - 1) / 4 - 1`, then `fibQuat (ZMod p) n`
is a zero divisor in `ℍ[ZMod p]`. -/
theorem fibQuat_not_mem_nonZeroDivisors_of_mod_twenty_rat {p : ℕ} [Fact p.Prime]
    (hp20 : p % 20 = 13 ∨ p % 20 = 17) {l n : ℕ} (hl : 1 ≤ l)
    (hn : (n : ℚ) = ((p : ℚ) * (2 * (l : ℚ) + 1) + 2 * (l : ℚ) - 1) / 4 - 1) :
    fibQuat (ZMod p) n ∉ nonZeroDivisors ℍ[ZMod p] := by
  obtain ⟨m, hm⟩ := four_dvd_mod_twenty_expr hp20 l
  have hdiv4 : (p * (2 * l + 1) + 2 * l - 1) / 4 = m := by omega
  have hp13 : 13 ≤ p := by omega
  have hge1 : 1 ≤ p * (2 * l + 1) + 2 * l := by nlinarith
  have h41 : 41 ≤ p * (2 * l + 1) + 2 * l := by nlinarith
  have h4m_add : 4 * m + 1 = p * (2 * l + 1) + 2 * l := by omega
  have hm_ge : 1 ≤ m := by omega
  have hm_rat : ((m - 1 : ℕ) : ℚ) = (n : ℚ) := by
    have h4m : (4 * m : ℚ) = (p : ℚ) * (2 * (l : ℚ) + 1) + 2 * (l : ℚ) - 1 := by
      have hnat : 4 * m + 1 = p * (2 * l + 1) + 2 * l := by omega
      have hcast := congrArg (Nat.cast (R := ℚ)) hnat
      push_cast at hcast
      linarith
    rw [hn]
    push_cast [hm_ge]
    linarith
  have hn_eq : n = (p * (2 * l + 1) + 2 * l - 1) / 4 - 1 := by
    rw [hdiv4]
    exact (Nat.cast_injective hm_rat).symm
  rw [hn_eq]
  exact fibQuat_not_mem_nonZeroDivisors_of_mod_twenty hp20 hl

end ModTwenty

/-! ### 5. General primes `p > 5` -/

section PrimesGreaterThanFive

/-- For every prime `p > 5`, `fibQuat (ZMod p) n` is a zero divisor in `ℍ[ZMod p]` if and only
if `∃ l : ℕ, 2 * n + 3 = (2 * l + 1) * fibEntryPoint p`. -/
theorem fibQuat_not_mem_nonZeroDivisors_iff_exists_odd_mul {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (n : ℕ) :
    fibQuat (ZMod p) n ∉ nonZeroDivisors ℍ[ZMod p] ↔
      ∃ l : ℕ, 2 * n + 3 = (2 * l + 1) * fibEntryPoint p := by
  have hp : p.Prime := Fact.out
  have hp3 : p ≠ 3 := by omega
  rw [fibQuat_not_mem_nonZeroDivisors_iff_dvd hp3, prime_dvd_fib_iff hp]
  constructor
  · rintro ⟨m, hm⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨l, rfl⟩
    · have hmul : fibEntryPoint p * (k + k) = 2 * (k * fibEntryPoint p) := by ring
      omega
    · exact ⟨l, by rw [hm, mul_comm]⟩
  · rintro ⟨l, hl⟩
    exact ⟨2 * l + 1, by rw [hl, mul_comm]⟩

/-- Rational-equality characterization for every prime `p > 5`: `fibQuat (ZMod p) n` is a zero
divisor in `ℍ[ZMod p]` if and only if
`∃ l : ℕ, (n : ℚ) = ((2 * (l : ℚ) + 1) * (fibEntryPoint p : ℚ) - 1) / 2 - 1`. -/
theorem fibQuat_not_mem_nonZeroDivisors_iff_rat {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) (n : ℕ) :
    fibQuat (ZMod p) n ∉ nonZeroDivisors ℍ[ZMod p] ↔
      ∃ l : ℕ, (n : ℚ) = ((2 * (l : ℚ) + 1) * (fibEntryPoint p : ℚ) - 1) / 2 - 1 := by
  rw [fibQuat_not_mem_nonZeroDivisors_iff_exists_odd_mul hp5 n]
  refine exists_congr fun l ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hq : ((2 * n + 3 : ℕ) : ℚ) = (((2 * l + 1) * fibEntryPoint p : ℕ) : ℚ) :=
      congrArg Nat.cast h
    push_cast at hq
    linarith
  · have hq : ((2 * n + 3 : ℕ) : ℚ) = (((2 * l + 1) * fibEntryPoint p : ℕ) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_injective hq

/-- For every odd prime `p` with `Odd (fibEntryPoint p)`, `4 ≤ pisanoPeriod p`. -/
theorem four_le_pisanoPeriod_of_odd_fibEntryPoint {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hodd : Odd (fibEntryPoint p)) :
    4 ≤ pisanoPeriod p := by
  have hp : p.Prime := Fact.out
  have hk := pisanoPeriod_of_odd_fibEntryPoint hp hp2 hodd
  have hz := fibEntryPoint_pos hp.one_lt.le
  omega

/-- For any prime `p > 5` with `Odd (fibEntryPoint p)`, there are `4` zero-divisor Fibonacci
quaternions in `ℍ[ZMod p]`. -/
theorem natCard_range_fibQuat_not_mem_nonZeroDivisors_of_odd_fibEntryPoint {p : ℕ} [Fact p.Prime]
    (hp5 : 5 < p) (hodd : Odd (fibEntryPoint p)) :
    Nat.card {q : Set.range (fibQuat (ZMod p)) // q.1 ∉ nonZeroDivisors ℍ[ZMod p]} = 4 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hk : pisanoPeriod p = 4 * fibEntryPoint p :=
    pisanoPeriod_of_odd_fibEntryPoint hp hp2 hodd
  have hz3 : 3 ≤ fibEntryPoint p := three_le_fibEntryPoint hp
  obtain ⟨m, hm⟩ := hodd
  have hz_odd : fibEntryPoint p = 2 * m + 1 := hm
  rw [natCard_range_fibQuat_not_mem_nonZeroDivisors p hp.two_le]
  let idx : Fin 4 → ℕ := fun l ↦ ((2 * l.1 + 1) * fibEntryPoint p - 3) / 2
  have hidx_eq : ∀ l : Fin 4, 2 * idx l + 3 = (2 * l.1 + 1) * fibEntryPoint p := by
    intro l
    dsimp [idx]
    have hge3 : 3 ≤ (2 * l.1 + 1) * fibEntryPoint p := by nlinarith
    have heven : ((2 * l.1 + 1) * fibEntryPoint p - 3) % 2 = 0 := by
      have hmul : (2 * l.1 + 1) * fibEntryPoint p =
          2 * (2 * l.1 * m + l.1 + m) + 1 := by
        rw [hz_odd]
        ring
      omega
    omega
  have hidx_lt : ∀ l : Fin 4, idx l < pisanoPeriod p := by
    intro l
    rw [hk]
    have hmul : (2 * l.1 + 1) * fibEntryPoint p ≤ 7 * fibEntryPoint p :=
      Nat.mul_le_mul_right _ (by omega)
    have h2lt : 2 * idx l + 3 < 8 * fibEntryPoint p := by
      rw [hidx_eq l]
      omega
    omega
  have hbij : Function.Bijective
      (fun l : Fin 4 ↦
        (⟨⟨idx l, hidx_lt l⟩,
          (fibQuat_not_mem_nonZeroDivisors_iff_exists_odd_mul hp5 (idx l)).mpr
            ⟨l.1, hidx_eq l⟩⟩ :
          {i : Fin (pisanoPeriod p) // fibQuat (ZMod p) i.1 ∉ nonZeroDivisors ℍ[ZMod p]})) := by
    constructor
    · intro l₁ l₂ h
      have hv : idx l₁ = idx l₂ := by
        simpa using congrArg (fun x ↦ x.1.1) h
      have hmul : (2 * l₁.1 + 1) * fibEntryPoint p = (2 * l₂.1 + 1) * fibEntryPoint p := by
        rw [← hidx_eq l₁, ← hidx_eq l₂, hv]
      have hl : 2 * l₁.1 + 1 = 2 * l₂.1 + 1 :=
        mul_right_cancel₀ (by omega : fibEntryPoint p ≠ 0) hmul
      exact Fin.ext (by omega)
    · rintro ⟨i, hi⟩
      obtain ⟨l, hl⟩ := (fibQuat_not_mem_nonZeroDivisors_iff_exists_odd_mul hp5 i.1).mp hi
      have hbound : (2 * l + 1) * fibEntryPoint p < 9 * fibEntryPoint p := by
        have hi_lt : i.1 < 4 * fibEntryPoint p := hk ▸ i.isLt
        omega
      have hl_lt : 2 * l + 1 < 9 := Nat.lt_of_mul_lt_mul_right hbound
      have hi_eq : idx ⟨l, by omega⟩ = i.1 := by
        have h2 : 2 * idx ⟨l, by omega⟩ + 3 = 2 * i.1 + 3 := by
          rw [hidx_eq ⟨l, by omega⟩, ← hl]
        omega
      exact ⟨⟨l, by omega⟩, Subtype.ext (Fin.ext hi_eq)⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

/-- For any prime `p > 5` with `Odd (fibEntryPoint p)`, there are `pisanoPeriod p - 4` invertible
Fibonacci quaternions in `ℍ[ZMod p]`. -/
theorem natCard_range_fibQuat_isUnit_of_odd_fibEntryPoint {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hodd : Odd (fibEntryPoint p)) :
    Nat.card {q : Set.range (fibQuat (ZMod p)) // IsUnit q.1} = pisanoPeriod p - 4 := by
  have hsum := natCard_range_fibQuat_not_mem_nonZeroDivisors_add_isUnit (p := p)
  rw [natCard_range_fibQuat_not_mem_nonZeroDivisors_of_odd_fibEntryPoint hp5 hodd] at hsum
  omega

/-- For any prime `p > 5` with `Even (fibEntryPoint p)`, there are `0` zero-divisor Fibonacci
quaternions in `ℍ[ZMod p]`. -/
theorem natCard_range_fibQuat_not_mem_nonZeroDivisors_of_even_fibEntryPoint {p : ℕ} [Fact p.Prime]
    (hp5 : 5 < p) (heven : Even (fibEntryPoint p)) :
    Nat.card {q : Set.range (fibQuat (ZMod p)) // q.1 ∉ nonZeroDivisors ℍ[ZMod p]} = 0 := by
  obtain ⟨k, hk⟩ := heven
  have hemp :
      IsEmpty {q : Set.range (fibQuat (ZMod p)) // q.1 ∉ nonZeroDivisors ℍ[ZMod p]} := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := q.2
    have hqn : fibQuat (ZMod p) n ∉ nonZeroDivisors ℍ[ZMod p] := by
      simpa [hn] using hq
    obtain ⟨l, hl⟩ := (fibQuat_not_mem_nonZeroDivisors_iff_exists_odd_mul hp5 n).mp hqn
    have hmul : (2 * l + 1) * fibEntryPoint p = 2 * ((2 * l + 1) * k) := by
      rw [hk]
      ring
    omega
  exact @Nat.card_of_isEmpty _ hemp

/-- For any prime `p > 5` with `Even (fibEntryPoint p)`, there are `pisanoPeriod p` invertible
Fibonacci quaternions in `ℍ[ZMod p]`. -/
theorem natCard_range_fibQuat_isUnit_of_even_fibEntryPoint {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (heven : Even (fibEntryPoint p)) :
    Nat.card {q : Set.range (fibQuat (ZMod p)) // IsUnit q.1} = pisanoPeriod p := by
  have hsum := natCard_range_fibQuat_not_mem_nonZeroDivisors_add_isUnit (p := p)
  rw [natCard_range_fibQuat_not_mem_nonZeroDivisors_of_even_fibEntryPoint hp5 heven] at hsum
  omega

/-- Combined zero-divisor count for any prime `p > 5`: `4` when `Odd (fibEntryPoint p)` and `0`
when `Even (fibEntryPoint p)`. -/
theorem natCard_range_fibQuat_not_mem_nonZeroDivisors_gt_five {p : ℕ} [Fact p.Prime]
    (hp5 : 5 < p) :
    Nat.card {q : Set.range (fibQuat (ZMod p)) // q.1 ∉ nonZeroDivisors ℍ[ZMod p]} =
      if Odd (fibEntryPoint p) then 4 else 0 := by
  split_ifs with hodd
  · exact natCard_range_fibQuat_not_mem_nonZeroDivisors_of_odd_fibEntryPoint hp5 hodd
  · exact natCard_range_fibQuat_not_mem_nonZeroDivisors_of_even_fibEntryPoint hp5
      (Nat.not_odd_iff_even.mp hodd)

/-- Combined invertible Fibonacci quaternion count for any prime `p > 5`: `pisanoPeriod p - 4` when
`Odd (fibEntryPoint p)` and `pisanoPeriod p` when `Even (fibEntryPoint p)`. -/
theorem natCard_range_fibQuat_isUnit_gt_five {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) :
    Nat.card {q : Set.range (fibQuat (ZMod p)) // IsUnit q.1} =
      if Odd (fibEntryPoint p) then pisanoPeriod p - 4 else pisanoPeriod p := by
  split_ifs with hodd
  · exact natCard_range_fibQuat_isUnit_of_odd_fibEntryPoint hp5 hodd
  · exact natCard_range_fibQuat_isUnit_of_even_fibEntryPoint hp5 (Nat.not_odd_iff_even.mp hodd)

end PrimesGreaterThanFive

/-! ### 6. Concrete prime witnesses (`p = 7` and `p = 13`) -/

section ConcreteWitnesses

/-- Entry point of `7` in the Fibonacci sequence: `fibEntryPoint 7 = 8`. -/
theorem fibEntryPoint_seven : fibEntryPoint 7 = 8 := by
  have hle : fibEntryPoint 7 ≤ 8 := fibEntryPoint_le_of_dvd (by decide) (by decide) (by decide)
  have hpos := fibEntryPoint_pos (p := 7) (by decide)
  have hdvd := dvd_fib_fibEntryPoint (p := 7) (by decide)
  interval_cases h : fibEntryPoint 7 <;> revert hdvd <;> decide

/-- Pisano period of `7`: `pisanoPeriod 7 = 16`. -/
theorem pisanoPeriod_seven : pisanoPeriod 7 = 16 := by
  have heven : fibEntryPoint 7 % 4 = 0 := by rw [fibEntryPoint_seven]
  rw [pisanoPeriod_of_fibEntryPoint_mod_four_eq_zero (by decide) (by decide) heven,
    fibEntryPoint_seven]

/-- Counterexample witness at `p = 7`: `ℍ[ZMod 7]` contains `0` zero-divisor Fibonacci
quaternions, rather than `4`. -/
theorem natCard_range_fibQuat_seven_not_mem_nonZeroDivisors :
    Nat.card {q : Set.range (fibQuat (ZMod 7)) // q.1 ∉ nonZeroDivisors ℍ[ZMod 7]} = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact natCard_range_fibQuat_not_mem_nonZeroDivisors_of_even_fibEntryPoint (by decide)
    (by rw [fibEntryPoint_seven]; decide)

/-- Counterexample witness at `p = 7`: `ℍ[ZMod 7]` contains `16` invertible Fibonacci quaternions,
rather than `pisanoPeriod 7 - 4 = 12`. -/
theorem natCard_range_fibQuat_seven_isUnit :
    Nat.card {q : Set.range (fibQuat (ZMod 7)) // IsUnit q.1} = 16 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [natCard_range_fibQuat_isUnit_of_even_fibEntryPoint (by decide)
    (by rw [fibEntryPoint_seven]; decide), pisanoPeriod_seven]

/-- Entry point of `13` in the Fibonacci sequence: `fibEntryPoint 13 = 7`. -/
theorem fibEntryPoint_thirteen : fibEntryPoint 13 = 7 := by
  have hle : fibEntryPoint 13 ≤ 7 := fibEntryPoint_le_of_dvd (by decide) (by decide) (by decide)
  have hpos := fibEntryPoint_pos (p := 13) (by decide)
  have hdvd := dvd_fib_fibEntryPoint (p := 13) (by decide)
  interval_cases h : fibEntryPoint 13 <;> revert hdvd <;> decide

/-- Pisano period of `13`: `pisanoPeriod 13 = 28`. -/
theorem pisanoPeriod_thirteen : pisanoPeriod 13 = 28 := by
  have hodd : Odd (fibEntryPoint 13) := by rw [fibEntryPoint_thirteen]; decide
  rw [pisanoPeriod_of_odd_fibEntryPoint (by decide) (by decide) hodd, fibEntryPoint_thirteen]

/-- Witness at `p = 13`: `ℍ[ZMod 13]` contains `4` zero-divisor Fibonacci quaternions. -/
theorem natCard_range_fibQuat_thirteen_not_mem_nonZeroDivisors :
    Nat.card {q : Set.range (fibQuat (ZMod 13)) // q.1 ∉ nonZeroDivisors ℍ[ZMod 13]} = 4 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact natCard_range_fibQuat_not_mem_nonZeroDivisors_of_odd_fibEntryPoint (by decide)
    (by rw [fibEntryPoint_thirteen]; decide)

/-- Witness at `p = 13`: `ℍ[ZMod 13]` contains `24` invertible Fibonacci quaternions. -/
theorem natCard_range_fibQuat_thirteen_isUnit :
    Nat.card {q : Set.range (fibQuat (ZMod 13)) // IsUnit q.1} = 24 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [natCard_range_fibQuat_isUnit_of_odd_fibEntryPoint (by decide)
    (by rw [fibEntryPoint_thirteen]; decide), pisanoPeriod_thirteen]

end ConcreteWitnesses

end Papers.arxiv_1510_00318
