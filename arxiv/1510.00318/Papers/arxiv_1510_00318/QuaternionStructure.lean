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

import Mathlib.Analysis.Quaternion
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Structure of Quaternion Algebras over Finite Fields and Fibonacci Norms (`arXiv:1510.00318`)

Structural results for Hamilton quaternion algebras over `ℝ` and finite prime fields `ZMod p`,
counting formulas for units and zero divisors, and the norm and periodicity of Fibonacci
quaternions, following Diana Savin, *About special elements in quaternion algebras over finite
fields* (`arXiv:1510.00318`, `main.tex`):

- **Division vs. non-division dichotomy**: `ℍ[ℝ]` is a division algebra (`isDivision_hamilton_real`,
  `normSq_hamilton_real_eq_zero_iff`), whereas `ℍ[ZMod p]` fails to be a division algebra for every
  prime `p` (`exists_ne_zero_not_isUnit_hamilton_zmod`, `not_isDivision_hamilton_zmod`,
  `exists_ne_zero_not_mem_nonZeroDivisors_hamilton_zmod`).
- **Matrix splitting vs. commutativity at `p = 2`**: for every odd prime `p`, `ℍ[ZMod p]` is
  `ZMod p`-algebra isomorphic to `Matrix (Fin 2) (Fin 2) (ZMod p)`
  (`nonempty_algEquiv_matrix_zmod`), whereas `ℍ[ZMod 2]` is commutative (`hamilton_zmod_two_comm`)
  and admits no ring isomorphism to `Matrix (Fin 2) (Fin 2) (ZMod 2)`
  (`isEmpty_ringEquiv_matrix_zmod_two`).
- **Unit and zero-divisor counts (`Theorem 1.2` and `p = 2`)**: for odd primes `p`,
  `Nat.card ℍ[ZMod p]ˣ = (p ^ 2 - 1) * (p * (p - 1))` (`natCard_units_hamilton_zmod`) and
  `Nat.card {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} = p ^ 3 + p ^ 2 - p`
  (`natCard_not_mem_nonZeroDivisors_hamilton_zmod`,
  `natCard_not_mem_nonZeroDivisors_hamilton_zmod_add`), while at `p = 2` there are `8` zero
  divisors and `8` units (`natCard_not_mem_nonZeroDivisors_hamilton_zmod_two`,
  `natCard_units_hamilton_zmod_two`).
- **Fibonacci quaternion norm and periodicity (`Proposition 1.6`)**:
  `normSq (fibQuat R n) = (3 * Nat.fib (2 * n + 3) : R)` (`normSq_fibQuat`), nonvanishing modulo
  any prime (`fibQuat_ne_zero`), characterization of zero divisors and non-units via `normSq`
  (`fibQuat_not_mem_nonZeroDivisors_iff`, `fibQuat_not_isUnit_iff`,
  `fibQuat_not_mem_nonZeroDivisors_iff_dvd`), periodicity modulo `pisanoPeriod p`
  (`fibQuat_zmod_eq_iff_modEq`, `fibQuat_zmod_mod_pisanoPeriod`), and the explicit bijection
  `fibQuatRangeEquiv` showing `Nat.card (Set.range (fibQuat (ZMod p))) = pisanoPeriod p`.

## Main declarations

- `Papers.arxiv_1510_00318.isDivision_hamilton_real`,
  `Papers.arxiv_1510_00318.normSq_hamilton_real_eq_zero_iff`
- `Papers.arxiv_1510_00318.exists_ne_zero_not_mem_nonZeroDivisors_hamilton_zmod`,
  `Papers.arxiv_1510_00318.exists_ne_zero_not_isUnit_hamilton_zmod`,
  `Papers.arxiv_1510_00318.not_isDivision_hamilton_zmod`
- `Papers.arxiv_1510_00318.nonempty_algEquiv_matrix_zmod`,
  `Papers.arxiv_1510_00318.hamilton_zmod_two_comm`,
  `Papers.arxiv_1510_00318.isEmpty_ringEquiv_matrix_zmod_two`
- `Papers.arxiv_1510_00318.natCard_units_hamilton_zmod`,
  `Papers.arxiv_1510_00318.natCard_not_mem_nonZeroDivisors_hamilton_zmod_add`,
  `Papers.arxiv_1510_00318.natCard_not_mem_nonZeroDivisors_hamilton_zmod`,
  `Papers.arxiv_1510_00318.natCard_not_mem_nonZeroDivisors_hamilton_zmod_two`,
  `Papers.arxiv_1510_00318.natCard_units_hamilton_zmod_two`
- `Papers.arxiv_1510_00318.normSq_fibQuat`, `Papers.arxiv_1510_00318.fibQuat_ne_zero`,
  `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_iff`,
  `Papers.arxiv_1510_00318.fibQuat_not_isUnit_iff`,
  `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_iff_dvd`
- `Papers.arxiv_1510_00318.fibQuat_zmod_eq_iff_modEq`,
  `Papers.arxiv_1510_00318.fibQuat_zmod_mod_pisanoPeriod`,
  `Papers.arxiv_1510_00318.fibQuatRangeEquiv`, `Papers.arxiv_1510_00318.natCard_range_fibQuat`,
  `Papers.arxiv_1510_00318.fibQuatRangeSubtypeEquiv`,
  `Papers.arxiv_1510_00318.fibQuatRangeNotMemNonZeroDivisorsEquiv`,
  `Papers.arxiv_1510_00318.fibQuatRangeIsUnitEquiv`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_isUnit`,
  `Papers.arxiv_1510_00318.natCard_range_fibQuat_not_mem_nonZeroDivisors_add_isUnit`

## Source correspondence

- Section 1 (lines 94–100): `Papers.arxiv_1510_00318.isDivision_hamilton_real`,
  `Papers.arxiv_1510_00318.normSq_hamilton_real_eq_zero_iff`,
  `Papers.arxiv_1510_00318.exists_ne_zero_not_isUnit_hamilton_zmod`,
  `Papers.arxiv_1510_00318.not_isDivision_hamilton_zmod`,
  `Papers.arxiv_1510_00318.exists_ne_zero_not_mem_nonZeroDivisors_hamilton_zmod`,
  `Papers.arxiv_1510_00318.nonempty_algEquiv_matrix_zmod`.
- Section 1, Proposition 1.6 (lines 158–160): `Papers.arxiv_1510_00318.normSq_fibQuat`.
- Section 1, Theorem 1.2 (lines 162–167): `Papers.arxiv_1510_00318.natCard_units_hamilton_zmod`,
  `Papers.arxiv_1510_00318.natCard_not_mem_nonZeroDivisors_hamilton_zmod`,
  `Papers.arxiv_1510_00318.natCard_not_mem_nonZeroDivisors_hamilton_zmod_add`.
- Section 2 introduction (lines 214–217): `Papers.arxiv_1510_00318.nonempty_algEquiv_matrix_zmod`,
  `Papers.arxiv_1510_00318.hamilton_zmod_two_comm`,
  `Papers.arxiv_1510_00318.isEmpty_ringEquiv_matrix_zmod_two`,
  `Papers.arxiv_1510_00318.fibQuat_not_mem_nonZeroDivisors_iff`,
  `Papers.arxiv_1510_00318.fibQuat_not_isUnit_iff`.

## Formalization notes

- In `arXiv:1510.00318` (Section 2 introduction, lines 214–215), the paper states that
  `ℍ[ZMod p]` is isomorphic to `M_2(ZMod p)` for every prime `p`. That matrix isomorphism holds
  for all odd primes `p ≠ 2` (`Papers.arxiv_1510_00318.nonempty_algEquiv_matrix_zmod`), whereas
  at `p = 2` the ring `ℍ[ZMod 2]` is commutative
  (`Papers.arxiv_1510_00318.hamilton_zmod_two_comm`) and cannot be isomorphic to `M_2(ZMod 2)`
  (`Papers.arxiv_1510_00318.isEmpty_ringEquiv_matrix_zmod_two`).
- Relatedly, Theorem 1.2 (`p^3 + p^2 - p` zero divisors) applies to odd primes `p ≠ 2`, while at
  `p = 2` (Proposition 2.1(ii), line 222) `ℍ[ZMod 2]` has `8` zero divisors and `8` units
  (`Papers.arxiv_1510_00318.natCard_not_mem_nonZeroDivisors_hamilton_zmod_two`,
  `Papers.arxiv_1510_00318.natCard_units_hamilton_zmod_two`) rather than `2^3 + 2^2 - 2 = 10`.
- Even without the matrix isomorphism at `p = 2`, the equivalence between zero divisors, non-units,
  and norm-zero elements in `ℍ[ZMod p]` (Section 2 introduction, lines 216–217) holds for every
  prime `p`, including `p = 2`.
-/

public section

open scoped Quaternion
open Quaternion

namespace Papers.arxiv_1510_00318

/-! ### 1. Division vs. split characterization over `ℝ` and `ZMod p` -/

section DivisionAndSplit

/-- Over `ℝ`, the reduced norm `normSq x` vanishes if and only if `x = 0`. -/
theorem normSq_hamilton_real_eq_zero_iff : ∀ x : ℍ[ℝ], normSq x = 0 ↔ x = 0 :=
  fun _ ↦ Quaternion.normSq_eq_zero

/-- The real Hamilton quaternions `ℍ[ℝ]` form a division algebra: every nonzero element is a
unit. -/
theorem isDivision_hamilton_real : ∀ x : ℍ[ℝ], x ≠ 0 → IsUnit x :=
  fun _ hx ↦ isUnit_iff_ne_zero.mpr hx

/-- Over `ZMod p` for any prime `p` (including `p = 2`), `ℍ[ZMod p]` contains a nonzero zero
divisor (`x ∉ nonZeroDivisors ℍ[ZMod p]`). -/
theorem exists_ne_zero_not_mem_nonZeroDivisors_hamilton_zmod (p : ℕ) [Fact p.Prime] :
    ∃ x : ℍ[ZMod p], x ≠ 0 ∧ x ∉ nonZeroDivisors ℍ[ZMod p] := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  refine ⟨⟨a, b, 1, 0⟩, ?_, ?_⟩
  · intro h
    have hj : (1 : ZMod p) = 0 := by simpa using congrArg QuaternionAlgebra.imJ h
    exact one_ne_zero hj
  · rw [not_mem_nonZeroDivisors_iff_normSq_eq_zero, normSq_def']
    have hsum : a ^ 2 + b ^ 2 + (1 : ZMod p) ^ 2 + (0 : ZMod p) ^ 2 = 0 := by
      rw [hab]
      ring
    exact hsum

/-- Over `ZMod p` for any prime `p` (including `p = 2`), `ℍ[ZMod p]` contains a nonzero
non-unit. -/
theorem exists_ne_zero_not_isUnit_hamilton_zmod (p : ℕ) [Fact p.Prime] :
    ∃ x : ℍ[ZMod p], x ≠ 0 ∧ ¬ IsUnit x := by
  obtain ⟨x, hx0, hxn⟩ := exists_ne_zero_not_mem_nonZeroDivisors_hamilton_zmod p
  exact ⟨x, hx0, not_mem_nonZeroDivisors_iff_not_isUnit.mp hxn⟩

/-- Over `ZMod p` for any prime `p` (including `p = 2`), `ℍ[ZMod p]` is not a division
algebra. -/
theorem not_isDivision_hamilton_zmod (p : ℕ) [Fact p.Prime] :
    ¬ ∀ x : ℍ[ZMod p], x ≠ 0 → IsUnit x := by
  intro h
  obtain ⟨x, hx0, hxu⟩ := exists_ne_zero_not_isUnit_hamilton_zmod p
  exact hxu (h x hx0)

/-- For every odd prime `p`, `ℍ[ZMod p]` splits as a `ZMod p`-algebra: it is isomorphic to the
`2 × 2` matrix algebra `Matrix (Fin 2) (Fin 2) (ZMod p)`. -/
theorem nonempty_algEquiv_matrix_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Nonempty (ℍ[ZMod p] ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2'
    · exact (Fact.out : p.Prime).ne_one h1
    · exact hp h2'
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero h2
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  have hsplit :
      Nonempty (ℍ[ZMod p,((-1 : (ZMod p)ˣ) : ZMod p),((-1 : (ZMod p)ˣ) : ZMod p)] ≃ₐ[ZMod p]
        Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    (TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
      (-1 : (ZMod p)ˣ) (-1 : (ZMod p)ˣ)).mpr
      ⟨a, b, by simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, sub_neg_eq_add, hab]⟩
  simpa using hsplit

/-- Over `ZMod 2`, multiplication in `ℍ[ZMod 2]` is commutative. -/
theorem hamilton_zmod_two_comm : ∀ x y : ℍ[ZMod 2], x * y = y * x := by
  intro x y
  have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
  ext <;> simp [hsub] <;> ring

/-- There is no ring isomorphism between `ℍ[ZMod 2]` and `Matrix (Fin 2) (Fin 2) (ZMod 2)`, since
`ℍ[ZMod 2]` is commutative while `Matrix (Fin 2) (Fin 2) (ZMod 2)` is not. -/
theorem isEmpty_ringEquiv_matrix_zmod_two :
    IsEmpty (ℍ[ZMod 2] ≃+* Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  refine ⟨fun e ↦ ?_⟩
  let a : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let b : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
  have hcomm : a * b = b * a := by
    calc
      a * b = e (e.symm a) * e (e.symm b) := by simp
      _ = e (e.symm a * e.symm b) := (e.map_mul _ _).symm
      _ = e (e.symm b * e.symm a) := by rw [hamilton_zmod_two_comm]
      _ = b * a := by simp
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ m 0 0) hcomm
  simp [a, b] at h00

end DivisionAndSplit

/-! ### 2. Unit and zero-divisor cardinalities in `ℍ[ZMod p]` (`Theorem 1.2` and `p = 2`) -/

section Cardinalities

private lemma natCard_hamilton_zmod (n : ℕ) : Nat.card ℍ[ZMod n] = n ^ 4 := by
  rw [Nat.card_congr (Quaternion.equivTuple (ZMod n)), Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private lemma natCard_units_add_not_mem_nonZeroDivisors_hamilton_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card ℍ[ZMod p]ˣ + Nat.card {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} = p ^ 4 := by
  classical
  have hfin : Finite ℍ[ZMod p] := Finite.of_equiv _ (Quaternion.equivTuple (ZMod p)).symm
  have hunits : ℍ[ZMod p]ˣ ≃ {x : ℍ[ZMod p] // x ∈ nonZeroDivisors ℍ[ZMod p]} :=
    { toFun := fun u ↦
        ⟨(u : ℍ[ZMod p]),
          not_not.mp (not_mem_nonZeroDivisors_iff_not_isUnit.not.mpr (not_not.mpr u.isUnit))⟩
      invFun := fun x ↦
        (not_not.mp (not_mem_nonZeroDivisors_iff_not_isUnit.not.mp (not_not.mpr x.2))).unit
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hsum :
      Nat.card {x : ℍ[ZMod p] // x ∈ nonZeroDivisors ℍ[ZMod p]} +
          Nat.card {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} =
        Nat.card ℍ[ZMod p] := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (· ∈ nonZeroDivisors ℍ[ZMod p]))]
  rw [Nat.card_congr hunits, hsum, natCard_hamilton_zmod]

/-- For every odd prime `p`, the unit group `ℍ[ZMod p]ˣ` has order `(p ^ 2 - 1) * (p * (p - 1))`. -/
theorem natCard_units_hamilton_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card ℍ[ZMod p]ˣ = (p ^ 2 - 1) * (p * (p - 1)) := by
  obtain ⟨e⟩ := nonempty_algEquiv_matrix_zmod hp
  have he : ℍ[ZMod p]ˣ ≃ GL (Fin 2) (ZMod p) := (Units.mapEquiv e.toMulEquiv).toEquiv
  rw [Nat.card_congr he, TauCeti.natCard_GL_fin_two_eq_sq_sub_one_mul (ZMod p), Nat.card_zmod]

/-- Additive zero-divisor cardinality formula in `ℍ[ZMod p]`: for every odd prime `p`,
`Nat.card {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} + p = p ^ 3 + p ^ 2`. -/
theorem natCard_not_mem_nonZeroDivisors_hamilton_zmod_add {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} + p = p ^ 3 + p ^ 2 := by
  have hsum := natCard_units_add_not_mem_nonZeroDivisors_hamilton_zmod p
  rw [natCard_units_hamilton_zmod hp] at hsum
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hpsq : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp1
  zify [hp1, hpsq] at hsum ⊢
  linear_combination hsum

/-- For every odd prime `p`, the number of zero divisors in `ℍ[ZMod p]` is
`p ^ 3 + p ^ 2 - p`. -/
theorem natCard_not_mem_nonZeroDivisors_hamilton_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} = p ^ 3 + p ^ 2 - p :=
  Nat.eq_sub_of_add_eq (natCard_not_mem_nonZeroDivisors_hamilton_zmod_add hp)

/-- At `p = 2`, there are exactly `8` zero divisors in `ℍ[ZMod 2]`. -/
theorem natCard_not_mem_nonZeroDivisors_hamilton_zmod_two :
    Nat.card {x : ℍ[ZMod 2] // x ∉ nonZeroDivisors ℍ[ZMod 2]} = 8 := by
  have heq :
      {x : ℍ[ZMod 2] // x ∉ nonZeroDivisors ℍ[ZMod 2]} ≃
        {v : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 //
          v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 = 0} :=
    Equiv.subtypeEquiv (Quaternion.equivProd (ZMod 2)) fun x ↦ by
      rw [not_mem_nonZeroDivisors_iff_normSq_eq_zero, normSq_def']
      rfl
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  decide

/-- At `p = 2`, there are exactly `8` units in `ℍ[ZMod 2]`. -/
theorem natCard_units_hamilton_zmod_two : Nat.card ℍ[ZMod 2]ˣ = 8 := by
  have hsum := natCard_units_add_not_mem_nonZeroDivisors_hamilton_zmod 2
  rw [natCard_not_mem_nonZeroDivisors_hamilton_zmod_two] at hsum
  omega

end Cardinalities

/-! ### 3. Proposition 1.6 and Fibonacci quaternion periodicity -/

section FibQuaternions

/-- Over any commutative ring `R`, the reduced norm `normSq` of the `n`-th Fibonacci quaternion
`fibQuat R n` equals `(3 * Nat.fib (2 * n + 3) : R)`. -/
theorem normSq_fibQuat (R : Type*) [CommRing R] (n : ℕ) :
    (fibQuat R n).normSq = (3 * Nat.fib (2 * n + 3) : R) := by
  rw [normSq_def', re_fibQuat, imI_fibQuat, imJ_fibQuat, imK_fibQuat]
  have hnat :
      Nat.fib n ^ 2 + Nat.fib (n + 1) ^ 2 +
          (Nat.fib (n + 2) ^ 2 + Nat.fib (n + 3) ^ 2) =
        3 * Nat.fib (2 * n + 3) := by
    rw [fib_sq_add_fib_succ_sq n, fib_sq_add_fib_succ_sq (n + 2)]
    have hidx1 : 2 * (n + 2) + 1 = (2 * n + 1) + 4 := by omega
    have hidx2 : 2 * n + 3 = (2 * n + 1) + 2 := by omega
    rw [hidx1, hidx2]
    exact fib_add_fib_add_four (2 * n + 1)
  have hcast := congrArg (Nat.cast (R := R)) hnat
  push_cast at hcast
  linear_combination hcast

/-- For every prime `p` and `n : ℕ`, the Fibonacci quaternion `fibQuat (ZMod p) n` is nonzero. -/
theorem fibQuat_ne_zero {p : ℕ} [Fact p.Prime] (n : ℕ) : fibQuat (ZMod p) n ≠ 0 := by
  intro h
  have h0 : (Nat.fib n : ZMod p) = 0 := by
    simpa [re_fibQuat] using congrArg QuaternionAlgebra.re h
  have h1 : (Nat.fib (n + 1) : ZMod p) = 0 := by
    simpa [imI_fibQuat] using congrArg QuaternionAlgebra.imI h
  have hd0 : p ∣ Nat.fib n := (ZMod.natCast_eq_zero_iff _ p).mp h0
  have hd1 : p ∣ Nat.fib (n + 1) := (ZMod.natCast_eq_zero_iff _ p).mp h1
  have hd : p ∣ 1 := by
    simpa only [Nat.fib_coprime_fib_succ n] using Nat.dvd_gcd hd0 hd1
  exact (Fact.out : p.Prime).not_dvd_one hd

/-- A Fibonacci quaternion `fibQuat (ZMod p) n` is a zero divisor in `ℍ[ZMod p]` if and only if
`3 * Nat.fib (2 * n + 3) ≡ 0 [MOD p]`. -/
theorem fibQuat_not_mem_nonZeroDivisors_iff {p : ℕ} [Fact p.Prime] (n : ℕ) :
    fibQuat (ZMod p) n ∉ nonZeroDivisors ℍ[ZMod p] ↔ (3 * Nat.fib (2 * n + 3) : ZMod p) = 0 := by
  rw [not_mem_nonZeroDivisors_iff_normSq_eq_zero, normSq_fibQuat]

/-- A Fibonacci quaternion `fibQuat (ZMod p) n` fails to be a unit in `ℍ[ZMod p]` if and only if
`3 * Nat.fib (2 * n + 3) ≡ 0 [MOD p]`. -/
theorem fibQuat_not_isUnit_iff {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ¬ IsUnit (fibQuat (ZMod p) n) ↔ (3 * Nat.fib (2 * n + 3) : ZMod p) = 0 := by
  rw [← not_mem_nonZeroDivisors_iff_not_isUnit, fibQuat_not_mem_nonZeroDivisors_iff]

/-- For a prime `p ≠ 3`, `fibQuat (ZMod p) n` is a zero divisor in `ℍ[ZMod p]` if and only if
`p ∣ Nat.fib (2 * n + 3)`. -/
theorem fibQuat_not_mem_nonZeroDivisors_iff_dvd {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) (n : ℕ) :
    fibQuat (ZMod p) n ∉ nonZeroDivisors ℍ[ZMod p] ↔ p ∣ Nat.fib (2 * n + 3) := by
  rw [fibQuat_not_mem_nonZeroDivisors_iff]
  have hcast : (3 * Nat.fib (2 * n + 3) : ZMod p) = ((3 * Nat.fib (2 * n + 3) : ℕ) : ZMod p) := by
    push_cast
    rfl
  rw [hcast, ZMod.natCast_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ dvd_mul_of_dvd_right h 3⟩
  rcases (Fact.out : p.Prime).dvd_mul.mp h with hp_dvd_3 | hp_dvd_fib
  · exfalso
    rcases (Nat.dvd_prime Nat.prime_three).mp hp_dvd_3 with h1 | h3
    · exact (Fact.out : p.Prime).ne_one h1
    · exact hp3 h3
  · exact hp_dvd_fib

/-- For `2 ≤ p`, two Fibonacci quaternions `fibQuat (ZMod p) a` and `fibQuat (ZMod p) b` agree if
and only if `a ≡ b [MOD pisanoPeriod p]`. -/
theorem fibQuat_zmod_eq_iff_modEq {p : ℕ} (hp : 2 ≤ p) (a b : ℕ) :
    fibQuat (ZMod p) a = fibQuat (ZMod p) b ↔ a ≡ b [MOD pisanoPeriod p] := by
  rw [← fib_pair_zmod_eq_iff_modEq hp a b]
  constructor
  · intro h
    exact ⟨by simpa [re_fibQuat] using congrArg QuaternionAlgebra.re h,
      by simpa [imI_fibQuat] using congrArg QuaternionAlgebra.imI h⟩
  · rintro ⟨h0, h1⟩
    have h2 : (Nat.fib (a + 2) : ZMod p) = (Nat.fib (b + 2) : ZMod p) := by
      have ha := congrArg (Nat.cast (R := ZMod p)) (Nat.fib_add_two (n := a))
      have hb := congrArg (Nat.cast (R := ZMod p)) (Nat.fib_add_two (n := b))
      push_cast at ha hb
      rw [ha, hb, h0, h1]
    have h3 : (Nat.fib (a + 3) : ZMod p) = (Nat.fib (b + 3) : ZMod p) := by
      have ha := congrArg (Nat.cast (R := ZMod p)) (Nat.fib_add_two (n := a + 1))
      have hb := congrArg (Nat.cast (R := ZMod p)) (Nat.fib_add_two (n := b + 1))
      push_cast at ha hb
      rw [ha, hb, h1, h2]
    ext <;> simp only [re_fibQuat, imI_fibQuat, imJ_fibQuat, imK_fibQuat]
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-- Reducing the index modulo `pisanoPeriod p` leaves `fibQuat (ZMod p) n` unchanged (`2 ≤ p`). -/
theorem fibQuat_zmod_mod_pisanoPeriod {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    fibQuat (ZMod p) (n % pisanoPeriod p) = fibQuat (ZMod p) n :=
  (fibQuat_zmod_eq_iff_modEq hp _ _).mpr (Nat.mod_modEq n (pisanoPeriod p))

/-- Explicit bijection between `Fin (pisanoPeriod p)` and `Set.range (fibQuat (ZMod p))` for
`2 ≤ p`. -/
@[expose] noncomputable def fibQuatRangeEquiv (p : ℕ) (hp : 2 ≤ p) :
    Fin (pisanoPeriod p) ≃ Set.range (fibQuat (ZMod p)) :=
  Equiv.ofBijective (fun i ↦ ⟨fibQuat (ZMod p) i.1, i.1, rfl⟩)
    ⟨fun i j hij ↦ Fin.ext <| by
      have heq : fibQuat (ZMod p) i.1 = fibQuat (ZMod p) j.1 := congrArg Subtype.val hij
      have hmod := (fibQuat_zmod_eq_iff_modEq hp i.1 j.1).mp heq
      rwa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod,
     fun ⟨_, n, rfl⟩ ↦
      ⟨⟨n % pisanoPeriod p, Nat.mod_lt n (pisanoPeriod_pos (by omega))⟩,
        Subtype.ext (fibQuat_zmod_mod_pisanoPeriod hp n)⟩⟩

/-- Forward evaluation of `fibQuatRangeEquiv`: the underlying quaternion at `i` is
`fibQuat (ZMod p) i.1`. -/
@[simp]
theorem fibQuatRangeEquiv_apply (p : ℕ) (hp : 2 ≤ p) (i : Fin (pisanoPeriod p)) :
    (fibQuatRangeEquiv p hp i : ℍ[ZMod p]) = fibQuat (ZMod p) i.1 :=
  rfl

/-- Inverse evaluation of `fibQuatRangeEquiv` on an indexed element `fibQuat (ZMod p) i.1`. -/
@[simp]
theorem fibQuatRangeEquiv_symm_apply (p : ℕ) (hp : 2 ≤ p) (i : Fin (pisanoPeriod p))
    (hi : fibQuat (ZMod p) i.1 ∈ Set.range (fibQuat (ZMod p))) :
    (fibQuatRangeEquiv p hp).symm ⟨fibQuat (ZMod p) i.1, hi⟩ = i := by
  apply (fibQuatRangeEquiv p hp).injective
  ext1
  simp

/-- Applying `fibQuat (ZMod p)` to the inverse image `(fibQuatRangeEquiv p hp).symm q` recovers
`q.1`. -/
theorem fibQuat_fibQuatRangeEquiv_symm (p : ℕ) (hp : 2 ≤ p)
    (q : Set.range (fibQuat (ZMod p))) :
    fibQuat (ZMod p) ((fibQuatRangeEquiv p hp).symm q).1 = q.1 := by
  simpa only [← fibQuatRangeEquiv_apply p hp] using
    congrArg Subtype.val ((fibQuatRangeEquiv p hp).apply_symm_apply q)

/-- For `2 ≤ p`, there are `pisanoPeriod p` distinct Fibonacci quaternions in `ℍ[ZMod p]`. -/
theorem natCard_range_fibQuat {p : ℕ} (hp : 2 ≤ p) :
    Nat.card (Set.range (fibQuat (ZMod p))) = pisanoPeriod p := by
  rw [← Nat.card_congr (fibQuatRangeEquiv p hp), Nat.card_fin]

/-- Bijection transporting any predicate `P : ℍ[ZMod p] → Prop` between `Fin (pisanoPeriod p)`
and `Set.range (fibQuat (ZMod p))`. -/
@[expose] noncomputable def fibQuatRangeSubtypeEquiv (p : ℕ) (hp : 2 ≤ p) (P : ℍ[ZMod p] → Prop) :
    {i : Fin (pisanoPeriod p) // P (fibQuat (ZMod p) i.1)} ≃
      {q : Set.range (fibQuat (ZMod p)) // P q.1} :=
  Equiv.subtypeEquiv (fibQuatRangeEquiv p hp) fun i ↦ by simp

@[simp]
theorem fibQuatRangeSubtypeEquiv_apply (p : ℕ) (hp : 2 ≤ p) (P : ℍ[ZMod p] → Prop)
    (i : {i : Fin (pisanoPeriod p) // P (fibQuat (ZMod p) i.1)}) :
    ((fibQuatRangeSubtypeEquiv p hp P i : Set.range (fibQuat (ZMod p))) : ℍ[ZMod p]) =
      fibQuat (ZMod p) i.1.1 :=
  rfl

/-- Cardinality of a subtype of `Set.range (fibQuat (ZMod p))` equals the cardinality of the
corresponding subtype of `Fin (pisanoPeriod p)`. -/
theorem natCard_range_fibQuat_subtype (p : ℕ) (hp : 2 ≤ p) (P : ℍ[ZMod p] → Prop) :
    Nat.card {q : Set.range (fibQuat (ZMod p)) // P q.1} =
      Nat.card {i : Fin (pisanoPeriod p) // P (fibQuat (ZMod p) i.1)} :=
  Nat.card_congr (fibQuatRangeSubtypeEquiv p hp P).symm

/-- Bijection between zero-divisor Fibonacci quaternion indices in `Fin (pisanoPeriod p)` and
zero-divisor Fibonacci quaternions in `Set.range (fibQuat (ZMod p))`. -/
@[expose] noncomputable def fibQuatRangeNotMemNonZeroDivisorsEquiv (p : ℕ) (hp : 2 ≤ p) :
    {i : Fin (pisanoPeriod p) // fibQuat (ZMod p) i.1 ∉ nonZeroDivisors ℍ[ZMod p]} ≃
      {q : Set.range (fibQuat (ZMod p)) // q.1 ∉ nonZeroDivisors ℍ[ZMod p]} :=
  fibQuatRangeSubtypeEquiv p hp (· ∉ nonZeroDivisors ℍ[ZMod p])

@[simp]
theorem fibQuatRangeNotMemNonZeroDivisorsEquiv_apply (p : ℕ) (hp : 2 ≤ p)
    (i : {i : Fin (pisanoPeriod p) // fibQuat (ZMod p) i.1 ∉ nonZeroDivisors ℍ[ZMod p]}) :
    ((fibQuatRangeNotMemNonZeroDivisorsEquiv p hp i :
        Set.range (fibQuat (ZMod p))) : ℍ[ZMod p]) =
      fibQuat (ZMod p) i.1.1 :=
  rfl

/-- Bijection between invertible Fibonacci quaternion indices in `Fin (pisanoPeriod p)` and
invertible Fibonacci quaternions in `Set.range (fibQuat (ZMod p))`. -/
@[expose] noncomputable def fibQuatRangeIsUnitEquiv (p : ℕ) (hp : 2 ≤ p) :
    {i : Fin (pisanoPeriod p) // IsUnit (fibQuat (ZMod p) i.1)} ≃
      {q : Set.range (fibQuat (ZMod p)) // IsUnit q.1} :=
  fibQuatRangeSubtypeEquiv p hp IsUnit

@[simp]
theorem fibQuatRangeIsUnitEquiv_apply (p : ℕ) (hp : 2 ≤ p)
    (i : {i : Fin (pisanoPeriod p) // IsUnit (fibQuat (ZMod p) i.1)}) :
    ((fibQuatRangeIsUnitEquiv p hp i : Set.range (fibQuat (ZMod p))) : ℍ[ZMod p]) =
      fibQuat (ZMod p) i.1.1 :=
  rfl

/-- Number of zero-divisor Fibonacci quaternions in `Set.range (fibQuat (ZMod p))` equals the
number of indices in `Fin (pisanoPeriod p)` whose Fibonacci quaternion is a zero divisor. -/
theorem natCard_range_fibQuat_not_mem_nonZeroDivisors (p : ℕ) (hp : 2 ≤ p) :
    Nat.card {q : Set.range (fibQuat (ZMod p)) // q.1 ∉ nonZeroDivisors ℍ[ZMod p]} =
      Nat.card {i : Fin (pisanoPeriod p) // fibQuat (ZMod p) i.1 ∉ nonZeroDivisors ℍ[ZMod p]} :=
  Nat.card_congr (fibQuatRangeNotMemNonZeroDivisorsEquiv p hp).symm

/-- Number of invertible Fibonacci quaternions in `Set.range (fibQuat (ZMod p))` equals the
number of indices in `Fin (pisanoPeriod p)` whose Fibonacci quaternion is a unit. -/
theorem natCard_range_fibQuat_isUnit (p : ℕ) (hp : 2 ≤ p) :
    Nat.card {q : Set.range (fibQuat (ZMod p)) // IsUnit q.1} =
      Nat.card {i : Fin (pisanoPeriod p) // IsUnit (fibQuat (ZMod p) i.1)} :=
  Nat.card_congr (fibQuatRangeIsUnitEquiv p hp).symm

/-- For every prime `p`, the counts of zero-divisor and invertible Fibonacci quaternions in
`ℍ[ZMod p]` sum to `pisanoPeriod p`. -/
theorem natCard_range_fibQuat_not_mem_nonZeroDivisors_add_isUnit {p : ℕ} [Fact p.Prime] :
    Nat.card {q : Set.range (fibQuat (ZMod p)) // q.1 ∉ nonZeroDivisors ℍ[ZMod p]} +
        Nat.card {q : Set.range (fibQuat (ZMod p)) // IsUnit q.1} =
      pisanoPeriod p := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfin : Finite (Set.range (fibQuat (ZMod p))) :=
    Finite.of_equiv _ (fibQuatRangeEquiv p hp2)
  have hcompl :
      {q : Set.range (fibQuat (ZMod p)) // q.1 ∉ nonZeroDivisors ℍ[ZMod p]} ≃
        {q : Set.range (fibQuat (ZMod p)) // ¬ IsUnit q.1} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ not_mem_nonZeroDivisors_iff_not_isUnit
  have hsum :
      Nat.card {q : Set.range (fibQuat (ZMod p)) // IsUnit q.1} +
          Nat.card {q : Set.range (fibQuat (ZMod p)) // ¬ IsUnit q.1} =
        Nat.card (Set.range (fibQuat (ZMod p))) := by
    rw [← Nat.card_sum,
      Nat.card_congr (Equiv.sumCompl fun q : Set.range (fibQuat (ZMod p)) ↦ IsUnit q.1)]
  rw [Nat.card_congr hcompl, add_comm, hsum, natCard_range_fibQuat hp2]

end FibQuaternions

end Papers.arxiv_1510_00318
