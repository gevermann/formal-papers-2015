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

public import PaperLib.Algebra.LinearRecurrence.AffineStep
public import PaperLib.Algebra.Quaternion.Basic
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.LehmerSequence.LucasBridge
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Definitions, Fibonacci–Lucas Identities, Entry Points, and Pisano Periods (`arXiv:1510.00318`)

Foundational definitions and Section 1 preliminary results for Diana Savin, *About special elements
in quaternion algebras over finite fields* (`arXiv:1510.00318`, `main.tex`):

- **Quaternion zero-divisor and unit characterizations**: over any field `K`, a quaternion
  `x : ℍ[K]` (or `x : ℍ[K,α,β]`) fails to lie in `nonZeroDivisors` if and only if it is not a
  unit, if and only if its norm `normSq x` (resp. `normForm α 0 β x`) vanishes.
- **Fibonacci and generalized Fibonacci–Lucas quaternions**: `Papers.arxiv_1510_00318.fibQuat`,
  `Papers.arxiv_1510_00318.genFibLucas`, and `Papers.arxiv_1510_00318.genFibLucasQuat`, together
  with coordinate APIs and ring-homomorphism functoriality.
- **Elementary Fibonacci–Lucas results (`Propositions 1.1–1.5, 1.7`)**: primality of index
  (`prime_of_prime_fib`), divisibility (`fib_dvd_of_dvd`), modular cycles mod `2`, `3`, and `5`,
  and the five identities of Proposition 1.7 (`fib_sq_add_fib_succ_sq`, `fib_add_fib_add_four`,
  `lucas_sq_add_lucas_succ_sq`, `fib_mul_lucas_add`, `fib_add_fib_add_two`).
- **Entry point and Pisano period (`Definition 1.1`, `Remarks 1.1–1.3`)**:
  `Papers.arxiv_1510_00318.fibEntryPoint` (bridged to `lucasRank 1 (-1)`),
  `Papers.arxiv_1510_00318.pisanoPeriod` (bridged to `Function.IsLeastPosPeriod`), divisibility
  equivalence `prime_dvd_fib_iff`, `fibEntryPoint_dvd_pisanoPeriod`, and the Daykin–Dresel
  classification of `pisanoPeriod p` in terms of `fibEntryPoint p mod 4` for odd primes `p`.

## Main declarations

- `Papers.arxiv_1510_00318.fibQuat`, `Papers.arxiv_1510_00318.genFibLucas`,
  `Papers.arxiv_1510_00318.genFibLucasQuat`
- `Papers.arxiv_1510_00318.not_mem_nonZeroDivisors_iff_normForm_eq_zero`,
  `Papers.arxiv_1510_00318.not_isUnit_iff_normForm_eq_zero`,
  `Papers.arxiv_1510_00318.isDivision_quaternionAlgebra_iff`,
  `Papers.arxiv_1510_00318.not_mem_nonZeroDivisors_iff_normSq_eq_zero`,
  `Papers.arxiv_1510_00318.not_isUnit_iff_normSq_eq_zero`,
  `Papers.arxiv_1510_00318.not_mem_nonZeroDivisors_iff_not_isUnit`
- `Papers.arxiv_1510_00318.prime_of_prime_fib`, `Papers.arxiv_1510_00318.fib_dvd_of_dvd`
- `Papers.arxiv_1510_00318.fib_zmod_two_periodic`, `Papers.arxiv_1510_00318.two_dvd_fib_iff`,
  `Papers.arxiv_1510_00318.two_dvd_lucas_iff`, `Papers.arxiv_1510_00318.pisanoPeriod_two`
- `Papers.arxiv_1510_00318.fib_zmod_three_periodic`, `Papers.arxiv_1510_00318.pisanoPeriod_three`
- `Papers.arxiv_1510_00318.fib_zmod_five_periodic`, `Papers.arxiv_1510_00318.five_dvd_fib_iff`,
  `Papers.arxiv_1510_00318.pisanoPeriod_five`
- `Papers.arxiv_1510_00318.fibEntryPoint`, `Papers.arxiv_1510_00318.prime_dvd_fib_iff`
- `Papers.arxiv_1510_00318.pisanoPeriod`, `Papers.arxiv_1510_00318.isLeastPosPeriod_fib_zmod`,
  `Papers.arxiv_1510_00318.fibEntryPoint_dvd_pisanoPeriod`,
  `Papers.arxiv_1510_00318.pisanoPeriod_of_fibEntryPoint_mod_four_eq_two`,
  `Papers.arxiv_1510_00318.pisanoPeriod_of_fibEntryPoint_mod_four_eq_zero`,
  `Papers.arxiv_1510_00318.pisanoPeriod_of_odd_fibEntryPoint`
- `Papers.arxiv_1510_00318.fib_sq_add_fib_succ_sq`, `Papers.arxiv_1510_00318.fib_add_fib_add_four`,
  `Papers.arxiv_1510_00318.lucas_sq_add_lucas_succ_sq`, `Papers.arxiv_1510_00318.fib_mul_lucas_add`,
  `Papers.arxiv_1510_00318.fib_add_fib_add_two`

## Source correspondence

- **Section 1, quaternion norm and division criterion** (`main.tex`, lines 73–97):
  `Papers.arxiv_1510_00318.not_mem_nonZeroDivisors_iff_normForm_eq_zero`,
  `Papers.arxiv_1510_00318.not_isUnit_iff_normForm_eq_zero`,
  `Papers.arxiv_1510_00318.isDivision_quaternionAlgebra_iff`,
  `Papers.arxiv_1510_00318.not_mem_nonZeroDivisors_iff_normSq_eq_zero`,
  `Papers.arxiv_1510_00318.not_isUnit_iff_normSq_eq_zero`,
  `Papers.arxiv_1510_00318.not_mem_nonZeroDivisors_iff_not_isUnit`.
- **Section 1, Fibonacci quaternions** (`main.tex`, lines 112–115):
  `Papers.arxiv_1510_00318.fibQuat`, `Papers.arxiv_1510_00318.fibQuat_def`,
  `Papers.arxiv_1510_00318.fibQuat_map`.
- **Section 1, Propositions 1.1–1.2** (`main.tex`, lines 124–127):
  `Papers.arxiv_1510_00318.prime_of_prime_fib`, `Papers.arxiv_1510_00318.fib_dvd_of_dvd`.
- **Section 1, Propositions 1.3–1.5** (`main.tex`, lines 141–156):
  `Papers.arxiv_1510_00318.fib_zmod_two_periodic`, `Papers.arxiv_1510_00318.pisanoPeriod_two`,
  `Papers.arxiv_1510_00318.fib_zmod_two_mod_three`, `Papers.arxiv_1510_00318.two_dvd_fib_iff`,
  `Papers.arxiv_1510_00318.two_dvd_lucas_iff`, `Papers.arxiv_1510_00318.fib_zmod_three_periodic`,
  `Papers.arxiv_1510_00318.fib_zmod_three_mod_eight`, `Papers.arxiv_1510_00318.pisanoPeriod_three`,
  `Papers.arxiv_1510_00318.fib_zmod_five_periodic`,
  `Papers.arxiv_1510_00318.fib_zmod_five_mod_twenty`, `Papers.arxiv_1510_00318.pisanoPeriod_five`,
  `Papers.arxiv_1510_00318.five_dvd_fib_iff`.
- **Section 1, Definition 1.1 and Remarks 1.1–1.3** (`main.tex`, lines 168–184):
  `Papers.arxiv_1510_00318.fibEntryPoint`, `Papers.arxiv_1510_00318.fibEntryPoint_eq_sInf`,
  `Papers.arxiv_1510_00318.prime_dvd_fib_iff`, `Papers.arxiv_1510_00318.pisanoPeriod`,
  `Papers.arxiv_1510_00318.isLeastPosPeriod_fib_zmod`,
  `Papers.arxiv_1510_00318.fibEntryPoint_dvd_pisanoPeriod`,
  `Papers.arxiv_1510_00318.pisanoPeriod_of_fibEntryPoint_mod_four_eq_two`,
  `Papers.arxiv_1510_00318.pisanoPeriod_of_fibEntryPoint_mod_four_eq_zero`,
  `Papers.arxiv_1510_00318.pisanoPeriod_of_odd_fibEntryPoint`,
  `Papers.arxiv_1510_00318.fibEntryPoint_two`, `Papers.arxiv_1510_00318.fibEntryPoint_three`,
  `Papers.arxiv_1510_00318.fibEntryPoint_five`.
- **Section 1, Proposition 1.7(i)–(v)** (`main.tex`, lines 186–207):
  `Papers.arxiv_1510_00318.fib_sq_add_fib_succ_sq`, `Papers.arxiv_1510_00318.fib_add_fib_add_four`,
  `Papers.arxiv_1510_00318.lucas_sq_add_lucas_succ_sq`, `Papers.arxiv_1510_00318.fib_mul_lucas_add`,
  `Papers.arxiv_1510_00318.fib_add_fib_add_two`.
- **Section 3, generalized Fibonacci–Lucas definitions** (`main.tex`, lines 280–291):
  `Papers.arxiv_1510_00318.genFibLucas`, `Papers.arxiv_1510_00318.genFibLucas_def`,
  `Papers.arxiv_1510_00318.genFibLucas_one`, `Papers.arxiv_1510_00318.genFibLucas_add_two`,
  `Papers.arxiv_1510_00318.genFibLucasQuat`, `Papers.arxiv_1510_00318.genFibLucasQuat_def`,
  `Papers.arxiv_1510_00318.genFibLucasQuat_map`.
-/

public section

open scoped Quaternion
open Quaternion

namespace Papers.arxiv_1510_00318

/-! ### 1. Zero-divisors, units, and norms over a field -/

section FieldQuaternions

variable {K : Type*} [Field K]

/-- Over any field `K`, an element `x : ℍ[K,α,β]` is not a regular element
(`x ∉ nonZeroDivisors`) if and only if its reduced norm `normForm α 0 β x` equals `0`. -/
theorem not_mem_nonZeroDivisors_iff_normForm_eq_zero {α β : K} {x : ℍ[K,α,β]} :
    x ∉ nonZeroDivisors ℍ[K,α,β] ↔ QuaternionAlgebra.normForm α 0 β x = 0 := by
  rw [QuaternionAlgebra.mem_nonZeroDivisors_iff, mem_nonZeroDivisors_iff_ne_zero, not_ne_iff]

/-- Over any field `K`, an element `x : ℍ[K,α,β]` is not a unit if and only if its reduced norm
`normForm α 0 β x` equals `0`. -/
theorem not_isUnit_iff_normForm_eq_zero {α β : K} {x : ℍ[K,α,β]} :
    ¬ IsUnit x ↔ QuaternionAlgebra.normForm α 0 β x = 0 := by
  rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit, isUnit_iff_ne_zero, not_ne_iff]

/-- Over any field `K`, `ℍ[K,α,β]` is a division algebra (every nonzero element is invertible) if
and only if `normForm α 0 β x = 0 ↔ x = 0` for all `x : ℍ[K,α,β]`. -/
theorem isDivision_quaternionAlgebra_iff {α β : K} :
    (∀ x : ℍ[K,α,β], x ≠ 0 → IsUnit x) ↔
      ∀ x : ℍ[K,α,β], QuaternionAlgebra.normForm α 0 β x = 0 ↔ x = 0 := by
  rw [← QuaternionAlgebra.anisotropic_normForm_iff]
  constructor
  · intro h x
    exact ⟨fun hx ↦ h x hx, fun hx ↦ by subst hx; simp⟩
  · intro h x hx
    exact (h x).mp hx

/-- Over any field `K`, an element `x : ℍ[K]` belongs to the complement of `nonZeroDivisors ℍ[K]`
if and only if `normSq x = 0`. -/
theorem not_mem_nonZeroDivisors_iff_normSq_eq_zero {x : ℍ[K]} :
    x ∉ nonZeroDivisors ℍ[K] ↔ normSq x = 0 := by
  rw [normSq_eq_normForm]
  exact not_mem_nonZeroDivisors_iff_normForm_eq_zero

/-- Over any field `K`, an element `x : ℍ[K]` is not invertible if and only if `normSq x = 0`. -/
theorem not_isUnit_iff_normSq_eq_zero {x : ℍ[K]} :
    ¬ IsUnit x ↔ normSq x = 0 := by
  rw [normSq_eq_normForm]
  exact not_isUnit_iff_normForm_eq_zero

/-- Over any field `K`, an element `x : ℍ[K]` is a zero divisor (`x ∉ nonZeroDivisors ℍ[K]`) if
and only if it is not a unit. -/
theorem not_mem_nonZeroDivisors_iff_not_isUnit {x : ℍ[K]} :
    x ∉ nonZeroDivisors ℍ[K] ↔ ¬ IsUnit x :=
  not_mem_nonZeroDivisors_iff_normSq_eq_zero.trans not_isUnit_iff_normSq_eq_zero.symm

end FieldQuaternions

/-! ### 2. Fibonacci quaternions and generalized Fibonacci–Lucas quaternions -/

section QuatSequences

/-- The `n`-th Fibonacci quaternion
`Nat.fib n + Nat.fib (n + 1) * i + Nat.fib (n + 2) * j + Nat.fib (n + 3) * k` in `ℍ[R]`. -/
@[expose] def fibQuat (R : Type*) [CommRing R] (n : ℕ) : ℍ[R] :=
  ⟨(Nat.fib n : R), (Nat.fib (n + 1) : R), (Nat.fib (n + 2) : R), (Nat.fib (n + 3) : R)⟩

/-- Definitional coordinate expansion of `Papers.arxiv_1510_00318.fibQuat`. -/
theorem fibQuat_def (R : Type*) [CommRing R] (n : ℕ) :
    fibQuat R n =
      ⟨(Nat.fib n : R), (Nat.fib (n + 1) : R), (Nat.fib (n + 2) : R), (Nat.fib (n + 3) : R)⟩ :=
  rfl

@[simp, grind =]
theorem re_fibQuat (R : Type*) [CommRing R] (n : ℕ) : (fibQuat R n).re = (Nat.fib n : R) := rfl

@[simp, grind =]
theorem imI_fibQuat (R : Type*) [CommRing R] (n : ℕ) :
    (fibQuat R n).imI = (Nat.fib (n + 1) : R) := rfl

@[simp, grind =]
theorem imJ_fibQuat (R : Type*) [CommRing R] (n : ℕ) :
    (fibQuat R n).imJ = (Nat.fib (n + 2) : R) := rfl

@[simp, grind =]
theorem imK_fibQuat (R : Type*) [CommRing R] (n : ℕ) :
    (fibQuat R n).imK = (Nat.fib (n + 3) : R) := rfl

/-- Ring homomorphism `ℍ[R] →+* ℍ[S]` induced by `f : R →+* S`. -/
@[expose] def mapHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : ℍ[R] →+* ℍ[S] where
  toFun q := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring

@[simp, grind =]
theorem re_mapHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : ℍ[R]) :
    (mapHom f q).re = f q.re := rfl

@[simp, grind =]
theorem imI_mapHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : ℍ[R]) :
    (mapHom f q).imI = f q.imI := rfl

@[simp, grind =]
theorem imJ_mapHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : ℍ[R]) :
    (mapHom f q).imJ = f q.imJ := rfl

@[simp, grind =]
theorem imK_mapHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : ℍ[R]) :
    (mapHom f q).imK = f q.imK := rfl

/-- Ring homomorphisms map `fibQuat R n` to `fibQuat S n`. -/
theorem fibQuat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    mapHom f (fibQuat R n) = fibQuat S n := by
  ext <;> simp

/-- Generalized Fibonacci–Lucas sequence over `ℤ`, defined at `0` by `p + 2 * q` and at `n + 1`
by `(p * Nat.fib n + q * Nat.lucas (n + 1) : ℤ)`. -/
@[expose] def genFibLucas (p q : ℤ) : ℕ → ℤ
  | 0 => p + 2 * q
  | n + 1 => p * (Nat.fib n : ℤ) + q * (Nat.lucas (n + 1) : ℤ)

/-- Definitional formula for `Papers.arxiv_1510_00318.genFibLucas`. -/
theorem genFibLucas_def (p q : ℤ) (n : ℕ) :
    genFibLucas p q n = match n with
      | 0 => p + 2 * q
      | k + 1 => p * (Nat.fib k : ℤ) + q * (Nat.lucas (k + 1) : ℤ) := by
  cases n <;> rfl

@[simp, grind =]
theorem genFibLucas_zero (p q : ℤ) : genFibLucas p q 0 = p + 2 * q := rfl

@[simp, grind =]
theorem genFibLucas_succ (p q : ℤ) (n : ℕ) :
    genFibLucas p q (n + 1) = p * (Nat.fib n : ℤ) + q * (Nat.lucas (n + 1) : ℤ) := rfl

/-- Initial value at `n = 1`: `genFibLucas p q 1 = q`. -/
@[grind =]
theorem genFibLucas_one (p q : ℤ) : genFibLucas p q 1 = q := by
  simp

/-- Second-order recurrence
`genFibLucas p q (n + 2) = genFibLucas p q (n + 1) + genFibLucas p q n`. -/
theorem genFibLucas_add_two (p q : ℤ) (n : ℕ) :
    genFibLucas p q (n + 2) = genFibLucas p q (n + 1) + genFibLucas p q n := by
  cases n with
  | zero =>
    rw [zero_add, genFibLucas_succ, genFibLucas_one, genFibLucas_zero, Nat.fib_one,
      Nat.lucas_two]
    push_cast
    ring
  | succ m =>
    have hf : (Nat.fib (m + 2) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := m)
    have hl : (Nat.lucas (m + 3) : ℤ) = (Nat.lucas (m + 1) : ℤ) + (Nat.lucas (m + 2) : ℤ) := by
      exact_mod_cast Nat.lucas_add_two (m + 1)
    simp only [genFibLucas_succ]
    rw [hf, hl]
    ring

/-- The `n`-th generalized Fibonacci–Lucas quaternion in `ℍ[R]`, with coordinates
`genFibLucas p q (n + i)` for `i = 0, 1, 2, 3`. -/
@[expose] def genFibLucasQuat (R : Type*) [CommRing R] (p q : ℤ) (n : ℕ) : ℍ[R] :=
  ⟨(genFibLucas p q n : R), (genFibLucas p q (n + 1) : R),
    (genFibLucas p q (n + 2) : R), (genFibLucas p q (n + 3) : R)⟩

/-- Definitional coordinate expansion of `Papers.arxiv_1510_00318.genFibLucasQuat`. -/
theorem genFibLucasQuat_def (R : Type*) [CommRing R] (p q : ℤ) (n : ℕ) :
    genFibLucasQuat R p q n =
      ⟨(genFibLucas p q n : R), (genFibLucas p q (n + 1) : R),
        (genFibLucas p q (n + 2) : R), (genFibLucas p q (n + 3) : R)⟩ :=
  rfl

@[simp, grind =]
theorem re_genFibLucasQuat (R : Type*) [CommRing R] (p q : ℤ) (n : ℕ) :
    (genFibLucasQuat R p q n).re = (genFibLucas p q n : R) := rfl

@[simp, grind =]
theorem imI_genFibLucasQuat (R : Type*) [CommRing R] (p q : ℤ) (n : ℕ) :
    (genFibLucasQuat R p q n).imI = (genFibLucas p q (n + 1) : R) := rfl

@[simp, grind =]
theorem imJ_genFibLucasQuat (R : Type*) [CommRing R] (p q : ℤ) (n : ℕ) :
    (genFibLucasQuat R p q n).imJ = (genFibLucas p q (n + 2) : R) := rfl

@[simp, grind =]
theorem imK_genFibLucasQuat (R : Type*) [CommRing R] (p q : ℤ) (n : ℕ) :
    (genFibLucasQuat R p q n).imK = (genFibLucas p q (n + 3) : R) := rfl

/-- Ring homomorphisms map `genFibLucasQuat R p q n` to `genFibLucasQuat S p q n`. -/
theorem genFibLucasQuat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p q : ℤ) (n : ℕ) :
    mapHom f (genFibLucasQuat R p q n) = genFibLucasQuat S p q n := by
  ext <;> simp

end QuatSequences

/-! ### 3. Elementary Fibonacci and Lucas identities -/

section FibLucasIdentities

/-- If `n ≥ 5` and `Nat.fib n` is prime, then `n` is prime. -/
theorem prime_of_prime_fib {n : ℕ} (hn : 5 ≤ n) (hf : (Nat.fib n).Prime) : n.Prime := by
  by_contra hnp
  have hex : ∃ d : ℕ, d ∣ n ∧ 3 ≤ d ∧ d < n := by
    have hn2 : 2 ≤ n := by omega
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hplt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpn) fun hpeq ↦ hnp (hpeq ▸ hp)
    rcases eq_or_ne p 2 with rfl | hp2
    · obtain ⟨k, hnk⟩ := hpn
      have hk3 : 3 ≤ k := by omega
      by_cases hk_odd : k % 2 = 1
      · exact ⟨k, ⟨2, by rw [hnk, mul_comm]⟩, hk3, by omega⟩
      · obtain ⟨m, hm⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
        have h4 : 4 ∣ n := ⟨m, by rw [hnk, hm]; ring⟩
        exact ⟨4, h4, by decide, by omega⟩
    · exact ⟨p, hpn, by have := hp.two_le; omega, hplt⟩
  obtain ⟨d, hdn, hd3, hdltn⟩ := hex
  have hdvd : Nat.fib d ∣ Nat.fib n := Nat.fib_dvd d n hdn
  have hfd_ge : 2 ≤ Nat.fib d := by
    change Nat.fib 3 ≤ Nat.fib d
    exact Nat.fib_mono hd3
  have hfd_lt : Nat.fib d < Nat.fib n := (Nat.fib_lt_fib (by omega : 2 ≤ d)).mpr hdltn
  rcases hf.eq_one_or_self_of_dvd (Nat.fib d) hdvd with h1 | heq <;> omega

/-- If `n ∣ m`, then `Nat.fib n ∣ Nat.fib m`. -/
theorem fib_dvd_of_dvd {n m : ℕ} (hnm : n ∣ m) :
    Nat.fib n ∣ Nat.fib m :=
  Nat.fib_dvd n m hnm

/-- Sum of consecutive squared Fibonacci numbers:
`Nat.fib n ^ 2 + Nat.fib (n + 1) ^ 2 = Nat.fib (2 * n + 1)`. -/
theorem fib_sq_add_fib_succ_sq (n : ℕ) :
    Nat.fib n ^ 2 + Nat.fib (n + 1) ^ 2 = Nat.fib (2 * n + 1) := by
  rw [Nat.fib_two_mul_add_one, add_comm]

/-- Three-fold middle-term Fibonacci identity:
`Nat.fib n + Nat.fib (n + 4) = 3 * Nat.fib (n + 2)`. -/
theorem fib_add_fib_add_four (n : ℕ) :
    Nat.fib n + Nat.fib (n + 4) = 3 * Nat.fib (n + 2) := by
  have h1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h3 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  omega

/-- Sum of consecutive squared Lucas numbers:
`Nat.lucas n ^ 2 + Nat.lucas (n + 1) ^ 2 = 5 * Nat.fib (2 * n + 1)`. -/
theorem lucas_sq_add_lucas_succ_sq (n : ℕ) :
    Nat.lucas n ^ 2 + Nat.lucas (n + 1) ^ 2 = 5 * Nat.fib (2 * n + 1) := by
  have h2 : 2 * Nat.fib (n + 1) = Nat.fib n + Nat.lucas n := Nat.two_mul_fib_succ n
  have h3 : 2 * Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.lucas (n + 1) :=
    Nat.two_mul_fib_succ (n + 1)
  have hfib : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hmul : Nat.fib (2 * n + 1) = Nat.fib (n + 1) ^ 2 + Nat.fib n ^ 2 :=
    Nat.fib_two_mul_add_one n
  zify
  have hl0 : (Nat.lucas n : ℤ) = 2 * Nat.fib (n + 1) - Nat.fib n := by omega
  have hl1 : (Nat.lucas (n + 1) : ℤ) = Nat.fib (n + 1) + 2 * Nat.fib n := by omega
  rw [hl0, hl1, hmul]
  push_cast
  ring

/-- Cross-product Fibonacci–Lucas identity over `ℤ`:
`(Nat.fib m : ℤ) * (Nat.lucas (m + k) : ℤ) = Nat.fib (2 * m + k) + (-1) ^ (m + 1) * Nat.fib k`. -/
theorem fib_mul_lucas_add (m k : ℕ) :
    (Nat.fib m : ℤ) * (Nat.lucas (m + k) : ℤ) =
      (Nat.fib (2 * m + k) : ℤ) + (-1 : ℤ) ^ (m + 1) * (Nat.fib k : ℤ) := by
  have hlin : (Nat.lucas (m + k) : ℤ) = 2 * Nat.fib (m + k + 1) - Nat.fib (m + k) := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.two_mul_fib_succ (m + k))
    push_cast at h
    omega
  rw [hlin]
  cases m with
  | zero =>
    simp
  | succ r =>
    have hsum_idx : 2 * (r + 1) + k = (r + 1) + (r + k) + 1 := by omega
    have hfib_2m :
        Nat.fib (2 * (r + 1) + k) =
          Nat.fib (r + 1) * Nat.fib (r + k) + Nat.fib (r + 2) * Nat.fib (r + k + 1) := by
      rw [hsum_idx]
      exact Nat.fib_add (r + 1) (r + k)
    have hdoc' :
        (Nat.fib (k + (r + 1)) : ℤ) * Nat.fib (r + 2) -
            (Nat.fib (k + (r + 1) + 1) : ℤ) * Nat.fib (r + 1) =
          (-1 : ℤ) ^ (r + 1) * Nat.fib k :=
      Nat.fib_add_mul_fib_succ_sub k (r + 1)
    have hrec_rk2 : (Nat.fib (r + k + 2) : ℤ) = Nat.fib (r + k) + Nat.fib (r + k + 1) := by
      exact_mod_cast Nat.fib_add_two (n := r + k)
    have hfib_2m_z :
        (Nat.fib (2 * (r + 1) + k) : ℤ) =
          Nat.fib (r + 1) * Nat.fib (r + k) + Nat.fib (r + 2) * Nat.fib (r + k + 1) := by
      exact_mod_cast hfib_2m
    have hcomm1 : r + 1 + k = r + k + 1 := by omega
    have hcomm2 : k + (r + 1) = r + k + 1 := by omega
    have hcomm3 : r + k + 1 + 1 = r + k + 2 := by omega
    have hneg : (-1 : ℤ) ^ (r + 1 + 1) = -((-1 : ℤ) ^ (r + 1)) := by
      rw [pow_succ]
      ring
    rw [hcomm2, hcomm3] at hdoc'
    rw [hcomm1, hcomm3, hfib_2m_z, hrec_rk2, hneg]
    rw [hrec_rk2] at hdoc'
    have hd :
        (-1 : ℤ) ^ (r + 1) * (Nat.fib k : ℤ) =
          (Nat.fib (r + k + 1) : ℤ) * Nat.fib (r + 2) -
            ((Nat.fib (r + k) : ℤ) + Nat.fib (r + k + 1)) * Nat.fib (r + 1) := by
      rw [← hdoc']
    rw [neg_mul, hd]
    ring

/-- Sum of Fibonacci numbers separated by two steps:
`Nat.fib n + Nat.fib (n + 2) = Nat.lucas (n + 1)`. -/
theorem fib_add_fib_add_two (n : ℕ) : Nat.fib n + Nat.fib (n + 2) = Nat.lucas (n + 1) :=
  (Nat.lucas_succ_eq_fib_add_fib_add_two n).symm

end FibLucasIdentities

/-! ### 4. Fibonacci entry points and Pisano periods -/

section EntryPointAndPisano

/-- Fibonacci entry point of a positive integer `p`: the least `k ≥ 1` such that `p ∣ Nat.fib k`,
defined directly via `lucasRank 1 (-1) p`. -/
@[expose] noncomputable def fibEntryPoint (p : ℕ) : ℕ :=
  lucasRank 1 (-1) p

/-- Definitional formula for `Papers.arxiv_1510_00318.fibEntryPoint`. -/
theorem fibEntryPoint_def (p : ℕ) : fibEntryPoint p = lucasRank 1 (-1) p :=
  rfl

private lemma lucasSeqInt_one_neg_one (n : ℕ) :
    lucasSeqInt 1 (-1) n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasSeqInt_add_two, ih0, ih1, Nat.fib_add_two]
    push_cast
    ring

/-- Explicit `sInf` characterization `fibEntryPoint p = sInf {k | 1 ≤ k ∧ p ∣ Nat.fib k}` for
`1 ≤ p`. -/
theorem fibEntryPoint_eq_sInf {p : ℕ} (hp : 1 ≤ p) :
    fibEntryPoint p = sInf {k : ℕ | 1 ≤ k ∧ p ∣ Nat.fib k} := by
  rw [fibEntryPoint_def, lucasRank_def]
  have hcop : Nat.Coprime p (-1 : ℤ).natAbs := by simp
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp, hcop⟩ h]
  congr 1
  ext k
  simp [lucasSeqInt_one_neg_one, Int.natCast_dvd_natCast]

/-- Positivity `1 ≤ fibEntryPoint p` for every `1 ≤ p`. -/
theorem fibEntryPoint_pos {p : ℕ} (hp : 1 ≤ p) : 1 ≤ fibEntryPoint p :=
  lucasRank_pos 1 hp (by simp)

/-- Divisibility `p ∣ Nat.fib (fibEntryPoint p)` for every `1 ≤ p`. -/
theorem dvd_fib_fibEntryPoint {p : ℕ} (hp : 1 ≤ p) : p ∣ Nat.fib (fibEntryPoint p) := by
  have h := dvd_lucasSeqInt_lucasRank (P := (1 : ℤ)) (Q := -1) hp (by simp)
  rw [← fibEntryPoint_def, lucasSeqInt_one_neg_one] at h
  exact Int.natCast_dvd_natCast.mp h

/-- Minimality `fibEntryPoint p ≤ k` whenever `1 ≤ p`, `1 ≤ k`, and `p ∣ Nat.fib k`. -/
theorem fibEntryPoint_le_of_dvd {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (hdvd : p ∣ Nat.fib k) :
    fibEntryPoint p ≤ k := by
  refine lucasRank_le_of_dvd hp (by simp) hk ?_
  rw [lucasSeqInt_one_neg_one]
  exact Int.natCast_dvd_natCast.mpr hdvd

/-- For any prime `p`, `3 ≤ fibEntryPoint p`. -/
theorem three_le_fibEntryPoint {p : ℕ} (hp : p.Prime) : 3 ≤ fibEntryPoint p := by
  have hpos := fibEntryPoint_pos hp.one_lt.le
  have hdvd := dvd_fib_fibEntryPoint hp.one_lt.le
  have hne1 : fibEntryPoint p ≠ 1 := by
    intro h1
    rw [h1, Nat.fib_one] at hdvd
    exact hp.not_dvd_one hdvd
  have hne2 : fibEntryPoint p ≠ 2 := by
    intro h2
    rw [h2, Nat.fib_two] at hdvd
    exact hp.not_dvd_one hdvd
  omega

/-- For any prime `p` and `n : ℕ`, `p ∣ Nat.fib n ↔ fibEntryPoint p ∣ n`. -/
theorem prime_dvd_fib_iff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p ∣ Nat.fib n ↔ fibEntryPoint p ∣ n := by
  have hndvd : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
    intro hd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr hd))
  have h := @IsLucasPair.dvd_lucasSeqInt_iff fibLehmerZeta fibLehmerEta 1 (-1)
    instIsLucasPairFib p hp hndvd n
  rw [lucasSeqInt_one_neg_one, Int.natCast_dvd_natCast, ← fibEntryPoint_def] at h
  exact h

/-- Pisano period of a natural number `p`: the least `k ≥ 1` such that
`(Nat.fib k : ZMod p) = 0` and `(Nat.fib (k + 1) : ZMod p) = 1`. -/
@[expose] noncomputable def pisanoPeriod (p : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ (Nat.fib k : ZMod p) = 0 ∧ (Nat.fib (k + 1) : ZMod p) = 1}

/-- Definitional `sInf` formula for `Papers.arxiv_1510_00318.pisanoPeriod`. -/
theorem pisanoPeriod_def (p : ℕ) :
    pisanoPeriod p =
      sInf {k : ℕ | 1 ≤ k ∧ (Nat.fib k : ZMod p) = 0 ∧ (Nat.fib (k + 1) : ZMod p) = 1} :=
  rfl

private lemma fib_zmod_shift_back (p : ℕ) {i j : ℕ} (hij : i ≤ j)
    (h0 : (Nat.fib i : ZMod p) = (Nat.fib j : ZMod p))
    (h1 : (Nat.fib (i + 1) : ZMod p) = (Nat.fib (j + 1) : ZMod p)) :
    ∀ t : ℕ, t ≤ i →
      (Nat.fib (i - t) : ZMod p) = (Nat.fib (j - t) : ZMod p) ∧
        (Nat.fib (i - t + 1) : ZMod p) = (Nat.fib (j - t + 1) : ZMod p)
  | 0, _ => ⟨h0, h1⟩
  | t + 1, ht => by
    obtain ⟨ih0, ih1⟩ := fib_zmod_shift_back p hij h0 h1 t (by omega)
    have hi1 : i - (t + 1) + 1 = i - t := by omega
    have hj1 : j - (t + 1) + 1 = j - t := by omega
    refine ⟨?_, by rwa [hi1, hj1]⟩
    have hi2 : i - (t + 1) + 2 = i - t + 1 := by omega
    have hj2 : j - (t + 1) + 2 = j - t + 1 := by omega
    have hfi : (Nat.fib (i - (t + 1)) : ZMod p) =
        (Nat.fib (i - (t + 1) + 2) : ZMod p) - (Nat.fib (i - (t + 1) + 1) : ZMod p) := by
      have hr : Nat.fib (i - (t + 1) + 2) =
          Nat.fib (i - (t + 1)) + Nat.fib (i - (t + 1) + 1) := Nat.fib_add_two
      have hr' := congrArg (Nat.cast (R := ZMod p)) hr
      push_cast at hr'
      exact eq_sub_of_add_eq hr'.symm
    have hfj : (Nat.fib (j - (t + 1)) : ZMod p) =
        (Nat.fib (j - (t + 1) + 2) : ZMod p) - (Nat.fib (j - (t + 1) + 1) : ZMod p) := by
      have hr : Nat.fib (j - (t + 1) + 2) =
          Nat.fib (j - (t + 1)) + Nat.fib (j - (t + 1) + 1) := Nat.fib_add_two
      have hr' := congrArg (Nat.cast (R := ZMod p)) hr
      push_cast at hr'
      exact eq_sub_of_add_eq hr'.symm
    rw [hfi, hfj, hi1, hi2, hj1, hj2, ih0, ih1]

/-- For every `p ≥ 1`, there exists `k ≥ 1` with `(Nat.fib k : ZMod p) = 0` and
`(Nat.fib (k + 1) : ZMod p) = 1`. -/
theorem exists_pos_fib_zmod_zero_one {p : ℕ} (hp : 1 ≤ p) :
    ∃ k : ℕ, 1 ≤ k ∧ (Nat.fib k : ZMod p) = 0 ∧ (Nat.fib (k + 1) : ZMod p) = 1 := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let f : Fin (p ^ 2 + 1) → ZMod p × ZMod p :=
    fun r ↦ ((Nat.fib r.1 : ZMod p), (Nat.fib (r.1 + 1) : ZMod p))
  have hcard : Fintype.card (ZMod p × ZMod p) < Fintype.card (Fin (p ^ 2 + 1)) := by
    simp [sq]
  obtain ⟨r₁, r₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hwlog : ∃ i j : ℕ, i < j ∧
      (Nat.fib i : ZMod p) = (Nat.fib j : ZMod p) ∧
      (Nat.fib (i + 1) : ZMod p) = (Nat.fib (j + 1) : ZMod p) := by
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
    · exact ⟨r₁.1, r₂.1, hlt, (Prod.mk.inj hfeq).1, (Prod.mk.inj hfeq).2⟩
    · exact absurd (Fin.ext heq) hne
    · exact ⟨r₂.1, r₁.1, hgt, (Prod.mk.inj hfeq).1.symm, (Prod.mk.inj hfeq).2.symm⟩
  obtain ⟨i, j, hij, h0, h1⟩ := hwlog
  obtain ⟨hs0, hs1⟩ := fib_zmod_shift_back p hij.le h0 h1 i le_rfl
  rw [Nat.sub_self, Nat.fib_zero, Nat.cast_zero] at hs0
  rw [Nat.sub_self, zero_add, Nat.fib_one, Nat.cast_one] at hs1
  exact ⟨j - i, by omega, hs0.symm, hs1.symm⟩

private lemma pisanoPeriod_spec {p : ℕ} (hp : 1 ≤ p) :
    1 ≤ pisanoPeriod p ∧
      (Nat.fib (pisanoPeriod p) : ZMod p) = 0 ∧
      (Nat.fib (pisanoPeriod p + 1) : ZMod p) = 1 := by
  have hne : {k : ℕ | 1 ≤ k ∧ (Nat.fib k : ZMod p) = 0 ∧
      (Nat.fib (k + 1) : ZMod p) = 1}.Nonempty :=
    exists_pos_fib_zmod_zero_one hp
  exact Nat.sInf_mem hne

/-- Positivity `1 ≤ pisanoPeriod p` for every `1 ≤ p`. -/
theorem pisanoPeriod_pos {p : ℕ} (hp : 1 ≤ p) : 1 ≤ pisanoPeriod p :=
  (pisanoPeriod_spec hp).1

/-- `(Nat.fib (pisanoPeriod p) : ZMod p) = 0` for every `1 ≤ p`. -/
theorem fib_pisanoPeriod {p : ℕ} (hp : 1 ≤ p) : (Nat.fib (pisanoPeriod p) : ZMod p) = 0 :=
  (pisanoPeriod_spec hp).2.1

/-- `(Nat.fib (pisanoPeriod p + 1) : ZMod p) = 1` for every `1 ≤ p`. -/
theorem fib_pisanoPeriod_add_one {p : ℕ} (hp : 1 ≤ p) :
    (Nat.fib (pisanoPeriod p + 1) : ZMod p) = 1 :=
  (pisanoPeriod_spec hp).2.2

/-- Minimality of `pisanoPeriod p`: if `1 ≤ k`, `(Nat.fib k : ZMod p) = 0`, and
`(Nat.fib (k + 1) : ZMod p) = 1`, then `pisanoPeriod p ≤ k`. -/
theorem pisanoPeriod_le_of_zero_one {p k : ℕ} (hk : 1 ≤ k)
    (h0 : (Nat.fib k : ZMod p) = 0) (h1 : (Nat.fib (k + 1) : ZMod p) = 1) :
    pisanoPeriod p ≤ k :=
  Nat.sInf_le ⟨hk, h0, h1⟩

private lemma fib_zmod_periodic_of_zero_one {p k : ℕ} (h0 : (Nat.fib k : ZMod p) = 0)
    (h1 : (Nat.fib (k + 1) : ZMod p) = 1) :
    Function.Periodic (fun n ↦ (Nat.fib n : ZMod p)) k := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [add_comm 1 k, h1]
  | more n ih0 ih1 =>
    have hlhs : Nat.fib (n + 2 + k) = Nat.fib (n + k) + Nat.fib (n + 1 + k) := by
      rw [show n + 2 + k = (n + k) + 2 by omega, show n + 1 + k = (n + k) + 1 by omega]
      exact Nat.fib_add_two
    have hlhs' := congrArg (Nat.cast (R := ZMod p)) hlhs
    have hrhs' := congrArg (Nat.cast (R := ZMod p)) (Nat.fib_add_two (n := n))
    push_cast at hlhs' hrhs'
    change (Nat.fib (n + 2 + k) : ZMod p) = (Nat.fib (n + 2) : ZMod p)
    change (Nat.fib (n + k) : ZMod p) = (Nat.fib n : ZMod p) at ih0
    change (Nat.fib (n + 1 + k) : ZMod p) = (Nat.fib (n + 1) : ZMod p) at ih1
    rw [hlhs', hrhs', ih0, ih1]

/-- For every `1 ≤ p`, `n ↦ (Nat.fib n : ZMod p)` is periodic with period `pisanoPeriod p`. -/
theorem fib_zmod_periodic_pisanoPeriod {p : ℕ} (hp : 1 ≤ p) :
    Function.Periodic (fun n ↦ (Nat.fib n : ZMod p)) (pisanoPeriod p) :=
  fib_zmod_periodic_of_zero_one (fib_pisanoPeriod hp) (fib_pisanoPeriod_add_one hp)

/-- Shift equality `(Nat.fib (n + pisanoPeriod p) : ZMod p) = (Nat.fib n : ZMod p)` for `1 ≤ p`. -/
theorem fib_add_pisanoPeriod {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (Nat.fib (n + pisanoPeriod p) : ZMod p) = (Nat.fib n : ZMod p) :=
  fib_zmod_periodic_pisanoPeriod hp n

/-- For every `2 ≤ p`, `pisanoPeriod p` is the least positive period of
`n ↦ (Nat.fib n : ZMod p)`. -/
theorem isLeastPosPeriod_fib_zmod {p : ℕ} (hp : 2 ≤ p) :
    Function.IsLeastPosPeriod (fun n ↦ (Nat.fib n : ZMod p)) (pisanoPeriod p) := by
  have hp1 : 1 ≤ p := by omega
  refine ⟨pisanoPeriod_pos hp1, fib_zmod_periodic_pisanoPeriod hp1, fun q hq_pos hq_per ↦ ?_⟩
  have h0 : (Nat.fib q : ZMod p) = 0 := by simpa using hq_per 0
  have h1 : (Nat.fib (q + 1) : ZMod p) = 1 := by
    have hq1 := hq_per 1
    rw [add_comm q 1]
    simpa using hq1
  exact pisanoPeriod_le_of_zero_one hq_pos h0 h1

/-- Any period `q` of `n ↦ (Nat.fib n : ZMod p)` (`2 ≤ p`) is divisible by `pisanoPeriod p`. -/
theorem pisanoPeriod_dvd_of_periodic {p q : ℕ} (hp : 2 ≤ p)
    (hq : Function.Periodic (fun n ↦ (Nat.fib n : ZMod p)) q) :
    pisanoPeriod p ∣ q :=
  (isLeastPosPeriod_fib_zmod hp).dvd_of_periodic hq

/-- Uniqueness characterization: for `2 ≤ p`, `k = pisanoPeriod p` iff `k` is the least positive
period of `n ↦ (Nat.fib n : ZMod p)`. -/
theorem pisanoPeriod_eq_iff_isLeastPosPeriod {p k : ℕ} (hp : 2 ≤ p) :
    pisanoPeriod p = k ↔ Function.IsLeastPosPeriod (fun n ↦ (Nat.fib n : ZMod p)) k :=
  ⟨fun h ↦ h ▸ isLeastPosPeriod_fib_zmod hp, fun h ↦ (isLeastPosPeriod_fib_zmod hp).unique h⟩

private lemma fib_zmod_eq_mod_pisanoPeriod {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (Nat.fib n : ZMod p) = (Nat.fib (n % pisanoPeriod p) : ZMod p) := by
  have hper := fib_zmod_periodic_pisanoPeriod hp
  have hd := Nat.mod_add_div n (pisanoPeriod p)
  have h : n = n % pisanoPeriod p + (n / pisanoPeriod p) * pisanoPeriod p := by
    linear_combination -hd
  conv_lhs => rw [h]
  exact hper.nat_mul (n / pisanoPeriod p) (n % pisanoPeriod p)

/-- Two consecutive-pair states `(Nat.fib a, Nat.fib (a + 1))` modulo `p` (`2 ≤ p`) coincide if
and only if `a ≡ b [MOD pisanoPeriod p]`. -/
theorem fib_pair_zmod_eq_iff_modEq {p : ℕ} (hp : 2 ≤ p) (a b : ℕ) :
    ((Nat.fib a : ZMod p) = (Nat.fib b : ZMod p) ∧
      (Nat.fib (a + 1) : ZMod p) = (Nat.fib (b + 1) : ZMod p)) ↔
      a ≡ b [MOD pisanoPeriod p] := by
  have hp1 : 1 ≤ p := by omega
  have hper := fib_zmod_periodic_pisanoPeriod hp1
  constructor
  · rintro ⟨h0, h1⟩
    wlog hab : a ≤ b generalizing a b
    · exact (this b a h0.symm h1.symm (le_of_not_ge hab)).symm
    obtain ⟨hs0, hs1⟩ := fib_zmod_shift_back p hab h0 h1 a le_rfl
    rw [Nat.sub_self, Nat.fib_zero, Nat.cast_zero] at hs0
    rw [Nat.sub_self, zero_add, Nat.fib_one, Nat.cast_one] at hs1
    have hq_per := fib_zmod_periodic_of_zero_one hs0.symm hs1.symm
    obtain ⟨m, hm⟩ := pisanoPeriod_dvd_of_periodic hp hq_per
    rw [Nat.modEq_iff_dvd]
    exact ⟨(m : ℤ), by omega⟩
  · intro hmod
    have ha1 : (Nat.fib (a + 1) : ZMod p) = (Nat.fib (a % pisanoPeriod p + 1) : ZMod p) := by
      have hd := Nat.mod_add_div a (pisanoPeriod p)
      have h' : a + 1 = (a % pisanoPeriod p + 1) + (a / pisanoPeriod p) * pisanoPeriod p := by
        linear_combination -hd
      conv_lhs => rw [h']
      exact hper.nat_mul (a / pisanoPeriod p) (a % pisanoPeriod p + 1)
    have hb1 : (Nat.fib (b + 1) : ZMod p) = (Nat.fib (b % pisanoPeriod p + 1) : ZMod p) := by
      have hd := Nat.mod_add_div b (pisanoPeriod p)
      have h' : b + 1 = (b % pisanoPeriod p + 1) + (b / pisanoPeriod p) * pisanoPeriod p := by
        linear_combination -hd
      conv_lhs => rw [h']
      exact hper.nat_mul (b / pisanoPeriod p) (b % pisanoPeriod p + 1)
    rw [fib_zmod_eq_mod_pisanoPeriod hp1 a, fib_zmod_eq_mod_pisanoPeriod hp1 b, ha1, hb1, hmod]
    exact ⟨rfl, rfl⟩

/-- For any prime `p`, the Fibonacci entry point divides the Pisano period:
`fibEntryPoint p ∣ pisanoPeriod p`. -/
theorem fibEntryPoint_dvd_pisanoPeriod {p : ℕ} (hp : p.Prime) :
    fibEntryPoint p ∣ pisanoPeriod p := by
  have hdvd : p ∣ Nat.fib (pisanoPeriod p) :=
    (ZMod.natCast_eq_zero_iff (Nat.fib (pisanoPeriod p)) p).mp (fib_pisanoPeriod hp.one_lt.le)
  exact (prime_dvd_fib_iff hp (pisanoPeriod p)).mp hdvd

private lemma fib_mul_fibEntryPoint_zmod {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (Nat.fib (m * fibEntryPoint p) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff _ p).mpr
    ((prime_dvd_fib_iff hp (m * fibEntryPoint p)).mpr (dvd_mul_left _ _))

private lemma fib_mul_fibEntryPoint_add_one_zmod {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (Nat.fib (m * fibEntryPoint p + 1) : ZMod p) =
      (Nat.fib (fibEntryPoint p + 1) : ZMod p) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd := congrArg (Nat.cast (R := ZMod p))
      (Nat.fib_add (m * fibEntryPoint p) (fibEntryPoint p))
    push_cast at hadd
    rw [show (m + 1) * fibEntryPoint p + 1 = m * fibEntryPoint p + fibEntryPoint p + 1 by ring,
      hadd, fib_mul_fibEntryPoint_zmod hp m, zero_mul, zero_add, ih, pow_succ]

private lemma fib_fibEntryPoint_add_one_sq_zmod {p : ℕ} (hp : p.Prime) :
    (Nat.fib (fibEntryPoint p + 1) : ZMod p) ^ 2 = (-1 : ZMod p) ^ fibEntryPoint p := by
  set z := fibEntryPoint p
  have hz3 : 3 ≤ z := three_le_fibEntryPoint hp
  have hcass := congrArg (Int.cast (R := ZMod p))
    (Nat.fib_add_one_mul_fib_sub_one_sub_sq (n := z) (by omega))
  push_cast at hcass
  have hfz : (Nat.fib z : ZMod p) = 0 := by
    simpa [z] using fib_mul_fibEntryPoint_zmod hp 1
  have hrec := congrArg (Nat.cast (R := ZMod p)) (Nat.fib_add_one (n := z) (by omega))
  push_cast at hrec
  rw [hfz, add_zero] at hrec
  rw [← hrec, hfz] at hcass
  linear_combination hcass

private lemma zmod_neg_one_ne_one {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    (-1 : ZMod p) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  exact Ring.neg_one_ne_one_of_char_ne_two hchar

private lemma pisanoPeriod_eq_mul_of_pow_eq_one {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hm_eq : (Nat.fib (fibEntryPoint p + 1) : ZMod p) ^ m = 1)
    (hm_min : ∀ d : ℕ, 1 ≤ d → d < m → (Nat.fib (fibEntryPoint p + 1) : ZMod p) ^ d ≠ 1) :
    pisanoPeriod p = m * fibEntryPoint p := by
  set z := fibEntryPoint p
  have hz_pos : 1 ≤ z := fibEntryPoint_pos hp.one_lt.le
  have hle : pisanoPeriod p ≤ m * z :=
    pisanoPeriod_le_of_zero_one (Nat.mul_pos hm hz_pos)
      (fib_mul_fibEntryPoint_zmod hp m)
      (by rw [fib_mul_fibEntryPoint_add_one_zmod hp m, hm_eq])
  obtain ⟨d, hd⟩ := fibEntryPoint_dvd_pisanoPeriod hp
  have hd_pos : 1 ≤ d := by
    have hkp := pisanoPeriod_pos hp.one_lt.le
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [mul_zero] at hd; omega
    · exact hd0
  have hd_pow : (Nat.fib (z + 1) : ZMod p) ^ d = 1 := by
    rw [← fib_mul_fibEntryPoint_add_one_zmod hp d, mul_comm d z, ← hd]
    exact fib_pisanoPeriod_add_one hp.one_lt.le
  have hle' : d * z ≤ m * z := by
    calc
      d * z = z * d := mul_comm d z
      _ = pisanoPeriod p := hd.symm
      _ ≤ m * z := hle
  have hdm : d ≤ m := Nat.le_of_mul_le_mul_right hle' hz_pos
  rcases lt_or_eq_of_le hdm with hlt | rfl
  · exact absurd hd_pow (hm_min d hd_pos hlt)
  · rw [hd, mul_comm]

private lemma fib_fibEntryPoint_add_one_of_even {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (heven : Even (fibEntryPoint p)) :
    (Nat.fib (fibEntryPoint p + 1) : ZMod p) = -((-1 : ZMod p) ^ (fibEntryPoint p / 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  set z := fibEntryPoint p
  obtain ⟨h, hh⟩ := heven
  have hzh : z = 2 * h := by omega
  have hh_half : z / 2 = h := by omega
  have hz3 : 3 ≤ z := three_le_fibEntryPoint hp
  have hh_pos : 1 ≤ h := by omega
  have hh_lt : h < z := by omega
  have hp_ndvd_fh : ¬ p ∣ Nat.fib h := by
    intro hdvd
    have hle := fibEntryPoint_le_of_dvd hp.one_lt.le hh_pos hdvd
    omega
  have hp_dvd_f2h : p ∣ Nat.fib (2 * h) := by
    rw [← hzh]
    exact dvd_fib_fibEntryPoint hp.one_lt.le
  rw [Nat.fib_two_mul_eq_fib_mul_lucas] at hp_dvd_f2h
  have hp_dvd_lh : p ∣ Nat.lucas h :=
    (hp.dvd_mul.mp hp_dvd_f2h).resolve_left hp_ndvd_fh
  have hlh_zero : (Nat.lucas h : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (Nat.lucas h) p).mpr hp_dvd_lh
  have hl2h : (Nat.lucas (2 * h) : ZMod p) = -(2 * (-1 : ZMod p) ^ h) := by
    have hl := congrArg (Int.cast (R := ZMod p)) (Nat.lucas_two_mul_intCast h)
    push_cast at hl
    simpa [hlh_zero] using hl
  have h2f : (2 : ZMod p) * (Nat.fib (2 * h + 1) : ZMod p) =
      (2 : ZMod p) * (-((-1 : ZMod p) ^ h)) := by
    have h2 := congrArg (Nat.cast (R := ZMod p)) (Nat.two_mul_fib_succ (2 * h))
    push_cast at h2
    have hf2h_zero : (Nat.fib (2 * h) : ZMod p) = 0 := by
      rw [← hzh]
      simpa [z] using fib_mul_fibEntryPoint_zmod hp 1
    rw [hf2h_zero, zero_add, hl2h] at h2
    rw [h2]
    ring
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2z
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    exact hp_odd ((Nat.dvd_prime Nat.prime_two).mp hd2 |>.resolve_left hp.ne_one)
  have hres := mul_left_cancel₀ h2ne h2f
  simpa [hzh, hh_half] using hres

/-- For an odd prime `p`, if `fibEntryPoint p % 4 = 2`, then
`pisanoPeriod p = fibEntryPoint p`. -/
theorem pisanoPeriod_of_fibEntryPoint_mod_four_eq_two {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hmod : fibEntryPoint p % 4 = 2) :
    pisanoPeriod p = fibEntryPoint p := by
  have heven : Even (fibEntryPoint p) := Nat.even_iff.mpr (by omega)
  have hodd_half : Odd (fibEntryPoint p / 2) := Nat.odd_iff.mpr (by omega)
  have hc := fib_fibEntryPoint_add_one_of_even hp hp_odd heven
  rw [hodd_half.neg_one_pow, neg_neg] at hc
  simpa using pisanoPeriod_eq_mul_of_pow_eq_one hp (m := 1) le_rfl (by simp [hc])
    fun d hd1 hdlt ↦ by omega

/-- For an odd prime `p`, if `fibEntryPoint p % 4 = 0`, then
`pisanoPeriod p = 2 * fibEntryPoint p`. -/
theorem pisanoPeriod_of_fibEntryPoint_mod_four_eq_zero {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hmod : fibEntryPoint p % 4 = 0) :
    pisanoPeriod p = 2 * fibEntryPoint p := by
  have heven : Even (fibEntryPoint p) := Nat.even_iff.mpr (by omega)
  have heven_half : Even (fibEntryPoint p / 2) := Nat.even_iff.mpr (by omega)
  have hc := fib_fibEntryPoint_add_one_of_even hp hp_odd heven
  rw [heven_half.neg_one_pow] at hc
  refine pisanoPeriod_eq_mul_of_pow_eq_one hp (m := 2) (by omega) ?_ ?_
  · rw [hc]
    ring
  · intro d hd1 hdlt
    have hd_eq : d = 1 := by omega
    subst hd_eq
    rw [pow_one, hc]
    exact zmod_neg_one_ne_one hp hp_odd

/-- For an odd prime `p`, if `fibEntryPoint p` is odd, then
`pisanoPeriod p = 4 * fibEntryPoint p`. -/
theorem pisanoPeriod_of_odd_fibEntryPoint {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hodd : Odd (fibEntryPoint p)) :
    pisanoPeriod p = 4 * fibEntryPoint p := by
  have hsq : (Nat.fib (fibEntryPoint p + 1) : ZMod p) ^ 2 = -1 := by
    rw [fib_fibEntryPoint_add_one_sq_zmod hp, hodd.neg_one_pow]
  have hneg : (-1 : ZMod p) ≠ 1 := zmod_neg_one_ne_one hp hp_odd
  refine pisanoPeriod_eq_mul_of_pow_eq_one hp (m := 4) (by omega) ?_ ?_
  · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    ring
  · intro d hd1 hdlt
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · intro hc1
      rw [pow_one] at hc1
      rw [hc1, one_pow] at hsq
      exact hneg hsq.symm
    · rw [hsq]
      exact hneg
    · intro hc3
      have hc3' : (Nat.fib (fibEntryPoint p + 1) : ZMod p) ^ 3 =
          -(Nat.fib (fibEntryPoint p + 1) : ZMod p) := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hsq, pow_one, neg_one_mul]
      rw [hc3'] at hc3
      have hc_eq : (Nat.fib (fibEntryPoint p + 1) : ZMod p) = -1 :=
        neg_eq_iff_eq_neg.mp hc3
      rw [hc_eq, neg_one_sq] at hsq
      exact hneg hsq.symm

end EntryPointAndPisano

/-! ### 5. Fibonacci cycles modulo `2`, `3`, and `5` -/

section SmallModuliCycles

/-- Modulo `2`, the Fibonacci sequence `n ↦ (Nat.fib n : ZMod 2)` has period `3`. -/
theorem fib_zmod_two_periodic : Function.Periodic (fun n ↦ (Nat.fib n : ZMod 2)) 3 :=
  fib_zmod_periodic_of_zero_one (by decide) (by decide)

/-- The Pisano period modulo `2` is `pisanoPeriod 2 = 3`. -/
theorem pisanoPeriod_two : pisanoPeriod 2 = 3 := by
  refine le_antisymm (pisanoPeriod_le_of_zero_one (by decide) (by decide) (by decide)) ?_
  by_contra! hlt
  have hpos := pisanoPeriod_pos (p := 2) (by decide)
  have hk0 := fib_pisanoPeriod (p := 2) (by decide)
  have hk1 := fib_pisanoPeriod_add_one (p := 2) (by decide)
  have hcases : pisanoPeriod 2 = 1 ∨ pisanoPeriod 2 = 2 := by omega
  rcases hcases with h | h <;> rw [h] at hk0 hk1 <;> revert hk0 hk1 <;> decide

/-- Explicit values of `Nat.fib n` modulo `2` indexed by `n % 3`. -/
theorem fib_zmod_two_mod_three (n : ℕ) :
    (Nat.fib n : ZMod 2) = (Nat.fib (n % 3) : ZMod 2) := by
  have hd := Nat.mod_add_div n 3
  have h : n = n % 3 + (n / 3) * 3 := by linear_combination -hd
  conv_lhs => rw [h]
  exact fib_zmod_two_periodic.nat_mul (n / 3) (n % 3)

/-- `Nat.fib n` is divisible by `2` if and only if `n % 3 = 0`. -/
theorem two_dvd_fib_iff (n : ℕ) : 2 ∣ Nat.fib n ↔ n % 3 = 0 := by
  rw [← ZMod.natCast_eq_zero_iff, fib_zmod_two_mod_three]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases h : n % 3 <;> decide

/-- `Nat.lucas n` is divisible by `2` if and only if `n % 3 = 0`. -/
theorem two_dvd_lucas_iff (n : ℕ) : 2 ∣ Nat.lucas n ↔ n % 3 = 0 := by
  have h2 : (Nat.lucas n : ZMod 2) = (Nat.fib n : ZMod 2) := by
    have h := congrArg (Nat.cast (R := ZMod 2)) (Nat.two_mul_fib_succ n)
    push_cast at h
    have h0 : (2 : ZMod 2) = 0 := rfl
    rw [h0, zero_mul] at h
    exact (CharTwo.add_eq_zero.mp h.symm).symm
  rw [← ZMod.natCast_eq_zero_iff, h2, ZMod.natCast_eq_zero_iff, two_dvd_fib_iff]

/-- Modulo `3`, the Fibonacci sequence `n ↦ (Nat.fib n : ZMod 3)` has period `8`. -/
theorem fib_zmod_three_periodic : Function.Periodic (fun n ↦ (Nat.fib n : ZMod 3)) 8 :=
  fib_zmod_periodic_of_zero_one (by decide) (by decide)

/-- Explicit values of `Nat.fib n` modulo `3` indexed by `n % 8`. -/
theorem fib_zmod_three_mod_eight (n : ℕ) :
    (Nat.fib n : ZMod 3) = (Nat.fib (n % 8) : ZMod 3) := by
  have hd := Nat.mod_add_div n 8
  have h : n = n % 8 + (n / 8) * 8 := by linear_combination -hd
  conv_lhs => rw [h]
  exact fib_zmod_three_periodic.nat_mul (n / 8) (n % 8)

/-- The Pisano period modulo `3` is `pisanoPeriod 3 = 8`. -/
theorem pisanoPeriod_three : pisanoPeriod 3 = 8 := by
  refine le_antisymm (pisanoPeriod_le_of_zero_one (by decide) (by decide) (by decide)) ?_
  by_contra! hlt
  have hpos := pisanoPeriod_pos (p := 3) (by decide)
  have hk0 := fib_pisanoPeriod (p := 3) (by decide)
  have hk1 := fib_pisanoPeriod_add_one (p := 3) (by decide)
  have hcases :
      pisanoPeriod 3 = 1 ∨ pisanoPeriod 3 = 2 ∨ pisanoPeriod 3 = 3 ∨ pisanoPeriod 3 = 4 ∨
      pisanoPeriod 3 = 5 ∨ pisanoPeriod 3 = 6 ∨ pisanoPeriod 3 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h <;> rw [h] at hk0 hk1 <;> revert hk0 hk1 <;> decide

/-- Modulo `5`, the Fibonacci sequence `n ↦ (Nat.fib n : ZMod 5)` has period `20`. -/
theorem fib_zmod_five_periodic : Function.Periodic (fun n ↦ (Nat.fib n : ZMod 5)) 20 :=
  fib_zmod_periodic_of_zero_one (by decide) (by decide)

/-- Explicit values of `Nat.fib n` modulo `5` indexed by `n % 20`. -/
theorem fib_zmod_five_mod_twenty (n : ℕ) :
    (Nat.fib n : ZMod 5) = (Nat.fib (n % 20) : ZMod 5) := by
  have hd := Nat.mod_add_div n 20
  have h : n = n % 20 + (n / 20) * 20 := by linear_combination -hd
  conv_lhs => rw [h]
  exact fib_zmod_five_periodic.nat_mul (n / 20) (n % 20)

/-- The Pisano period modulo `5` is `pisanoPeriod 5 = 20`. -/
theorem pisanoPeriod_five : pisanoPeriod 5 = 20 := by
  refine le_antisymm (pisanoPeriod_le_of_zero_one (by decide) (by decide) (by decide)) ?_
  by_contra! hlt
  have hpos := pisanoPeriod_pos (p := 5) (by decide)
  have hk0 := fib_pisanoPeriod (p := 5) (by decide)
  have hk1 := fib_pisanoPeriod_add_one (p := 5) (by decide)
  interval_cases h : pisanoPeriod 5 <;> revert hk0 hk1 <;> decide

/-- `Nat.fib n` is divisible by `5` if and only if `n % 5 = 0`. -/
theorem five_dvd_fib_iff (n : ℕ) : 5 ∣ Nat.fib n ↔ n % 5 = 0 := by
  rw [← ZMod.natCast_eq_zero_iff, fib_zmod_five_mod_twenty]
  have hlt : n % 20 < 20 := Nat.mod_lt n (by decide)
  have hmod5 : n % 5 = (n % 20) % 5 := by omega
  rw [hmod5]
  interval_cases h : n % 20 <;> decide

/-- Fibonacci entry point for `p = 2`: `fibEntryPoint 2 = 3`. -/
theorem fibEntryPoint_two : fibEntryPoint 2 = 3 := by
  have hle : fibEntryPoint 2 ≤ 3 := fibEntryPoint_le_of_dvd (by decide) (by decide) (by decide)
  have hpos := fibEntryPoint_pos (p := 2) (by decide)
  have hdvd := dvd_fib_fibEntryPoint (p := 2) (by decide)
  interval_cases h : fibEntryPoint 2 <;> revert hdvd <;> decide

/-- Fibonacci entry point for `p = 3`: `fibEntryPoint 3 = 4`. -/
theorem fibEntryPoint_three : fibEntryPoint 3 = 4 := by
  have hle : fibEntryPoint 3 ≤ 4 := fibEntryPoint_le_of_dvd (by decide) (by decide) (by decide)
  have hpos := fibEntryPoint_pos (p := 3) (by decide)
  have hdvd := dvd_fib_fibEntryPoint (p := 3) (by decide)
  interval_cases h : fibEntryPoint 3 <;> revert hdvd <;> decide

/-- Fibonacci entry point for `p = 5`: `fibEntryPoint 5 = 5`. -/
theorem fibEntryPoint_five : fibEntryPoint 5 = 5 := by
  have hle : fibEntryPoint 5 ≤ 5 := fibEntryPoint_le_of_dvd (by decide) (by decide) (by decide)
  have hpos := fibEntryPoint_pos (p := 5) (by decide)
  have hdvd := dvd_fib_fibEntryPoint (p := 5) (by decide)
  interval_cases h : fibEntryPoint 5 <;> revert hdvd <;> decide

end SmallModuliCycles

end Papers.arxiv_1510_00318
