module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Armstrong, "Avoiding
   Contradictions in the Paradoxes, the Halting Problem, and Diagonalization", arXiv:1509.08003
   (revised 2015-09-26), https://arxiv.org/abs/1509.08003. Original paper copyright (c) 2015
   Timothy J. Armstrong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Cslib.Logics.Kleene.Basic
public import Mathlib.Computability.PartrecCode
public import Mathlib.Logic.Function.Basic

/-!
# Diagonalization: Refutation of Section 6 and Three-Valued Sequences

This module formalizes Section 6 (`sec:diagonalization`, `main.tex:321-347`, equations (18)-(19))
of Timothy J. Armstrong, *Avoiding Contradictions in the Paradoxes, the Halting Problem, and
Diagonalization* (`arXiv:1509.08003`).

## Formalization scope (refutation of total binary claims and sound three-valued analysis)

In Section 6, the paper examines Boolos, Burgess, and Jeffrey's (2007) diagonalization equation
`s_m(m) = 1 - s_m(m)` (eq. (18), `main.tex:335-338`, where `s_m(m)` takes value `0` or `1`) and
Turing's (1937, §8) equation `φ_K(K) = 1 - φ_K(K)` (eq. (19), `main.tex:343-346`), proposing that
both should be treated as infinitely recursive rather than contradictions.

Under the paper's own stated domain (`{0, 1}`-valued total sequences), both eq. (18) and eq. (19)
ARE genuine contradictions (`0 ≠ 1` and `1 ≠ 0`). This module:

1. **Formally refutes the Section 6 claims on eq. (18) and eq. (19)**
   (`not_exists_binary_self_complement`, `cantor_binary_diagonal_contradiction`,
   `turing_computable_binary_diagonal_contradiction`, `not_exists_computable_enum_total_binary`),
   and proves that even three-valued `{0, 1, r}`-digit sequences (`ℕ → Cslib.Logic.Kleene.Value`)
   remain uncountable (`cantor_uncountable_threeValued_sequences`).
2. **Formalizes the valid three-valued / partial content of Section 6**: over
   `Cslib.Logic.Kleene.Value` (`{0, 1, r}`), a sequence matrix CAN contain both its diagonal and
   Kleene anti-diagonal rows, necessarily placing the recursive digit `.unknown` on the diagonal
   (`threeValued_antiDiagonal_forces_unknown`, `sampleThreeValuedMatrix_spec`), and Turing's
   universal partial anti-diagonal machine genuinely diverges on its own code `K`
   (`turing_partial_universal_diagonal_diverges`).

## Main definitions

- `rotValue`: fixed-point-free 3-cycle on `Cslib.Logic.Kleene.Value`.
- `sampleThreeValuedMatrix`: explicit `{0, 1, r}`-valued matrix containing both its own diagonal
  row and its own Kleene anti-diagonal row alongside infinitely many binary rows.
- `turingPartialDiag`: universal partial anti-diagonal function `n ↦ 1 - eval (ofNat Code n) n`.

## Main results

- `not_exists_binary_self_complement`, `cantor_binary_diagonal_contradiction`,
  `cantor_surjective_recall`: formal refutation of the eq. (18) claim (`main.tex:335-338`).
- `turing_computable_binary_diagonal_contradiction`, `not_exists_computable_enum_total_binary`:
  formal refutation of the eq. (19) claim (`main.tex:340-347`).
- `cantor_uncountable_threeValued_sequences`: `ℕ → Value` is still uncountable despite the third
  digit `.unknown`.
- `threeValued_antiDiagonal_forces_unknown`, `sampleThreeValuedMatrix_spec`: valid three-valued
  anti-diagonal behavior (`main.tex:328-332`).
- `turing_partial_universal_diagonal_diverges`: Turing's partial diagonal computation diverges on
  its own code `K` (`main.tex:330`).
-/

public section

namespace Papers.arxiv_1509_08003

open Cslib.Logic.Kleene
open scoped Cslib.Logic.Kleene.Value
open Nat.Partrec (Code)

/-! ### Refutation of eq. (18): Cantor and Boolos-Burgess-Jeffrey (`main.tex:332-339`) -/

/-- **Refutation of the eq. (18) claim (`main.tex:335-338`)**: no binary digit `v ∈ {0, 1}`
satisfies
`v = 1 - v`. -/
theorem not_exists_binary_self_complement :
    ¬ ∃ v : ℕ, (v = 0 ∨ v = 1) ∧ v = 1 - v := by
  rintro ⟨v, hv | hv, heq⟩ <;> subst hv <;> simp at heq

/-- No Boolean value satisfies `b = !b`. -/
theorem not_exists_bool_self_neg : ¬ ∃ b : Bool, b = !b := by
  rintro ⟨b, hb⟩
  cases b <;> simp at hb

/-- **Refutation of Section 6 on Cantor's diagonal argument (`main.tex:332-339`, eq. (18))**:
for any enumeration `s : ℕ → ℕ → ℕ` of `{0, 1}`-valued sequences, the anti-diagonal sequence
`fun n ↦ 1 - s n n` is `{0, 1}`-valued and differs from every row `s m`. -/
theorem cantor_binary_diagonal_contradiction (s : ℕ → ℕ → ℕ)
    (hbin : ∀ i j, s i j = 0 ∨ s i j = 1) :
    (∀ n, 1 - s n n = 0 ∨ 1 - s n n = 1) ∧
    ∀ m, (fun n ↦ 1 - s n n) ≠ s m := by
  refine ⟨fun n ↦ ?_, fun m hm ↦ ?_⟩
  · rcases hbin n n with h0 | h1
    · right; simp [h0]
    · left; simp [h1]
  · have heq : s m m = 1 - s m m := (congr_fun hm m).symm
    exact not_exists_binary_self_complement ⟨s m m, hbin m m, heq⟩

/-- Upstream recall of Cantor's theorem (`Mathlib.Logic.Function.Basic`): no function `α → Set α`
is surjective. -/
theorem cantor_surjective_recall {α : Type*} (f : α → Set α) : ¬ Function.Surjective f :=
  Function.cantor_surjective f

/-- Uncountability of binary sequences `ℕ → Bool` (`main.tex:332-339`). -/
theorem cantor_uncountable_binary_sequences :
    ¬ ∃ s : ℕ → (ℕ → Bool), Function.Surjective s := by
  rintro ⟨s, hs⟩
  obtain ⟨m, hm⟩ := hs (fun n ↦ !(s n n))
  exact not_exists_bool_self_neg ⟨s m m, congr_fun hm m⟩

/-! ### Refutation of eq. (19): Turing's computable diagonalization (`main.tex:340-347`) -/

/-- **Refutation of Section 6 on Turing §8 (`main.tex:340-347`, eq. (19))**:
for any total computable enumeration `φ : ℕ → ℕ → ℕ` of `{0, 1}`-valued sequences, the
anti-diagonal sequence `fun n ↦ 1 - φ n n` is total computable and `{0, 1}`-valued, yet differs
from every row `φ K` (since `φ K K = 1 - φ K K` is a contradiction). -/
theorem turing_computable_binary_diagonal_contradiction (φ : ℕ → ℕ → ℕ)
    (hcomp : Computable₂ φ) (hbin : ∀ i j, φ i j = 0 ∨ φ i j = 1) :
    Computable (fun n ↦ 1 - φ n n) ∧
    (∀ n, 1 - φ n n = 0 ∨ 1 - φ n n = 1) ∧
    ∀ K, φ K ≠ (fun n ↦ 1 - φ n n) := by
  have hdiag : Computable (fun n : ℕ ↦ φ n n) := hcomp.comp Computable.id Computable.id
  have hsub : Computable (fun n : ℕ ↦ 1 - φ n n) :=
    Primrec.nat_sub.to_comp.comp (Computable.const 1) hdiag
  have hcantor := cantor_binary_diagonal_contradiction φ hbin
  exact ⟨hsub, hcantor.1, fun K hK ↦ hcantor.2 K hK.symm⟩

/-- No total computable function `φ : ℕ → ℕ → Bool` enumerates all total computable binary
sequences `ℕ → Bool` (`main.tex:340-347`, eq. (19)). -/
theorem not_exists_computable_enum_total_binary :
    ¬ ∃ φ : ℕ → ℕ → Bool, Computable₂ φ ∧
      ∀ f : ℕ → Bool, Computable f → ∃ K, φ K = f := by
  rintro ⟨φ, hcomp, henum⟩
  have hdiag : Computable (fun n : ℕ ↦ !(φ n n)) :=
    Primrec.not.to_comp.comp (hcomp.comp Computable.id Computable.id)
  obtain ⟨K, hK⟩ := henum (fun n ↦ !(φ n n)) hdiag
  exact not_exists_bool_self_neg ⟨φ K K, congr_fun hK K⟩

/-! ### Uncountability persists even with the third recursive digit `r` (`main.tex:328`) -/

/-- A fixed-point-free cyclic permutation on `Cslib.Logic.Kleene.Value`:
`false ↦ true ↦ unknown ↦ false`. -/
def rotValue : Value → Value
  | .false => .true
  | .true => .unknown
  | .unknown => .false

/-- `rotValue` has no fixed point on `Cslib.Logic.Kleene.Value`. -/
theorem rotValue_ne_self (v : Value) : rotValue v ≠ v := by
  cases v <;> decide

/-- Even after adjoining the third recursive digit `.unknown` ("r", `main.tex:328`), the space
`ℕ → Value` of three-valued sequences remains uncountable. -/
theorem cantor_uncountable_threeValued_sequences :
    ¬ ∃ S : ℕ → (ℕ → Value), Function.Surjective S := by
  rintro ⟨S, hS⟩
  obtain ⟨m, hm⟩ := hS (fun n ↦ rotValue (S n n))
  exact rotValue_ne_self (S m m) (congr_fun hm m).symm

/-! ### Valid three-valued diagonalization and Turing's partial diagonal machine -/

/-- **Valid three-valued anti-diagonal theorem (`main.tex:332`)**:
in any three-valued matrix `S : ℕ → ℕ → Value`, if row `m` equals the Kleene anti-diagonal
`fun n ↦ (S n n)ᶜ`, then its diagonal entry `S m m` MUST be the recursive digit `.unknown`. -/
theorem threeValued_antiDiagonal_forces_unknown (S : ℕ → ℕ → Value) {m : ℕ}
    (hm : ∀ n, S m n = (S n n)ᶜ) : S m m = .unknown := by
  have heq : S m m = (S m m)ᶜ := hm m
  cases h : S m m <;> simp [h] at heq ⊢

/-- Diagonal profile used to construct `sampleThreeValuedMatrix`. -/
def sampleDiagProfile : ℕ → Value
  | 0 => .false
  | 1 => .true
  | 2 => .unknown
  | 3 => .true
  | 4 => .unknown
  | n + 5 => Value.ofBool (n % 2 == 0)

/-- Concrete `{0, 1, r}`-valued matrix containing both its own Kleene anti-diagonal (row `2`,
starting `1, 0, r, 0, r, ...`, cf. `main.tex:328`) and its own diagonal (row `4`), together with
infinitely many classical binary rows (`0`, `1`, `3`, and all `n ≥ 5`). -/
def sampleThreeValuedMatrix (i j : ℕ) : Value :=
  if i = 2 then (sampleDiagProfile j)ᶜ
  else if i = 4 then sampleDiagProfile j
  else sampleDiagProfile i

/-- Every diagonal entry of `sampleThreeValuedMatrix` equals `sampleDiagProfile`. -/
theorem sampleThreeValuedMatrix_diag (i : ℕ) :
    sampleThreeValuedMatrix i i = sampleDiagProfile i := by
  unfold sampleThreeValuedMatrix
  split_ifs with h2 h4
  · subst h2; rfl
  · subst h4; rfl
  · rfl

/-- Non-vacuity and specification of `sampleThreeValuedMatrix` (`main.tex:328, 332`):
row `2` is the exact Kleene anti-diagonal (acquiring `.unknown` at `(2, 2)` while beginning
`.true, .false, .unknown, .false`), row `4` is the exact diagonal (acquiring `.unknown` at
`(4, 4)`), and rows `0`, `1`, `3`, and `n + 5` are classical definite binary sequences. -/
theorem sampleThreeValuedMatrix_spec :
    (∀ n, sampleThreeValuedMatrix 2 n = (sampleThreeValuedMatrix n n)ᶜ) ∧
    (∀ n, sampleThreeValuedMatrix 4 n = sampleThreeValuedMatrix n n) ∧
    sampleThreeValuedMatrix 2 0 = .true ∧
    sampleThreeValuedMatrix 2 1 = .false ∧
    sampleThreeValuedMatrix 2 2 = .unknown ∧
    sampleThreeValuedMatrix 2 3 = .false ∧
    sampleThreeValuedMatrix 4 4 = .unknown ∧
    (∀ n j, sampleThreeValuedMatrix (n + 5) j = Value.ofBool (n % 2 == 0)) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, rfl, rfl, rfl, rfl, rfl, fun n j ↦ ?_⟩
  · rw [sampleThreeValuedMatrix_diag]
    rfl
  · rw [sampleThreeValuedMatrix_diag]
    rfl
  · unfold sampleThreeValuedMatrix
    have h2 : n + 5 ≠ 2 := by omega
    have h4 : n + 5 ≠ 4 := by omega
    simp [h2, h4, sampleDiagProfile]

/-- Turing's §8 universal partial anti-diagonal function (`main.tex:330, 343`): on input `n`,
simulate program number `n` on `n` and return `1 - v` if it terminates with output `v`. -/
def turingPartialDiag (n : ℕ) : Part ℕ :=
  ((Denumerable.ofNat Code n).eval n).map fun v ↦ 1 - v

/-- `turingPartialDiag` is partial recursive (`Nat.Partrec`). -/
theorem turingPartialDiag_partrec : Nat.Partrec turingPartialDiag := by
  have hofNat : Computable (Denumerable.ofNat Code) := Computable.ofNat Code
  have heval : Partrec (fun n : ℕ ↦ (Denumerable.ofNat Code n).eval n) :=
    Code.eval_part.comp hofNat Computable.id
  have hsub : Computable₂ (fun (_ : ℕ) (v : ℕ) ↦ 1 - v) :=
    Primrec.nat_sub.to_comp.comp (Computable.const 1) Computable.snd
  have hmap : Partrec (fun n : ℕ ↦ ((Denumerable.ofNat Code n).eval n).bind
      fun v ↦ Part.some (1 - v)) :=
    Partrec.bind heval hsub.partrec₂
  refine Partrec.nat_iff.mp (hmap.of_eq fun n ↦ ?_)
  unfold turingPartialDiag
  ext u
  simp [Part.mem_bind_iff, Part.mem_map_iff, eq_comm]

/-- **Valid partial diagonalization theorem for Turing §8 (`main.tex:330`)**:
`turingPartialDiag` has a program code `K : Code`, and on its own program number
`encode K` its computation necessarily diverges (infinite recursion / recursive digit `.unknown`),
preventing `K` from defining a total computable binary sequence. -/
theorem turing_partial_universal_diagonal_diverges :
    ∃ K : Code, K.eval = turingPartialDiag ∧ ¬ (K.eval (Encodable.encode K)).Dom := by
  obtain ⟨K, hK⟩ := Code.exists_code.mp turingPartialDiag_partrec
  refine ⟨K, hK, ?_⟩
  intro hdom
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
  have hv' : v ∈ turingPartialDiag (Encodable.encode K) := hK ▸ hv
  unfold turingPartialDiag at hv'
  rw [Denumerable.ofNat_encode, Part.mem_map_iff] at hv'
  rcases hv' with ⟨u, hu, huv⟩
  have hu_eq : u = v := Part.mem_unique hu hv
  subst hu_eq
  omega

end Papers.arxiv_1509_08003
