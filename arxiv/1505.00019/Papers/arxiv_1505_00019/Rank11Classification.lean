module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Zolotov, "Another Solution to the
   Thue Problem of Non-Repeating Words", arXiv:1505.00019v1, https://arxiv.org/abs/1505.00019v1.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1505_00019.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-!
# Rank-`11` Squarefree Ternary Morphisms and Two-Orbit Classification

This module formalizes the Section 9 Proposition and Appendix (B) of Boris Zolotov,
*"Another Solution to the Thue Problem of Non-Repeating Words"* (`arXiv:1505.00019v1`):

1. **Synchronizing rank-`11` generators (`rank11Gen1`, `rank11Gen2`)**: explicit `11`-uniform
   ternary morphisms over `Fin 3` (`0, 1, 2` representing `1, 2, 3`), proved squarefree via
   `TauCeti.UniformMorphism.isSquarefree_of_synchronizing` with synchronization window pairs
   `(S₁, S₂) = (5, 6)` (`isSquarefree_rank11Gen1`) and `(S₁, S₂) = (6, 7)`
   (`isSquarefree_rank11Gen2`), together with infinite squarefree fixed points at `0`
   (`isSquarefreeInf_fixedPoint_rank11Gen1`, `isSquarefreeInf_fixedPoint_rank11Gen2`).
2. **Symmetry-orbit operations (`applySymmetry`, `InSymmetryOrbit`)**: action of output alphabet
   permutations `permLeft`, input alphabet permutations `permRight`, and reversal `revMorphism`
   on uniform morphisms, preserving `IsSquarefree`.
3. **Appendix (B) table and two-orbit structure (`appendixBRank11`,
   `mem_appendixBRank11_iff_orbits`, `isSquarefree_of_mem_appendixBRank11`)**: exact `144`-triple
   list from Appendix (B), verification that `rank11Gen1` and `rank11Gen2` generate two disjoint
   `72`-element symmetry orbits whose union is `appendixBRank11`, and proof that every morphism
   represented in `appendixBRank11` is squarefree and non-cyclic.

## Main declarations

- `uniformMorphismEquivFun`, `blockTriple`, `blockTriple_injective`.
- `rank11Gen1`, `wordBlock_rank11Gen1`, `isProlongable_rank11Gen1`, `isSquarefree_rank11Gen1`,
  `isSquarefreeInf_fixedPoint_rank11Gen1`.
- `rank11Gen2`, `wordBlock_rank11Gen2`, `isProlongable_rank11Gen2`, `isSquarefree_rank11Gen2`,
  `isSquarefreeInf_fixedPoint_rank11Gen2`.
- `applySymmetry`, `InSymmetryOrbit`, `isSquarefree_applySymmetry`,
  `InSymmetryOrbit.isSquarefree`.
- `appendixBRank11`, `length_appendixBRank11`, `nodup_appendixBRank11`,
  `mem_appendixBRank11_iff_orbits`, `disjoint_orbits_rank11Gen`,
  `card_orbit_rank11Gen1`, `card_orbit_rank11Gen2`,
  `isSquarefree_of_mem_appendixBRank11`, `not_isCyclic_of_mem_appendixBRank11`.

## Source correspondence

- **Section 9, Proposition** — `rank11Gen1`, `rank11Gen2`, `isSquarefree_rank11Gen1`,
  `isSquarefree_rank11Gen2`, `InSymmetryOrbit`, `mem_appendixBRank11_iff_orbits`,
  `disjoint_orbits_rank11Gen`, `card_orbit_rank11Gen1`, `card_orbit_rank11Gen2`.
- **Appendix (B)** — `appendixBRank11`, `length_appendixBRank11`, `nodup_appendixBRank11`,
  `isSquarefree_of_mem_appendixBRank11`.
-/

public section

namespace Papers.arxiv_1505_00019

section Rank11GeneratorsAndAppendixB

/-- Equivalence between `TauCeti.UniformMorphism L α` and its underlying block map
`α → Fin L → α`. -/
def uniformMorphismEquivFun (L : ℕ) (α : Type*) :
    TauCeti.UniformMorphism L α ≃ (α → Fin L → α) where
  toFun φ := φ.block
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite-type instance on `TauCeti.UniformMorphism L α` over a finite alphabet `α`. -/
scoped instance instFintypeUniformMorphism (L : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype (TauCeti.UniformMorphism L α) :=
  Fintype.ofEquiv (α → Fin L → α) (uniformMorphismEquivFun L α).symm

/-- Decidable equality on `TauCeti.UniformMorphism L α` over a decidable finite alphabet `α`. -/
scoped instance instDecidableEqUniformMorphism (L : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    DecidableEq (TauCeti.UniformMorphism L α) :=
  fun φ ψ ↦ decidable_of_iff (φ.block = ψ.block)
    ⟨TauCeti.UniformMorphism.ext, congrArg TauCeti.UniformMorphism.block⟩

/-- The ordered triple of single-letter image words `(φ.wordBlock 0, φ.wordBlock 1, φ.wordBlock 2)`
for an `L`-uniform ternary morphism `φ`. -/
def blockTriple {L : ℕ} (φ : TauCeti.UniformMorphism L (Fin 3)) :
    List (Fin 3) × List (Fin 3) × List (Fin 3) :=
  (φ.wordBlock 0, φ.wordBlock 1, φ.wordBlock 2)

lemma blockTriple_def {L : ℕ} (φ : TauCeti.UniformMorphism L (Fin 3)) :
    blockTriple φ = (φ.wordBlock 0, φ.wordBlock 1, φ.wordBlock 2) := by rfl

/-- Two `L`-uniform ternary morphisms with equal `blockTriple` are equal. -/
theorem blockTriple_injective {L : ℕ} :
    Function.Injective (blockTriple (L := L)) := by
  intro φ ψ h
  have h0 : φ.wordBlock 0 = ψ.wordBlock 0 := congrArg Prod.fst h
  have h1 : φ.wordBlock 1 = ψ.wordBlock 1 := congrArg (Prod.fst ∘ Prod.snd) h
  have h2 : φ.wordBlock 2 = ψ.wordBlock 2 := congrArg (Prod.snd ∘ Prod.snd) h
  have hwb : ∀ a : Fin 3, φ.wordBlock a = ψ.wordBlock a := by
    intro a; fin_cases a <;> assumption
  refine TauCeti.UniformMorphism.ext (funext fun a ↦ funext fun d ↦ ?_)
  have hget := congrArg (fun l ↦ l[d.1]?) (hwb a)
  have hd1 : d.1 < (φ.wordBlock a).length := by simp
  have hd2 : d.1 < (ψ.wordBlock a).length := by simp
  rw [List.getElem?_eq_getElem hd1, List.getElem?_eq_getElem hd2,
    φ.getElem_wordBlock, ψ.getElem_wordBlock, Option.some.injEq] at hget
  exact hget

private def gen1Blk : Fin 3 → List (Fin 3)
  | 0 => [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2]
  | 1 => [0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2]
  | 2 => [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2]

private lemma length_gen1Blk (a : Fin 3) : (gen1Blk a).length = 11 := by
  fin_cases a <;> rfl

/-- First rank-`11` squarefree generator `φ₁` from Section 9 Proposition:
- `0 ↦ 01020121012` (`1 ↦ 12131232123`),
- `1 ↦ 02101210212` (`2 ↦ 13212321323`),
- `2 ↦ 02102010212` (`3 ↦ 13213121323`). -/
def rank11Gen1 : TauCeti.UniformMorphism 11 (Fin 3) where
  block a d := (gen1Blk a)[d.1]'(by rw [length_gen1Blk]; exact d.2)

private lemma wordBlock_rank11Gen1_eq (a : Fin 3) : rank11Gen1.wordBlock a = gen1Blk a := by
  refine List.ext_getElem (by rw [rank11Gen1.length_wordBlock, length_gen1Blk]) fun i hi _ ↦ ?_
  rw [rank11Gen1.getElem_wordBlock]
  simp only [rank11Gen1]

/-- Explicit single-letter block formula for `rank11Gen1`. -/
@[simp, grind =]
lemma wordBlock_rank11Gen1 (a : Fin 3) :
    rank11Gen1.wordBlock a = match a with
      | 0 => [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2]
      | 1 => [0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2]
      | 2 => [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2] := by
  rw [wordBlock_rank11Gen1_eq]
  fin_cases a <;> rfl

/-- `rank11Gen1` is prolongable at `0 : Fin 3`. -/
lemma isProlongable_rank11Gen1 : rank11Gen1.IsProlongable 0 := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]
  rfl

private lemma gen1_sync_pref :
    ∀ a b c : Fin 3, ∀ off : Fin 11,
      ((gen1Blk a ++ gen1Blk b).drop off.1).take 5 = (gen1Blk c).take 5 →
        off.1 = 0 ∧ a = c := by decide

private lemma gen1_sync_suf :
    ∀ a b c : Fin 3, ∀ off : Fin 11,
      ((gen1Blk a ++ gen1Blk b).drop (off.1 + 1)).take 6 = (gen1Blk c).drop (11 - 6) →
        off.1 + 1 = 11 - 6 ∧ a = c := by decide

private lemma gen1_sep :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → ∀ r : Fin 11, 0 < r.1 →
      ¬ ((gen1Blk a).drop r.1 = (gen1Blk b).drop r.1 ∧
          (gen1Blk b).take r.1 = (gen1Blk c).take r.1) := by decide

private lemma gen1_sf_1 : ∀ a : Fin 3, List.isSquarefreeFast (gen1Blk a) = true := by decide
private lemma gen1_sf_2 :
    ∀ a b : Fin 3, a ≠ b → List.isSquarefreeFast (gen1Blk a ++ gen1Blk b) = true := by decide
private lemma gen1_sf_3 :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c →
      List.isSquarefreeFast (gen1Blk a ++ gen1Blk b ++ gen1Blk c) = true := by decide

private lemma sf3_of_blk {L : ℕ} (φ : TauCeti.UniformMorphism L (Fin 3))
    (blk : Fin 3 → List (Fin 3)) (hwb : ∀ a, φ.wordBlock a = blk a)
    (h1 : ∀ a, List.isSquarefreeFast (blk a) = true)
    (h2 : ∀ a b, a ≠ b → List.isSquarefreeFast (blk a ++ blk b) = true)
    (h3 : ∀ a b c, a ≠ b → b ≠ c → List.isSquarefreeFast (blk a ++ blk b ++ blk c) = true) :
    ∀ u : List (Fin 3), u.length ≤ 3 → u.IsSquarefreeWord → (φ.expandWord u).IsSquarefreeWord := by
  intro u hlen hu
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp
  · rw [φ.expandWord_singleton, hwb]
    exact (List.isSquarefreeFast_eq_true_iff _).mp (h1 a)
  · have hab : a ≠ b := fun h ↦ hu [a, a] ⟨[], [], h ▸ rfl⟩ ⟨[a], by simp, rfl⟩
    rw [φ.expandWord_cons, φ.expandWord_singleton, hwb, hwb]
    exact (List.isSquarefreeFast_eq_true_iff _).mp (h2 a b hab)
  · rcases rest with _ | ⟨_, _⟩
    · have hab : a ≠ b := fun h ↦ hu [a, a] ⟨[], [c], h ▸ rfl⟩ ⟨[a], by simp, rfl⟩
      have hbc : b ≠ c := fun h ↦ hu [b, b] ⟨[a], [], h ▸ rfl⟩ ⟨[b], by simp, rfl⟩
      rw [φ.expandWord_cons, φ.expandWord_cons, φ.expandWord_singleton, hwb, hwb, hwb,
        ← List.append_assoc]
      exact (List.isSquarefreeFast_eq_true_iff _).mp (h3 a b c hab hbc)
    · simp at hlen; omega

/-- **Section 9 Proposition (generator 1)**: `rank11Gen1` is a squarefree `11`-uniform morphism on
`Fin 3`. -/
theorem isSquarefree_rank11Gen1 : rank11Gen1.IsSquarefree :=
  TauCeti.UniformMorphism.isSquarefree_of_synchronizing rank11Gen1
    (S₁ := 5) (S₂ := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun a b c off ↦ by
      rw [wordBlock_rank11Gen1_eq, wordBlock_rank11Gen1_eq, wordBlock_rank11Gen1_eq]
      exact gen1_sync_pref a b c off)
    (fun a b c off ↦ by
      rw [wordBlock_rank11Gen1_eq, wordBlock_rank11Gen1_eq, wordBlock_rank11Gen1_eq]
      exact gen1_sync_suf a b c off)
    (fun a b c hab hbc r hr ↦ by
      rw [wordBlock_rank11Gen1_eq, wordBlock_rank11Gen1_eq, wordBlock_rank11Gen1_eq]
      exact gen1_sep a b c hab hbc r hr)
    (sf3_of_blk rank11Gen1 gen1Blk wordBlock_rank11Gen1_eq gen1_sf_1 gen1_sf_2 gen1_sf_3)

/-- The infinite fixed point `rank11Gen1.fixedPoint 0` is squarefree. -/
theorem isSquarefreeInf_fixedPoint_rank11Gen1 :
    List.IsSquarefreeInf (rank11Gen1.fixedPoint 0) :=
  TauCeti.UniformMorphism.isSquarefreeInf_fixedPoint rank11Gen1 (by decide)
    isProlongable_rank11Gen1 isSquarefree_rank11Gen1

private def gen2Blk : Fin 3 → List (Fin 3)
  | 0 => [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2]
  | 1 => [0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2]
  | 2 => [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2]

private lemma length_gen2Blk (a : Fin 3) : (gen2Blk a).length = 11 := by
  fin_cases a <;> rfl

/-- Second rank-`11` squarefree generator `φ₂` from Section 9 Proposition:
- `0 ↦ 01202120102` (`1 ↦ 12313231213`),
- `1 ↦ 01210120102` (`2 ↦ 12321231213`),
- `2 ↦ 12021012102` (`3 ↦ 23132123213`). -/
def rank11Gen2 : TauCeti.UniformMorphism 11 (Fin 3) where
  block a d := (gen2Blk a)[d.1]'(by rw [length_gen2Blk]; exact d.2)

private lemma wordBlock_rank11Gen2_eq (a : Fin 3) : rank11Gen2.wordBlock a = gen2Blk a := by
  refine List.ext_getElem (by rw [rank11Gen2.length_wordBlock, length_gen2Blk]) fun i hi _ ↦ ?_
  rw [rank11Gen2.getElem_wordBlock]
  simp only [rank11Gen2]

/-- Explicit single-letter block formula for `rank11Gen2`. -/
@[simp, grind =]
lemma wordBlock_rank11Gen2 (a : Fin 3) :
    rank11Gen2.wordBlock a = match a with
      | 0 => [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2]
      | 1 => [0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2]
      | 2 => [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2] := by
  rw [wordBlock_rank11Gen2_eq]
  fin_cases a <;> rfl

/-- `rank11Gen2` is prolongable at `0 : Fin 3`. -/
lemma isProlongable_rank11Gen2 : rank11Gen2.IsProlongable 0 := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]
  rfl

private lemma gen2_sync_pref :
    ∀ a b c : Fin 3, ∀ off : Fin 11,
      ((gen2Blk a ++ gen2Blk b).drop off.1).take 6 = (gen2Blk c).take 6 →
        off.1 = 0 ∧ a = c := by decide

private lemma gen2_sync_suf :
    ∀ a b c : Fin 3, ∀ off : Fin 11,
      ((gen2Blk a ++ gen2Blk b).drop (off.1 + 1)).take 7 = (gen2Blk c).drop (11 - 7) →
        off.1 + 1 = 11 - 7 ∧ a = c := by decide

private lemma gen2_sep :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → ∀ r : Fin 11, 0 < r.1 →
      ¬ ((gen2Blk a).drop r.1 = (gen2Blk b).drop r.1 ∧
          (gen2Blk b).take r.1 = (gen2Blk c).take r.1) := by decide

private lemma gen2_sf_1 : ∀ a : Fin 3, List.isSquarefreeFast (gen2Blk a) = true := by decide
private lemma gen2_sf_2 :
    ∀ a b : Fin 3, a ≠ b → List.isSquarefreeFast (gen2Blk a ++ gen2Blk b) = true := by decide
private lemma gen2_sf_3 :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c →
      List.isSquarefreeFast (gen2Blk a ++ gen2Blk b ++ gen2Blk c) = true := by decide

/-- **Section 9 Proposition (generator 2)**: `rank11Gen2` is a squarefree `11`-uniform morphism on
`Fin 3`. -/
theorem isSquarefree_rank11Gen2 : rank11Gen2.IsSquarefree :=
  TauCeti.UniformMorphism.isSquarefree_of_synchronizing rank11Gen2
    (S₁ := 6) (S₂ := 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun a b c off ↦ by
      rw [wordBlock_rank11Gen2_eq, wordBlock_rank11Gen2_eq, wordBlock_rank11Gen2_eq]
      exact gen2_sync_pref a b c off)
    (fun a b c off ↦ by
      rw [wordBlock_rank11Gen2_eq, wordBlock_rank11Gen2_eq, wordBlock_rank11Gen2_eq]
      exact gen2_sync_suf a b c off)
    (fun a b c hab hbc r hr ↦ by
      rw [wordBlock_rank11Gen2_eq, wordBlock_rank11Gen2_eq, wordBlock_rank11Gen2_eq]
      exact gen2_sep a b c hab hbc r hr)
    (sf3_of_blk rank11Gen2 gen2Blk wordBlock_rank11Gen2_eq gen2_sf_1 gen2_sf_2 gen2_sf_3)

/-- The infinite fixed point `rank11Gen2.fixedPoint 0` is squarefree. -/
theorem isSquarefreeInf_fixedPoint_rank11Gen2 :
    List.IsSquarefreeInf (rank11Gen2.fixedPoint 0) :=
  TauCeti.UniformMorphism.isSquarefreeInf_fixedPoint rank11Gen2 (by decide)
    isProlongable_rank11Gen2 isSquarefree_rank11Gen2

/-- Combined symmetry transformation `(σ₁, σ₂, rev)` acting on an `L`-uniform morphism `φ` by
`permRight (permLeft σ₁ φ) σ₂`, followed by `revMorphism` when `rev = true`. -/
def applySymmetry {L : ℕ} {α : Type*} (σ₁ σ₂ : Equiv.Perm α) (rev : Bool)
    (φ : TauCeti.UniformMorphism L α) : TauCeti.UniformMorphism L α :=
  if rev then revMorphism (permRight (permLeft σ₁ φ) σ₂) else permRight (permLeft σ₁ φ) σ₂

lemma applySymmetry_def {L : ℕ} {α : Type*} (σ₁ σ₂ : Equiv.Perm α) (rev : Bool)
    (φ : TauCeti.UniformMorphism L α) :
    applySymmetry σ₁ σ₂ rev φ =
      if rev then revMorphism (permRight (permLeft σ₁ φ) σ₂)
      else permRight (permLeft σ₁ φ) σ₂ := by rfl

/-- `ψ` lies in the Section 9 symmetry orbit of `φ` if `ψ = applySymmetry σ₁ σ₂ rev φ` for some
output permutation `σ₁`, input permutation `σ₂`, and optional reversal flag `rev`. -/
def InSymmetryOrbit {L : ℕ} {α : Type*} (φ ψ : TauCeti.UniformMorphism L α) : Prop :=
  ∃ (σ₁ σ₂ : Equiv.Perm α) (rev : Bool), ψ = applySymmetry σ₁ σ₂ rev φ

lemma inSymmetryOrbit_def {L : ℕ} {α : Type*} (φ ψ : TauCeti.UniformMorphism L α) :
    InSymmetryOrbit φ ψ =
      ∃ (σ₁ σ₂ : Equiv.Perm α) (rev : Bool), ψ = applySymmetry σ₁ σ₂ rev φ := by rfl

/-- `applySymmetry` preserves `IsSquarefree`. -/
theorem isSquarefree_applySymmetry {L : ℕ} {α : Type*} (σ₁ σ₂ : Equiv.Perm α) (rev : Bool)
    {φ : TauCeti.UniformMorphism L α} (hφ : φ.IsSquarefree) :
    (applySymmetry σ₁ σ₂ rev φ).IsSquarefree := by
  cases rev with
  | false => exact isSquarefree_permRight σ₂ (isSquarefree_permLeft σ₁ hφ)
  | true => exact isSquarefree_revMorphism (isSquarefree_permRight σ₂ (isSquarefree_permLeft σ₁ hφ))

/-- Any morphism in the symmetry orbit of a squarefree morphism is squarefree. -/
theorem InSymmetryOrbit.isSquarefree {L : ℕ} {α : Type*} {φ ψ : TauCeti.UniformMorphism L α}
    (horb : InSymmetryOrbit φ ψ) (hφ : φ.IsSquarefree) : ψ.IsSquarefree := by
  rcases horb with ⟨σ₁, σ₂, rev, rfl⟩
  exact isSquarefree_applySymmetry σ₁ σ₂ rev hφ

private def appendixBChunk0 : List (List (Fin 3) × List (Fin 3) × List (Fin 3)) := [
  ([0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2],
    [0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2], [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2]),
  ([0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2],
    [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2], [0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2]),
  ([0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2],
    [0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2], [0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2]),
  ([0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2],
    [0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2], [0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2]),
  ([0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2],
    [0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2], [0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2]),
  ([0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2],
    [0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2], [0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2]),
  ([0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1],
    [0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1], [0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1]),
  ([0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1],
    [0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1], [0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1]),
  ([0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2],
    [0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2], [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2]),
  ([0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2],
    [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1]),
  ([0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2],
    [0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1], [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1]),
  ([0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2],
    [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2], [0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2]),
  ([0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1],
    [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1], [0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1]),
  ([0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1],
    [0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1], [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1]),
  ([0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2],
    [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2], [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2]),
  ([0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2],
    [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2], [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2]),
  ([0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2],
    [0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2], [0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2]),
  ([0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2],
    [0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2], [0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2]),
  ([0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1],
    [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2], [0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1]),
  ([0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1],
    [0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1], [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2]),
  ([0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1],
    [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1], [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1]),
  ([0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1],
    [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1], [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]),
  ([0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1],
    [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2], [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1]),
  ([0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1],
    [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1], [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2]),
  ([0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1],
    [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1], [0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1]),
  ([0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1],
    [0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1], [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1]),
  ([0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1],
    [0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1], [0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1]),
  ([0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1],
    [0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1], [0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1]),
  ([0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1],
    [0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1], [0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1]),
  ([0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1],
    [0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1], [0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1]),
  ([0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1],
    [0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2], [0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2]),
  ([0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1],
    [0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2], [0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2]),
  ([0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1],
    [0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1], [2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1]),
  ([0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1],
    [2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1], [0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1]),
  ([0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2],
    [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2], [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2]),
  ([0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2],
    [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2], [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2])
]

private def appendixBChunk1 : List (List (Fin 3) × List (Fin 3) × List (Fin 3)) := [
  ([0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2],
    [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2], [0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2]),
  ([0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2],
    [0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2], [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2]),
  ([0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2],
    [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1], [0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2]),
  ([0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2],
    [0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2], [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1]),
  ([0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2],
    [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2], [1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2]),
  ([0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2],
    [1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2], [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2]),
  ([0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2],
    [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1], [0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2]),
  ([0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2],
    [0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2], [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1]),
  ([0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1],
    [0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1], [0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1]),
  ([0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1],
    [0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1], [0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1]),
  ([0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1],
    [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1], [2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1]),
  ([0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1],
    [2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1], [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1]),
  ([1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2],
    [1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2], [1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2]),
  ([1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2],
    [1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2], [1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2]),
  ([1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2],
    [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2], [1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2]),
  ([1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2],
    [1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2], [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]),
  ([1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2],
    [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2], [1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2]),
  ([1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2],
    [1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2], [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]),
  ([1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2],
    [0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2], [1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2]),
  ([1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2],
    [1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2], [0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2]),
  ([1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2],
    [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2], [1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2]),
  ([1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2],
    [1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2], [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]),
  ([1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0],
    [1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0], [1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2]),
  ([1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0],
    [1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2], [1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0]),
  ([1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0],
    [1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0], [1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2]),
  ([1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0],
    [1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2], [1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0]),
  ([1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0],
    [2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0], [2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0]),
  ([1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0],
    [2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0], [2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0]),
  ([1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0],
    [1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0], [1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0]),
  ([1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0],
    [1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0], [1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0]),
  ([1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2],
    [0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2], [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2]),
  ([1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2],
    [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2], [0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2]),
  ([1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2],
    [1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0], [1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0]),
  ([1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2],
    [1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0], [1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0]),
  ([1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0],
    [1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0], [1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0]),
  ([1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0],
    [1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0], [1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0])
]

private def appendixBChunk2 : List (List (Fin 3) × List (Fin 3) × List (Fin 3)) := [
  ([1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2],
    [1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2], [1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2]),
  ([1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2],
    [1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2], [1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2]),
  ([1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0],
    [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2], [1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]),
  ([1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0],
    [1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2], [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2]),
  ([1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0],
    [1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0], [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0]),
  ([1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0],
    [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0], [1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0]),
  ([1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2],
    [1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2], [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]),
  ([1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2],
    [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2], [1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2]),
  ([1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2],
    [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2], [0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2]),
  ([1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2],
    [0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2], [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2]),
  ([1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2],
    [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0], [1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]),
  ([1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2],
    [1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2], [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0]),
  ([1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2],
    [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0], [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2]),
  ([1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2],
    [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2], [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0]),
  ([1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0],
    [1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0], [1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0]),
  ([1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0],
    [1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0], [1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0]),
  ([1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0],
    [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0], [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0]),
  ([1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0],
    [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0], [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0]),
  ([1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0],
    [1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0], [1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0]),
  ([1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0],
    [1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0], [1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0]),
  ([1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0],
    [1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0], [1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0]),
  ([1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0],
    [1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0], [1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0]),
  ([1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0],
    [1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0], [1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0]),
  ([1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0],
    [1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0], [1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0]),
  ([2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1],
    [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1], [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1]),
  ([2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1],
    [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1], [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1]),
  ([2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1],
    [2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1], [2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1]),
  ([2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1],
    [2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1], [2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1]),
  ([2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0],
    [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0], [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1]),
  ([2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0],
    [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1], [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0]),
  ([2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0],
    [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0], [1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0]),
  ([2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0],
    [1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0], [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0]),
  ([2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0],
    [2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0], [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1]),
  ([2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0],
    [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1], [2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0]),
  ([2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0],
    [2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0], [2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0]),
  ([2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0],
    [2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0], [2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0])
]

private def appendixBChunk3 : List (List (Fin 3) × List (Fin 3) × List (Fin 3)) := [
  ([2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0],
    [2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0], [2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0]),
  ([2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0],
    [2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0], [2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0]),
  ([2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1],
    [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1], [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]),
  ([2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1],
    [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1], [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1]),
  ([2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1],
    [2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0], [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0]),
  ([2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1],
    [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0], [2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0]),
  ([2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1],
    [2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1], [2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1]),
  ([2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1],
    [2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1], [2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1]),
  ([2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1],
    [2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1], [2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1]),
  ([2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1],
    [2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1], [2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1]),
  ([2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1],
    [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1], [2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1]),
  ([2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1],
    [2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1], [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]),
  ([2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1],
    [2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1], [2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0]),
  ([2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1],
    [2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0], [2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1]),
  ([2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1],
    [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1], [0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1]),
  ([2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1],
    [0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1], [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1]),
  ([2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1],
    [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1], [2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0]),
  ([2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1],
    [2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0], [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]),
  ([2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0],
    [2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0], [2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0]),
  ([2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0],
    [2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0], [2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]),
  ([2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0],
    [1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0], [2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0]),
  ([2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0],
    [2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0], [1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0]),
  ([2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1],
    [2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1], [2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1]),
  ([2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1],
    [2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1], [2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1]),
  ([2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0],
    [1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0], [2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0]),
  ([2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0],
    [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1], [2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1]),
  ([2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0],
    [2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1], [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]),
  ([2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0],
    [2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0], [1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0]),
  ([2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1],
    [2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1], [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]),
  ([2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1],
    [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1], [2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1]),
  ([2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0],
    [2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0], [2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0]),
  ([2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0],
    [2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0], [2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0]),
  ([2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0],
    [2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0], [2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]),
  ([2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0],
    [2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0], [2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0]),
  ([2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0],
    [2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0], [2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0]),
  ([2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0],
    [2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0], [2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0])
]

/-- Exact `144`-element table of rank-`11` squarefree ternary morphisms from Appendix (B) of
`arXiv:1505.00019` (with `1, 2, 3` encoded as `0, 1, 2 : Fin 3`). -/
def appendixBRank11 : List (List (Fin 3) × List (Fin 3) × List (Fin 3)) :=
  (appendixBChunk0 ++ appendixBChunk1) ++ (appendixBChunk2 ++ appendixBChunk3)

private lemma appendixBRank11_eq_chunks :
    appendixBRank11 =
      (appendixBChunk0 ++ appendixBChunk1) ++ (appendixBChunk2 ++ appendixBChunk3) := rfl

/-- Appendix (B) lists `144` triples. -/
theorem length_appendixBRank11 : appendixBRank11.length = 144 := by
  rw [appendixBRank11_eq_chunks]; rfl

private lemma nodup_chunk01 : (appendixBChunk0 ++ appendixBChunk1).Nodup := by decide
private lemma nodup_chunk23 : (appendixBChunk2 ++ appendixBChunk3).Nodup := by decide
private lemma disj_chunk01_23 :
    ∀ t ∈ appendixBChunk0 ++ appendixBChunk1, t ∉ appendixBChunk2 ++ appendixBChunk3 := by decide

/-- All `144` triples in `appendixBRank11` are pairwise distinct. -/
theorem nodup_appendixBRank11 : appendixBRank11.Nodup := by
  rw [appendixBRank11_eq_chunks]
  exact List.nodup_append.mpr
    ⟨nodup_chunk01, nodup_chunk23, fun a ha b hb hab ↦ disj_chunk01_23 a ha (hab ▸ hb)⟩

private def permFun : Fin 6 → Fin 3 → Fin 3
  | 0 => fun x ↦ x
  | 1 => fun | 0 => 1 | 1 => 0 | 2 => 2
  | 2 => fun | 0 => 2 | 1 => 1 | 2 => 0
  | 3 => fun | 0 => 0 | 1 => 2 | 2 => 1
  | 4 => fun | 0 => 1 | 1 => 2 | 2 => 0
  | 5 => fun | 0 => 2 | 1 => 0 | 2 => 1

private def permInvIdx : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4

private lemma permFun_left_inv :
    ∀ k : Fin 6, ∀ x : Fin 3, permFun (permInvIdx k) (permFun k x) = x := by decide

private lemma permFun_right_inv :
    ∀ k : Fin 6, ∀ x : Fin 3, permFun k (permFun (permInvIdx k) x) = x := by decide

private def permEquiv (k : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := permFun k
  invFun := permFun (permInvIdx k)
  left_inv := permFun_left_inv k
  right_inv := permFun_right_inv k

private lemma exists_permEquiv (σ : Equiv.Perm (Fin 3)) : ∃ k : Fin 6, σ = permEquiv k := by
  have h : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ k : Fin 6, permFun k 0 = a ∧ permFun k 1 = b ∧ permFun k 2 = c := by decide
  obtain ⟨k, h0, h1, h2⟩ := h (σ 0) (σ 1) (σ 2)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  refine ⟨k, Equiv.ext fun x ↦ ?_⟩
  rcases x with ⟨_ | _ | _ | x, hx⟩
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · omega

private def actTriple (k₁ k₂ : Fin 6) (rev : Bool) (blk : Fin 3 → List (Fin 3)) :
    List (Fin 3) × List (Fin 3) × List (Fin 3) :=
  let f := fun a : Fin 3 ↦
    let w := (blk (permFun k₂ a)).map (permFun k₁)
    if rev then w.reverse else w
  (f 0, f 1, f 2)

private lemma blockTriple_applySymmetry_eq {L : ℕ} (k₁ k₂ : Fin 6) (rev : Bool)
    (φ : TauCeti.UniformMorphism L (Fin 3)) (blk : Fin 3 → List (Fin 3))
    (hwb : ∀ a, φ.wordBlock a = blk a) :
    blockTriple (applySymmetry (permEquiv k₁) (permEquiv k₂) rev φ) =
      actTriple k₁ k₂ rev blk := by
  have h1 : ∀ a : Fin 3,
      (applySymmetry (permEquiv k₁) (permEquiv k₂) rev φ).wordBlock a =
        (if rev then ((blk (permFun k₂ a)).map (permFun k₁)).reverse
         else (blk (permFun k₂ a)).map (permFun k₁)) := by
    intro a
    cases rev with
    | false =>
      simp only [applySymmetry, Bool.false_eq_true, ↓reduceIte, wordBlock_permRight,
        wordBlock_permLeft, hwb]
      rfl
    | true =>
      simp only [applySymmetry, ↓reduceIte, wordBlock_revMorphism, wordBlock_permRight,
        wordBlock_permLeft, hwb]
      rfl
  simp only [blockTriple, actTriple, h1]

private def orbitTriplesBlk (blk : Fin 3 → List (Fin 3)) :
    List (List (Fin 3) × List (Fin 3) × List (Fin 3)) :=
  (List.finRange 6).flatMap fun k₁ ↦
    (List.finRange 6).flatMap fun k₂ ↦
      [false, true].map fun rev ↦ actTriple k₁ k₂ rev blk

private lemma mem_orbitTriplesBlk_iff {L : ℕ} (φ ψ : TauCeti.UniformMorphism L (Fin 3))
    (blk : Fin 3 → List (Fin 3)) (hwb : ∀ a, φ.wordBlock a = blk a) :
    blockTriple ψ ∈ orbitTriplesBlk blk ↔ InSymmetryOrbit φ ψ := by
  simp only [orbitTriplesBlk, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    InSymmetryOrbit]
  constructor
  · rintro ⟨k₁, k₂, rev, _, heq⟩
    rw [← blockTriple_applySymmetry_eq k₁ k₂ rev φ blk hwb] at heq
    exact ⟨permEquiv k₁, permEquiv k₂, rev, blockTriple_injective heq.symm⟩
  · rintro ⟨σ₁, σ₂, rev, rfl⟩
    obtain ⟨k₁, rfl⟩ := exists_permEquiv σ₁
    obtain ⟨k₂, rfl⟩ := exists_permEquiv σ₂
    exact ⟨k₁, k₂, rev, by cases rev <;> simp,
      (blockTriple_applySymmetry_eq k₁ k₂ rev φ blk hwb).symm⟩

private lemma nodup_orbit1 : (orbitTriplesBlk gen1Blk).Nodup := by decide
private lemma nodup_orbit2 : (orbitTriplesBlk gen2Blk).Nodup := by decide
private lemma length_orbit1 : (orbitTriplesBlk gen1Blk).length = 72 := rfl
private lemma length_orbit2 : (orbitTriplesBlk gen2Blk).length = 72 := rfl

private lemma disjoint_orbit1_orbit2 :
    ∀ t ∈ orbitTriplesBlk gen1Blk, t ∉ orbitTriplesBlk gen2Blk := by decide

private lemma chunk01_subset_orbits :
    ∀ t ∈ appendixBChunk0 ++ appendixBChunk1,
      t ∈ orbitTriplesBlk gen1Blk ∨ t ∈ orbitTriplesBlk gen2Blk := by decide

private lemma chunk23_subset_orbits :
    ∀ t ∈ appendixBChunk2 ++ appendixBChunk3,
      t ∈ orbitTriplesBlk gen1Blk ∨ t ∈ orbitTriplesBlk gen2Blk := by decide

private lemma orbit1_subset_chunks :
    ∀ t ∈ orbitTriplesBlk gen1Blk,
      t ∈ appendixBChunk0 ++ appendixBChunk1 ∨ t ∈ appendixBChunk2 ++ appendixBChunk3 := by
  decide

private lemma orbit2_subset_chunks :
    ∀ t ∈ orbitTriplesBlk gen2Blk,
      t ∈ appendixBChunk0 ++ appendixBChunk1 ∨ t ∈ appendixBChunk2 ++ appendixBChunk3 := by
  decide

/-- **Section 9 Proposition (orbit decomposition of Appendix (B))**: a `11`-uniform ternary
morphism `φ` has `blockTriple φ ∈ appendixBRank11` if and only if `φ` lies in the symmetry orbit
of `rank11Gen1` or `rank11Gen2`. -/
theorem mem_appendixBRank11_iff_orbits (φ : TauCeti.UniformMorphism 11 (Fin 3)) :
    blockTriple φ ∈ appendixBRank11 ↔
      InSymmetryOrbit rank11Gen1 φ ∨ InSymmetryOrbit rank11Gen2 φ := by
  rw [← mem_orbitTriplesBlk_iff rank11Gen1 φ gen1Blk wordBlock_rank11Gen1_eq,
    ← mem_orbitTriplesBlk_iff rank11Gen2 φ gen2Blk wordBlock_rank11Gen2_eq,
    appendixBRank11_eq_chunks, List.mem_append]
  exact ⟨fun h ↦ h.elim (chunk01_subset_orbits _) (chunk23_subset_orbits _),
    fun h ↦ h.elim (orbit1_subset_chunks _) (orbit2_subset_chunks _)⟩

/-- The symmetry orbits of `rank11Gen1` and `rank11Gen2` are disjoint. -/
theorem disjoint_orbits_rank11Gen (φ : TauCeti.UniformMorphism 11 (Fin 3)) :
    ¬ (InSymmetryOrbit rank11Gen1 φ ∧ InSymmetryOrbit rank11Gen2 φ) := by
  rw [← mem_orbitTriplesBlk_iff rank11Gen1 φ gen1Blk wordBlock_rank11Gen1_eq,
    ← mem_orbitTriplesBlk_iff rank11Gen2 φ gen2Blk wordBlock_rank11Gen2_eq]
  exact fun ⟨h1, h2⟩ ↦ disjoint_orbit1_orbit2 (blockTriple φ) h1 h2

/-- Decidable-predicate instance for `InSymmetryOrbit φ` over a decidable finite alphabet `α`. -/
scoped instance instDecidablePredInSymmetryOrbit {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (φ : TauCeti.UniformMorphism L α) : DecidablePred (InSymmetryOrbit φ) :=
  fun ψ ↦ decidable_of_iff
    (∃ (σ₁ σ₂ : Equiv.Perm α) (rev : Bool), ψ = applySymmetry σ₁ σ₂ rev φ)
    ⟨fun h ↦ (inSymmetryOrbit_def φ ψ).symm ▸ h, fun h ↦ inSymmetryOrbit_def φ ψ ▸ h⟩

private lemma card_orbit_of_blk (φ : TauCeti.UniformMorphism 11 (Fin 3))
    (blk : Fin 3 → List (Fin 3)) (hwb : ∀ a, φ.wordBlock a = blk a)
    (hnodup : (orbitTriplesBlk blk).Nodup) :
    (Finset.univ.filter (InSymmetryOrbit φ)).card = (orbitTriplesBlk blk).length := by
  have heq : Finset.univ.filter (InSymmetryOrbit φ) =
      Finset.univ.filter (fun ψ ↦ blockTriple ψ ∈ orbitTriplesBlk blk) := by
    ext ψ; simp [mem_orbitTriplesBlk_iff φ ψ blk hwb]
  rw [heq]
  have himg : (Finset.univ.filter (fun ψ : TauCeti.UniformMorphism 11 (Fin 3) ↦
        blockTriple ψ ∈ orbitTriplesBlk blk)).image blockTriple =
      (orbitTriplesBlk blk).toFinset := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    refine ⟨fun ⟨ψ, hψ, ht⟩ ↦ ht ▸ hψ, fun ht ↦ ?_⟩
    have ht' := ht
    simp only [orbitTriplesBlk, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ht'
    obtain ⟨k₁, k₂, rev, _, hact⟩ := ht'
    have heq_bt := (blockTriple_applySymmetry_eq k₁ k₂ rev φ blk hwb).trans hact
    exact ⟨applySymmetry (permEquiv k₁) (permEquiv k₂) rev φ, heq_bt.symm ▸ ht, heq_bt⟩
  rw [← Finset.card_image_of_injective _ blockTriple_injective, himg,
    List.toFinset_card_of_nodup hnodup]

/-- The symmetry orbit of `rank11Gen1` contains `72` distinct `11`-uniform morphisms. -/
theorem card_orbit_rank11Gen1 :
    (Finset.univ.filter (InSymmetryOrbit rank11Gen1)).card = 72 :=
  (card_orbit_of_blk rank11Gen1 gen1Blk wordBlock_rank11Gen1_eq nodup_orbit1).trans length_orbit1

/-- The symmetry orbit of `rank11Gen2` contains `72` distinct `11`-uniform morphisms. -/
theorem card_orbit_rank11Gen2 :
    (Finset.univ.filter (InSymmetryOrbit rank11Gen2)).card = 72 :=
  (card_orbit_of_blk rank11Gen2 gen2Blk wordBlock_rank11Gen2_eq nodup_orbit2).trans length_orbit2

/-- Every `11`-uniform morphism whose `blockTriple` belongs to `appendixBRank11` is genuinely
squarefree. -/
theorem isSquarefree_of_mem_appendixBRank11 {φ : TauCeti.UniformMorphism 11 (Fin 3)}
    (hmem : blockTriple φ ∈ appendixBRank11) : φ.IsSquarefree := by
  rcases (mem_appendixBRank11_iff_orbits φ).mp hmem with h1 | h2
  · exact h1.isSquarefree isSquarefree_rank11Gen1
  · exact h2.isSquarefree isSquarefree_rank11Gen2

private lemma chunk01_not_cyclic :
    ∀ t ∈ appendixBChunk0 ++ appendixBChunk1,
      ¬ (t.2.1 = wordAddOne t.1 ∧ t.2.2 = wordAddOne t.2.1) := by decide

private lemma chunk23_not_cyclic :
    ∀ t ∈ appendixBChunk2 ++ appendixBChunk3,
      ¬ (t.2.1 = wordAddOne t.1 ∧ t.2.2 = wordAddOne t.2.1) := by decide

/-- No morphism represented in `appendixBRank11` is cyclic. -/
theorem not_isCyclic_of_mem_appendixBRank11 {φ : TauCeti.UniformMorphism 11 (Fin 3)}
    (hmem : blockTriple φ ∈ appendixBRank11) : ¬ IsCyclic φ := by
  intro hcyc
  have hc0 : (blockTriple φ).2.1 = wordAddOne (blockTriple φ).1 := hcyc 0
  have hc1 : (blockTriple φ).2.2 = wordAddOne (blockTriple φ).2.1 := hcyc 1
  rw [appendixBRank11_eq_chunks, List.mem_append] at hmem
  exact hmem.elim (fun h ↦ chunk01_not_cyclic _ h ⟨hc0, hc1⟩)
    (fun h ↦ chunk23_not_cyclic _ h ⟨hc0, hc1⟩)

private lemma chunk01_not_first_bijective :
    ∀ t ∈ appendixBChunk0 ++ appendixBChunk1,
      ¬ (t.1.head? ≠ t.2.1.head? ∧ t.1.head? ≠ t.2.2.head? ∧ t.2.1.head? ≠ t.2.2.head?) := by
  decide

private lemma chunk23_not_first_bijective :
    ∀ t ∈ appendixBChunk2 ++ appendixBChunk3,
      ¬ (t.1.head? ≠ t.2.1.head? ∧ t.1.head? ≠ t.2.2.head? ∧ t.2.1.head? ≠ t.2.2.head?) := by
  decide

/-- No morphism represented in `appendixBRank11` has pairwise distinct first letters across the
three single-letter image words. -/
theorem not_first_bijective_of_mem_appendixBRank11
    (t : List (Fin 3) × List (Fin 3) × List (Fin 3)) (hmem : t ∈ appendixBRank11) :
    ¬ (t.1.head? ≠ t.2.1.head? ∧ t.1.head? ≠ t.2.2.head? ∧ t.2.1.head? ≠ t.2.2.head?) := by
  rw [appendixBRank11_eq_chunks, List.mem_append] at hmem
  exact hmem.elim (chunk01_not_first_bijective t) (chunk23_not_first_bijective t)

end Rank11GeneratorsAndAppendixB

end Papers.arxiv_1505_00019
