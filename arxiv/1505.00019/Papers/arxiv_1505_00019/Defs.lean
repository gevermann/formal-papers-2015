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

public import PaperLib.Combinatorics.Words.SynchronizingMorphism
public import PaperLib.Combinatorics.Words.WeakSquareFree

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Ternary Cyclic Operations, Morphism Symmetries, and Base Morphisms

This module formalizes the foundational definitions, symmetry operations, fixed-point
prolongability analysis, and base uniform morphisms from Boris Zolotov's paper
*"Another Solution to the Thue Problem of Non-Repeating Words"* (`arXiv:1505.00019v1`):

1. **Ternary cyclic operations (`cycAdd1`, `cycSub1`, `wordAddOne`, `wordSubOne`)**:
   cyclic addition and subtraction by `1` on `Fin 3` (`0, 1, 2` representing `1, 2, 3`) and
   letterwise extensions on `List (Fin 3)`, with cancellation, injectivity, and preservation of
   squarefreeness, cubefreeness, overlap-freeness, and weak squarefreeness.
2. **Cyclic morphisms, monotonic factors, and canonical fragments**: `IsCyclic`,
   `IsIncreasingWord`, `IsDecreasingWord`, `canonicalFragment`, unique letter-position
   determination in cyclic morphisms (`IsCyclic.unique_letter_at`), and impossibility of
   simultaneously increasing and decreasing words of length at least `2`
   (`not_isIncreasingWord_and_isDecreasingWord`).
3. **Morphism symmetries (`permLeft`, `permRight`, `revMorphism`)**: output alphabet
   permutation, input alphabet permutation, and block reversal on `TauCeti.UniformMorphism L α`,
   word-expansion formulas, and preservation of `IsSquarefree`, `IsKSquarefree k`, `IsCubefree`,
   `IsOverlapFree`, and `IsWeaklySquarefree`.
4. **Fixed-point prolongability (Section 6 Lemma (0))**: explicit counterexamples
   `idMorphism1` (`lemma0_counterexample_id`) and `erasingCounterexample`
   (`lemma0_counterexample_erasing`), the repaired general iff characterization
   `lemma0_repaired`, and the uniform-morphism equivalence `lemma0_uniform`.
5. **Newly created ternary morphisms (`phi5`, `phi4`, `phi3Prime`)**: explicit block formulas,
   cyclicness, and prolongability at `0`.

## Main declarations

- `cycAdd1`, `cycSub1`, `wordAddOne`, `wordSubOne`.
- `IsCyclic`, `IsCyclic.unique_letter_at`, `IsIncreasingWord`, `IsDecreasingWord`,
  `not_isIncreasingWord_and_isDecreasingWord`, `canonicalFragment`,
  `canonicalFragment_eq_wordBlock`.
- `permLeft`, `permRight`, `revMorphism`, `expandWord_permLeft`, `expandWord_permRight`,
  `expandWord_revMorphism`, and preservation theorems for `IsSquarefree`, `IsKSquarefree`,
  `IsCubefree`, `IsOverlapFree`, `IsWeaklySquarefree`.
- `idMorphism1`, `lemma0_counterexample_id`, `erasingCounterexample`,
  `lemma0_counterexample_erasing`, `lemma0_repaired`, `lemma0_uniform`.
- `phi5`, `wordBlock_phi5`, `isCyclic_phi5`, `isProlongable_phi5_zero`, `phi4`,
  `wordBlock_phi4`, `isCyclic_phi4`, `isProlongable_phi4_zero`, `phi3Prime`,
  `wordBlock_phi3Prime`, `isCyclic_phi3Prime`, `isProlongable_phi3Prime_zero`.

## Source correspondence

- **Section 3 (Definitions)**: `cycAdd1`, `cycSub1`, `wordAddOne`, `wordSubOne`, `IsCyclic`,
  `IsIncreasingWord`, `IsDecreasingWord`, `canonicalFragment`.
- **Section 5 & Section 6 (Newly created morphisms & Lemma (0))**: `idMorphism1`,
  `lemma0_counterexample_id`, `erasingCounterexample`, `lemma0_counterexample_erasing`,
  `lemma0_repaired`, `lemma0_uniform`, `phi5`, `phi4`, `phi3Prime`.
- **Section 9 (Natural symmetry operations on uniform morphisms)**: `permLeft`, `permRight`,
  `revMorphism`, and preservation of repetition-avoidance properties.
-/

@[expose] public section

namespace Papers.arxiv_1505_00019

/-! ### 1. Ternary cyclic operations on `Fin 3` and `List (Fin 3)` -/

section CyclicOperations

/-- Cyclic addition by `1` on `Fin 3` (`0 ↦ 1 ↦ 2 ↦ 0`). -/
def cycAdd1 (a : Fin 3) : Fin 3 := a + 1

/-- Cyclic subtraction by `1` on `Fin 3` (`0 ↦ 2 ↦ 1 ↦ 0`). -/
def cycSub1 (a : Fin 3) : Fin 3 := a - 1

lemma cycAdd1_def (a : Fin 3) : cycAdd1 a = a + 1 := rfl
lemma cycSub1_def (a : Fin 3) : cycSub1 a = a - 1 := rfl

@[simp, grind =] lemma cycAdd1_zero : cycAdd1 0 = 1 := rfl
@[simp, grind =] lemma cycAdd1_one : cycAdd1 1 = 2 := rfl
@[simp, grind =] lemma cycAdd1_two : cycAdd1 2 = 0 := rfl
@[simp, grind =] lemma cycSub1_zero : cycSub1 0 = 2 := rfl
@[simp, grind =] lemma cycSub1_one : cycSub1 1 = 0 := rfl
@[simp, grind =] lemma cycSub1_two : cycSub1 2 = 1 := rfl

/-- Cyclic subtraction cancels cyclic addition on `Fin 3`. -/
@[simp, grind =]
lemma cycSub1_cycAdd1 (a : Fin 3) : cycSub1 (cycAdd1 a) = a :=
  add_sub_cancel_right a 1

/-- Cyclic addition cancels cyclic subtraction on `Fin 3`. -/
@[simp, grind =]
lemma cycAdd1_cycSub1 (a : Fin 3) : cycAdd1 (cycSub1 a) = a :=
  sub_add_cancel a 1

/-- Cyclic addition and subtraction by `1` never agree on `Fin 3`. -/
lemma cycAdd1_ne_cycSub1 (a : Fin 3) : cycAdd1 a ≠ cycSub1 a := by revert a; decide

/-- Cyclic addition by `1` has no fixed points on `Fin 3`. -/
lemma cycAdd1_ne_self (a : Fin 3) : cycAdd1 a ≠ a := by revert a; decide

/-- Cyclic subtraction by `1` has no fixed points on `Fin 3`. -/
lemma cycSub1_ne_self (a : Fin 3) : cycSub1 a ≠ a := by revert a; decide

/-- Adding `1` twice modulo `3` equals subtracting `1` modulo `3`. -/
lemma cycAdd1_cycAdd1 (a : Fin 3) : cycAdd1 (cycAdd1 a) = cycSub1 a := by revert a; decide

/-- Subtracting `1` twice modulo `3` equals adding `1` modulo `3`. -/
lemma cycSub1_cycSub1 (a : Fin 3) : cycSub1 (cycSub1 a) = cycAdd1 a := by revert a; decide

/-- `cycAdd1` is injective on `Fin 3`. -/
lemma cycAdd1_injective : Function.Injective cycAdd1 :=
  fun _ _ h ↦ add_right_cancel h

/-- `cycSub1` is injective on `Fin 3`. -/
lemma cycSub1_injective : Function.Injective cycSub1 :=
  fun a b h ↦ by simpa using congrArg cycAdd1 h

/-- Letterwise cyclic shift `+ 1` on ternary words. -/
def wordAddOne (w : List (Fin 3)) : List (Fin 3) := w.map cycAdd1

/-- Letterwise cyclic shift `- 1` on ternary words. -/
def wordSubOne (w : List (Fin 3)) : List (Fin 3) := w.map cycSub1

lemma wordAddOne_def (w : List (Fin 3)) : wordAddOne w = w.map cycAdd1 := rfl
lemma wordSubOne_def (w : List (Fin 3)) : wordSubOne w = w.map cycSub1 := rfl

@[simp, grind =] lemma wordAddOne_nil : wordAddOne [] = [] := rfl
@[simp, grind =] lemma wordSubOne_nil : wordSubOne [] = [] := rfl
@[simp, grind =] lemma wordAddOne_cons (a : Fin 3) (w : List (Fin 3)) :
    wordAddOne (a :: w) = cycAdd1 a :: wordAddOne w := rfl
@[simp, grind =] lemma wordSubOne_cons (a : Fin 3) (w : List (Fin 3)) :
    wordSubOne (a :: w) = cycSub1 a :: wordSubOne w := rfl
@[simp, grind =] lemma wordAddOne_append (u v : List (Fin 3)) :
    wordAddOne (u ++ v) = wordAddOne u ++ wordAddOne v := List.map_append
@[simp, grind =] lemma wordSubOne_append (u v : List (Fin 3)) :
    wordSubOne (u ++ v) = wordSubOne u ++ wordSubOne v := List.map_append
@[simp, grind =] lemma length_wordAddOne (w : List (Fin 3)) :
    (wordAddOne w).length = w.length := List.length_map _
@[simp, grind =] lemma length_wordSubOne (w : List (Fin 3)) :
    (wordSubOne w).length = w.length := List.length_map _
@[simp, grind =] lemma getElem_wordAddOne (w : List (Fin 3)) (i : ℕ)
    (hi : i < (wordAddOne w).length) :
    (wordAddOne w)[i] = cycAdd1 (w[i]'(by simpa using hi)) := List.getElem_map _
@[simp, grind =] lemma getElem_wordSubOne (w : List (Fin 3)) (i : ℕ)
    (hi : i < (wordSubOne w).length) :
    (wordSubOne w)[i] = cycSub1 (w[i]'(by simpa using hi)) := List.getElem_map _
@[simp, grind =] lemma map_wordAddOne {β : Type*} (f : Fin 3 → β) (w : List (Fin 3)) :
    (wordAddOne w).map f = w.map (f ∘ cycAdd1) := List.map_map
@[simp, grind =] lemma map_wordSubOne {β : Type*} (f : Fin 3 → β) (w : List (Fin 3)) :
    (wordSubOne w).map f = w.map (f ∘ cycSub1) := List.map_map

/-- `wordSubOne` cancels `wordAddOne`. -/
@[simp, grind =]
lemma wordSubOne_wordAddOne (w : List (Fin 3)) : wordSubOne (wordAddOne w) = w := by
  rw [wordSubOne_def, wordAddOne_def, List.map_map]
  simp [Function.comp_def]

/-- `wordAddOne` cancels `wordSubOne`. -/
@[simp, grind =]
lemma wordAddOne_wordSubOne (w : List (Fin 3)) : wordAddOne (wordSubOne w) = w := by
  rw [wordAddOne_def, wordSubOne_def, List.map_map]
  simp [Function.comp_def]

/-- `wordAddOne` is injective on `List (Fin 3)`. -/
lemma wordAddOne_injective : Function.Injective wordAddOne :=
  List.map_injective_iff.mpr cycAdd1_injective

/-- `wordSubOne` is injective on `List (Fin 3)`. -/
lemma wordSubOne_injective : Function.Injective wordSubOne :=
  List.map_injective_iff.mpr cycSub1_injective

/-- `wordAddOne` preserves and reflects `List.IsSquarefreeWord`. -/
@[grind =] lemma isSquarefreeWord_wordAddOne_iff {w : List (Fin 3)} :
    (wordAddOne w).IsSquarefreeWord ↔ w.IsSquarefreeWord :=
  List.isSquarefreeWord_map_iff cycAdd1_injective
/-- `wordSubOne` preserves and reflects `List.IsSquarefreeWord`. -/
@[grind =] lemma isSquarefreeWord_wordSubOne_iff {w : List (Fin 3)} :
    (wordSubOne w).IsSquarefreeWord ↔ w.IsSquarefreeWord :=
  List.isSquarefreeWord_map_iff cycSub1_injective
/-- `wordAddOne` preserves `List.IsSquarefreeWord`. -/
lemma isSquarefreeWord_wordAddOne {w : List (Fin 3)} (hw : w.IsSquarefreeWord) :
    (wordAddOne w).IsSquarefreeWord := isSquarefreeWord_wordAddOne_iff.mpr hw
/-- `wordSubOne` preserves `List.IsSquarefreeWord`. -/
lemma isSquarefreeWord_wordSubOne {w : List (Fin 3)} (hw : w.IsSquarefreeWord) :
    (wordSubOne w).IsSquarefreeWord := isSquarefreeWord_wordSubOne_iff.mpr hw

/-- `wordAddOne` preserves and reflects `List.IsCubefreeWord`. -/
@[grind =] lemma isCubefreeWord_wordAddOne_iff {w : List (Fin 3)} :
    (wordAddOne w).IsCubefreeWord ↔ w.IsCubefreeWord :=
  List.isCubefreeWord_map_iff cycAdd1_injective
/-- `wordSubOne` preserves and reflects `List.IsCubefreeWord`. -/
@[grind =] lemma isCubefreeWord_wordSubOne_iff {w : List (Fin 3)} :
    (wordSubOne w).IsCubefreeWord ↔ w.IsCubefreeWord :=
  List.isCubefreeWord_map_iff cycSub1_injective
/-- `wordAddOne` preserves `List.IsCubefreeWord`. -/
lemma isCubefreeWord_wordAddOne {w : List (Fin 3)} (hw : w.IsCubefreeWord) :
    (wordAddOne w).IsCubefreeWord := isCubefreeWord_wordAddOne_iff.mpr hw
/-- `wordSubOne` preserves `List.IsCubefreeWord`. -/
lemma isCubefreeWord_wordSubOne {w : List (Fin 3)} (hw : w.IsCubefreeWord) :
    (wordSubOne w).IsCubefreeWord := isCubefreeWord_wordSubOne_iff.mpr hw

/-- `wordAddOne` preserves and reflects `List.IsOverlapFreeWord`. -/
@[grind =] lemma isOverlapFreeWord_wordAddOne_iff {w : List (Fin 3)} :
    (wordAddOne w).IsOverlapFreeWord ↔ w.IsOverlapFreeWord :=
  List.isOverlapFreeWord_map_iff cycAdd1_injective
/-- `wordSubOne` preserves and reflects `List.IsOverlapFreeWord`. -/
@[grind =] lemma isOverlapFreeWord_wordSubOne_iff {w : List (Fin 3)} :
    (wordSubOne w).IsOverlapFreeWord ↔ w.IsOverlapFreeWord :=
  List.isOverlapFreeWord_map_iff cycSub1_injective
/-- `wordAddOne` preserves `List.IsOverlapFreeWord`. -/
lemma isOverlapFreeWord_wordAddOne {w : List (Fin 3)} (hw : w.IsOverlapFreeWord) :
    (wordAddOne w).IsOverlapFreeWord := isOverlapFreeWord_wordAddOne_iff.mpr hw
/-- `wordSubOne` preserves `List.IsOverlapFreeWord`. -/
lemma isOverlapFreeWord_wordSubOne {w : List (Fin 3)} (hw : w.IsOverlapFreeWord) :
    (wordSubOne w).IsOverlapFreeWord := isOverlapFreeWord_wordSubOne_iff.mpr hw

/-- `wordAddOne` preserves and reflects `List.IsWeaklySquarefreeWord`. -/
@[grind =] lemma isWeaklySquarefreeWord_wordAddOne_iff {w : List (Fin 3)} :
    (wordAddOne w).IsWeaklySquarefreeWord ↔ w.IsWeaklySquarefreeWord :=
  List.isWeaklySquarefreeWord_map_iff cycAdd1_injective
/-- `wordSubOne` preserves and reflects `List.IsWeaklySquarefreeWord`. -/
@[grind =] lemma isWeaklySquarefreeWord_wordSubOne_iff {w : List (Fin 3)} :
    (wordSubOne w).IsWeaklySquarefreeWord ↔ w.IsWeaklySquarefreeWord :=
  List.isWeaklySquarefreeWord_map_iff cycSub1_injective
/-- `wordAddOne` preserves `List.IsWeaklySquarefreeWord`. -/
lemma isWeaklySquarefreeWord_wordAddOne {w : List (Fin 3)} (hw : w.IsWeaklySquarefreeWord) :
    (wordAddOne w).IsWeaklySquarefreeWord := isWeaklySquarefreeWord_wordAddOne_iff.mpr hw
/-- `wordSubOne` preserves `List.IsWeaklySquarefreeWord`. -/
lemma isWeaklySquarefreeWord_wordSubOne {w : List (Fin 3)} (hw : w.IsWeaklySquarefreeWord) :
    (wordSubOne w).IsWeaklySquarefreeWord := isWeaklySquarefreeWord_wordSubOne_iff.mpr hw

end CyclicOperations

/-! ### 2. Cyclic morphisms, increasing/decreasing words, and canonical fragments -/

section CyclicMorphisms

/-- A uniform ternary morphism `φ` is cyclic if
`φ.wordBlock (cycAdd1 a) = wordAddOne (φ.wordBlock a)` for every letter `a : Fin 3`. -/
def IsCyclic {L : ℕ} (φ : TauCeti.UniformMorphism L (Fin 3)) : Prop :=
  ∀ a : Fin 3, φ.wordBlock (cycAdd1 a) = wordAddOne (φ.wordBlock a)
lemma isCyclic_def {L : ℕ} (φ : TauCeti.UniformMorphism L (Fin 3)) :
    IsCyclic φ = ∀ a : Fin 3, φ.wordBlock (cycAdd1 a) = wordAddOne (φ.wordBlock a) := rfl
@[simp, grind =] lemma isCyclic_iff {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)} :
    IsCyclic φ ↔ ∀ a : Fin 3, φ.wordBlock (cycAdd1 a) = wordAddOne (φ.wordBlock a) := Iff.rfl

/-- For a cyclic morphism `φ`, `φ.wordBlock (cycSub1 a) = wordSubOne (φ.wordBlock a)`. -/
lemma IsCyclic.wordBlock_cycSub1 {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)}
    (hφ : IsCyclic φ) (a : Fin 3) :
    φ.wordBlock (cycSub1 a) = wordSubOne (φ.wordBlock a) := by
  have h := congrArg wordSubOne (hφ (cycSub1 a))
  simpa only [cycAdd1_cycSub1, wordSubOne_wordAddOne] using h.symm

/-- For a cyclic morphism `φ`, `φ.block (cycAdd1 a) d = cycAdd1 (φ.block a d)`. -/
lemma IsCyclic.block_cycAdd1 {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)}
    (hφ : IsCyclic φ) (a : Fin 3) (d : Fin L) :
    φ.block (cycAdd1 a) d = cycAdd1 (φ.block a d) := by
  have h := congrArg (fun l ↦ l[d.1]?) (hφ a)
  have hd1 : d.1 < (φ.wordBlock (cycAdd1 a)).length := by simp
  have hd2 : d.1 < (wordAddOne (φ.wordBlock a)).length := by simp
  rw [List.getElem?_eq_getElem hd1, List.getElem?_eq_getElem hd2, φ.getElem_wordBlock,
    getElem_wordAddOne, φ.getElem_wordBlock, Option.some.injEq] at h
  exact h

/-- Blockwise characterization of `IsCyclic`. -/
lemma isCyclic_iff_block {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)} :
    IsCyclic φ ↔ ∀ (a : Fin 3) (d : Fin L), φ.block (cycAdd1 a) d = cycAdd1 (φ.block a d) := by
  refine ⟨fun h a d ↦ h.block_cycAdd1 a d, fun h a ↦ List.ext_getElem (by simp) fun i hi _ ↦ ?_⟩
  have hiL : i < L := by simpa using hi
  rw [φ.getElem_wordBlock, getElem_wordAddOne, φ.getElem_wordBlock]
  exact h a ⟨i, hiL⟩

/-- Decidable-predicate instance for `IsCyclic` on `L`-uniform ternary morphisms. -/
instance instDecidablePredIsCyclic {L : ℕ} : DecidablePred (IsCyclic (L := L)) :=
  fun φ ↦ decidable_of_iff
    (∀ d : Fin L,
      φ.block (cycAdd1 0) d = cycAdd1 (φ.block 0 d) ∧
      φ.block (cycAdd1 1) d = cycAdd1 (φ.block 1 d) ∧
      φ.block (cycAdd1 2) d = cycAdd1 (φ.block 2 d))
    ⟨fun h ↦ isCyclic_iff_block.mpr fun a d ↦ by
      rcases a with ⟨_ | _ | _ | a, ha⟩
      · exact (h d).1
      · exact (h d).2.1
      · exact (h d).2.2
      · omega,
     fun h d ↦
      ⟨isCyclic_iff_block.mp h 0 d, isCyclic_iff_block.mp h 1 d, isCyclic_iff_block.mp h 2 d⟩⟩

/-- In a cyclic morphism `φ`, every block letter is the cyclic shift `φ.block 0 d + a`. -/
lemma IsCyclic.block_eq_add {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)}
    (hφ : IsCyclic φ) (a : Fin 3) (d : Fin L) :
    φ.block a d = φ.block 0 d + a := by
  rcases a with ⟨_ | _ | _ | a, ha⟩
  · simp
  · simpa [cycAdd1_def] using hφ.block_cycAdd1 0 d
  · change φ.block (cycAdd1 1) d = φ.block 0 d + 2
    rw [hφ.block_cycAdd1 1 d, show (1 : Fin 3) = cycAdd1 0 from rfl, hφ.block_cycAdd1 0 d]
    have h12 : (1 : Fin 3) + 1 = 2 := rfl
    rw [cycAdd1_def, cycAdd1_def, add_assoc, h12]
  · omega

/-- A cyclic morphism commutes with `wordAddOne` under `expandWord`. -/
lemma IsCyclic.expandWord_wordAddOne {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)}
    (hφ : IsCyclic φ) (w : List (Fin 3)) :
    φ.expandWord (wordAddOne w) = wordAddOne (φ.expandWord w) := by
  induction w with
  | nil => simp
  | cons a u ih => simp [hφ a, ih]

/-- A cyclic morphism commutes with `wordSubOne` under `expandWord`. -/
lemma IsCyclic.expandWord_wordSubOne {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)}
    (hφ : IsCyclic φ) (w : List (Fin 3)) :
    φ.expandWord (wordSubOne w) = wordSubOne (φ.expandWord w) := by
  induction w with
  | nil => simp
  | cons a u ih => simp [hφ.wordBlock_cycSub1 a, ih]

/-- In a cyclic uniform morphism, any letter `x : Fin 3` at position `d : Fin L` uniquely
determines the preimage letter `b : Fin 3` (and hence the entire canonical fragment). -/
theorem IsCyclic.unique_letter_at {L : ℕ} {φ : TauCeti.UniformMorphism L (Fin 3)}
    (hφ : IsCyclic φ) (d : Fin L) (x : Fin 3) :
    ∃! b : Fin 3, φ.block b d = x := by
  refine ⟨x - φ.block 0 d, ?_, ?_⟩
  · dsimp only
    rw [hφ.block_eq_add (x - φ.block 0 d) d, add_sub_cancel]
  · intro b hb
    rw [hφ.block_eq_add b d] at hb
    exact eq_sub_of_add_eq' hb

/-- A ternary word `w` is increasing if each adjacent letter satisfies `w[i + 1] = cycAdd1 w[i]`. -/
def IsIncreasingWord (w : List (Fin 3)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < w.length), w[i + 1] = cycAdd1 w[i]
lemma isIncreasingWord_def (w : List (Fin 3)) :
    IsIncreasingWord w = ∀ (i : ℕ) (hi : i + 1 < w.length), w[i + 1] = cycAdd1 w[i] := rfl
@[simp, grind =] lemma isIncreasingWord_iff {w : List (Fin 3)} :
    IsIncreasingWord w ↔ ∀ (i : ℕ) (hi : i + 1 < w.length), w[i + 1] = cycAdd1 w[i] := Iff.rfl

/-- A ternary word `w` is decreasing if each adjacent letter satisfies `w[i + 1] = cycSub1 w[i]`. -/
def IsDecreasingWord (w : List (Fin 3)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < w.length), w[i + 1] = cycSub1 w[i]
lemma isDecreasingWord_def (w : List (Fin 3)) :
    IsDecreasingWord w = ∀ (i : ℕ) (hi : i + 1 < w.length), w[i + 1] = cycSub1 w[i] := rfl
@[simp, grind =] lemma isDecreasingWord_iff {w : List (Fin 3)} :
    IsDecreasingWord w ↔ ∀ (i : ℕ) (hi : i + 1 < w.length), w[i + 1] = cycSub1 w[i] := Iff.rfl

/-- Decidable-predicate instance for `IsIncreasingWord` on finite ternary words. -/
instance instDecidablePredIsIncreasingWord : DecidablePred IsIncreasingWord :=
  fun w ↦ decidable_of_iff
    (∀ i : Fin (w.length - 1), w[i.1 + 1]'(by omega) = cycAdd1 (w[i.1]'(by omega)))
    ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.1 (by omega)⟩

/-- Decidable-predicate instance for `IsDecreasingWord` on finite ternary words. -/
instance instDecidablePredIsDecreasingWord : DecidablePred IsDecreasingWord :=
  fun w ↦ decidable_of_iff
    (∀ i : Fin (w.length - 1), w[i.1 + 1]'(by omega) = cycSub1 (w[i.1]'(by omega)))
    ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.1 (by omega)⟩

private lemma stepWord_of_infix {f : Fin 3 → Fin 3} {u w : List (Fin 3)}
    (hw : ∀ (i : ℕ) (hi : i + 1 < w.length), w[i + 1] = f w[i]) (h : u <:+: w) :
    ∀ (i : ℕ) (hi : i + 1 < u.length), u[i + 1] = f u[i] := by
  rcases h with ⟨s, t, rfl⟩
  intro i hi
  have h1 : s.length + i < (s ++ u).length := by simp only [List.length_append]; omega
  have h2 : s.length + i + 1 < (s ++ u).length := by simp only [List.length_append]; omega
  have h3 : s.length + i + 1 < (s ++ u ++ t).length := by simp only [List.length_append]; omega
  have hu1 : (s ++ u ++ t)[s.length + i] = u[i] := by
    rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  have hu2 : (s ++ u ++ t)[s.length + i + 1] = u[i + 1] := by
    rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
    simp [Nat.add_assoc]
  rw [← hu1, ← hu2]
  exact hw (s.length + i) h3

/-- Every contiguous factor of an increasing word is increasing. -/
lemma IsIncreasingWord.of_infix {u w : List (Fin 3)} (hw : IsIncreasingWord w) (h : u <:+: w) :
    IsIncreasingWord u := stepWord_of_infix hw h
/-- Every contiguous factor of a decreasing word is decreasing. -/
lemma IsDecreasingWord.of_infix {u w : List (Fin 3)} (hw : IsDecreasingWord w) (h : u <:+: w) :
    IsDecreasingWord u := stepWord_of_infix hw h
/-- Applying `wordAddOne` preserves increasing words. -/
lemma IsIncreasingWord.wordAddOne {w : List (Fin 3)} (hw : IsIncreasingWord w) :
    IsIncreasingWord (wordAddOne w) := by
  intro i hi; simp only [length_wordAddOne] at hi; simp only [getElem_wordAddOne, hw i hi]
/-- Applying `wordAddOne` preserves decreasing words. -/
lemma IsDecreasingWord.wordAddOne {w : List (Fin 3)} (hw : IsDecreasingWord w) :
    IsDecreasingWord (wordAddOne w) := by
  intro i hi; simp only [length_wordAddOne] at hi
  simp only [getElem_wordAddOne, hw i hi, cycAdd1_cycSub1, cycSub1_cycAdd1]
/-- Applying `wordSubOne` preserves increasing words. -/
lemma IsIncreasingWord.wordSubOne {w : List (Fin 3)} (hw : IsIncreasingWord w) :
    IsIncreasingWord (wordSubOne w) := by
  intro i hi; simp only [length_wordSubOne] at hi
  simp only [getElem_wordSubOne, hw i hi, cycSub1_cycAdd1, cycAdd1_cycSub1]
/-- Applying `wordSubOne` preserves decreasing words. -/
lemma IsDecreasingWord.wordSubOne {w : List (Fin 3)} (hw : IsDecreasingWord w) :
    IsDecreasingWord (wordSubOne w) := by
  intro i hi; simp only [length_wordSubOne] at hi; simp only [getElem_wordSubOne, hw i hi]

/-- No ternary word of length at least `2` can be both increasing and decreasing. -/
theorem not_isIncreasingWord_and_isDecreasingWord {w : List (Fin 3)} (hw : 2 ≤ w.length) :
    ¬ (IsIncreasingWord w ∧ IsDecreasingWord w) := by
  rintro ⟨hinc, hdec⟩
  have h1 : w[1] = cycAdd1 w[0] := hinc 0 (by omega)
  have h2 : w[1] = cycSub1 w[0] := hdec 0 (by omega)
  exact cycAdd1_ne_cycSub1 w[0] (h1.symm.trans h2)

/-- The `k`-th canonical fragment `((φ.expandWord w).drop (L * k)).take L` of `φ.expandWord w`. -/
def canonicalFragment {L : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism L α)
    (w : List α) (k : ℕ) : List α :=
  ((φ.expandWord w).drop (L * k)).take L
lemma canonicalFragment_def {L : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism L α)
    (w : List α) (k : ℕ) :
    canonicalFragment φ w k = ((φ.expandWord w).drop (L * k)).take L := rfl

/-- For `k < w.length`, the `k`-th canonical fragment of `φ.expandWord w` equals
`φ.wordBlock w[k]`. -/
theorem canonicalFragment_eq_wordBlock {L : ℕ} {α : Type*}
    (φ : TauCeti.UniformMorphism L α) (w : List α) {k : ℕ} (hk : k < w.length) :
    canonicalFragment φ w k = φ.wordBlock w[k] := by
  rw [canonicalFragment_def]
  have hw : w = w.take k ++ w[k] :: w.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k w, List.drop_eq_getElem_cons hk]
  conv_lhs => rw [hw, φ.expandWord_append, φ.expandWord_cons]
  have hlen : (φ.expandWord (w.take k)).length = L * k := by
    rw [φ.length_expandWord, List.length_take, Nat.min_eq_left hk.le]
  rw [List.drop_left' hlen, List.take_left' (φ.length_wordBlock w[k])]

end CyclicMorphisms

/-! ### 3. Symmetry operations on uniform morphisms -/

section SymmetryOperations

variable {L : ℕ} {α : Type*}

/-- Post-composition of a uniform morphism `φ` with an alphabet permutation `σ`
(`a ↦ (φ.wordBlock a).map σ`). -/
def permLeft (σ : Equiv.Perm α) (φ : TauCeti.UniformMorphism L α) :
    TauCeti.UniformMorphism L α :=
  ⟨fun a d ↦ σ (φ.block a d)⟩
lemma permLeft_def (σ : Equiv.Perm α) (φ : TauCeti.UniformMorphism L α) :
    permLeft σ φ = ⟨fun a d ↦ σ (φ.block a d)⟩ := rfl
@[simp, grind =] lemma permLeft_block (σ : Equiv.Perm α) (φ : TauCeti.UniformMorphism L α)
    (a : α) (d : Fin L) : (permLeft σ φ).block a d = σ (φ.block a d) := rfl
@[simp, grind =] lemma wordBlock_permLeft (σ : Equiv.Perm α) (φ : TauCeti.UniformMorphism L α)
    (a : α) : (permLeft σ φ).wordBlock a = (φ.wordBlock a).map σ := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [TauCeti.UniformMorphism.getElem_wordBlock, permLeft_block, List.getElem_map]

/-- Pre-composition of a uniform morphism `φ` with an alphabet permutation `τ`
(`a ↦ φ.wordBlock (τ a)`). -/
def permRight (φ : TauCeti.UniformMorphism L α) (τ : Equiv.Perm α) :
    TauCeti.UniformMorphism L α :=
  ⟨fun a d ↦ φ.block (τ a) d⟩
lemma permRight_def (φ : TauCeti.UniformMorphism L α) (τ : Equiv.Perm α) :
    permRight φ τ = ⟨fun a d ↦ φ.block (τ a) d⟩ := rfl
@[simp, grind =] lemma permRight_block (φ : TauCeti.UniformMorphism L α) (τ : Equiv.Perm α)
    (a : α) (d : Fin L) : (permRight φ τ).block a d = φ.block (τ a) d := rfl
@[simp, grind =] lemma wordBlock_permRight (φ : TauCeti.UniformMorphism L α) (τ : Equiv.Perm α)
    (a : α) : (permRight φ τ).wordBlock a = φ.wordBlock (τ a) := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [TauCeti.UniformMorphism.getElem_wordBlock, permRight_block]

/-- Block reversal of a uniform morphism `φ` (`a ↦ (φ.wordBlock a).reverse`). -/
def revMorphism (φ : TauCeti.UniformMorphism L α) : TauCeti.UniformMorphism L α :=
  ⟨fun a d ↦ φ.block a ⟨L - 1 - d.1, by omega⟩⟩
lemma revMorphism_def (φ : TauCeti.UniformMorphism L α) :
    revMorphism φ = ⟨fun a d ↦ φ.block a ⟨L - 1 - d.1, by omega⟩⟩ := rfl
@[simp, grind =] lemma revMorphism_block (φ : TauCeti.UniformMorphism L α) (a : α) (d : Fin L) :
    (revMorphism φ).block a d = φ.block a ⟨L - 1 - d.1, by omega⟩ := rfl
@[simp, grind =] lemma wordBlock_revMorphism (φ : TauCeti.UniformMorphism L α) (a : α) :
    (revMorphism φ).wordBlock a = (φ.wordBlock a).reverse := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hiL : i < L := by simpa using hi
  rw [TauCeti.UniformMorphism.getElem_wordBlock, revMorphism_block, List.getElem_reverse,
    TauCeti.UniformMorphism.getElem_wordBlock]
  congr 1; ext; simp

/-- Word expansion under `permLeft σ φ` post-composes `φ.expandWord w` with `σ`. -/
@[simp, grind =]
theorem expandWord_permLeft (σ : Equiv.Perm α) (φ : TauCeti.UniformMorphism L α) (w : List α) :
    (permLeft σ φ).expandWord w = (φ.expandWord w).map σ := by
  induction w with | nil => simp | cons a u ih => simp [ih, List.map_append]

/-- Word expansion under `permRight φ τ` pre-composes `w` with `τ`. -/
@[simp, grind =]
theorem expandWord_permRight (φ : TauCeti.UniformMorphism L α) (τ : Equiv.Perm α) (w : List α) :
    (permRight φ τ).expandWord w = φ.expandWord (w.map τ) := by
  induction w with | nil => simp | cons a u ih => simp [ih]

/-- Word expansion under `revMorphism φ` conjugates `φ.expandWord` by list reversal. -/
@[simp, grind =]
theorem expandWord_revMorphism (φ : TauCeti.UniformMorphism L α) (w : List α) :
    (revMorphism φ).expandWord w = (φ.expandWord w.reverse).reverse := by
  induction w with | nil => simp | cons a u ih => simp [ih, List.reverse_append]

private lemma permLeft_preserve {P : List α → Prop}
    (hmap : ∀ (f : Equiv.Perm α) (w : List α), P w → P (w.map f))
    (σ : Equiv.Perm α) {φ : TauCeti.UniformMorphism L α}
    (hφ : ∀ w : List α, P w → P (φ.expandWord w)) :
    ∀ w : List α, P w → P ((permLeft σ φ).expandWord w) := by
  intro w hw
  rw [expandWord_permLeft]
  exact hmap σ _ (hφ w hw)

private lemma permRight_preserve {P : List α → Prop}
    (hmap : ∀ (f : Equiv.Perm α) (w : List α), P w → P (w.map f))
    (τ : Equiv.Perm α) {φ : TauCeti.UniformMorphism L α}
    (hφ : ∀ w : List α, P w → P (φ.expandWord w)) :
    ∀ w : List α, P w → P ((permRight φ τ).expandWord w) := by
  intro w hw
  rw [expandWord_permRight]
  exact hφ (w.map τ) (hmap τ w hw)

private lemma revMorphism_preserve {P : List α → Prop}
    (hrev : ∀ w : List α, P w → P w.reverse)
    {φ : TauCeti.UniformMorphism L α}
    (hφ : ∀ w : List α, P w → P (φ.expandWord w)) :
    ∀ w : List α, P w → P ((revMorphism φ).expandWord w) := by
  intro w hw
  rw [expandWord_revMorphism]
  exact hrev _ (hφ w.reverse (hrev w hw))

private lemma permRight_preserve_k {k : ℕ} {P : List α → Prop}
    (hmap : ∀ (f : Equiv.Perm α) (w : List α), P w → P (w.map f))
    (τ : Equiv.Perm α) {φ : TauCeti.UniformMorphism L α}
    (hφ : ∀ w : List α, w.length = k → P w → P (φ.expandWord w)) :
    ∀ w : List α, w.length = k → P w → P ((permRight φ τ).expandWord w) := by
  intro w hlen hw
  rw [expandWord_permRight]
  exact hφ (w.map τ) (by simp [hlen]) (hmap τ w hw)

private lemma revMorphism_preserve_k {k : ℕ} {P : List α → Prop}
    (hrev : ∀ w : List α, P w → P w.reverse)
    {φ : TauCeti.UniformMorphism L α}
    (hφ : ∀ w : List α, w.length = k → P w → P (φ.expandWord w)) :
    ∀ w : List α, w.length = k → P w → P ((revMorphism φ).expandWord w) := by
  intro w hlen hw
  rw [expandWord_revMorphism]
  exact hrev _ (hφ w.reverse (by simp [hlen]) (hrev w hw))

/-- `permLeft` preserves `TauCeti.UniformMorphism.IsSquarefree`. -/
theorem isSquarefree_permLeft (σ : Equiv.Perm α) {φ : TauCeti.UniformMorphism L α}
    (hφ : φ.IsSquarefree) : (permLeft σ φ).IsSquarefree :=
  TauCeti.UniformMorphism.isSquarefree_iff.mpr <|
    permLeft_preserve (fun f _ hw ↦ (List.isSquarefreeWord_map_iff f.injective).mpr hw) σ
      (TauCeti.UniformMorphism.isSquarefree_iff.mp hφ)
/-- `permRight` preserves `TauCeti.UniformMorphism.IsSquarefree`. -/
theorem isSquarefree_permRight {φ : TauCeti.UniformMorphism L α} (τ : Equiv.Perm α)
    (hφ : φ.IsSquarefree) : (permRight φ τ).IsSquarefree :=
  TauCeti.UniformMorphism.isSquarefree_iff.mpr <|
    permRight_preserve (fun f _ hw ↦ (List.isSquarefreeWord_map_iff f.injective).mpr hw) τ
      (TauCeti.UniformMorphism.isSquarefree_iff.mp hφ)
/-- `revMorphism` preserves `TauCeti.UniformMorphism.IsSquarefree`. -/
theorem isSquarefree_revMorphism {φ : TauCeti.UniformMorphism L α}
    (hφ : φ.IsSquarefree) : (revMorphism φ).IsSquarefree :=
  TauCeti.UniformMorphism.isSquarefree_iff.mpr <|
    revMorphism_preserve (fun _ hw ↦ List.isSquarefreeWord_reverse_iff.mpr hw)
      (TauCeti.UniformMorphism.isSquarefree_iff.mp hφ)

/-- `permLeft` preserves `TauCeti.UniformMorphism.IsKSquarefree k`. -/
theorem isKSquarefree_permLeft (σ : Equiv.Perm α) (k : ℕ) {φ : TauCeti.UniformMorphism L α}
    (hφ : φ.IsKSquarefree k) : (permLeft σ φ).IsKSquarefree k := by
  rw [TauCeti.UniformMorphism.isKSquarefree_iff] at hφ ⊢
  intro w hlen hw
  rw [expandWord_permLeft]
  exact (List.isSquarefreeWord_map_iff σ.injective).mpr (hφ w hlen hw)
/-- `permRight` preserves `TauCeti.UniformMorphism.IsKSquarefree k`. -/
theorem isKSquarefree_permRight {φ : TauCeti.UniformMorphism L α} (τ : Equiv.Perm α) (k : ℕ)
    (hφ : φ.IsKSquarefree k) : (permRight φ τ).IsKSquarefree k :=
  TauCeti.UniformMorphism.isKSquarefree_iff.mpr <|
    permRight_preserve_k (fun f _ hw ↦ (List.isSquarefreeWord_map_iff f.injective).mpr hw) τ
      (TauCeti.UniformMorphism.isKSquarefree_iff.mp hφ)
/-- `revMorphism` preserves `TauCeti.UniformMorphism.IsKSquarefree k`. -/
theorem isKSquarefree_revMorphism {φ : TauCeti.UniformMorphism L α} (k : ℕ)
    (hφ : φ.IsKSquarefree k) : (revMorphism φ).IsKSquarefree k :=
  TauCeti.UniformMorphism.isKSquarefree_iff.mpr <|
    revMorphism_preserve_k (fun _ hw ↦ List.isSquarefreeWord_reverse_iff.mpr hw)
      (TauCeti.UniformMorphism.isKSquarefree_iff.mp hφ)

/-- `permLeft` preserves `TauCeti.UniformMorphism.IsCubefree`. -/
theorem isCubefree_permLeft (σ : Equiv.Perm α) {φ : TauCeti.UniformMorphism L α}
    (hφ : φ.IsCubefree) : (permLeft σ φ).IsCubefree :=
  TauCeti.UniformMorphism.isCubefree_iff.mpr <|
    permLeft_preserve (fun f _ hw ↦ (List.isCubefreeWord_map_iff f.injective).mpr hw) σ
      (TauCeti.UniformMorphism.isCubefree_iff.mp hφ)
/-- `permRight` preserves `TauCeti.UniformMorphism.IsCubefree`. -/
theorem isCubefree_permRight {φ : TauCeti.UniformMorphism L α} (τ : Equiv.Perm α)
    (hφ : φ.IsCubefree) : (permRight φ τ).IsCubefree :=
  TauCeti.UniformMorphism.isCubefree_iff.mpr <|
    permRight_preserve (fun f _ hw ↦ (List.isCubefreeWord_map_iff f.injective).mpr hw) τ
      (TauCeti.UniformMorphism.isCubefree_iff.mp hφ)
/-- `revMorphism` preserves `TauCeti.UniformMorphism.IsCubefree`. -/
theorem isCubefree_revMorphism {φ : TauCeti.UniformMorphism L α}
    (hφ : φ.IsCubefree) : (revMorphism φ).IsCubefree :=
  TauCeti.UniformMorphism.isCubefree_iff.mpr <|
    revMorphism_preserve (fun _ hw ↦ List.isCubefreeWord_reverse_iff.mpr hw)
      (TauCeti.UniformMorphism.isCubefree_iff.mp hφ)

/-- `permLeft` preserves `TauCeti.UniformMorphism.IsOverlapFree`. -/
theorem isOverlapFree_permLeft (σ : Equiv.Perm α) {φ : TauCeti.UniformMorphism L α}
    (hφ : φ.IsOverlapFree) : (permLeft σ φ).IsOverlapFree :=
  TauCeti.UniformMorphism.isOverlapFree_iff.mpr <|
    permLeft_preserve (fun f _ hw ↦ (List.isOverlapFreeWord_map_iff f.injective).mpr hw) σ
      (TauCeti.UniformMorphism.isOverlapFree_iff.mp hφ)
/-- `permRight` preserves `TauCeti.UniformMorphism.IsOverlapFree`. -/
theorem isOverlapFree_permRight {φ : TauCeti.UniformMorphism L α} (τ : Equiv.Perm α)
    (hφ : φ.IsOverlapFree) : (permRight φ τ).IsOverlapFree :=
  TauCeti.UniformMorphism.isOverlapFree_iff.mpr <|
    permRight_preserve (fun f _ hw ↦ (List.isOverlapFreeWord_map_iff f.injective).mpr hw) τ
      (TauCeti.UniformMorphism.isOverlapFree_iff.mp hφ)
/-- `revMorphism` preserves `TauCeti.UniformMorphism.IsOverlapFree`. -/
theorem isOverlapFree_revMorphism {φ : TauCeti.UniformMorphism L α}
    (hφ : φ.IsOverlapFree) : (revMorphism φ).IsOverlapFree :=
  TauCeti.UniformMorphism.isOverlapFree_iff.mpr <|
    revMorphism_preserve (fun _ hw ↦ List.isOverlapFreeWord_reverse_iff.mpr hw)
      (TauCeti.UniformMorphism.isOverlapFree_iff.mp hφ)

/-- `permLeft` preserves `TauCeti.UniformMorphism.IsWeaklySquarefree`. -/
theorem isWeaklySquarefree_permLeft (σ : Equiv.Perm α) {φ : TauCeti.UniformMorphism L α}
    (hφ : φ.IsWeaklySquarefree) : (permLeft σ φ).IsWeaklySquarefree :=
  TauCeti.UniformMorphism.isWeaklySquarefree_iff.mpr <|
    permLeft_preserve (fun f _ hw ↦ (List.isWeaklySquarefreeWord_map_iff f.injective).mpr hw) σ
      (TauCeti.UniformMorphism.isWeaklySquarefree_iff.mp hφ)
/-- `permRight` preserves `TauCeti.UniformMorphism.IsWeaklySquarefree`. -/
theorem isWeaklySquarefree_permRight {φ : TauCeti.UniformMorphism L α} (τ : Equiv.Perm α)
    (hφ : φ.IsWeaklySquarefree) : (permRight φ τ).IsWeaklySquarefree :=
  TauCeti.UniformMorphism.isWeaklySquarefree_iff.mpr <|
    permRight_preserve (fun f _ hw ↦ (List.isWeaklySquarefreeWord_map_iff f.injective).mpr hw) τ
      (TauCeti.UniformMorphism.isWeaklySquarefree_iff.mp hφ)
/-- `revMorphism` preserves `TauCeti.UniformMorphism.IsWeaklySquarefree`. -/
theorem isWeaklySquarefree_revMorphism {φ : TauCeti.UniformMorphism L α}
    (hφ : φ.IsWeaklySquarefree) : (revMorphism φ).IsWeaklySquarefree :=
  TauCeti.UniformMorphism.isWeaklySquarefree_iff.mpr <|
    revMorphism_preserve (fun _ hw ↦ List.isWeaklySquarefreeWord_reverse_iff.mpr hw)
      (TauCeti.UniformMorphism.isWeaklySquarefree_iff.mp hφ)

end SymmetryOperations

/-! ### 4. Fixed-point prolongability: counterexamples and repaired characterization -/

section FixedPointProlongability

/-- The `1`-uniform identity morphism on `Fin 3` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2`). -/
def idMorphism1 : TauCeti.UniformMorphism 1 (Fin 3) :=
  ⟨fun a _ ↦ a⟩

lemma idMorphism1_def : idMorphism1 = ⟨fun a _ ↦ a⟩ := rfl

@[simp, grind =]
lemma wordBlock_idMorphism1 (a : Fin 3) : idMorphism1.wordBlock a = [a] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  rw [idMorphism1.getElem_wordBlock]
  rfl

/-- Counterexample to the unguarded fixed-point existence claim: `idMorphism1` satisfies
`wordBlock 0 = [0] ++ []`, yet every iterate `idMorphism1.iterWord 0 n` has length `1`, so the
iterate lengths are bounded and `idMorphism1.toEnd` is not prolongable at `0`. -/
theorem lemma0_counterexample_id :
    idMorphism1.wordBlock 0 = [0] ++ [] ∧
      (∀ n : ℕ, (idMorphism1.iterWord 0 n).length = 1) ∧
      ¬ (∀ N : ℕ, ∃ n : ℕ, N ≤ (idMorphism1.iterWord 0 n).length) ∧
      ¬ FreeMonoid.IsProlongableAt idMorphism1.toEnd 0 := by
  have hwb : idMorphism1.wordBlock 0 = [0] ++ [] := by simp
  have hiter : ∀ n : ℕ, (idMorphism1.iterWord 0 n).length = 1 := fun n ↦ by simp
  have hunb : ¬ (∀ N : ℕ, ∃ n : ℕ, N ≤ (idMorphism1.iterWord 0 n).length) := by
    intro h
    obtain ⟨n, hn⟩ := h 2
    rw [hiter n] at hn
    omega
  have hprol : ¬ FreeMonoid.IsProlongableAt idMorphism1.toEnd 0 := by
    intro h
    obtain ⟨n, hn⟩ := (FreeMonoid.isProlongableAt_iff.mp h).2 2
    have hpow : ∀ m : ℕ, (idMorphism1.toEnd ^ m) (.of (0 : Fin 3)) = .of 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply, ih,
          TauCeti.UniformMorphism.toEnd_of, wordBlock_idMorphism1]
        rfl
    rw [hpow n] at hn
    simp at hn
  exact ⟨hwb, hiter, hunb, hprol⟩

/-- Erasing binary endomorphism (`0 ↦ [0, 1], 1 ↦ []`) on `FreeMonoid (Fin 2)`. -/
def erasingCounterexample : Monoid.End (FreeMonoid (Fin 2)) :=
  FreeMonoid.lift fun a ↦ match a with
    | 0 => FreeMonoid.ofList ([0, 1] : List (Fin 2))
    | 1 => 1

lemma erasingCounterexample_def :
    erasingCounterexample = FreeMonoid.lift fun a : Fin 2 ↦ match a with
      | 0 => FreeMonoid.ofList ([0, 1] : List (Fin 2))
      | 1 => 1 := rfl

@[simp]
private lemma erasingCounterexample_of_zero :
    erasingCounterexample (.of 0) = FreeMonoid.ofList ([0, 1] : List (Fin 2)) :=
  FreeMonoid.lift_eval_of _ 0

@[simp]
private lemma erasingCounterexample_of_one :
    erasingCounterexample (.of 1) = 1 :=
  FreeMonoid.lift_eval_of _ 1

/-- Counterexample showing that even a nonempty suffix `V = [1]` in `σ(0) = 0V` does not suffice
when `σ` erases letters: `(erasingCounterexample (.of 0)).toList = [0, 1]`, yet every iterate
`((erasingCounterexample ^ n) (.of 0)).toList` has length at most `2`. -/
theorem lemma0_counterexample_erasing :
    (erasingCounterexample (.of 0)).toList = [0, 1] ∧
      (∀ n : ℕ, ((erasingCounterexample ^ n) (.of 0)).toList.length ≤ 2) ∧
      ¬ FreeMonoid.IsProlongableAt erasingCounterexample 0 := by
  have h0 : (erasingCounterexample (.of 0)).toList = [0, 1] := by simp
  have hstep : erasingCounterexample (FreeMonoid.ofList ([0, 1] : List (Fin 2))) =
      FreeMonoid.ofList ([0, 1] : List (Fin 2)) := by
    have hmul : FreeMonoid.ofList ([0, 1] : List (Fin 2)) = .of 0 * .of 1 :=
      FreeMonoid.ext (by simp)
    conv_lhs => rw [hmul]
    rw [map_mul, erasingCounterexample_of_zero, erasingCounterexample_of_one, mul_one]
  have hpow : ∀ n : ℕ, ((erasingCounterexample ^ n) (.of 0)).toList.length ≤ 2 := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      have hm : (erasingCounterexample ^ (m + 1)) (.of 0) =
          FreeMonoid.ofList ([0, 1] : List (Fin 2)) := by
        induction m with
        | zero => simp
        | succ k ih => rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply, ih, hstep]
      rw [hm, FreeMonoid.toList_ofList]
      decide
  have hprol : ¬ FreeMonoid.IsProlongableAt erasingCounterexample 0 := by
    intro h
    obtain ⟨n, hn⟩ := (FreeMonoid.isProlongableAt_iff.mp h).2 3
    have hle := hpow n
    omega
  exact ⟨h0, hpow, hprol⟩

/-- Repaired characterization of prolongability for a general free-monoid endomorphism `σ`:
`σ` is prolongable at `u` if and only if `σ` admits an infinite fixed point starting at `u` and
the iterate lengths `((σ ^ n) (.of u)).toList.length` are unbounded. -/
theorem lemma0_repaired {α : Type*} (σ : Monoid.End (FreeMonoid α)) (u : α) :
    FreeMonoid.IsProlongableAt σ u ↔
      (∃ z : ℕ → α, FreeMonoid.IsInfiniteFixedPoint σ z ∧ z 0 = u) ∧
        (∀ N : ℕ, ∃ n : ℕ, N ≤ ((σ ^ n) (.of u)).toList.length) :=
  FreeMonoid.isProlongableAt_iff_exists_isInfiniteFixedPoint_and_unbounded

/-- For an `L`-uniform morphism `φ` with `2 ≤ L`, existence of an infinite word `z` with `z 0 = u`
matching all iterates `φ.iterWord u m` is equivalent to `φ.wordBlock u = u :: v` for some `v`. -/
theorem lemma0_uniform {L : ℕ} [NeZero L] (hL : 2 ≤ L) {α : Type*}
    (φ : TauCeti.UniformMorphism L α) (u : α) :
    (∃ z : ℕ → α, (∀ m : ℕ, List.infPrefix z (L ^ m) = φ.iterWord u m) ∧ z 0 = u) ↔
      ∃ v : List α, φ.wordBlock u = u :: v := by
  constructor
  · rintro ⟨z, hm, hz0⟩
    have h1 := hm 1
    rw [pow_one, φ.iterWord_one u] at h1
    have hpos : 0 < (φ.wordBlock u).length := by rw [φ.length_wordBlock]; omega
    obtain ⟨a, v, hav⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos)
    have h0 := congrArg (·[0]?) h1
    rw [List.getElem?_infPrefix, ite_eq_left_iff.mpr (by omega), hz0, hav,
      List.getElem?_cons_zero, Option.some.injEq] at h0
    exact ⟨v, by rw [hav, h0]⟩
  · rintro ⟨v, hv⟩
    have hprol : φ.IsProlongable u := by
      rw [TauCeti.UniformMorphism.isProlongable_iff]
      have hpos : 0 < (φ.wordBlock u).length := by rw [φ.length_wordBlock]; omega
      have hget := φ.getElem_wordBlock u 0 hpos
      have hd0 : (⟨0, φ.length_wordBlock u ▸ hpos⟩ : Fin L) = 0 := Fin.ext rfl
      rw [hd0] at hget
      rw [← hget]
      simp [hv]
    refine ⟨φ.fixedPoint u, fun m ↦ ?_, φ.fixedPoint_zero u⟩
    rw [hprol.iterWord_eq_map_range hL m, List.infPrefix_def]

end FixedPointProlongability

/-! ### 5. The three newly created ternary uniform morphisms -/

section NewlyCreatedMorphisms

/-- The `5`-uniform cyclic ternary morphism `0 ↦ 01210`, `1 ↦ 12021`, `2 ↦ 20102`. -/
def phi5 : TauCeti.UniformMorphism 5 (Fin 3) where
  block a d := match d.1 with
    | 0 => a
    | 1 => a + 1
    | 2 => a + 2
    | 3 => a + 1
    | _ => a

lemma phi5_def : phi5 = ⟨fun a d ↦ match d.1 with
    | 0 => a | 1 => a + 1 | 2 => a + 2 | 3 => a + 1 | _ => a⟩ := rfl

@[simp, grind =]
lemma wordBlock_phi5 (a : Fin 3) :
    phi5.wordBlock a = [a, a + 1, a + 2, a + 1, a] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [phi5.getElem_wordBlock]
  rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | (simp at hi; omega)

/-- `phi5` is cyclic on `Fin 3`. -/
lemma isCyclic_phi5 : IsCyclic phi5 := by decide

/-- `phi5` is prolongable at `0 : Fin 3`. -/
lemma isProlongable_phi5_zero : phi5.IsProlongable 0 := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]; rfl

/-- The `4`-uniform cyclic ternary morphism `0 ↦ 0110`, `1 ↦ 1221`, `2 ↦ 2002`. -/
def phi4 : TauCeti.UniformMorphism 4 (Fin 3) where
  block a d := match d.1 with
    | 0 => a
    | 1 => a + 1
    | 2 => a + 1
    | _ => a

lemma phi4_def : phi4 = ⟨fun a d ↦ match d.1 with
    | 0 => a | 1 => a + 1 | 2 => a + 1 | _ => a⟩ := rfl

@[simp, grind =]
lemma wordBlock_phi4 (a : Fin 3) :
    phi4.wordBlock a = [a, a + 1, a + 1, a] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [phi4.getElem_wordBlock]
  rcases i with _ | _ | _ | _ | i <;> first | rfl | (simp at hi; omega)

/-- `phi4` is cyclic on `Fin 3`. -/
lemma isCyclic_phi4 : IsCyclic phi4 := by decide

/-- `phi4` is prolongable at `0 : Fin 3`. -/
lemma isProlongable_phi4_zero : phi4.IsProlongable 0 := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]; rfl

/-- The `3`-uniform cyclic ternary morphism `0 ↦ 010`, `1 ↦ 121`, `2 ↦ 202`. -/
def phi3Prime : TauCeti.UniformMorphism 3 (Fin 3) where
  block a d := match d.1 with
    | 0 => a
    | 1 => a + 1
    | _ => a

lemma phi3Prime_def : phi3Prime = ⟨fun a d ↦ match d.1 with
    | 0 => a | 1 => a + 1 | _ => a⟩ := rfl

@[simp, grind =]
lemma wordBlock_phi3Prime (a : Fin 3) :
    phi3Prime.wordBlock a = [a, a + 1, a] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [phi3Prime.getElem_wordBlock]
  rcases i with _ | _ | _ | i <;> first | rfl | (simp at hi; omega)

/-- `phi3Prime` is cyclic on `Fin 3`. -/
lemma isCyclic_phi3Prime : IsCyclic phi3Prime := by decide

/-- `phi3Prime` is prolongable at `0 : Fin 3`. -/
lemma isProlongable_phi3Prime_zero : phi3Prime.IsProlongable 0 := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]; rfl

end NewlyCreatedMorphisms

end Papers.arxiv_1505_00019
