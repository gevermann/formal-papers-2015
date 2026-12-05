module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshar Varma, "Existence of k-ary Trees:
   Subtree Sizes, Heights and Depths", arXiv:1510.00958, https://arxiv.org/abs/1510.00958.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_1510_00958.ParentArray
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP Membership of Tree Realization Problems (`arXiv:1510.00958`)

Using the parent-array representation in `ParentArray.lean`, this module builds polynomial-time
verifiers and certifies `∈ NP` for all `k`-ary and full `k`-ary tree-realization problems
involving subtree sizes (Section 3.1.3, Corollaries 3.2, 5.1, 5.2, 5.3).
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time permutation check and parent-array evaluators -/

/-- `checkPerm l₁ l₂` tests whether `l₁` and `l₂` are permutations of each other. -/
@[expose] def checkPerm {α : Type} [BEq α] (l₁ l₂ : List α) : Bool :=
  l₁.all (fun x => l₁.count x == l₂.count x) && l₂.all (fun x => l₁.count x == l₂.count x)

/-- `checkPerm` decides `List.Perm` for any `LawfulBEq` type. -/
theorem checkPerm_eq_true_iff {α : Type} [BEq α] [LawfulBEq α] (l₁ l₂ : List α) :
    checkPerm l₁ l₂ = true ↔ l₁.Perm l₂ := by
  rw [List.perm_iff_count]
  simp only [checkPerm, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩ a
    by_cases ha1 : a ∈ l₁
    · exact h1 a ha1
    · by_cases ha2 : a ∈ l₂
      · exact h2 a ha2
      · rw [List.count_eq_zero.mpr ha1, List.count_eq_zero.mpr ha2]
  · intro hall
    exact ⟨fun x _ => hall x, fun x _ => hall x⟩

/-- Polynomial-time computability of `checkPerm` on any list encoding `encList enc`. -/
theorem computableInPolyTime_checkPerm {α : Type} [BEq α] [LawfulBEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List α => checkPerm p.1 p.2)
      (encPair (encList enc) (encList enc)) encBool := by
  unfold checkPerm
  have hcnt1 : ComputableInPolyTime (fun p : (List α × List α) × α => p.1.1.count p.2)
      (encPair (encPair (encList enc) (encList enc)) enc) encUnary := by fun_prop
  have hcnt2 : ComputableInPolyTime (fun p : (List α × List α) × α => p.1.2.count p.2)
      (encPair (encPair (encList enc) (encList enc)) enc) encUnary := by fun_prop
  have hcmp : ComputableInPolyTime
      (fun p : (List α × List α) × α => p.1.1.count p.2 == p.1.2.count p.2)
      (encPair (encPair (encList enc) (encList enc)) enc) encBool :=
    ComputableInPolyTime.unary_beq hcnt1 hcnt2
  have ha1 : ComputableInPolyTime
      (fun p : List α × List α => p.1.all fun x => p.1.count x == p.2.count x)
      (encPair (encList enc) (encList enc)) encBool :=
    ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst (encList enc) (encList enc)) hcmp
  have ha2 : ComputableInPolyTime
      (fun p : List α × List α => p.2.all fun x => p.1.count x == p.2.count x)
      (encPair (encList enc) (encList enc)) encBool :=
    ComputableInPolyTime.allWithInput (ComputableInPolyTime.snd (encList enc) (encList enc)) hcmp
  exact ComputableInPolyTime.bool_and.comp (ha1.prod ha2)

/-- `checkValidParentArray` is computable in polynomial time on `encList encUnary`. -/
@[fun_prop]
theorem computableInPolyTime_checkValidParentArray :
    ComputableInPolyTime checkValidParentArray (encList encUnary) encBool := by
  rw [show checkValidParentArray = fun p : List ℕ =>
      decide (0 < p.length) && (p.getD 0 0 == 0) &&
        (List.range p.length).all fun i => decide (i = 0 ∨ p.getD i 0 < i) from
    funext checkValidParentArray_eq_bool]
  fun_prop

/-- `parentAnc` is computable in polynomial time when `p`, `s`, `v` are encoded in unary. -/
@[fun_prop]
theorem computableInPolyTime_parentAnc :
    ComputableInPolyTime (fun x : List ℕ × (ℕ × ℕ) => parentAnc x.1 x.2.1 x.2.2)
      (encPair (encList encUnary) (encPair encUnary encUnary)) encUnary := by
  let step : List ℕ × ℕ → List ℕ × ℕ := fun q => (q.1, parentStepCapped q.1 q.2)
  have hstep : ComputableInPolyTime step (encPair (encList encUnary) encUnary)
      (encPair (encList encUnary) encUnary) := by
    rw [show step = fun q => (q.1, min (q.1.getD q.2 0) q.1.length) from
      funext fun q => by simp only [step, parentStepCapped_eq_min]]
    fun_prop
  have hiter_fst : ∀ (p : List ℕ) (v s : ℕ), (step^[s] (p, v)).1 = p := by
    intro p v s
    induction s with
    | zero => rfl
    | succ s ih => simp only [Function.iterate_succ_apply', step, ih]
  have hiter_snd : ∀ (p : List ℕ) (v s : ℕ), (step^[s] (p, v)).2 = parentAnc p s v := by
    intro p v s
    induction s with
    | zero => rfl
    | succ s ih =>
      simp only [Function.iterate_succ_apply', step, parentAnc_succ_outer, hiter_fst, ih]
  have hiter : ComputableInPolyTime
      (fun x : List ℕ × (ℕ × ℕ) => step^[x.2.1] (x.1, x.2.2))
      (encPair (encList encUnary) (encPair encUnary encUnary))
      (encPair (encList encUnary) encUnary) :=
    (ComputableInPolyTime.iterate_spec
      (encIn := encPair (encList encUnary) (encPair encUnary encUnary))
      (encState := encPair (encList encUnary) encUnary)
      (count := fun x => x.2.1) (init := fun x => (x.1, x.2.2)) (step := step)
      (by fun_prop) (by fun_prop) hstep
      (invariant := fun x _ st => st.1 = x.1 ∧ st.2 ≤ max x.2.2 x.1.length)
      (fun x => ⟨rfl, Nat.le_max_left _ _⟩)
      (fun x _ st _ ⟨h1, _⟩ => ⟨h1, by
        dsimp only [step]; rw [parentStepCapped_eq_min, h1]
        exact (Nat.min_le_right _ _).trans (Nat.le_max_right _ _)⟩)
      (size := fun x => 2 * (encPair (encList encUnary) (encPair encUnary encUnary) x).length + 1)
      (by
        refine ⟨fun n => 2 * n + 1, by fun_prop, fun x => le_rfl⟩)
      (fun x _ st _ ⟨h1, h2⟩ => by
        rw [length_encPair, h1, length_encPair, length_encPair]
        have hu1 : (encUnary st.2).length = st.2 := List.length_replicate
        have hu2 : (encUnary x.2.2).length = x.2.2 := List.length_replicate
        have hlen_p : x.1.length ≤ (encList encUnary x.1).length :=
          length_le_length_encList encUnary x.1
        rw [hu1, hu2]
        omega)).1
  have hcomp := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp hiter
  have heq : (fun x : List ℕ × (ℕ × ℕ) => (step^[x.2.1] (x.1, x.2.2)).2) =
      (fun x : List ℕ × (ℕ × ℕ) => parentAnc x.1 x.2.1 x.2.2) :=
    funext fun x => hiter_snd x.1 x.2.2 x.2.1
  rwa [← heq]

/-- `parentIsDesc` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parentIsDesc :
    ComputableInPolyTime (fun x : List ℕ × (ℕ × ℕ) => parentIsDesc x.1 x.2.1 x.2.2)
      (encPair (encList encUnary) (encPair encUnary encUnary)) encBool := by
  rw [show (fun x : List ℕ × (ℕ × ℕ) => parentIsDesc x.1 x.2.1 x.2.2) =
      (fun x : List ℕ × (ℕ × ℕ) =>
        (List.range x.1.length).any fun s => parentAnc x.1 s x.2.2 == x.2.1)
    from funext fun x => parentIsDesc_eq_any x.1 x.2.1 x.2.2]
  refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
  have harg : ComputableInPolyTime
      (fun q : (List ℕ × (ℕ × ℕ)) × ℕ => (q.1.1, (q.2, q.1.2.2)))
      (encPair (encPair (encList encUnary) (encPair encUnary encUnary)) encUnary)
      (encPair (encList encUnary) (encPair encUnary encUnary)) := by fun_prop
  have hanc : ComputableInPolyTime
      (fun q : (List ℕ × (ℕ × ℕ)) × ℕ => parentAnc q.1.1 q.2 q.1.2.2)
      (encPair (encPair (encList encUnary) (encPair encUnary encUnary)) encUnary) encUnary :=
    computableInPolyTime_parentAnc.comp harg
  exact ComputableInPolyTime.unary_beq hanc (by fun_prop)

/-- `parentSubtreeSize` is computable in polynomial time (output in unary). -/
@[fun_prop]
theorem computableInPolyTime_parentSubtreeSize :
    ComputableInPolyTime (fun x : List ℕ × ℕ => parentSubtreeSize x.1 x.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  rw [show (fun x : List ℕ × ℕ => parentSubtreeSize x.1 x.2) =
      (fun x : List ℕ × ℕ => (List.range x.1.length).countP fun v => parentIsDesc x.1 x.2 v)
    from funext fun x => parentSubtreeSize_eq_countP x.1 x.2]
  have harg : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => (q.1.1, (q.1.2, q.2)))
      (encPair (encPair (encList encUnary) encUnary) encUnary)
      (encPair (encList encUnary) (encPair encUnary encUnary)) := by fun_prop
  exact ComputableInPolyTime.countPWithInput (by fun_prop)
    (computableInPolyTime_parentIsDesc.comp harg)

/-- `parentDepth` is computable in polynomial time (output in unary). -/
@[fun_prop]
theorem computableInPolyTime_parentDepth :
    ComputableInPolyTime (fun x : List ℕ × ℕ => parentDepth x.1 x.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  rw [show (fun x : List ℕ × ℕ => parentDepth x.1 x.2) =
      (fun x : List ℕ × ℕ => (List.range x.1.length).countP fun s => parentAnc x.1 s x.2 != 0)
    from funext fun x => parentDepth_eq_countP x.1 x.2]
  refine ComputableInPolyTime.countPWithInput (by fun_prop) ?_
  have harg : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => (q.1.1, (q.2, q.1.2)))
      (encPair (encPair (encList encUnary) encUnary) encUnary)
      (encPair (encList encUnary) (encPair encUnary encUnary)) := by fun_prop
  have hanc : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => parentAnc q.1.1 q.2 q.1.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary :=
    computableInPolyTime_parentAnc.comp harg
  exact ComputableInPolyTime.bne hanc (ComputableInPolyTime.const 0)

/-- `parentHeight` is computable in polynomial time (output in unary). -/
@[fun_prop]
theorem computableInPolyTime_parentHeight :
    ComputableInPolyTime (fun x : List ℕ × ℕ => parentHeight x.1 x.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  rw [show (fun x : List ℕ × ℕ => parentHeight x.1 x.2) =
      (fun x : List ℕ × ℕ =>
        (((List.range x.1.length).filter fun v => parentIsDesc x.1 x.2 v).map fun v =>
          parentDepth x.1 v - parentDepth x.1 x.2).foldl max 0)
    from funext fun x => by rw [parentHeight_eq_listMax, listMax_eq_foldl]]
  have harg : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => (q.1.1, (q.1.2, q.2)))
      (encPair (encPair (encList encUnary) encUnary) encUnary)
      (encPair (encList encUnary) (encPair encUnary encUnary)) := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun x : List ℕ × ℕ => (List.range x.1.length).filter fun v => parentIsDesc x.1 x.2 v)
      (encPair (encList encUnary) encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (by fun_prop)
      (computableInPolyTime_parentIsDesc.comp harg)
  have harg1 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => (q.1.1, q.2))
      (encPair (encPair (encList encUnary) encUnary) encUnary)
      (encPair (encList encUnary) encUnary) := by fun_prop
  have harg2 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => (q.1.1, q.1.2))
      (encPair (encPair (encList encUnary) encUnary) encUnary)
      (encPair (encList encUnary) encUnary) := by fun_prop
  have hmap : ComputableInPolyTime
      (fun x : List ℕ × ℕ =>
        ((List.range x.1.length).filter fun v => parentIsDesc x.1 x.2 v).map fun v =>
          parentDepth x.1 v - parentDepth x.1 x.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hfilt
      (ComputableInPolyTime.unary_sub'
        (computableInPolyTime_parentDepth.comp harg1)
        (computableInPolyTime_parentDepth.comp harg2))
  exact (ComputableInPolyTime.unary_foldl_max 0).comp hmap

/-- `parentChildCount` is computable in polynomial time (output in unary). -/
@[fun_prop]
theorem computableInPolyTime_parentChildCount :
    ComputableInPolyTime (fun x : List ℕ × ℕ => parentChildCount x.1 x.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  rw [show (fun x : List ℕ × ℕ => parentChildCount x.1 x.2) =
      (fun x : List ℕ × ℕ =>
        (List.range x.1.length).countP fun v => decide (x.2 < v ∧ x.1.getD v 0 = x.2))
    from funext fun x => parentChildCount_eq_countP x.1 x.2]
  exact ComputableInPolyTime.countPWithInput (by fun_prop) (by fun_prop)

/-- Checking `IsKary k` on a parent array. -/
@[expose] def checkParentKary (k : ℕ) (p : List ℕ) : Bool :=
  checkValidParentArray p &&
    (List.range p.length).all fun u => decide (parentChildCount p u ≤ k)

/-- Checking `IsFullKary k` on a parent array. -/
@[expose] def checkParentFullKary (k : ℕ) (p : List ℕ) : Bool :=
  checkValidParentArray p &&
    (List.range p.length).all fun u =>
      decide (parentChildCount p u = 0 ∨ parentChildCount p u = k)

/-- `checkParentKary` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkParentKary (k : ℕ) :
    ComputableInPolyTime (checkParentKary k) (encList encUnary) encBool := by
  unfold checkParentKary
  have hall : ComputableInPolyTime
      (fun p : List ℕ => (List.range p.length).all fun u => decide (parentChildCount p u ≤ k))
      (encList encUnary) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp (computableInPolyTime_checkValidParentArray.prod hall)

/-- `checkParentFullKary` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkParentFullKary (k : ℕ) :
    ComputableInPolyTime (checkParentFullKary k) (encList encUnary) encBool := by
  unfold checkParentFullKary
  have hall : ComputableInPolyTime
      (fun p : List ℕ => (List.range p.length).all fun u =>
        decide (parentChildCount p u = 0 ∨ parentChildCount p u = k))
      (encList encUnary) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp (computableInPolyTime_checkValidParentArray.prod hall)

/-- List of subtree sizes from parent array `p`. -/
@[expose] def parentSizes (p : List ℕ) : List ℕ :=
  (List.range p.length).map (parentSubtreeSize p)

/-- List of heights from parent array `p`. -/
@[expose] def parentHeights (p : List ℕ) : List ℕ :=
  (List.range p.length).map (parentHeight p)

/-- List of depths from parent array `p`. -/
@[expose] def parentDepths (p : List ℕ) : List ℕ :=
  (List.range p.length).map (parentDepth p)

/-- Length of `parentDepths p` equals `p.length`. -/
@[simp]
theorem length_parentDepths (p : List ℕ) : (parentDepths p).length = p.length := by
  simp [parentDepths]

/-- Indexing equation for `parentDepths p`. -/
theorem getElem_parentDepths (p : List ℕ) (i : ℕ) (hi : i < (parentDepths p).length) :
    (parentDepths p)[i] = parentDepth p i := by
  simp [parentDepths]

/-- List of synchronized `(size, depth)` pairs from `p`. -/
@[expose] def parentSizeDepths (p : List ℕ) : List (ℕ × ℕ) :=
  (List.range p.length).map fun u => (parentSubtreeSize p u, parentDepth p u)

/-- List of synchronized `(size, height)` pairs from `p`. -/
@[expose] def parentSizeHeights (p : List ℕ) : List (ℕ × ℕ) :=
  (List.range p.length).map fun u => (parentSubtreeSize p u, parentHeight p u)

/-- List of synchronized `(size, (height, depth))` triples from `p`. -/
@[expose] def parentSizeHeightDepths (p : List ℕ) : List (ℕ × (ℕ × ℕ)) :=
  (List.range p.length).map fun u => (parentSubtreeSize p u, (parentHeight p u, parentDepth p u))

/-- `parentSizes` is computable in polynomial time from a unary parent array. -/
@[fun_prop]
theorem computableInPolyTime_parentSizes :
    ComputableInPolyTime parentSizes (encList encUnary) encNatList := by
  unfold parentSizes
  exact ComputableInPolyTime.mapWithInput (by fun_prop)
    (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_parentSubtreeSize)

/-- `parentHeights` is computable in polynomial time from a unary parent array. -/
@[fun_prop]
theorem computableInPolyTime_parentHeights :
    ComputableInPolyTime parentHeights (encList encUnary) encNatList := by
  unfold parentHeights
  exact ComputableInPolyTime.mapWithInput (by fun_prop)
    (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_parentHeight)

/-- `parentDepths` is computable in polynomial time from a unary parent array. -/
@[fun_prop]
theorem computableInPolyTime_parentDepths :
    ComputableInPolyTime parentDepths (encList encUnary) encNatList := by
  unfold parentDepths
  exact ComputableInPolyTime.mapWithInput (by fun_prop)
    (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_parentDepth)

/-- `parentSizeDepths` is computable in polynomial time from a unary parent array. -/
@[fun_prop]
theorem computableInPolyTime_parentSizeDepths :
    ComputableInPolyTime parentSizeDepths (encList encUnary) encPairList := by
  unfold parentSizeDepths
  exact ComputableInPolyTime.mapWithInput (by fun_prop)
    ((ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_parentSubtreeSize).prod
      (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_parentDepth))

/-- `parentSizeHeights` is computable in polynomial time from a unary parent array. -/
@[fun_prop]
theorem computableInPolyTime_parentSizeHeights :
    ComputableInPolyTime parentSizeHeights (encList encUnary) encPairList := by
  unfold parentSizeHeights
  exact ComputableInPolyTime.mapWithInput (by fun_prop)
    ((ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_parentSubtreeSize).prod
      (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_parentHeight))

/-- `parentSizeHeightDepths` is computable in polynomial time from a unary parent array. -/
@[fun_prop]
theorem computableInPolyTime_parentSizeHeightDepths :
    ComputableInPolyTime parentSizeHeightDepths (encList encUnary) encTripleList := by
  unfold parentSizeHeightDepths
  exact ComputableInPolyTime.mapWithInput (by fun_prop)
    ((ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_parentSubtreeSize).prod
      ((ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_parentHeight).prod
        (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_parentDepth)))

/-- Permutation correspondence between `(treeOfParents p).subtreeSizes` and `parentSizes p`. -/
theorem treeOfParents_subtreeSizes_perm {p : List ℕ} (hp : IsValidParentArray p) :
    (treeOfParents p).subtreeSizes.Perm (parentSizes p) := by
  have h := (treeOfParents_sizeHeightDepths_perm hp).map Prod.fst
  simpa only [RootedTree.map_fst_sizeHeightDepths, List.map_map, Function.comp_def,
    parentSizes] using h

/-- Permutation correspondence between `(treeOfParents p).heights` and `parentHeights p`. -/
theorem treeOfParents_heights_perm {p : List ℕ} (hp : IsValidParentArray p) :
    (treeOfParents p).heights.Perm (parentHeights p) := by
  have h := (treeOfParents_sizeHeightDepths_perm hp).map fun x => x.2.1
  simpa only [RootedTree.map_height_sizeHeightDepths, List.map_map, Function.comp_def,
    parentHeights] using h

/-- Permutation correspondence between `(treeOfParents p).depths` and `parentDepths p`. -/
theorem treeOfParents_depths_perm {p : List ℕ} (hp : IsValidParentArray p) :
    (treeOfParents p).depths.Perm (parentDepths p) := by
  have h := (treeOfParents_sizeHeightDepths_perm hp).map fun x => x.2.2
  simpa only [RootedTree.map_depth_sizeHeightDepths, List.map_map, Function.comp_def,
    parentDepths] using h

/-- Permutation correspondence between `(treeOfParents p).heightDepths` and the `(height, depth)`
projection of `p`. -/
theorem treeOfParents_heightDepths_perm {p : List ℕ} (hp : IsValidParentArray p) :
    (treeOfParents p).heightDepths.Perm
      ((List.range p.length).map fun u => (parentHeight p u, parentDepth p u)) := by
  have h := (treeOfParents_sizeHeightDepths_perm hp).map Prod.snd
  simpa only [RootedTree.map_snd_sizeHeightDepths, List.map_map, Function.comp_def] using h

/-- Witness length bound: `(encList encUnary (parentsOfTree t)).length ≤ 2 * n^2 + n`. -/
theorem length_encList_parentsOfTree_le (t : RootedTree) :
    (encList encUnary (parentsOfTree t)).length ≤ 2 * t.numNodes ^ 2 + t.numNodes := by
  have hvalid := isValidParentArray_parentsOfTree t
  have hlen : (parentsOfTree t).length = t.numNodes := length_parentsOfTreeAux 0 0 t
  have hbound : ∀ x ∈ parentsOfTree t, (encUnary x).length ≤ t.numNodes := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    change (List.replicate (parentsOfTree t)[i] true).length ≤ t.numNodes
    rw [List.length_replicate]
    have hget : (parentsOfTree t).getD i 0 = (parentsOfTree t)[i] := by
      simp [List.getD_eq_getElem?_getD, hi]
    by_cases hi0 : i = 0
    · subst hi0; rw [← hget, hvalid.2.1]; exact Nat.zero_le _
    · have := hvalid.2.2 i (by omega) hi
      omega
  have hle := length_encList_le encUnary (parentsOfTree t) hbound
  rw [hlen] at hle
  calc (encList encUnary (parentsOfTree t)).length ≤ t.numNodes * (2 * t.numNodes + 1) := hle
    _ = 2 * t.numNodes ^ 2 + t.numNodes := by ring

/-! ### Uniform `NP`-membership builders -/

private theorem mem_NP_of_parentCheck {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {treePred : RootedTree → Prop} {pCheck : List ℕ → Bool}
    {attrCheck : α × List ℕ → Bool}
    (hpCheck : ComputableInPolyTime pCheck (encList encUnary) encBool)
    (hattrCheck : ComputableInPolyTime attrCheck (encPair enc (encList encUnary)) encBool)
    (hpSound : ∀ p, pCheck p = true → IsValidParentArray p ∧ treePred (treeOfParents p))
    (hpComp : ∀ t, treePred t → pCheck (parentsOfTree t) = true)
    (hSound : ∀ a p, IsValidParentArray p → treePred (treeOfParents p) →
      attrCheck (a, p) = true → a ∈ A)
    (hComp : ∀ a ∈ A, ∃ t : RootedTree, treePred t ∧ attrCheck (a, parentsOfTree t) = true ∧
      t.numNodes ≤ (enc a).length) :
    A ∈ NP enc := by
  let q : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.X
  refine mem_NP_of_check (Decoder.list Decoder.unary) (p := q)
    (check := fun x : α × List ℕ => pCheck x.2 && attrCheck x)
    (ComputableInPolyTime.bool_and.comp
      ((hpCheck.comp (ComputableInPolyTime.snd enc (encList encUnary))).prod hattrCheck))
    (fun a p h => by
      simp only [Bool.and_eq_true] at h
      obtain ⟨hval, hpred⟩ := hpSound p h.1
      exact hSound a p hval hpred h.2)
    (fun a ha => by
      obtain ⟨t, ht, hchk, hnum⟩ := hComp a ha
      refine ⟨parentsOfTree t, by simp [hpComp t ht, hchk], ?_⟩
      have h1 := length_encList_parentsOfTree_le t
      have h2 : 2 * t.numNodes ^ 2 + t.numNodes ≤ q.eval (enc a).length := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        nlinarith
      exact h1.trans h2)

private theorem checkParentKary_iff (k : ℕ) (p : List ℕ) :
    checkParentKary k p = true ↔ IsValidParentArray p ∧ (treeOfParents p).IsKary k := by
  simp only [checkParentKary, Bool.and_eq_true, checkValidParentArray_eq_true_iff,
    List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨hp, hall⟩ => ⟨hp, (treeOfParents_isKary_iff hp k).mpr hall⟩,
    fun ⟨hp, hk⟩ => ⟨hp, (treeOfParents_isKary_iff hp k).mp hk⟩⟩

private theorem checkParentFullKary_iff (k : ℕ) (p : List ℕ) :
    checkParentFullKary k p = true ↔ IsValidParentArray p ∧ (treeOfParents p).IsFullKary k := by
  simp only [checkParentFullKary, Bool.and_eq_true, checkValidParentArray_eq_true_iff,
    List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨hp, hall⟩ => ⟨hp, (treeOfParents_isFullKary_iff hp k).mpr hall⟩,
    fun ⟨hp, hk⟩ => ⟨hp, (treeOfParents_isFullKary_iff hp k).mp hk⟩⟩

private theorem treeOfParents_sizes_perm {p : List ℕ} (hp : IsValidParentArray p) :
    (treeOfParents p).subtreeSizes.Perm (parentSizes p) :=
  treeOfParents_subtreeSizes_perm hp

private theorem treeOfParents_sizeDepths_perm {p : List ℕ} (hp : IsValidParentArray p) :
    (treeOfParents p).sizeDepths.Perm (parentSizeDepths p) := by
  have h := (treeOfParents_sizeHeightDepths_perm hp).map (fun x => (x.1, x.2.2))
  simpa only [RootedTree.map_sizeDepth_sizeHeightDepths, parentSizeDepths, List.map_map,
    Function.comp_def] using h

private theorem treeOfParents_sizeHeights_perm {p : List ℕ} (hp : IsValidParentArray p) :
    (treeOfParents p).sizeHeights.Perm (parentSizeHeights p) := by
  have h := (treeOfParents_sizeHeightDepths_perm hp).map (fun x => (x.1, x.2.1))
  simpa only [RootedTree.map_sizeHeight_sizeHeightDepths, parentSizeHeights, List.map_map,
    Function.comp_def] using h

/-- Reusable synchronized list-realization `∈ NP` builder. -/
private theorem mem_NP_sync {γ : Type} [BEq γ] [LawfulBEq γ] (encγ : γ ↪ List Bool)
    {treePred : RootedTree → Prop} {pCheck : List ℕ → Bool}
    (hpCheck : ComputableInPolyTime pCheck (encList encUnary) encBool)
    (hpSound : ∀ p, pCheck p = true → IsValidParentArray p ∧ treePred (treeOfParents p))
    (hpComp : ∀ t, treePred t → pCheck (parentsOfTree t) = true)
    (treeAttr : RootedTree → List γ) (parentAttr : List ℕ → List γ)
    (hparentAttr : ComputableInPolyTime parentAttr (encList encUnary) (encList encγ))
    (hlenAttr : ∀ t, (treeAttr t).length = t.numNodes)
    (hpermAttr : ∀ {p}, IsValidParentArray p → (treeAttr (treeOfParents p)).Perm (parentAttr p)) :
    { L : List γ | ∃ t : RootedTree, treePred t ∧ (treeAttr t).Perm L } ∈ NP (encList encγ) := by
  let chk : List γ × List ℕ → Bool := fun x => checkPerm x.1 (parentAttr x.2)
  have hchk : ComputableInPolyTime chk (encPair (encList encγ) (encList encUnary)) encBool :=
    (computableInPolyTime_checkPerm encγ).comp
      ((ComputableInPolyTime.fst (encList encγ) (encList encUnary)).prod
        (hparentAttr.comp (ComputableInPolyTime.snd (encList encγ) (encList encUnary))))
  refine mem_NP_of_parentCheck hpCheck hchk hpSound hpComp
    (fun L p hp hpred hc =>
      ⟨treeOfParents p, hpred, (hpermAttr hp).trans ((checkPerm_eq_true_iff L _).mp hc).symm⟩)
    (fun L ⟨t, ht, hperm⟩ => ⟨t, ht, by
      change checkPerm L (parentAttr (parentsOfTree t)) = true
      rw [checkPerm_eq_true_iff]
      have hp := hpermAttr (isValidParentArray_parentsOfTree t)
      rw [treeOfParents_parentsOfTree] at hp
      exact hperm.symm.trans hp,
      by rw [← hlenAttr t, hperm.length_eq]; exact length_le_length_encList encγ L⟩)

/-- Reusable asynchronized pair-realization `∈ NP` builder. -/
private theorem mem_NP_asyncPair
    {treePred : RootedTree → Prop} {pCheck : List ℕ → Bool}
    (hpCheck : ComputableInPolyTime pCheck (encList encUnary) encBool)
    (hpSound : ∀ p, pCheck p = true → IsValidParentArray p ∧ treePred (treeOfParents p))
    (hpComp : ∀ t, treePred t → pCheck (parentsOfTree t) = true)
    (attr₂ : RootedTree → List ℕ) (pattr₂ : List ℕ → List ℕ)
    (hpattr₂ : ComputableInPolyTime pattr₂ (encList encUnary) encNatList)
    (hperm₂ : ∀ {p}, IsValidParentArray p → (attr₂ (treeOfParents p)).Perm (pattr₂ p)) :
    { q : List ℕ × List ℕ | ∃ t : RootedTree, treePred t ∧
        t.subtreeSizes.Perm q.1 ∧ (attr₂ t).Perm q.2 } ∈ NP encAsyncPair := by
  let chk : (List ℕ × List ℕ) × List ℕ → Bool := fun x =>
    checkPerm x.1.1 (parentSizes x.2) && checkPerm x.1.2 (pattr₂ x.2)
  have hfst := ComputableInPolyTime.fst encAsyncPair (encList encUnary)
  have hsnd := ComputableInPolyTime.snd encAsyncPair (encList encUnary)
  have h1 : ComputableInPolyTime (fun x : (List ℕ × List ℕ) × List ℕ =>
      checkPerm x.1.1 (parentSizes x.2)) (encPair encAsyncPair (encList encUnary)) encBool :=
    (computableInPolyTime_checkPerm encNat).comp
      (((ComputableInPolyTime.fst encNatList encNatList).comp hfst).prod
        (computableInPolyTime_parentSizes.comp hsnd))
  have h2 : ComputableInPolyTime (fun x : (List ℕ × List ℕ) × List ℕ =>
      checkPerm x.1.2 (pattr₂ x.2)) (encPair encAsyncPair (encList encUnary)) encBool :=
    (computableInPolyTime_checkPerm encNat).comp
      (((ComputableInPolyTime.snd encNatList encNatList).comp hfst).prod (hpattr₂.comp hsnd))
  have hchk : ComputableInPolyTime chk (encPair encAsyncPair (encList encUnary)) encBool :=
    ComputableInPolyTime.bool_and.comp (h1.prod h2)
  refine mem_NP_of_parentCheck hpCheck hchk hpSound hpComp
    (fun a p hp hpred hc => by
      simp only [chk, Bool.and_eq_true, checkPerm_eq_true_iff] at hc
      exact ⟨treeOfParents p, hpred, (treeOfParents_sizes_perm hp).trans hc.1.symm,
        (hperm₂ hp).trans hc.2.symm⟩)
    (fun a ⟨t, ht, hps, hp2⟩ => ⟨t, ht, by
      simp only [chk, Bool.and_eq_true, checkPerm_eq_true_iff]
      have hs := treeOfParents_sizes_perm (isValidParentArray_parentsOfTree t)
      have h2' := hperm₂ (isValidParentArray_parentsOfTree t)
      rw [treeOfParents_parentsOfTree] at hs h2'
      exact ⟨hps.symm.trans hs, hp2.symm.trans h2'⟩,
      by
        rw [← RootedTree.length_subtreeSizes, hps.length_eq]
        have hl := length_le_length_encList encNat a.1
        rw [length_encAsyncPair, length_encNatList_eq]
        omega⟩)

/-- Reusable asynchronized triple-realization `∈ NP` builder. -/
private theorem mem_NP_asyncTriple
    {treePred : RootedTree → Prop} {pCheck : List ℕ → Bool}
    (hpCheck : ComputableInPolyTime pCheck (encList encUnary) encBool)
    (hpSound : ∀ p, pCheck p = true → IsValidParentArray p ∧ treePred (treeOfParents p))
    (hpComp : ∀ t, treePred t → pCheck (parentsOfTree t) = true) :
    { q : List ℕ × (List ℕ × List ℕ) | ∃ t : RootedTree, treePred t ∧
        t.subtreeSizes.Perm q.1 ∧ t.heights.Perm q.2.1 ∧ t.depths.Perm q.2.2 } ∈
      NP encAsyncTriple := by
  let chk : (List ℕ × (List ℕ × List ℕ)) × List ℕ → Bool := fun x =>
    checkPerm x.1.1 (parentSizes x.2) &&
    checkPerm x.1.2.1 (parentHeights x.2) &&
    checkPerm x.1.2.2 (parentDepths x.2)
  have hfst := ComputableInPolyTime.fst encAsyncTriple (encList encUnary)
  have hsnd := ComputableInPolyTime.snd encAsyncTriple (encList encUnary)
  have h1 : ComputableInPolyTime (fun x : (List ℕ × (List ℕ × List ℕ)) × List ℕ =>
      checkPerm x.1.1 (parentSizes x.2)) (encPair encAsyncTriple (encList encUnary)) encBool :=
    (computableInPolyTime_checkPerm encNat).comp
      (((ComputableInPolyTime.fst encNatList encAsyncPair).comp hfst).prod
        (computableInPolyTime_parentSizes.comp hsnd))
  have h2 : ComputableInPolyTime (fun x : (List ℕ × (List ℕ × List ℕ)) × List ℕ =>
      checkPerm x.1.2.1 (parentHeights x.2)) (encPair encAsyncTriple (encList encUnary)) encBool :=
    (computableInPolyTime_checkPerm encNat).comp
      (((ComputableInPolyTime.fst encNatList encNatList).comp
        ((ComputableInPolyTime.snd encNatList encAsyncPair).comp hfst)).prod
        (computableInPolyTime_parentHeights.comp hsnd))
  have h3 : ComputableInPolyTime (fun x : (List ℕ × (List ℕ × List ℕ)) × List ℕ =>
      checkPerm x.1.2.2 (parentDepths x.2)) (encPair encAsyncTriple (encList encUnary)) encBool :=
    (computableInPolyTime_checkPerm encNat).comp
      (((ComputableInPolyTime.snd encNatList encNatList).comp
        ((ComputableInPolyTime.snd encNatList encAsyncPair).comp hfst)).prod
        (computableInPolyTime_parentDepths.comp hsnd))
  have hchk : ComputableInPolyTime chk (encPair encAsyncTriple (encList encUnary)) encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
  refine mem_NP_of_parentCheck hpCheck hchk hpSound hpComp
    (fun a p hp hpred hc => by
      simp only [chk, Bool.and_eq_true, checkPerm_eq_true_iff] at hc
      exact ⟨treeOfParents p, hpred, (treeOfParents_sizes_perm hp).trans hc.1.1.symm,
        (treeOfParents_heights_perm hp).trans hc.1.2.symm,
        (treeOfParents_depths_perm hp).trans hc.2.symm⟩)
    (fun a ⟨t, ht, hps, hph, hpd⟩ => ⟨t, ht, by
      simp only [chk, Bool.and_eq_true, checkPerm_eq_true_iff]
      have hs := treeOfParents_sizes_perm (isValidParentArray_parentsOfTree t)
      have hh := treeOfParents_heights_perm (isValidParentArray_parentsOfTree t)
      have hd := treeOfParents_depths_perm (isValidParentArray_parentsOfTree t)
      rw [treeOfParents_parentsOfTree] at hs hh hd
      exact ⟨⟨hps.symm.trans hs, hph.symm.trans hh⟩, hpd.symm.trans hd⟩,
      by
        rw [← RootedTree.length_subtreeSizes, hps.length_eq]
        have hl := length_le_length_encList encNat a.1
        rw [length_encAsyncTriple, length_encNatList_eq]
        omega⟩)

/-! ### NP Membership of all 14 Tree-Realization Problems -/

private theorem length_sizeDepths (t : RootedTree) : t.sizeDepths.length = t.numNodes := by
  rw [← List.length_map (f := Prod.fst), RootedTree.map_fst_sizeDepths,
    RootedTree.length_subtreeSizes]

private theorem length_sizeHeights (t : RootedTree) : t.sizeHeights.length = t.numNodes := by
  rw [← List.length_map (f := Prod.fst), RootedTree.map_fst_sizeHeights,
    RootedTree.length_subtreeSizes]

private theorem length_sizeHeightDepths (t : RootedTree) :
    t.sizeHeightDepths.length = t.numNodes := by
  rw [← List.length_map (f := Prod.fst), RootedTree.map_fst_sizeHeightDepths,
    RootedTree.length_subtreeSizes]

private theorem kary_comp (k : ℕ) (t : RootedTree) (ht : t.IsKary k) :
    checkParentKary k (parentsOfTree t) = true :=
  (checkParentKary_iff k _).mpr
    ⟨isValidParentArray_parentsOfTree t, by rwa [treeOfParents_parentsOfTree]⟩

private theorem fullKary_comp (k : ℕ) (t : RootedTree) (ht : t.IsFullKary k) :
    checkParentFullKary k (parentsOfTree t) = true :=
  (checkParentFullKary_iff k _).mpr
    ⟨isValidParentArray_parentsOfTree t, by rwa [treeOfParents_parentsOfTree]⟩

/-- `SubtreeSizeRealizable k ∈ NP encNatList` (Section 3.1.3). -/
theorem SubtreeSizeRealizable_mem_NP (k : ℕ) : SubtreeSizeRealizable k ∈ NP encNatList :=
  mem_NP_sync encNat (computableInPolyTime_checkParentKary k)
    (fun p h => (checkParentKary_iff k p).mp h) (kary_comp k)
    RootedTree.subtreeSizes parentSizes computableInPolyTime_parentSizes
    RootedTree.length_subtreeSizes treeOfParents_sizes_perm

/-- `FullSubtreeSizeRealizable k ∈ NP encNatList` (Corollary 3.2). -/
theorem FullSubtreeSizeRealizable_mem_NP (k : ℕ) : FullSubtreeSizeRealizable k ∈ NP encNatList :=
  mem_NP_sync encNat (computableInPolyTime_checkParentFullKary k)
    (fun p h => (checkParentFullKary_iff k p).mp h) (fullKary_comp k)
    RootedTree.subtreeSizes parentSizes computableInPolyTime_parentSizes
    RootedTree.length_subtreeSizes treeOfParents_sizes_perm

/-- `SyncSizeDepthRealizable k ∈ NP encPairList` (Corollary 5.1). -/
theorem SyncSizeDepthRealizable_mem_NP (k : ℕ) : SyncSizeDepthRealizable k ∈ NP encPairList :=
  mem_NP_sync (encPair encNat encNat) (computableInPolyTime_checkParentKary k)
    (fun p h => (checkParentKary_iff k p).mp h) (kary_comp k)
    RootedTree.sizeDepths parentSizeDepths computableInPolyTime_parentSizeDepths
    length_sizeDepths treeOfParents_sizeDepths_perm

/-- `FullSyncSizeDepthRealizable k ∈ NP encPairList` (Corollary 5.1). -/
theorem FullSyncSizeDepthRealizable_mem_NP (k : ℕ) :
    FullSyncSizeDepthRealizable k ∈ NP encPairList :=
  mem_NP_sync (encPair encNat encNat) (computableInPolyTime_checkParentFullKary k)
    (fun p h => (checkParentFullKary_iff k p).mp h) (fullKary_comp k)
    RootedTree.sizeDepths parentSizeDepths computableInPolyTime_parentSizeDepths
    length_sizeDepths treeOfParents_sizeDepths_perm

/-- `AsyncSizeDepthRealizable k ∈ NP encAsyncPair` (Corollary 5.1). -/
theorem AsyncSizeDepthRealizable_mem_NP (k : ℕ) : AsyncSizeDepthRealizable k ∈ NP encAsyncPair :=
  mem_NP_asyncPair (computableInPolyTime_checkParentKary k)
    (fun p h => (checkParentKary_iff k p).mp h) (kary_comp k)
    RootedTree.depths parentDepths computableInPolyTime_parentDepths treeOfParents_depths_perm

/-- `FullAsyncSizeDepthRealizable k ∈ NP encAsyncPair` (Corollary 5.1). -/
theorem FullAsyncSizeDepthRealizable_mem_NP (k : ℕ) :
    FullAsyncSizeDepthRealizable k ∈ NP encAsyncPair :=
  mem_NP_asyncPair (computableInPolyTime_checkParentFullKary k)
    (fun p h => (checkParentFullKary_iff k p).mp h) (fullKary_comp k)
    RootedTree.depths parentDepths computableInPolyTime_parentDepths treeOfParents_depths_perm

/-- `SyncSizeHeightRealizable k ∈ NP encPairList` (Corollary 5.2). -/
theorem SyncSizeHeightRealizable_mem_NP (k : ℕ) : SyncSizeHeightRealizable k ∈ NP encPairList :=
  mem_NP_sync (encPair encNat encNat) (computableInPolyTime_checkParentKary k)
    (fun p h => (checkParentKary_iff k p).mp h) (kary_comp k)
    RootedTree.sizeHeights parentSizeHeights computableInPolyTime_parentSizeHeights
    length_sizeHeights treeOfParents_sizeHeights_perm

/-- `FullSyncSizeHeightRealizable k ∈ NP encPairList` (Corollary 5.2). -/
theorem FullSyncSizeHeightRealizable_mem_NP (k : ℕ) :
    FullSyncSizeHeightRealizable k ∈ NP encPairList :=
  mem_NP_sync (encPair encNat encNat) (computableInPolyTime_checkParentFullKary k)
    (fun p h => (checkParentFullKary_iff k p).mp h) (fullKary_comp k)
    RootedTree.sizeHeights parentSizeHeights computableInPolyTime_parentSizeHeights
    length_sizeHeights treeOfParents_sizeHeights_perm

/-- `AsyncSizeHeightRealizable k ∈ NP encAsyncPair` (Corollary 5.2). -/
theorem AsyncSizeHeightRealizable_mem_NP (k : ℕ) : AsyncSizeHeightRealizable k ∈ NP encAsyncPair :=
  mem_NP_asyncPair (computableInPolyTime_checkParentKary k)
    (fun p h => (checkParentKary_iff k p).mp h) (kary_comp k)
    RootedTree.heights parentHeights computableInPolyTime_parentHeights treeOfParents_heights_perm

/-- `FullAsyncSizeHeightRealizable k ∈ NP encAsyncPair` (Corollary 5.2). -/
theorem FullAsyncSizeHeightRealizable_mem_NP (k : ℕ) :
    FullAsyncSizeHeightRealizable k ∈ NP encAsyncPair :=
  mem_NP_asyncPair (computableInPolyTime_checkParentFullKary k)
    (fun p h => (checkParentFullKary_iff k p).mp h) (fullKary_comp k)
    RootedTree.heights parentHeights computableInPolyTime_parentHeights treeOfParents_heights_perm

/-- `SyncSizeHeightDepthRealizable k ∈ NP encTripleList` (Corollary 5.3). -/
theorem SyncSizeHeightDepthRealizable_mem_NP (k : ℕ) :
    SyncSizeHeightDepthRealizable k ∈ NP encTripleList :=
  mem_NP_sync (encPair encNat (encPair encNat encNat)) (computableInPolyTime_checkParentKary k)
    (fun p h => (checkParentKary_iff k p).mp h) (kary_comp k)
    RootedTree.sizeHeightDepths parentSizeHeightDepths computableInPolyTime_parentSizeHeightDepths
    length_sizeHeightDepths treeOfParents_sizeHeightDepths_perm

/-- `FullSyncSizeHeightDepthRealizable k ∈ NP encTripleList` (Corollary 5.3). -/
theorem FullSyncSizeHeightDepthRealizable_mem_NP (k : ℕ) :
    FullSyncSizeHeightDepthRealizable k ∈ NP encTripleList :=
  mem_NP_sync (encPair encNat (encPair encNat encNat)) (computableInPolyTime_checkParentFullKary k)
    (fun p h => (checkParentFullKary_iff k p).mp h) (fullKary_comp k)
    RootedTree.sizeHeightDepths parentSizeHeightDepths computableInPolyTime_parentSizeHeightDepths
    length_sizeHeightDepths treeOfParents_sizeHeightDepths_perm

/-- `AsyncSizeHeightDepthRealizable k ∈ NP encAsyncTriple` (Corollary 5.3). -/
theorem AsyncSizeHeightDepthRealizable_mem_NP (k : ℕ) :
    AsyncSizeHeightDepthRealizable k ∈ NP encAsyncTriple :=
  mem_NP_asyncTriple (computableInPolyTime_checkParentKary k)
    (fun p h => (checkParentKary_iff k p).mp h) (kary_comp k)

/-- `FullAsyncSizeHeightDepthRealizable k ∈ NP encAsyncTriple` (Corollary 5.3). -/
theorem FullAsyncSizeHeightDepthRealizable_mem_NP (k : ℕ) :
    FullAsyncSizeHeightDepthRealizable k ∈ NP encAsyncTriple :=
  mem_NP_asyncTriple (computableInPolyTime_checkParentFullKary k)
    (fun p h => (checkParentFullKary_iff k p).mp h) (fullKary_comp k)

end Papers.arxiv_1510_00958
