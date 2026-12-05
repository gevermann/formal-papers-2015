module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianer Chen, Chao Xu, "Dealing With
   4-Variables by Resolution: An Improved MaxSAT Algorithm", arXiv:1503.02920,
   https://arxiv.org/abs/1503.02920. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1503_02920.SetCoverBase
public import Papers.arxiv_1503_02920.SetCoverBranch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Polynomial-Time Certificates for Bounded-4 Set Cover Operations

This module provides reusable polynomial-time list helpers (`List.eraseDups`, `List.erase`,
unary `List.sum`, binary `min`/`max`, `optionMin`) together with polynomial-time multi-tape
Turing-machine certificates for every bounded-4 Set Cover weight, normalization, reduction,
base-case matching, and branching step, plus the quadratic encoding-length bound for normalized
set systems (`length_encSetSystem_le_of_inv`).

## Main definitions

* `Papers.arxiv_1503_02920.isNormalizedSCBool`: Boolean test equivalent to `NormalizedSC`.
* `Papers.arxiv_1503_02920.scIterStep`, `Papers.arxiv_1503_02920.scReduceAllChecked`:
  single reduction iterate and checked reduction wrapper.

## Main results

* `Papers.arxiv_1503_02920.computableInPolyTime_listEraseDups`,
  `Papers.arxiv_1503_02920.computableInPolyTime_listErase`,
  `Papers.arxiv_1503_02920.computableInPolyTime_unarySum`: reusable list certificates.
* `Papers.arxiv_1503_02920.length_encSetSystem_le_of_inv`: uniform quadratic encoding-length
  bound for normalized ancestor-bounded set systems.
* `Papers.arxiv_1503_02920.computableInPolyTime_scReduceAllChecked`,
  `Papers.arxiv_1503_02920.computableInPolyTime_scBaseCaseSolve`,
  `Papers.arxiv_1503_02920.computableInPolyTime_scBranchStep`: polynomial-time certificates
  for the reduction, base-case matching, and branching phases.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Reusable polynomial-time list and arithmetic helpers -/

private theorem foldl_eraseDups_eq {α : Type*} [BEq α] [LawfulBEq α]
    (l acc : List α) :
    (l.foldl (fun s a => if s.contains a then s else a :: s) acc).reverse =
      acc.reverse ++ (l.filter (fun b => !acc.contains b)).eraseDups := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases h : acc.contains a with
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact ih acc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [ih (a :: acc), List.reverse_cons, List.append_assoc, List.singleton_append,
        List.eraseDups_cons, List.filter_filter]
      congr 2
      congr 1
      apply List.filter_congr
      intro b _
      simp only [List.contains_cons, Bool.not_or]

private theorem length_encList_foldl_eraseDups_le {α : Type} [BEq α] (enc : α ↪ List Bool)
    (l acc : List α) :
    (encList enc (l.foldl (fun s a => if s.contains a then s else a :: s) acc)).length ≤
      (encList enc acc).length + (encList enc l).length := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
    split_ifs
    · have := ih acc; omega
    · have := ih (a :: acc)
      simp only [encList_cons, List.length_append, length_frame] at this
      omega

/-- Deduplicating a framed list with `List.eraseDups` is polynomial-time. -/
theorem computableInPolyTime_listEraseDups {α : Type} [BEq α] [LawfulBEq α]
    (enc : α ↪ List Bool) :
    ComputableInPolyTime (List.eraseDups (α := α)) (encList enc) (encList enc) := by
  have hstep : ComputableInPolyTime
      (fun p : List α × α => if p.1.contains p.2 then p.1 else p.2 :: p.1)
      (encPair (encList enc) enc) (encList enc) := by
    apply ComputableInPolyTime.ite (encC := encBool)
    · exact ComputableInPolyTime.contains (fst _ _) (snd _ _)
    · exact fst _ _
    · exact (cons enc).comp ((snd _ _).prod (fst _ _))
  have hfold := ComputableInPolyTime.foldl' (encA := enc) (encL := encList enc)
    (encB := encList enc) (list := id) (init := fun _ => ([] : List α))
    (step := fun s a => if s.contains a then s else a :: s)
    id' (const []) hstep (B := fun l => (encList enc l).length) .self fun l i _ => by
      dsimp only [id_eq]
      have h1 := length_encList_foldl_eraseDups_le enc (l.take i) []
      have h2 := length_encList_sublist enc (List.take_sublist i l)
      simp only [encList_nil, List.length_nil, Nat.zero_add] at h1
      omega
  have hrev := (listReverse enc).comp hfold
  refine hrev.of_enc_eq fun l => ?_
  have heq := foldl_eraseDups_eq l []
  have hfilt : l.filter (fun _ => true) = l := List.filter_eq_self.mpr fun _ _ => rfl
  simp only [List.reverse_nil, List.nil_append, List.contains_nil, Bool.not_false, hfilt] at heq
  simp only [Function.comp_apply, id_eq, heq]

/-- Composition rule for `List.eraseDups`. -/
@[fun_prop]
theorem computableInPolyTime_listEraseDups' {γ α : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α}
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).eraseDups) encIn (encList encA) :=
  (computableInPolyTime_listEraseDups encA).comp hl

private theorem foldl_erase_true_eq {α : Type*} [BEq α] (x : α) (l acc : List α) :
    (l.foldl (fun st a => if !st.2 && (a == x) then (st.1, true) else (a :: st.1, st.2))
      (acc, true)).1.reverse = acc.reverse ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [ih (a :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem foldl_erase_false_eq {α : Type*} [BEq α] (x : α) (l acc : List α) :
    (l.foldl (fun st a => if !st.2 && (a == x) then (st.1, true) else (a :: st.1, st.2))
      (acc, false)).1.reverse = acc.reverse ++ l.erase x := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Bool.not_false, Bool.true_and, List.erase_cons]
    cases h : (a == x) with
    | true =>
      simp only [↓reduceIte]
      exact foldl_erase_true_eq x rest acc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (a :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem length_encList_foldl_erase_le {α : Type} [BEq α] (enc : α ↪ List Bool)
    (x : α) (l : List α) (st : List α × Bool) :
    (encList enc (l.foldl
      (fun st a => if !st.2 && (a == x) then (st.1, true) else (a :: st.1, st.2)) st).1).length ≤
      (encList enc st.1).length + (encList enc l).length := by
  induction l generalizing st with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
    split_ifs
    · have := ih (st.1, true); dsimp only at this; omega
    · have := ih (a :: st.1, st.2)
      simp only [encList_cons, List.length_append, length_frame] at this
      omega

/-- Erasing the first occurrence of an element from a framed list is polynomial-time. -/
theorem computableInPolyTime_listErase {α : Type} [BEq α] [LawfulBEq α]
    (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × α => p.1.erase p.2)
      (encPair (encList enc) enc) (encList enc) := by
  let eIn := encPair (encPair enc (encPair (encList enc) encBool)) enc
  let step : α → (List α × Bool) → α → List α × Bool :=
    fun x st a => if !st.2 && (a == x) then (st.1, true) else (a :: st.1, st.2)
  have hstep : ComputableInPolyTime
      (fun q : (α × (List α × Bool)) × α => step q.1.1 q.1.2 q.2)
      eIn (encPair (encList enc) encBool) := by
    unfold step
    apply ComputableInPolyTime.ite (encC := encBool)
    · have h1 : ComputableInPolyTime
          (fun q : (α × (List α × Bool)) × α => !q.1.2.2) eIn encBool :=
        bool_not.comp ((snd (encList enc) encBool).comp
          ((snd enc (encPair (encList enc) encBool)).comp (fst _ _)))
      have h2 : ComputableInPolyTime
          (fun q : (α × (List α × Bool)) × α => q.2 == q.1.1) eIn encBool :=
        ComputableInPolyTime.beq (snd _ _)
          ((fst enc (encPair (encList enc) encBool)).comp (fst _ _))
      exact ComputableInPolyTime.bool_and.comp (h1.prod h2)
    · exact ((fst (encList enc) encBool).comp
        ((snd enc (encPair (encList enc) encBool)).comp (fst _ _))).prod (const true)
    · have hcons : ComputableInPolyTime
          (fun q : (α × (List α × Bool)) × α => q.2 :: q.1.2.1) eIn (encList enc) :=
        (cons enc).comp ((snd _ _).prod ((fst (encList enc) encBool).comp
          ((snd enc (encPair (encList enc) encBool)).comp (fst _ _))))
      exact hcons.prod ((snd (encList enc) encBool).comp
        ((snd enc (encPair (encList enc) encBool)).comp (fst _ _)))
  have hfold := ComputableInPolyTime.foldlWith (encA := enc) (encL := encList enc)
    (encB := encPair (encList enc) encBool) (encP := enc)
    (par := Prod.snd) (list := Prod.fst) (init := fun _ => (([] : List α), false))
    (step := step) (snd _ _) (fst _ _) (const ([], false)) hstep
    (B := fun p => 2 * (encPair (encList enc) enc p).length + 2)
    (((PolyBounded.const 2).mul .self).add (.const 2))
    fun p i _ => by
      dsimp only [step]
      have h1 := length_encList_foldl_erase_le enc p.2 (p.1.take i) ([], false)
      have h2 := length_encList_sublist enc (List.take_sublist i p.1)
      simp only [length_encPair, encList_nil, encBool_apply, List.length_nil,
        List.length_singleton, Nat.zero_add] at h1 ⊢
      omega
  have hres := (listReverse enc).comp ((fst (encList enc) encBool).comp hfold)
  refine hres.of_enc_eq fun p => ?_
  have heq := foldl_erase_false_eq p.2 p.1 []
  simp only [List.reverse_nil, List.nil_append] at heq
  simp only [Function.comp_apply, step, heq]

/-- Composition rule for `List.erase`. -/
@[fun_prop]
theorem computableInPolyTime_listErase' {γ α : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α} {a : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (ha : ComputableInPolyTime a encIn encA) :
    ComputableInPolyTime (fun x => (l x).erase (a x)) encIn (encList encA) :=
  (computableInPolyTime_listErase encA).comp (hl.prod ha)

/-- Summing a framed list of unary natural numbers is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_unarySum :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hsum_le : ∀ l : List ℕ, l.sum ≤ (encList encUnary l).length := fun l => by
    induction l with
    | nil => simp
    | cons a r ih =>
      simp only [List.sum_cons, encList_cons, List.length_append, length_frame,
        encUnary_apply, List.length_replicate]
      omega
  have hfold := ComputableInPolyTime.foldl' (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (list := id) (init := fun _ => 0) (step := fun s a => s + a)
    id' (const 0) unary_add (B := fun l => (encList encUnary l).length) .self fun l i _ => by
      simp only [id_eq, encUnary_apply, List.length_replicate, ← List.sum_eq_foldl_nat]
      exact (hsum_le (l.take i)).trans (length_encList_sublist encUnary (List.take_sublist i l))
  simpa only [← List.sum_eq_foldl_nat, id_eq] using hfold

/-- Binary `max` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_binaryMax :
    ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.2 else p.1)
      (encPair encNat encNat) encNat := by
    apply ComputableInPolyTime.ite (encC := encBool)
    · exact binary_le
    · exact snd _ _
    · exact fst _ _
  refine h.of_enc_eq fun p => ?_
  by_cases hle : p.1 ≤ p.2
  · simp [hle]
  · simp [hle, max_eq_left (Nat.le_of_not_ge hle)]

/-- Binary `min` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_binaryMin :
    ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2) (encPair encNat encNat) encNat := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.1 else p.2)
      (encPair encNat encNat) encNat := by
    apply ComputableInPolyTime.ite (encC := encBool)
    · exact binary_le
    · exact fst _ _
    · exact snd _ _
  refine h.of_enc_eq fun p => ?_
  by_cases hle : p.1 ≤ p.2
  · simp [hle]
  · simp [hle, min_eq_right (Nat.le_of_not_ge hle)]

/-- Composition rule for `optionMin` on binary naturals. -/
@[fun_prop]
theorem computableInPolyTime_optionMin :
    ComputableInPolyTime (fun p : Option ℕ × Option ℕ => optionMin p.1 p.2)
      (encPair (encOption encNat) (encOption encNat)) (encOption encNat) := by
  have h : ComputableInPolyTime
      (fun p : Option ℕ × Option ℕ =>
        p.1.elim p.2 fun a => p.2.elim (some a) fun b => some (min a b))
      (encPair (encOption encNat) (encOption encNat)) (encOption encNat) := by
    apply optionElimWithInput (fst _ _) (snd _ _)
    apply optionElimWithInput ((snd _ _).comp (fst _ _))
      ((optionSome encNat).comp (snd _ _))
    exact (optionSome encNat).comp
      (computableInPolyTime_binaryMin.comp (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  refine h.of_enc_eq fun p => ?_
  rcases p with ⟨_ | a, _ | b⟩ <;> rfl

/-! ### Polynomial-time certificates for Set Cover weights, measure, and primitives -/

/-- `elemWeight` on unary counters is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_elemWeight :
    ComputableInPolyTime elemWeight encUnary encUnary := by
  have h : ComputableInPolyTime
      (fun n : ℕ =>
        if decide (n ≤ 1) then 0
        else if decide (n = 2) then 17
        else if decide (n = 3) then 46
        else if decide (n = 4) then 57
        else 60) encUnary encUnary := by
    fun_prop
  refine h.of_enc_eq fun n => ?_
  match n with
  | 0 => simp [elemWeight_zero]
  | 1 => simp [elemWeight_one]
  | 2 => simp [elemWeight_two]
  | 3 => simp [elemWeight_three]
  | 4 => simp [elemWeight_four]
  | k + 5 => simp [elemWeight_of_ge_five (f := k + 5) (by omega)]

/-- `setWeight` on unary counters is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_setWeight :
    ComputableInPolyTime setWeight encUnary encUnary := by
  have h : ComputableInPolyTime
      (fun s : ℕ =>
        if decide (s ≤ 1) then 0
        else if decide (s = 2) then 37
        else if decide (s = 3) then 74
        else 90) encUnary encUnary := by
    fun_prop
  refine h.of_enc_eq fun s => ?_
  match s with
  | 0 => simp [setWeight_zero]
  | 1 => simp [setWeight_one]
  | 2 => simp [setWeight_two]
  | 3 => simp [setWeight_three]
  | k + 4 => simp [setWeight_of_ge_four (s := k + 4) (by omega)]

/-- `elemFreq` returns a unary count in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_elemFreq :
    ComputableInPolyTime (fun p : SetSystem × ℕ => elemFreq p.1 p.2)
      (encPair encSetSystem encNat) encUnary := by
  simp only [elemFreq_eq_countP]
  fun_prop

/-- `scMeasure` returns a unary potential in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_scMeasure :
    ComputableInPolyTime scMeasure encSetSystem encUnary := by
  have h1 : ComputableInPolyTime
      (fun S : SetSystem => S.ground.map (fun e => elemWeight (elemFreq S e)))
      encSetSystem (encList encUnary) := by
    apply mapWithInput computableInPolyTime_setSystemGround
    exact computableInPolyTime_elemWeight.comp computableInPolyTime_elemFreq
  have h2 : ComputableInPolyTime
      (fun S : SetSystem => S.sets.map (fun A => setWeight A.length))
      encSetSystem (encList encUnary) := by
    apply mapWithInput computableInPolyTime_setSystemSets
    exact computableInPolyTime_setWeight.comp ((length_list encNat).comp (snd _ _))
  exact unary_add' (computableInPolyTime_unarySum.comp h1)
    (computableInPolyTime_unarySum.comp h2)

/-- `scMaxElem` is polynomial-time into binary naturals. -/
@[fun_prop]
theorem computableInPolyTime_scMaxElem :
    ComputableInPolyTime scMaxElem encSetSystem encNat := by
  have hmem_or_zero : ∀ (l : List ℕ) (init : ℕ),
      l.foldl max init = init ∨ l.foldl max init ∈ l := fun l => by
    induction l with
    | nil => intro init; exact Or.inl rfl
    | cons a r ih =>
      intro init
      simp only [List.foldl_cons]
      rcases ih (max init a) with h | h
      · rw [h]
        by_cases hle : init ≤ a
        · rw [max_eq_right hle]; exact Or.inr List.mem_cons_self
        · rw [max_eq_left (by omega)]; exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h)
  exact ComputableInPolyTime.foldl' (encA := encNat) (encL := encList encNat) (encB := encNat)
    (list := SetSystem.ground) (init := fun _ => 0) (step := max)
    computableInPolyTime_setSystemGround (const 0) computableInPolyTime_binaryMax
    (B := fun S => (encSetSystem S).length) .self fun S i _ => by
      rcases hmem_or_zero (S.ground.take i) 0 with h0 | hm
      · rw [h0]; simp [encNat_apply]
      · have hmem : (S.ground.take i).foldl max 0 ∈ S.ground :=
          (List.take_sublist i S.ground).subset hm
        exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          S.ground _ hmem).trans (encSetSystem_ground_length_le S)

/-- `normalizeSC` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_normalizeSC :
    ComputableInPolyTime normalizeSC encSetSystem encSetSystem := by
  apply computableInPolyTime_setSystemMk
  · fun_prop
  · apply mapWithInput computableInPolyTime_setSystemSets
    apply computableInPolyTime_listEraseDups'
    apply filterWithInput (snd _ _)
    exact decide_mem (computableInPolyTime_setSystemGround.comp ((fst _ _).comp (fst _ _)))
      (snd _ _)

/-- Boolean test checking `NormalizedSC S`. -/
@[expose] def isNormalizedSCBool (S : SetSystem) : Bool :=
  (S.ground.eraseDups == S.ground) &&
  S.sets.all (fun A => (A.eraseDups == A) && decide (A.length ≤ 4) &&
    A.all (fun e => decide (e ∈ S.ground)))

theorem isNormalizedSCBool_eq_true_iff (S : SetSystem) :
    isNormalizedSCBool S = true ↔ NormalizedSC S := by
  simp only [isNormalizedSCBool, normalizedSC_iff, Bool.and_eq_true, beq_iff_eq,
    List.eraseDups_eq_self, List.all_eq_true, decide_eq_true_eq, and_assoc]

/-- `isNormalizedSCBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isNormalizedSCBool :
    ComputableInPolyTime isNormalizedSCBool encSetSystem encBool := by
  unfold isNormalizedSCBool
  fun_prop

/-- `scDropSet` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scDropSet :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => scDropSet p.1 p.2)
      (encPair encSetSystem (encList encNat)) encSetSystem := by
  change ComputableInPolyTime (fun p : SetSystem × List ℕ =>
      SetSystem.mk p.1.ground (p.1.sets.erase p.2)) _ _
  fun_prop

/-- `scTakeSet` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scTakeSet :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => scTakeSet p.1 p.2)
      (encPair encSetSystem (encList encNat)) encSetSystem := by
  change ComputableInPolyTime (fun p : SetSystem × List ℕ =>
      SetSystem.mk (p.1.ground.filter (fun e => decide (e ∉ p.2)))
        ((p.1.sets.erase p.2).map (fun B => B.filter (fun e => decide (e ∉ p.2))))) _ _
  fun_prop

/-- `scDropElem` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scDropElem :
    ComputableInPolyTime (fun p : SetSystem × ℕ => scDropElem p.1 p.2)
      (encPair encSetSystem encNat) encSetSystem := by
  change ComputableInPolyTime (fun p : SetSystem × ℕ =>
      SetSystem.mk (p.1.ground.filter (· ≠ p.2)) (p.1.sets.map (fun B => B.filter (· ≠ p.2)))) _ _
  fun_prop

/-- `scMergeFreq2` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scMergeFreq2 :
    ComputableInPolyTime
      (fun p : ((((SetSystem × ℕ) × ℕ) × ℕ) × List ℕ) × List ℕ =>
        scMergeFreq2 p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encSetSystem encNat) encNat) encNat)
        (encList encNat)) (encList encNat))
      encSetSystem := by
  change ComputableInPolyTime
      (fun p : ((((SetSystem × ℕ) × ℕ) × ℕ) × List ℕ) × List ℕ =>
        let S := p.1.1.1.1.1; let u := p.1.1.1.1.2; let a := p.1.1.1.2; let b := p.1.1.2
        let z := scMaxElem S + 1
        let rem := (S.sets.erase p.1.2).erase p.2
        let repl : List ℕ → List ℕ := fun B =>
          let B' := B.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))
          if a ∈ B ∨ b ∈ B then z :: B' else B'
        SetSystem.mk (z :: S.ground.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b)))
          ([z] :: rem.map repl)) _ _
  dsimp only
  fun_prop

/-! ### Polynomial-time certificates for SC-R1 through SC-R5 and `scReduceAllChecked` -/

/-- `setsShareElem` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_setsShareElem :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => setsShareElem p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  change ComputableInPolyTime (fun p : List ℕ × List ℕ =>
      p.1.any (fun e => decide (e ∈ p.2))) _ _
  fun_prop

/-- `expandCompStep` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_expandCompStep :
    ComputableInPolyTime (fun p : SetSystem × List (List ℕ) => expandCompStep p.1 p.2)
      (encPair encSetSystem encNatSetList) encNatSetList := by
  change ComputableInPolyTime (fun p : SetSystem × List (List ℕ) =>
      p.1.sets.filter (fun B => p.2.any (fun A => setsShareElem A B))) _ _
  fun_prop

/-- `smallCompFrom` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_smallCompFrom :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => smallCompFrom p.1 p.2)
      (encPair encSetSystem (encList encNat)) encNatSetList := by
  change ComputableInPolyTime (fun p : SetSystem × List ℕ =>
      expandCompStep p.1 (expandCompStep p.1 (expandCompStep p.1
        (expandCompStep p.1 (expandCompStep p.1 (expandCompStep p.1 [p.2])))))) _ _
  fun_prop

/-- `isClosedComp` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isClosedComp :
    ComputableInPolyTime (fun p : SetSystem × List (List ℕ) => isClosedComp p.1 p.2)
      (encPair encSetSystem encNatSetList) encBool := by
  simp only [isClosedComp_eq_all]
  fun_prop

/-- `minCoverSmall` at any fixed depth `d` is polynomial-time. -/
theorem computableInPolyTime_minCoverSmall (d : ℕ) :
    ComputableInPolyTime (fun p : List ℕ × List (List ℕ) => minCoverSmall p.1 d p.2)
      (encPair (encList encNat) encNatSetList) (encOption encNat) := by
  induction d with
  | zero =>
    have h : ComputableInPolyTime
        (fun p : List ℕ × List (List ℕ) =>
          if p.2.isEmpty then (if p.1.isEmpty then some (0 : ℕ) else none) else none)
        (encPair (encList encNat) encNatSetList) (encOption encNat) := by
      fun_prop
    refine h.of_enc_eq fun p => ?_
    rcases p with ⟨U, _ | ⟨A, rest⟩⟩
    · simp [minCoverSmall_nil]
    · simp [minCoverSmall_zero_cons]
  | succ d ih =>
    let eQ := encPair (encPair (encList encNat) encNatSetList) (encList encNat)
    have hU : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × List ℕ => q.1.1) eQ (encList encNat) :=
      (fst (encList encNat) encNatSetList).comp (fst _ _)
    have htail : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × List ℕ => q.1.2.tail) eQ encNatSetList :=
      (listTail (encList encNat)).comp ((snd (encList encNat) encNatSetList).comp (fst _ _))
    have hUfilt : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × List ℕ =>
          q.1.1.filter (fun e => decide (e ∉ q.2))) eQ (encList encNat) := by
      apply filterWithInput hU
      exact decide_not (decide_mem ((snd _ _).comp (fst _ _)) (snd _ _))
    have h1 : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × List ℕ =>
          minCoverSmall (q.1.1.filter (fun e => decide (e ∉ q.2))) d q.1.2.tail)
        eQ (encOption encNat) :=
      ih.comp (hUfilt.prod htail)
    have h1m : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × List ℕ =>
          (minCoverSmall (q.1.1.filter (fun e => decide (e ∉ q.2))) d q.1.2.tail).elim
            none (fun x => some (x + 1))) eQ (encOption encNat) := by
      apply optionElimWithInput h1 (const none)
      exact (optionSome encNat).comp (binary_add' (snd _ _) (const 1))
    have h1m' : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × List ℕ =>
          (minCoverSmall (q.1.1.filter (fun e => decide (e ∉ q.2))) d q.1.2.tail).map (· + 1))
        eQ (encOption encNat) :=
      h1m.of_enc_eq fun q => by cases minCoverSmall _ d _ <;> rfl
    have h2 : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × List ℕ => minCoverSmall q.1.1 d q.1.2.tail)
        eQ (encOption encNat) :=
      ih.comp (hU.prod htail)
    have hbody := computableInPolyTime_optionMin.comp (h1m'.prod h2)
    have hfull : ComputableInPolyTime
        (fun p : List ℕ × List (List ℕ) =>
          p.2.head?.elim
            (if p.1.isEmpty then some (0 : ℕ) else none)
            (fun A =>
              optionMin
                ((minCoverSmall (p.1.filter (fun e => decide (e ∉ A))) d p.2.tail).map (· + 1))
                (minCoverSmall p.1 d p.2.tail)))
        (encPair (encList encNat) encNatSetList) (encOption encNat) :=
      optionElimWithInput ((head? (encList encNat)).comp (snd _ _)) (by fun_prop) hbody
    refine hfull.of_enc_eq fun p => ?_
    rcases p with ⟨U, _ | ⟨A, rest⟩⟩ <;> rfl

/-- `scRule1Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scRule1Step :
    ComputableInPolyTime scRule1Step encSetSystem (encOption (encPair encSetSystem encNat)) := by
  change ComputableInPolyTime (fun S : SetSystem =>
      match S.sets.find? (fun A =>
          A.isEmpty || (S.sets.erase A).any (fun B => A.all (fun e => decide (e ∈ B)))) with
      | none => none
      | some A => some (scDropSet S A, 0)) _ _
  option_match_to_elim
  fun_prop

/-- `scRule2Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scRule2Step :
    ComputableInPolyTime scRule2Step encSetSystem
      (encOption (encOption (encPair encSetSystem encNat))) := by
  change ComputableInPolyTime (fun S : SetSystem =>
      match S.ground.find? (fun e => decide (elemFreq S e == 0)) with
      | some _ => some none
      | none =>
        match S.ground.find? (fun e => decide (elemFreq S e == 1)) with
        | none => none
        | some e =>
          match S.sets.find? (fun A => decide (e ∈ A)) with
          | none => some none
          | some A => some (some (scTakeSet S A, 1))) _ _
  option_match_to_elim
  fun_prop

/-- `scRule3Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scRule3Step :
    ComputableInPolyTime scRule3Step encSetSystem (encOption (encPair encSetSystem encNat)) := by
  change ComputableInPolyTime (fun S : SetSystem =>
      match S.ground.find? (fun e₂ =>
          S.ground.any (fun e₁ => decide (e₁ ≠ e₂) &&
            S.sets.all (fun A => !(decide (e₁ ∈ A)) || decide (e₂ ∈ A)))) with
      | none => none
      | some e₂ => some (scDropElem S e₂, 0)) _ _
  option_match_to_elim
  fun_prop

/-- `scRule4Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scRule4Step :
    ComputableInPolyTime scRule4Step encSetSystem (encOption (encPair encSetSystem encNat)) := by
  have heq (S : SetSystem) :
      scRule4Step S =
        (S.ground.find? (fun u =>
          decide (elemFreq S u == 2) &&
            (S.sets.filter (fun A => decide (u ∈ A))).all (fun A => decide (A.length == 2)))).elim
          none
          (fun u =>
            let L := S.sets.filter (fun A => decide (u ∈ A))
            if L.length == 2 then
              let A₁ := L.getD 0 []
              let A₂ := L.getD 1 []
              let a := (A₁.filter (· ≠ u)).headD 0
              let b := (A₂.filter (· ≠ u)).headD 0
              some (scMergeFreq2 S u a b A₁ A₂, 1)
            else none) := by
    change (match S.ground.find? (fun u =>
        decide (elemFreq S u == 2) &&
          (S.sets.filter (fun A => decide (u ∈ A))).all (fun A => decide (A.length == 2))) with
      | none => none
      | some u =>
        match S.sets.filter (fun A => decide (u ∈ A)) with
        | [A₁, A₂] =>
          let a := (A₁.filter (· ≠ u)).headD 0
          let b := (A₂.filter (· ≠ u)).headD 0
          some (scMergeFreq2 S u a b A₁ A₂, 1)
        | _ => none) = _
    cases S.ground.find? _ with
    | none => rfl
    | some u =>
      dsimp only [Option.elim]
      cases hL : S.sets.filter (fun A => decide (u ∈ A)) with
      | nil => rfl
      | cons A₁ r =>
        cases r with
        | nil => rfl
        | cons A₂ r' =>
          cases r' with
          | nil => rfl
          | cons _ _ => rfl
  have hmain : ComputableInPolyTime
      (fun S : SetSystem =>
        (S.ground.find? (fun u =>
          decide (elemFreq S u == 2) &&
            (S.sets.filter (fun A => decide (u ∈ A))).all (fun A => decide (A.length == 2)))).elim
          none
          (fun u =>
            let L := S.sets.filter (fun A => decide (u ∈ A))
            if L.length == 2 then
              let A₁ := L.getD 0 []
              let A₂ := L.getD 1 []
              let a := (A₁.filter (· ≠ u)).headD 0
              let b := (A₂.filter (· ≠ u)).headD 0
              some (scMergeFreq2 S u a b A₁ A₂, 1)
            else none))
      encSetSystem (encOption (encPair encSetSystem encNat)) := by
    apply optionElimWithInput (by fun_prop) (const none)
    have hL : ComputableInPolyTime
        (fun p : SetSystem × ℕ => p.1.sets.filter (fun A => decide (p.2 ∈ A)))
        (encPair encSetSystem encNat) encNatSetList := by fun_prop
    have hA1 : ComputableInPolyTime
        (fun p : SetSystem × ℕ => (p.1.sets.filter (fun A => decide (p.2 ∈ A))).getD 0 [])
        (encPair encSetSystem encNat) (encList encNat) :=
      listGetDWithInput hL (const 0) []
    have hA2 : ComputableInPolyTime
        (fun p : SetSystem × ℕ => (p.1.sets.filter (fun A => decide (p.2 ∈ A))).getD 1 [])
        (encPair encSetSystem encNat) (encList encNat) :=
      listGetDWithInput hL (const 1) []
    have ha : ComputableInPolyTime
        (fun p : SetSystem × ℕ =>
          (((p.1.sets.filter (fun A => decide (p.2 ∈ A))).getD 0 []).filter (· ≠ p.2)).headD 0)
        (encPair encSetSystem encNat) encNat := by
      apply listHeadDWithInput _ (const 0)
      exact filterWithInput hA1 (by fun_prop)
    have hb : ComputableInPolyTime
        (fun p : SetSystem × ℕ =>
          (((p.1.sets.filter (fun A => decide (p.2 ∈ A))).getD 1 []).filter (· ≠ p.2)).headD 0)
        (encPair encSetSystem encNat) encNat := by
      apply listHeadDWithInput _ (const 0)
      exact filterWithInput hA2 (by fun_prop)
    apply ComputableInPolyTime.ite (encC := encBool)
    · exact unary_beq ((length_list (encList encNat)).comp hL) (const 2)
    · apply (optionSome _).comp
      exact (computableInPolyTime_scMergeFreq2.comp
        (((((fst _ _).prod (snd _ _)).prod ha).prod hb).prod hA1 |>.prod hA2)).prod (const 1)
    · exact const none
  exact hmain.of_enc_eq fun S => congrArg _ (heq S)

/-- `scRule5Step` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scRule5Step :
    ComputableInPolyTime scRule5Step encSetSystem
      (encOption (encOption (encPair encSetSystem encNat))) := by
  have hm5 := computableInPolyTime_minCoverSmall 5
  change ComputableInPolyTime (fun S : SetSystem =>
      match S.sets.find? (fun A =>
          let comp := smallCompFrom S A
          decide (1 ≤ comp.length ∧ comp.length ≤ 5) && isClosedComp S comp) with
      | none => none
      | some A =>
        let comp := smallCompFrom S A
        let U₁ := S.ground.filter (fun e => comp.any (fun X => decide (e ∈ X)))
        let U₂ := S.ground.filter (fun e => !comp.any (fun X => decide (e ∈ X)))
        let C₂ := S.sets.filter (fun B => decide (B ∉ comp))
        match minCoverSmall U₁ 5 comp with
        | none => some none
        | some c => some (some (SetSystem.mk U₂ C₂, c))) _ _
  option_match_to_elim
  have hfind : ComputableInPolyTime
      (fun S : SetSystem => S.sets.find? (fun A =>
        decide (1 ≤ (smallCompFrom S A).length ∧ (smallCompFrom S A).length ≤ 5) &&
          isClosedComp S (smallCompFrom S A)))
      encSetSystem (encOption (encList encNat)) := by fun_prop
  apply optionElimWithInput hfind (const none)
  have hcomp : ComputableInPolyTime
      (fun p : SetSystem × List ℕ => smallCompFrom p.1 p.2)
      (encPair encSetSystem (encList encNat)) encNatSetList :=
    computableInPolyTime_smallCompFrom
  have hU1 : ComputableInPolyTime
      (fun p : SetSystem × List ℕ =>
        p.1.ground.filter (fun e => (smallCompFrom p.1 p.2).any (fun X => decide (e ∈ X))))
      (encPair encSetSystem (encList encNat)) (encList encNat) := by fun_prop
  have hU2 : ComputableInPolyTime
      (fun p : SetSystem × List ℕ =>
        p.1.ground.filter (fun e => !(smallCompFrom p.1 p.2).any (fun X => decide (e ∈ X))))
      (encPair encSetSystem (encList encNat)) (encList encNat) := by fun_prop
  have hC2 : ComputableInPolyTime
      (fun p : SetSystem × List ℕ =>
        p.1.sets.filter (fun B => decide (B ∉ smallCompFrom p.1 p.2)))
      (encPair encSetSystem (encList encNat)) encNatSetList := by fun_prop
  have hmin : ComputableInPolyTime
      (fun p : SetSystem × List ℕ =>
        minCoverSmall
          (p.1.ground.filter (fun e => (smallCompFrom p.1 p.2).any (fun X => decide (e ∈ X))))
          5 (smallCompFrom p.1 p.2))
      (encPair encSetSystem (encList encNat)) (encOption encNat) :=
    hm5.comp (hU1.prod hcomp)
  apply optionElimWithInput hmin (const (some none))
  exact (optionSome _).comp ((optionSome _).comp
    ((computableInPolyTime_setSystemMk (hU2.comp (fst _ _)) (hC2.comp (fst _ _))).prod (snd _ _)))

/-- `scReduceStep` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scReduceStep :
    ComputableInPolyTime scReduceStep encSetSystem
      (encOption (encOption (encPair encSetSystem encNat))) := by
  change ComputableInPolyTime (fun S : SetSystem =>
      match scRule1Step S with
      | some r => some (some r)
      | none => match scRule2Step S with
        | some r => some r
        | none => match scRule3Step S with
          | some r => some (some r)
          | none => match scRule4Step S with
            | some r => some (some r)
            | none => scRule5Step S) _ _
  option_match_to_elim
  fun_prop

/-! ### Encoding-length bound for normalized `SetSystem`s and checked reduction loop -/

/-- Uniform quadratic encoding-length bound for any normalized bounded-4 `SetSystem` obeying the
ancestor size and max-element invariants relative to `S₀`. -/
theorem length_encSetSystem_le_of_inv {S₀ T : SetSystem} (hT : NormalizedSC T)
    (hg : T.ground.length ≤ S₀.ground.length) (hs : T.sets.length ≤ S₀.sets.length)
    (hmax : scMaxElem T + T.ground.length ≤ scMaxElem S₀ + S₀.ground.length) :
    (encSetSystem T).length ≤ 40 * ((encSetSystem S₀).length + 1) ^ 2 := by
  set L := (encSetSystem S₀).length
  have hgL : S₀.ground.length ≤ L :=
    (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) S₀.ground).trans
      (encSetSystem_ground_length_le S₀)
  have hsL : S₀.sets.length ≤ L :=
    (SizedListEncoding.length_le (encA := encList encNat) (encL := encNatSetList) S₀.sets).trans
      (encSetSystem_sets_length_le S₀)
  have hMlen : (encNat (scMaxElem S₀)).length ≤ L := by
    have haux : ∀ (l : List ℕ) (init : ℕ), l.foldl max init = init ∨ l.foldl max init ∈ l := by
      intro l; induction l with
      | nil => intro init; exact Or.inl rfl
      | cons a r ih =>
        intro init; simp only [List.foldl_cons]
        rcases ih (max init a) with h | h
        · rw [h]; by_cases hle : init ≤ a
          · rw [max_eq_right hle]; exact Or.inr List.mem_cons_self
          · rw [max_eq_left (by omega)]; exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h)
    rcases haux S₀.ground 0 with h0 | hm
    · change (encNat (S₀.ground.foldl max 0)).length ≤ L
      rw [h0]; simp [encNat_apply]
    · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
        S₀.ground _ hm).trans (encSetSystem_ground_length_le S₀)
  have hMlt : scMaxElem S₀ < 2 ^ L := by
    rw [encNat_apply, Nat.size_eq_bits_len] at hMlen
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) hMlen)
  have hg_lt_pow : S₀.ground.length < 2 ^ L :=
    lt_of_le_of_lt hgL Nat.lt_two_pow_self
  have he_len : ∀ e ∈ T.ground, (encNat e).length ≤ L + 1 := fun e he => by
    apply length_encNat_le_of_lt_two_pow
    have h1 : e ≤ scMaxElem T := le_scMaxElem he
    rw [Nat.pow_succ]
    omega
  have hT_ground_len : (encList encNat T.ground).length ≤ L * (2 * (L + 1) + 1) :=
    (length_encList_le encNat T.ground he_len).trans
      (Nat.mul_le_mul_right _ (hg.trans hgL))
  have hT_set_len : ∀ A ∈ T.sets, (encList encNat A).length ≤ 4 * (2 * (L + 1) + 1) := fun A hA =>
    (length_encList_le encNat A fun e he => he_len e ((hT.2 A hA).2.2 e he)).trans
      (Nat.mul_le_mul_right _ (hT.2 A hA).2.1)
  have hT_sets_len : (encNatSetList T.sets).length ≤
      L * (2 * (4 * (2 * (L + 1) + 1)) + 1) :=
    (length_encList_le (encList encNat) T.sets hT_set_len).trans
      (Nat.mul_le_mul_right _ (hs.trans hsL))
  rw [encSetSystem_apply, length_encPair]
  nlinarith

/-- One iteration step of `scReduceLoop` on `Option (SetSystem × ℕ)`. -/
@[expose] def scIterStep : Option (SetSystem × ℕ) → Option (SetSystem × ℕ)
  | none => none
  | some (S, acc) =>
    match scReduceStep S with
    | none => some (S, acc)
    | some none => none
    | some (some (T, c)) => some (T, acc + c)

private theorem scIterStep_none_fixed (k : ℕ) : scIterStep^[k] none = none :=
  Function.iterate_fixed rfl k

private theorem scReduceLoop_eq_iterate (fuel : ℕ) (S : SetSystem) (acc : ℕ) :
    scReduceLoop fuel S acc = scIterStep^[fuel] (some (S, acc)) := by
  induction fuel generalizing S acc with
  | zero => rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply]
    change (match scReduceStep S with
      | none => some (S, acc)
      | some none => none
      | some (some (T, c)) => scReduceLoop f T (acc + c)) = _
    cases hr : scReduceStep S with
    | none =>
      have hfix : scIterStep (some (S, acc)) = some (S, acc) := by
        simp [scIterStep, hr]
      rw [hfix, Function.iterate_fixed hfix f]
    | some r =>
      cases r with
      | none =>
        have hstep : scIterStep (some (S, acc)) = none := by
          simp [scIterStep, hr]
        rw [hstep, scIterStep_none_fixed]
      | some p =>
        rcases p with ⟨T, c⟩
        have hstep : scIterStep (some (S, acc)) = some (T, acc + c) := by
          simp [scIterStep, hr]
        simp only [hstep]
        exact ih T (acc + c)

/-- `scIterStep` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scIterStep :
    ComputableInPolyTime scIterStep (encOption (encPair encSetSystem encNat))
      (encOption (encPair encSetSystem encNat)) := by
  have h : ComputableInPolyTime
      (fun st : Option (SetSystem × ℕ) =>
        st.elim none fun p =>
          (scReduceStep p.1).elim (some p) fun r =>
            r.elim none fun q => some (q.1, p.2 + q.2))
      (encOption (encPair encSetSystem encNat))
      (encOption (encPair encSetSystem encNat)) := by
    apply optionElimWithInput id' (const none)
    have hstep : ComputableInPolyTime
        (fun q : Option (SetSystem × ℕ) × (SetSystem × ℕ) => scReduceStep q.2.1)
        (encPair (encOption (encPair encSetSystem encNat)) (encPair encSetSystem encNat))
        (encOption (encOption (encPair encSetSystem encNat))) :=
      computableInPolyTime_scReduceStep.comp ((fst _ _).comp (snd _ _))
    apply optionElimWithInput hstep ((optionSome _).comp (snd _ _))
    apply optionElimWithInput (snd _ _) (const none)
    exact (optionSome _).comp
      (((fst _ _).comp (snd _ _)).prod
        (binary_add'
          ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
          ((snd _ _).comp (snd _ _))))
  refine h.of_enc_eq fun st => ?_
  cases st with
  | none => rfl
  | some p =>
    rcases p with ⟨S, acc⟩
    simp only [scIterStep, Option.elim]
    cases scReduceStep S with
    | none => rfl
    | some r =>
      cases r with
      | none => rfl
      | some q => rfl

/-- Checked reduction wrapper: runs `scReduceAll S` when `S` is normalized, else returns `none`. -/
@[expose] def scReduceAllChecked (S : SetSystem) : Option (SetSystem × ℕ) :=
  if isNormalizedSCBool S then scReduceAll S else none

theorem scReduceAllChecked_eq_of_normalized {S : SetSystem} (hS : NormalizedSC S) :
    scReduceAllChecked S = scReduceAll S := by
  simp [scReduceAllChecked, (isNormalizedSCBool_eq_true_iff S).mpr hS]

/-- `scReduceAllChecked` is polynomial-time on all `SetSystem` inputs. -/
@[fun_prop]
theorem computableInPolyTime_scReduceAllChecked :
    ComputableInPolyTime scReduceAllChecked encSetSystem
      (encOption (encPair encSetSystem encNat)) := by
  let count : SetSystem → ℕ :=
    fun S => if isNormalizedSCBool S then S.ground.length + S.sets.length + 1 else 0
  let init : SetSystem → Option (SetSystem × ℕ) :=
    fun S => if isNormalizedSCBool S then some (S, 0) else none
  let inv : SetSystem → ℕ → Option (SetSystem × ℕ) → Prop :=
    fun S₀ i st =>
      match st with
      | none => True
      | some (T, acc) =>
        NormalizedSC T ∧
        T.ground.length ≤ S₀.ground.length ∧
        T.sets.length ≤ S₀.sets.length ∧
        scMaxElem T + T.ground.length ≤ scMaxElem S₀ + S₀.ground.length ∧
        acc ≤ 5 * i
  have hcount : ComputableInPolyTime count encSetSystem encUnary := by
    unfold count; fun_prop
  have hinit : ComputableInPolyTime init encSetSystem
      (encOption (encPair encSetSystem encNat)) := by
    unfold init; fun_prop
  have hpoly : PolyBounded (fun S : SetSystem => (encSetSystem S).length)
      (fun S => 100 * ((encSetSystem S).length + 1) ^ 2 + 20) :=
    PolyBounded.of_forall_le 120 2 fun S => by
      have h1 : 1 ≤ ((encSetSystem S).length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      nlinarith
  have hiter := (ComputableInPolyTime.iterate_spec
    (count := count) (init := init) (step := scIterStep)
    hcount hinit computableInPolyTime_scIterStep inv
    (fun S₀ => by
      unfold init inv
      split_ifs with h
      · exact ⟨(isNormalizedSCBool_eq_true_iff S₀).mp h, le_rfl, le_rfl, le_rfl, Nat.zero_le _⟩
      · trivial)
    (fun S₀ i st _ hst => by
      cases st with
      | none => trivial
      | some p =>
        rcases p with ⟨T, acc⟩
        obtain ⟨hT, hg, hs, hmax, hacc⟩ := hst
        simp only [scIterStep]
        cases hr : scReduceStep T with
        | none =>
          exact ⟨hT, hg, hs, hmax, hacc.trans (by omega)⟩
        | some r =>
          cases r with
          | none => trivial
          | some q =>
            rcases q with ⟨T', c⟩
            have hspec := scReduceStep_spec hT
            rw [hr] at hspec
            obtain ⟨hT', _, _, hg', hs', _, hmax'⟩ := hspec
            have hc5 := scReduceStep_cost_le_five hr
            exact ⟨hT', hg'.trans hg, hs'.trans hs, hmax'.trans hmax, by omega⟩)
    hpoly
    (fun S₀ i st hi hst => by
      cases st with
      | none => simp [encOption_none]
      | some p =>
        rcases p with ⟨T, acc⟩
        obtain ⟨hT, hg, hs, hmax, hacc⟩ := hst
        have hTlen := length_encSetSystem_le_of_inv hT hg hs hmax
        have hgL : S₀.ground.length ≤ (encSetSystem S₀).length :=
          (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) S₀.ground).trans
            (encSetSystem_ground_length_le S₀)
        have hsL : S₀.sets.length ≤ (encSetSystem S₀).length :=
          (SizedListEncoding.length_le (encA := encList encNat) (encL := encNatSetList)
            S₀.sets).trans (encSetSystem_sets_length_le S₀)
        have hi_le : i ≤ 2 * (encSetSystem S₀).length + 1 := by
          unfold count at hi; split_ifs at hi <;> omega
        have hacc_len : (encNat acc).length ≤ 10 * ((encSetSystem S₀).length + 1) := by
          apply length_encNat_le_of_lt_two_pow
          calc acc ≤ 5 * i := hacc
            _ ≤ 10 * ((encSetSystem S₀).length + 1) := by omega
            _ < 2 ^ (10 * ((encSetSystem S₀).length + 1)) := Nat.lt_two_pow_self
        simp only [encOption_some, List.length_cons, length_encPair]
        have hsq : (encSetSystem S₀).length + 1 ≤ ((encSetSystem S₀).length + 1) ^ 2 := by
          nlinarith
        omega)).1
  refine hiter.of_enc_eq fun S => ?_
  unfold scReduceAllChecked count init
  change (encOption (encPair encSetSystem encNat)
    (if isNormalizedSCBool S then
      scReduceLoop (S.ground.length + S.sets.length + 1) S 0 else none)) = _
  split_ifs with h
  · congr 1
    exact scReduceLoop_eq_iterate _ S 0
  · rfl

/-! ### Polynomial-time certificates for base case and branching steps -/

/-- `scToGraph` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scToGraph :
    ComputableInPolyTime scToGraph encSetSystem encGraph := by
  apply encGraph_mk_polyTime computableInPolyTime_setSystemGround
  apply mapWithInput computableInPolyTime_setSystemSets
  exact (listGetDWithInput (snd _ _) (const 0) 0).prod
    (listGetDWithInput (snd _ _) (const 1) 0)

/-- `scBaseCaseSolve` is polynomial-time into binary naturals. -/
@[fun_prop]
theorem computableInPolyTime_scBaseCaseSolve :
    ComputableInPolyTime scBaseCaseSolve encSetSystem encNat := by
  have hmatch : ComputableInPolyTime
      (fun S : SetSystem => (scToGraph S).maximumMatching) encSetSystem
      (encList (encPair encNat encNat)) :=
    Graph.computableInPolyTime_maximumMatching.comp computableInPolyTime_scToGraph
  have hunary : ComputableInPolyTime scBaseCaseSolve encSetSystem encUnary := by
    exact unary_sub' ((length_list encNat).comp computableInPolyTime_setSystemGround)
      ((length_list (encPair encNat encNat)).comp hmatch)
  exact unary_to_binary.comp hunary

/-- `pickMaxSet` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pickMaxSet :
    ComputableInPolyTime pickMaxSet encSetSystem (encOption (encList encNat)) := by
  change ComputableInPolyTime (fun S : SetSystem =>
      match S.sets.find? (fun A => decide (A.length = 4)) with
      | some A => some A
      | none => S.sets.find? (fun A => decide (A.length = 3))) _ _
  option_match_to_elim
  fun_prop

/-- `partnerSets` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_partnerSets :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => partnerSets p.1 p.2)
      (encPair encSetSystem (encList encNat)) encNatSetList := by
  change ComputableInPolyTime (fun p : SetSystem × List ℕ =>
      (p.1.sets.erase p.2).filter (fun A =>
        p.2.any (fun e => decide (elemFreq p.1 e = 2) && decide (e ∈ A)))) _ _
  fun_prop

/-- `twoPartners` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_twoPartners :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => twoPartners p.1 p.2)
      (encPair encSetSystem (encList encNat)) encNatSetList := by
  simp only [twoPartners_eq_filter]
  fun_prop

/-- `bigPartners` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bigPartners :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => bigPartners p.1 p.2)
      (encPair encSetSystem (encList encNat)) encNatSetList := by
  simp only [bigPartners_eq_filter]
  fun_prop

/-- `outElem` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_outElem :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => outElem p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encNat := by
  simp only [outElem_eq_headD]
  fun_prop

/-- `scTakeMany` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scTakeMany :
    ComputableInPolyTime (fun p : SetSystem × List (List ℕ) => scTakeMany p.1 p.2)
      (encPair encSetSystem encNatSetList) encSetSystem := by
  change ComputableInPolyTime (fun p : SetSystem × List (List ℕ) =>
      let covered (e : ℕ) : Bool := p.2.any (fun A => decide (e ∈ A))
      SetSystem.mk (p.1.ground.filter (fun e => !covered e))
        ((p.1.sets.filter (fun B => decide (B ∉ p.2))).map
          (fun B => B.filter (fun e => !covered e)))) _ _
  dsimp only
  fun_prop

/-- `cleanUnitElem` is polynomial-time (returning binary cost). -/
@[fun_prop]
theorem computableInPolyTime_cleanUnitElem :
    ComputableInPolyTime (fun p : SetSystem × ℕ => cleanUnitElem p.1 p.2)
      (encPair encSetSystem encNat) (encPair encSetSystem encNat) := by
  change ComputableInPolyTime (fun p : SetSystem × ℕ =>
      if p.1.sets.any (fun B => decide (p.2 ∈ B) && decide (2 ≤ B.length)) then
        let T1 : SetSystem := ⟨p.1.ground, p.1.sets.filter (· ≠ [p.2])⟩
        if elemFreq T1 p.2 = 1 then
          match T1.sets.find? (fun B => decide (p.2 ∈ B)) with
          | some B => (scTakeSet T1 B, 1)
          | none => (T1, 0)
        else (T1, 0)
      else (scTakeSet p.1 [p.2], 1)) _ _
  option_match_to_elim
  have hT1 : ComputableInPolyTime
      (fun p : SetSystem × ℕ => SetSystem.mk p.1.ground (p.1.sets.filter (· ≠ [p.2])))
      (encPair encSetSystem encNat) encSetSystem := by
    apply computableInPolyTime_setSystemMk
    · fun_prop
    · apply filterWithInput (computableInPolyTime_setSystemSets.comp (fst _ _))
      have hsing : ComputableInPolyTime
          (fun q : (SetSystem × ℕ) × List ℕ => [q.1.2])
          (encPair (encPair encSetSystem encNat) (encList encNat)) (encList encNat) :=
        (cons encNat).comp (((snd _ _).comp (fst _ _)).prod (const []))
      exact decide_not (decide_eq' (snd _ _) hsing)
  apply ComputableInPolyTime.ite (encC := encBool)
  · fun_prop
  · apply ComputableInPolyTime.ite_decide
    · exact decide_eq' (computableInPolyTime_elemFreq.comp (hT1.prod (snd _ _))) (const 1)
    · have hfind : ComputableInPolyTime
          (fun p : SetSystem × ℕ =>
            (SetSystem.mk p.1.ground (p.1.sets.filter (· ≠ [p.2]))).sets.find?
              (fun B => decide (p.2 ∈ B)))
          (encPair encSetSystem encNat) (encOption (encList encNat)) := by
        apply findWithInput (computableInPolyTime_setSystemSets.comp hT1)
        exact decide_mem (snd _ _) ((snd _ _).comp (fst _ _))
      apply optionElimWithInput hfind (hT1.prod (const 0))
      exact (computableInPolyTime_scTakeSet.comp
        ((hT1.comp (fst _ _)).prod (snd _ _))).prod (const 1)
    · exact hT1.prod (const 0)
  · have hsing : ComputableInPolyTime (fun p : SetSystem × ℕ => [p.2])
        (encPair encSetSystem encNat) (encList encNat) :=
      (cons encNat).comp ((snd _ _).prod (const []))
    exact (computableInPolyTime_scTakeSet.comp ((fst _ _).prod hsing)).prod (const 1)

/-- `pickCleanElem` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pickCleanElem :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => pickCleanElem p.1 p.2)
      (encPair encSetSystem (encList encNat)) (encOption encNat) := by
  let eP := encPair encSetSystem (encList encNat)
  have hus : ComputableInPolyTime
      (fun p : SetSystem × List ℕ => (twoPartners p.1 p.2).map (outElem p.2))
      eP (encList encNat) :=
    mapWithInput computableInPolyTime_twoPartners
      (computableInPolyTime_outElem.comp (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  have hf1 : ComputableInPolyTime
      (fun p : SetSystem × List ℕ =>
        ((twoPartners p.1 p.2).map (outElem p.2)).find? (fun u => decide (3 ≤ elemFreq p.1 u)))
      eP (encOption encNat) := by
    apply findWithInput hus
    exact unary_le.comp ((const 3).prod
      (computableInPolyTime_elemFreq.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))))
  have hf2 : ComputableInPolyTime
      (fun p : SetSystem × List ℕ =>
        ((twoPartners p.1 p.2).map (outElem p.2)).find? (fun u =>
          (p.1.sets.filter (fun B => decide (u ∈ B) && decide (B ∉ twoPartners p.1 p.2))).all
            (fun B => decide (B ∉ bigPartners p.1 p.2))))
      eP (encOption encNat) := by
    apply findWithInput hus
    have hfilt : ComputableInPolyTime
        (fun q : (SetSystem × List ℕ) × ℕ =>
          q.1.1.sets.filter (fun B =>
            decide (q.2 ∈ B) && decide (B ∉ twoPartners q.1.1 q.1.2)))
        (encPair eP encNat) encNatSetList := by
      apply filterWithInput (computableInPolyTime_setSystemSets.comp ((fst _ _).comp (fst _ _)))
      exact bool_and.comp
        ((decide_mem (snd _ _) ((snd _ _).comp (fst _ _))).prod
          (decide_not (decide_mem (computableInPolyTime_twoPartners.comp
            ((fst _ _).comp (fst _ _))) (snd _ _))))
    apply allWithInput hfilt
    exact decide_not (decide_mem (computableInPolyTime_bigPartners.comp
      ((fst _ _).comp (fst _ _))) (snd _ _))
  have h : ComputableInPolyTime
      (fun p : SetSystem × List ℕ =>
        (((twoPartners p.1 p.2).map (outElem p.2)).find?
            (fun u => decide (3 ≤ elemFreq p.1 u))).elim
          ((((twoPartners p.1 p.2).map (outElem p.2)).find? (fun u =>
            (p.1.sets.filter (fun B => decide (u ∈ B) && decide (B ∉ twoPartners p.1 p.2))).all
              (fun B => decide (B ∉ bigPartners p.1 p.2)))).elim
            (((twoPartners p.1 p.2).map (outElem p.2)).head?) some)
          some)
      eP (encOption encNat) := by
    apply optionElimWithInput hf1
    · apply optionElimWithInput hf2 ((head? encNat).comp hus)
      exact (optionSome encNat).comp (snd _ _)
    · exact (optionSome encNat).comp (snd _ _)
  refine h.of_enc_eq fun p => ?_
  change (encOption encNat
    (let twos := twoPartners p.1 p.2; let bigs := bigPartners p.1 p.2
     let us := twos.map (outElem p.2)
     match us.find? (fun u => decide (3 ≤ elemFreq p.1 u)) with
     | some u => some u
     | none => match us.find? (fun u =>
         (p.1.sets.filter (fun B => decide (u ∈ B) && decide (B ∉ twos))).all
           (fun B => decide (B ∉ bigs))) with
       | some u => some u
       | none => us.head?)) = _
  dsimp only
  cases ((twoPartners p.1 p.2).map (outElem p.2)).find? (fun u => decide (3 ≤ elemFreq p.1 u)) with
  | some u => rfl
  | none =>
    cases ((twoPartners p.1 p.2).map (outElem p.2)).find? (fun u =>
      (p.1.sets.filter (fun B => decide (u ∈ B) && decide (B ∉ twoPartners p.1 p.2))).all
        (fun B => decide (B ∉ bigPartners p.1 p.2))) <;> rfl

/-- `scBranchStep` is polynomial-time (with binary branch costs). -/
@[fun_prop]
theorem computableInPolyTime_scBranchStep :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => scBranchStep p.1 p.2)
      (encPair encSetSystem (encList encNat))
      (encPair (encPair encSetSystem encNat) (encPair encSetSystem encNat)) := by
  let eP := encPair encSetSystem (encList encNat)
  have hres := computableInPolyTime_cleanUnitElem.comp
    ((computableInPolyTime_scTakeSet.comp (fst eP encNat)).prod (snd eP encNat))
  have hres' : ComputableInPolyTime
      (fun q : (SetSystem × List ℕ) × ℕ => cleanUnitElem (scTakeSet q.1.1 q.1.2) q.2)
      (encPair eP encNat) (encPair encSetSystem encNat) := by
    simpa only [Function.comp_def] using hres
  have hb1 : ComputableInPolyTime
      (fun p : SetSystem × List ℕ =>
        (pickCleanElem p.1 p.2).elim (scTakeSet p.1 p.2, (1 : ℕ))
          (fun u =>
            ((cleanUnitElem (scTakeSet p.1 p.2) u).1,
              1 + (cleanUnitElem (scTakeSet p.1 p.2) u).2)))
      eP (encPair encSetSystem encNat) :=
    optionElimWithInput
      computableInPolyTime_pickCleanElem
      (computableInPolyTime_scTakeSet.prod (const 1))
      (by
        simpa only [Function.comp_def] using
          ((fst encSetSystem encNat).comp hres').prod
            (binary_add' (const 1) ((snd encSetSystem encNat).comp hres')))
  have hb2 : ComputableInPolyTime
      (fun p : SetSystem × List ℕ =>
        (scTakeMany (scDropSet p.1 p.2) (partnerSets p.1 p.2), (partnerSets p.1 p.2).length))
      eP (encPair encSetSystem encNat) := by
    simpa only [Function.comp_def] using
      (computableInPolyTime_scTakeMany.comp
        (computableInPolyTime_scDropSet.prod computableInPolyTime_partnerSets)).prod
        (unary_to_binary.comp
          ((length_list (encList encNat)).comp computableInPolyTime_partnerSets))
  refine (hb1.prod hb2).of_enc_eq fun p => congrArg _ ?_
  rw [scBranchStep_eq]
  cases pickCleanElem p.1 p.2 <;> rfl

end Papers.arxiv_1503_02920
