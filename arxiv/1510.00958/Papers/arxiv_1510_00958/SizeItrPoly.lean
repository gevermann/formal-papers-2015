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

public import Papers.arxiv_1510_00958.Defs
public import Papers.arxiv_1510_00958.KPwT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Papers.arxiv_1510_00958.TreeNP

/-!
# Synchronized Subtree Size & Inorder Rank (`arXiv:1510.00958`, §5.2 Cor. 5.4) & Witnesses

This module formalizes Section 5.2 (Corollary 5.4, `coro:itr`) of `arXiv:1510.00958` together with
concrete non-degenerate non-vacuity witnesses across the paper's main problems (including Section 1
Example 1):

* `binSizeItrList_unique`: a binary tree is uniquely determined by its synchronized
  `(subtreeSize, inorderRank)` multiset.
* `SyncSizeItrRealizable_mem_P`: polynomial-time decision procedure for `SyncSizeItrRealizable` via
  a worklist stack partitioner.
* Concrete non-vacuity witnesses for Section 1 Example 1, `NMTS`, `NMTSK 3`, `KPwT 2`,
  `FullSyncHeightDepthRealizable 2`, and `SyncSizeItrRealizable`.

## Main results

* `binSizeItrList_unique`, `SyncSizeItrRealizable_mem_P`
* `example1_subtreeSizeRealizable_witness`, `nmts_witness`, `nmtsk_witness`, `kpwt_witness`,
  `fullSyncHeightDepth_witness`, `syncSizeItr_witness`
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 5.2 (Corollary 5.4): Synchronized Subtree Sizes and Inorder Traversal Rank -/

private theorem mem_binSizeItrFrom_bounds (offset : ℕ) :
    ∀ (t : BinaryTree Unit) {p : ℕ × ℕ}, p ∈ binSizeItrFrom offset t →
      1 ≤ p.1 ∧ p.1 ≤ t.numNodes ∧ offset < p.2 ∧ p.2 ≤ offset + t.numNodes
  | .nil, _, hp => by simp [binSizeItrFrom] at hp
  | .node () l r, p, hp => by
    simp only [binSizeItrFrom, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hl | rfl) | hr
    · obtain ⟨h1, h2, h3, h4⟩ := mem_binSizeItrFrom_bounds offset l hl
      simp only [BinaryTree.numNodes]; omega
    · simp only [BinaryTree.numNodes]; omega
    · obtain ⟨h1, h2, h3, h4⟩ := mem_binSizeItrFrom_bounds (offset + l.numNodes + 1) r hr
      simp only [BinaryTree.numNodes]; omega

private theorem filter_binSizeItrFrom_size_eq (offset : ℕ) (l r : BinaryTree Unit) :
    (binSizeItrFrom offset (.node () l r)).filter (fun p => p.1 == l.numNodes + r.numNodes + 1) =
      [(l.numNodes + r.numNodes + 1, offset + l.numNodes + 1)] := by
  simp only [binSizeItrFrom_node, List.filter_append, List.filter_cons, beq_self_eq_true,
    ↓reduceIte, List.filter_nil]
  have hl0 : (binSizeItrFrom offset l).filter (fun p => p.1 == l.numNodes + r.numNodes + 1) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp => by
      have := (mem_binSizeItrFrom_bounds offset l hp).2.1
      have hne : p.1 ≠ l.numNodes + r.numNodes + 1 := by omega
      simp [beq_eq_false_iff_ne.mpr hne]
  have hr0 : (binSizeItrFrom (offset + l.numNodes + 1) r).filter
      (fun p => p.1 == l.numNodes + r.numNodes + 1) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp => by
      have := (mem_binSizeItrFrom_bounds (offset + l.numNodes + 1) r hp).2.1
      have hne : p.1 ≠ l.numNodes + r.numNodes + 1 := by omega
      simp [beq_eq_false_iff_ne.mpr hne]
  rw [hl0, hr0, List.nil_append, List.append_nil]

private theorem binSizeItrFrom_unique_aux :
    ∀ (n offset : ℕ) (t₁ t₂ : BinaryTree Unit),
      t₁.numNodes = n →
      (binSizeItrFrom offset t₁).Perm (binSizeItrFrom offset t₂) →
      t₁ = t₂ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro offset t₁ t₂ hn hperm
    have hn2 : t₂.numNodes = n := by
      have := hperm.length_eq
      rw [length_binSizeItrFrom, length_binSizeItrFrom] at this; omega
    cases t₁ with
    | nil =>
      cases t₂ with
      | nil => rfl
      | node _ _ _ => simp [BinaryTree.numNodes] at hn hn2; omega
    | node u₁ l₁ r₁ =>
      cases u₁
      cases t₂ with
      | nil => simp [BinaryTree.numNodes] at hn hn2; omega
      | node u₂ l₂ r₂ =>
        cases u₂
        have hn1 : l₁.numNodes + r₁.numNodes + 1 = n := by
          simpa [BinaryTree.numNodes] using hn
        have hn2' : l₂.numNodes + r₂.numNodes + 1 = n := by
          simpa [BinaryTree.numNodes] using hn2
        have hf := hperm.filter (fun p => p.1 == n)
        have hf1 := filter_binSizeItrFrom_size_eq offset l₁ r₁
        have hf2 := filter_binSizeItrFrom_size_eq offset l₂ r₂
        rw [hn1] at hf1; rw [hn2'] at hf2
        rw [hf1, hf2] at hf
        have hroot_eq := List.Perm.eq_singleton hf.symm
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hroot_eq
        have hl_len : l₁.numNodes = l₂.numNodes := by omega
        have hfl := hperm.filter (fun p => decide (p.2 < offset + l₁.numNodes + 1))
        have hfl_eq : ∀ (l r : BinaryTree Unit), l.numNodes = l₁.numNodes →
            (binSizeItrFrom offset (.node () l r)).filter
              (fun p => decide (p.2 < offset + l₁.numNodes + 1)) = binSizeItrFrom offset l := by
          intro l r hl
          simp only [binSizeItrFrom_node, List.filter_append, List.filter_cons, List.filter_nil, hl,
            lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h1 : (binSizeItrFrom offset l).filter
              (fun p => decide (p.2 < offset + l₁.numNodes + 1)) = binSizeItrFrom offset l :=
            List.filter_eq_self.mpr fun p hp => by
              have := (mem_binSizeItrFrom_bounds offset l hp).2.2.2
              exact decide_eq_true (by omega)
          have h2 : (binSizeItrFrom (offset + l₁.numNodes + 1) r).filter
              (fun p => decide (p.2 < offset + l₁.numNodes + 1)) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by
              have := (mem_binSizeItrFrom_bounds _ r hp).2.2.1
              simp [show ¬ (p.2 < offset + l₁.numNodes + 1) by omega]
          rw [h1, h2, List.append_nil, List.append_nil]
        rw [hfl_eq l₁ r₁ rfl, hfl_eq l₂ r₂ hl_len.symm] at hfl
        have hl_eq : l₁ = l₂ := ih l₁.numNodes (by omega) offset l₁ l₂ rfl hfl
        have hfr := hperm.filter (fun p => decide (offset + l₁.numNodes + 1 < p.2))
        have hfr_eq : ∀ (l r : BinaryTree Unit), l.numNodes = l₁.numNodes →
            (binSizeItrFrom offset (.node () l r)).filter
              (fun p => decide (offset + l₁.numNodes + 1 < p.2)) =
              binSizeItrFrom (offset + l₁.numNodes + 1) r := by
          intro l r hl
          simp only [binSizeItrFrom_node, List.filter_append, List.filter_cons, List.filter_nil, hl,
            lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h1 : (binSizeItrFrom offset l).filter
              (fun p => decide (offset + l₁.numNodes + 1 < p.2)) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by
              have := (mem_binSizeItrFrom_bounds offset l hp).2.2.2
              simp [show ¬ (offset + l₁.numNodes + 1 < p.2) by omega]
          have h2 : (binSizeItrFrom (offset + l₁.numNodes + 1) r).filter
              (fun p => decide (offset + l₁.numNodes + 1 < p.2)) =
              binSizeItrFrom (offset + l₁.numNodes + 1) r :=
            List.filter_eq_self.mpr fun p hp => by
              have := (mem_binSizeItrFrom_bounds _ r hp).2.2.1
              exact decide_eq_true (by omega)
          rw [h1, h2, List.nil_append, List.nil_append]
        rw [hfr_eq l₁ r₁ rfl, hfr_eq l₂ r₂ hl_len.symm] at hfr
        have hr_eq : r₁ = r₂ := ih r₁.numNodes (by omega) _ r₁ r₂ rfl hfr
        rw [hl_eq, hr_eq]

/-- **Section 5.2 (Uniqueness)**: A binary tree is uniquely determined by its synchronized
`(subtreeSize, inorderRank)` multiset `binSizeItrList t`. -/
theorem binSizeItrList_unique {t₁ t₂ : BinaryTree Unit}
    (h : (binSizeItrList t₁).Perm (binSizeItrList t₂)) : t₁ = t₂ :=
  binSizeItrFrom_unique_aux t₁.numNodes 0 t₁ t₂ rfl h

/-- One step of the worklist stack checker for `SyncSizeItrRealizable`. -/
private def itrWorkStep (st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ))) :
    List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) :=
  let SI := st.1
  let ok := st.2.1
  let stack := st.2.2
  if !ok || stack.isEmpty then st
  else
    let top := stack.headD (0, 0)
    let rest := stack.tail
    let off := top.1
    let len := top.2
    let hits := SI.filter fun p =>
      (p.1 == len) && decide (off < p.2) && decide (p.2 ≤ off + len)
    if hits.isEmpty then (SI, (false, rest))
    else
      let r := min (off + len) (hits.headD (0, 0)).2
      let lLen := r - off - 1
      let rLen := off + len - r
      let rest1 := if decide (0 < rLen) then (r, rLen) :: rest else rest
      let rest2 := if decide (0 < lLen) then (off, lLen) :: rest1 else rest1
      (SI, (true, rest2))

private theorem itrWorkStep_invariant (SI : List (ℕ × ℕ))
    (st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)))
    (h1 : st.1 = SI)
    (h2 : ∀ x ∈ st.2.2, 0 < x.2 ∧ x.1 + x.2 ≤ SI.length)
    (h3 : (st.2.2.map Prod.snd).sum ≤ SI.length) :
    (itrWorkStep st).1 = SI ∧
    (∀ x ∈ (itrWorkStep st).2.2, 0 < x.2 ∧ x.1 + x.2 ≤ SI.length) ∧
    (((itrWorkStep st).2.2.map Prod.snd).sum ≤ SI.length) := by
  rcases st with ⟨SI', ok, stack⟩
  dsimp only at h1 h2 h3 ⊢
  subst h1
  by_cases hstop : (!ok || stack.isEmpty) = true
  · have hstep : itrWorkStep (SI', ok, stack) = (SI', ok, stack) := by
      unfold itrWorkStep; simp [hstop]
    rw [hstep]; exact ⟨rfl, h2, h3⟩
  · cases stack with
    | nil => simp at hstop
    | cons top rest =>
      have htop := h2 top List.mem_cons_self
      have hrest : ∀ x ∈ rest, 0 < x.2 ∧ x.1 + x.2 ≤ SI'.length := fun x hx =>
        h2 x (List.mem_cons_of_mem top hx)
      have hsum_eq : ((top :: rest).map Prod.snd).sum = top.2 + (rest.map Prod.snd).sum := rfl
      set hits := SI'.filter fun p =>
        (p.1 == top.2) && decide (top.1 < p.2) && decide (p.2 ≤ top.1 + top.2)
      by_cases hhe : hits.isEmpty = true
      · have hstep : itrWorkStep (SI', ok, top :: rest) = (SI', false, rest) := by
          unfold itrWorkStep
          simp only [hstop, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
          change (if hits.isEmpty then _ else _) = _
          simp [hhe]
        rw [hstep]
        dsimp only
        exact ⟨rfl, hrest, by omega⟩
      · have hne : hits ≠ [] := fun hnil => by simp [hnil] at hhe
        obtain ⟨hd, tl, hhits_eq⟩ := List.exists_cons_of_ne_nil hne
        have hhd_mem : hd ∈ hits := by rw [hhits_eq]; exact List.mem_cons_self
        have hhd_p := (List.mem_filter.mp hhd_mem).2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhd_p
        have hgt : top.1 < hd.2 := hhd_p.1.2
        have hle : hd.2 ≤ top.1 + top.2 := hhd_p.2
        let rLen := top.1 + top.2 - hd.2
        let lLen := hd.2 - top.1 - 1
        let rest1 := if decide (0 < rLen) then (hd.2, rLen) :: rest else rest
        let rest2 := if decide (0 < lLen) then (top.1, lLen) :: rest1 else rest1
        have hstep : itrWorkStep (SI', ok, top :: rest) = (SI', true, rest2) := by
          cases ok with
          | false => simp at hstop
          | true =>
            have hdef : itrWorkStep (SI', true, top :: rest) =
                (if hits.isEmpty then (SI', (false, rest))
                else
                  let r := min (top.1 + top.2) (hits.headD (0, 0)).2
                  let lLen := r - top.1 - 1
                  let rLen := top.1 + top.2 - r
                  let rest1 := if decide (0 < rLen) then (r, rLen) :: rest else rest
                  let rest2 := if decide (0 < lLen) then (top.1, lLen) :: rest1 else rest1
                  (SI', (true, rest2))) := rfl
            rw [hdef, hhits_eq]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
              Nat.min_eq_right hle]
            rfl
        rw [hstep]
        refine ⟨rfl, ?_, ?_⟩
        · intro x hx
          dsimp only [rest2, rest1] at hx
          by_cases hl : 0 < lLen <;> by_cases hr : 0 < rLen <;>
            simp only [hl, hr, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons] at hx
          · rcases hx with rfl | rfl | hx'
            · exact ⟨hl, by omega⟩
            · exact ⟨hr, by omega⟩
            · exact hrest x hx'
          · rcases hx with rfl | hx'
            · exact ⟨hl, by omega⟩
            · exact hrest x hx'
          · rcases hx with rfl | hx'
            · exact ⟨hr, by omega⟩
            · exact hrest x hx'
          · exact hrest x hx
        · dsimp only [rest2, rest1]
          by_cases hl : 0 < lLen <;> by_cases hr : 0 < rLen <;>
            simp only [hl, hr, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons] <;> omega

private theorem computableInPolyTime_itrWorkStep :
    let encStack := encList (encPair encUnary encUnary)
    let encSt := encPair encPairList (encPair encBool encStack)
    ComputableInPolyTime itrWorkStep encSt encSt := by
  intro encStack encSt
  unfold itrWorkStep
  have hSI : ComputableInPolyTime (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) => st.1)
      encSt encPairList := ComputableInPolyTime.fst encPairList (encPair encBool encStack)
  have hok : ComputableInPolyTime (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) => st.2.1)
      encSt encBool :=
    (ComputableInPolyTime.fst encBool encStack).comp'
      (ComputableInPolyTime.snd encPairList (encPair encBool encStack))
  have hstack : ComputableInPolyTime (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) => st.2.2)
      encSt encStack :=
    (ComputableInPolyTime.snd encBool encStack).comp'
      (ComputableInPolyTime.snd encPairList (encPair encBool encStack))
  have hstop : ComputableInPolyTime
      (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) => !st.2.1 || st.2.2.isEmpty) encSt encBool :=
    ComputableInPolyTime.bool_or.comp'
      ((ComputableInPolyTime.bool_not.comp' hok).prod
        ((ComputableInPolyTime.listIsEmpty' (encPair encUnary encUnary)).comp' hstack))
  have htop : ComputableInPolyTime
      (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) => st.2.2.headD (0, 0))
      encSt (encPair encUnary encUnary) :=
    (ComputableInPolyTime.headD (encA := encPair encUnary encUnary) (encL := encStack)
      (0, 0)).comp' hstack
  have hrest : ComputableInPolyTime
      (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) => st.2.2.tail) encSt encStack :=
    (ComputableInPolyTime.listTail (encPair encUnary encUnary)).comp' hstack
  have hoff : ComputableInPolyTime
      (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) => (st.2.2.headD (0, 0)).1) encSt encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp' htop
  have hlen : ComputableInPolyTime
      (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) => (st.2.2.headD (0, 0)).2) encSt encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp' htop
  have hsum : ComputableInPolyTime
      (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) =>
        (st.2.2.headD (0, 0)).1 + (st.2.2.headD (0, 0)).2) encSt encUnary :=
    ComputableInPolyTime.unary_add' hoff hlen
  have hhits : ComputableInPolyTime
      (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) =>
        st.1.filter fun p =>
          (p.1 == (st.2.2.headD (0, 0)).2) &&
          decide ((st.2.2.headD (0, 0)).1 < p.2) &&
          decide (p.2 ≤ (st.2.2.headD (0, 0)).1 + (st.2.2.headD (0, 0)).2))
      encSt encPairList := by
    refine ComputableInPolyTime.filterWithInput hSI ?_
    have hq := ComputableInPolyTime.fst encSt (encPair encNat encNat)
    have hp := ComputableInPolyTime.snd encSt (encPair encNat encNat)
    have hp1 := (ComputableInPolyTime.fst encNat encNat).comp' hp
    have hp2 := (ComputableInPolyTime.snd encNat encNat).comp' hp
    have c1 := ComputableInPolyTime.beq hp1
      (ComputableInPolyTime.unary_to_binary.comp' (hlen.comp' hq))
    have c2 := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp' (hoff.comp' hq)) hp2
    have c3 := ComputableInPolyTime.binary_le' hp2
      (ComputableInPolyTime.unary_to_binary.comp' (hsum.comp' hq))
    exact ComputableInPolyTime.bool_and.comp'
      ((ComputableInPolyTime.bool_and.comp' (c1.prod c2)).prod c3)
  have hhe : ComputableInPolyTime
      (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) =>
        (st.1.filter fun p =>
          (p.1 == (st.2.2.headD (0, 0)).2) &&
          decide ((st.2.2.headD (0, 0)).1 < p.2) &&
          decide (p.2 ≤ (st.2.2.headD (0, 0)).1 + (st.2.2.headD (0, 0)).2)).isEmpty)
      encSt encBool :=
    (ComputableInPolyTime.listIsEmpty' (encPair encNat encNat)).comp' hhits
  have hr : ComputableInPolyTime
      (fun st : List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) =>
        min ((st.2.2.headD (0, 0)).1 + (st.2.2.headD (0, 0)).2)
          (((st.1.filter fun p =>
            (p.1 == (st.2.2.headD (0, 0)).2) &&
            decide ((st.2.2.headD (0, 0)).1 < p.2) &&
            decide (p.2 ≤ (st.2.2.headD (0, 0)).1 + (st.2.2.headD (0, 0)).2)).headD (0, 0)).2))
      encSt encUnary :=
    ComputableInPolyTime.binary_min_unary' hsum
      ((ComputableInPolyTime.snd encNat encNat).comp'
        ((ComputableInPolyTime.headD (encA := encPair encNat encNat) (encL := encPairList)
          (0, 0)).comp' hhits))
  have hlLen := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_sub' hr hoff) (ComputableInPolyTime.const 1)
  have hrLen := ComputableInPolyTime.unary_sub' hsum hr
  have hrest1 := ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hrLen)
    ((ComputableInPolyTime.cons (encPair encUnary encUnary)).comp' ((hr.prod hrLen).prod hrest))
    hrest
  have hrest2 := ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hlLen)
    ((ComputableInPolyTime.cons (encPair encUnary encUnary)).comp' ((hoff.prod hlLen).prod hrest1))
    hrest1
  have hfail := hSI.prod ((ComputableInPolyTime.const (encOut := encBool) false).prod hrest)
  have hsucc := hSI.prod ((ComputableInPolyTime.const (encOut := encBool) true).prod hrest2)
  exact ComputableInPolyTime.ite' hstop ComputableInPolyTime.id'
    (ComputableInPolyTime.ite' hhe hfail hsucc)

private theorem itrWorkStep_false_fixed (SI : List (ℕ × ℕ)) :
    ∀ (m : ℕ) (stack : List (ℕ × ℕ)),
      (itrWorkStep^[m] (SI, (false, stack))) = (SI, (false, stack))
  | 0, _ => rfl
  | m + 1, stack => by
    rw [Function.iterate_succ_apply]
    have h1 : itrWorkStep (SI, (false, stack)) = (SI, (false, stack)) := by
      simp [itrWorkStep]
    rw [h1]
    exact itrWorkStep_false_fixed SI m stack

private theorem itrWorkStep_spec {SI : List (ℕ × ℕ)}
    (hranks : (SI.map Prod.snd).Perm ((List.range SI.length).map (· + 1))) :
    let subSI : ℕ → ℕ → List (ℕ × ℕ) := fun off len =>
      SI.filter fun p => decide (off < p.2) && decide (p.2 ≤ off + len)
    ∀ (steps : ℕ) (stack : List (ℕ × ℕ)),
      (∀ x ∈ stack, 0 < x.2 ∧ x.1 + x.2 ≤ SI.length) →
      (stack.map Prod.snd).sum = steps →
      ((itrWorkStep^[steps] (SI, (true, stack))).2 = (true, []) ↔
        ∀ x ∈ stack, ∃ t : BinaryTree Unit,
          t.numNodes = x.2 ∧ (binSizeItrFrom x.1 t).Perm (subSI x.1 x.2)) := by
  intro subSI steps
  have huniq_rank : ∀ {p q : ℕ × ℕ}, p ∈ SI → q ∈ SI → p.2 = q.2 → p = q := by
    have hnd : (SI.map Prod.snd).Nodup := by
      refine hranks.nodup_iff.mpr ?_
      exact List.nodup_range.map (fun _ _ h => by omega)
    have haux : ∀ l : List (ℕ × ℕ), (l.map Prod.snd).Nodup →
        ∀ {p q : ℕ × ℕ}, p ∈ l → q ∈ l → p.2 = q.2 → p = q := by
      intro l hnd_l
      induction l with
      | nil => intro _ _ hp; simp at hp
      | cons a as iha =>
        simp only [List.map_cons, List.nodup_cons] at hnd_l
        intro p q hp hq heq
        rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
        · rfl
        · exfalso; exact hnd_l.1 (by rw [heq]; exact List.mem_map_of_mem hq')
        · exfalso; exact hnd_l.1 (by rw [← heq]; exact List.mem_map_of_mem hp')
        · exact iha hnd_l.2 hp' hq' heq
    exact fun {_ _} hp hq heq => haux SI hnd hp hq heq
  have hsub_split : ∀ (off len r : ℕ), off < r → r ≤ off + len →
      ∀ (hr_mem : (len, r) ∈ SI),
      (subSI off len).Perm (subSI off (r - off - 1) ++ [(len, r)] ++ subSI r (off + len - r)) := by
    intro off len r hgt hle hr_mem
    have hpart : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.2 = r → p = (len, r)) →
        (l.filter fun p => decide (off < p.2) && decide (p.2 ≤ off + len)).Perm
        ((l.filter fun p => decide (off < p.2) && decide (p.2 ≤ off + (r - off - 1))) ++
         (l.filter fun p => p.2 == r) ++
         (l.filter fun p => decide (r < p.2) && decide (p.2 ≤ r + (off + len - r)))) := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
        have ih' := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
        simp only [List.filter_cons]
        by_cases h1 : off < p.2 ∧ p.2 ≤ off + len
        · have hb1 : (decide (off < p.2) && decide (p.2 ≤ off + len)) = true := by
            simp [h1.1, h1.2]
          simp only [hb1, ↓reduceIte]
          by_cases hlt : p.2 < r
          · have hbL : (decide (off < p.2) && decide (p.2 ≤ off + (r - off - 1))) = true := by
              simp [h1.1, show p.2 ≤ off + (r - off - 1) by omega]
            have hbM : (p.2 == r) = false := beq_eq_false_iff_ne.mpr (by omega)
            have hbR : (decide (r < p.2) && decide (p.2 ≤ r + (off + len - r))) = false := by
              simp [show ¬ (r < p.2) by omega]
            simp only [hbL, hbM, hbR, ↓reduceIte, Bool.false_eq_true, List.cons_append]
            exact List.Perm.cons p ih'
          · by_cases heq : p.2 = r
            · have hbL : (decide (off < p.2) && decide (p.2 ≤ off + (r - off - 1))) = false := by
                simp [show ¬ (p.2 ≤ off + (r - off - 1)) by omega]
              have hbM : (p.2 == r) = true := beq_iff_eq.mpr heq
              have hbR : (decide (r < p.2) && decide (p.2 ≤ r + (off + len - r))) = false := by
                simp [show ¬ (r < p.2) by omega]
              simp only [hbL, hbM, hbR, ↓reduceIte, Bool.false_eq_true]
              refine (List.Perm.cons p ih').trans ?_
              rw [List.append_assoc, List.append_assoc]
              exact List.perm_middle.symm
            · have hbL : (decide (off < p.2) && decide (p.2 ≤ off + (r - off - 1))) = false := by
                simp [show ¬ (p.2 ≤ off + (r - off - 1)) by omega]
              have hbM : (p.2 == r) = false := beq_eq_false_iff_ne.mpr heq
              have hbR : (decide (r < p.2) && decide (p.2 ≤ r + (off + len - r))) = true := by
                simp [show r < p.2 by omega, show p.2 ≤ r + (off + len - r) by omega]
              simp only [hbL, hbM, hbR, ↓reduceIte, Bool.false_eq_true]
              exact (List.Perm.cons p ih').trans List.perm_middle.symm
        · have hb1 : (decide (off < p.2) && decide (p.2 ≤ off + len)) = false := by
            by_cases ha : off < p.2
            · simp [ha, show ¬ (p.2 ≤ off + len) by omega]
            · simp [ha]
          have hbL : (decide (off < p.2) && decide (p.2 ≤ off + (r - off - 1))) = false := by
            by_cases ha : off < p.2
            · simp [ha, show ¬ (p.2 ≤ off + (r - off - 1)) by omega]
            · simp [ha]
          have hbM : (p.2 == r) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hbR : (decide (r < p.2) && decide (p.2 ≤ r + (off + len - r))) = false := by
            by_cases ha : r < p.2
            · simp [ha, show ¬ (p.2 ≤ r + (off + len - r)) by omega]
            · simp [ha]
          simp only [hb1, hbL, hbM, hbR, Bool.false_eq_true, ↓reduceIte]
          exact ih'
    have hmid : SI.filter (fun p => p.2 == r) = [(len, r)] := by
      have hcnt : (SI.filter fun p => p.2 == r).length = 1 := by
        rw [← List.countP_eq_length_filter]
        have h1 : SI.countP (fun p => p.2 == r) = (SI.map Prod.snd).count r := by
          rw [List.count_eq_countP, List.countP_map]; rfl
        rw [h1, hranks.count_eq]
        have hmem_r : r ∈ (List.range SI.length).map (· + 1) :=
          List.mem_map.mpr ⟨r - 1, List.mem_range.mpr (by
            have hrm := hranks.subset (List.mem_map_of_mem hr_mem)
            obtain ⟨i, hi, hei⟩ := List.mem_map.mp hrm
            have := List.mem_range.mp hi; omega), by omega⟩
        have hnd : ((List.range SI.length).map (· + 1)).Nodup :=
          List.nodup_range.map (fun _ _ h => by omega)
        exact List.count_eq_one_of_mem hnd hmem_r
      obtain ⟨q, hq_eq⟩ := List.length_eq_one_iff.mp hcnt
      have hq_mem : q ∈ SI.filter (fun p => p.2 == r) := by rw [hq_eq]; simp
      obtain ⟨hqSI, hqr⟩ := List.mem_filter.mp hq_mem
      have hqe : q = (len, r) := huniq_rank hqSI hr_mem (beq_iff_eq.mp hqr)
      rwa [hqe] at hq_eq
    have hp := hpart SI (fun p hp hpr => huniq_rank hp hr_mem hpr)
    rwa [hmid] at hp
  induction steps with
  | zero =>
    intro stack hpos hsum
    have hnil : stack = [] := by
      cases stack with
      | nil => rfl
      | cons x xs =>
        have := (hpos x List.mem_cons_self).1
        simp only [List.map_cons, List.sum_cons] at hsum; omega
    subst hnil; simp
  | succ s ih =>
    intro stack hpos hsum
    cases stack with
    | nil => simp at hsum
    | cons top rest =>
      rcases top with ⟨off, len⟩
      have htop_pos : 0 < len := (hpos (off, len) List.mem_cons_self).1
      have htop_le : off + len ≤ SI.length := (hpos (off, len) List.mem_cons_self).2
      have hrest_pos : ∀ x ∈ rest, 0 < x.2 ∧ x.1 + x.2 ≤ SI.length := fun x hx =>
        hpos x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons] at hsum
      rw [Function.iterate_succ_apply]
      set hits := SI.filter fun p => (p.1 == len) && decide (off < p.2) && decide (p.2 ≤ off + len)
      by_cases hhe : hits.isEmpty = true
      · have hstep : itrWorkStep (SI, (true, (off, len) :: rest)) = (SI, (false, rest)) := by
          simp [itrWorkStep, hits, hhe]
        rw [hstep, itrWorkStep_false_fixed]
        simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, false_iff, not_forall]
        refine ⟨(off, len), List.mem_cons_self, ?_⟩
        rintro ⟨t, htn, htp⟩
        cases t with
        | nil => simp [BinaryTree.numNodes] at htn; omega
        | node u l r =>
          cases u
          have hmem_root : (len, off + l.numNodes + 1) ∈ binSizeItrFrom off (.node () l r) := by
            simp only [BinaryTree.numNodes] at htn
            simp only [binSizeItrFrom_node, List.mem_append, List.mem_singleton, htn]
            exact Or.inl (Or.inr trivial)
          have hmem_sub := htp.subset hmem_root
          obtain ⟨hSI_m, hfilt⟩ := List.mem_filter.mp hmem_sub
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilt
          have hmem_hits : (len, off + l.numNodes + 1) ∈ hits :=
            List.mem_filter.mpr ⟨hSI_m, by simp [hfilt.1, hfilt.2]⟩
          have hnil : hits = [] := List.isEmpty_iff.mp hhe
          rw [hnil] at hmem_hits; simp at hmem_hits
      · have hne : hits ≠ [] := fun hnil => by simp [hnil] at hhe
        obtain ⟨hd, tl, hhits_eq⟩ := List.exists_cons_of_ne_nil hne
        have hhd_mem : hd ∈ hits := by rw [hhits_eq]; exact List.mem_cons_self
        obtain ⟨hhd_SI, hhd_p⟩ := List.mem_filter.mp hhd_mem
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhd_p
        rcases hd with ⟨s0, r⟩
        simp only at hhd_p
        obtain ⟨⟨hs0, hr_gt⟩, hr_le⟩ := hhd_p
        subst s0
        let lLen := r - off - 1
        let rLen := off + len - r
        let rest1 := if decide (0 < rLen) then (r, rLen) :: rest else rest
        let rest2 := if decide (0 < lLen) then (off, lLen) :: rest1 else rest1
        have hstep : itrWorkStep (SI, (true, (off, len) :: rest)) = (SI, (true, rest2)) := by
          have hdef : itrWorkStep (SI, (true, (off, len) :: rest)) =
              (if hits.isEmpty then (SI, (false, rest))
              else
                let r := min (off + len) (hits.headD (0, 0)).2
                let lLen := r - off - 1
                let rLen := off + len - r
                let rest1 := if decide (0 < rLen) then (r, rLen) :: rest else rest
                let rest2 := if decide (0 < lLen) then (off, lLen) :: rest1 else rest1
                (SI, (true, rest2))) := rfl
          rw [hdef, hhits_eq]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            Nat.min_eq_right hr_le]
          rfl
        rw [hstep]
        have hrest2_pos : ∀ x ∈ rest2, 0 < x.2 ∧ x.1 + x.2 ≤ SI.length := by
          intro x hx
          dsimp only [rest2, rest1] at hx
          by_cases hl : 0 < lLen <;> by_cases hr : 0 < rLen <;>
            simp only [hl, hr, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons] at hx
          · rcases hx with rfl | rfl | hx'
            · exact ⟨hl, by omega⟩
            · exact ⟨hr, by omega⟩
            · exact hrest_pos x hx'
          · rcases hx with rfl | hx'
            · exact ⟨hl, by omega⟩
            · exact hrest_pos x hx'
          · rcases hx with rfl | hx'
            · exact ⟨hr, by omega⟩
            · exact hrest_pos x hx'
          · exact hrest_pos x hx
        have hrest2_sum : (rest2.map Prod.snd).sum = s := by
          dsimp only [rest2, rest1]
          by_cases hl : 0 < lLen <;> by_cases hr : 0 < rLen <;>
            simp only [hl, hr, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons] <;> omega
        rw [ih rest2 hrest2_pos hrest2_sum]
        have hsub0 : ∀ o : ℕ, subSI o 0 = [] := fun o =>
          List.filter_eq_nil_iff.mpr fun p _ => by
            by_cases h1 : o < p.2 <;> simp [h1]
        constructor
        · intro hall x hx
          rcases List.mem_cons.mp hx with rfl | hx_rest
          · have hL : ∃ tL : BinaryTree Unit,
                tL.numNodes = lLen ∧ (binSizeItrFrom off tL).Perm (subSI off lLen) := by
              by_cases hl : 0 < lLen
              · exact hall (off, lLen) (by simp [rest2, hl])
              · have hl0 : lLen = 0 := by omega
                exact ⟨.nil, by simp [hl0, BinaryTree.numNodes],
                  by simp [hl0, binSizeItrFrom_nil, hsub0]⟩
            have hR : ∃ tR : BinaryTree Unit,
                tR.numNodes = rLen ∧ (binSizeItrFrom r tR).Perm (subSI r rLen) := by
              by_cases hr : 0 < rLen
              · refine hall (r, rLen) ?_
                dsimp only [rest2, rest1]
                by_cases hl : 0 < lLen <;> simp [hl, hr]
              · have hr0 : rLen = 0 := by omega
                exact ⟨.nil, by simp [hr0, BinaryTree.numNodes],
                  by simp [hr0, binSizeItrFrom_nil, hsub0]⟩
            obtain ⟨tL, htLn, htLp⟩ := hL
            obtain ⟨tR, htRn, htRp⟩ := hR
            refine ⟨.node () tL tR, by simp only [BinaryTree.numNodes, htLn, htRn]; omega, ?_⟩
            have hsp := hsub_split off len r hr_gt hr_le hhd_SI
            refine List.Perm.trans ?_ hsp.symm
            simp only [binSizeItrFrom_node, htLn, htRn]
            have h1 : lLen + rLen + 1 = len := by omega
            have h2 : off + lLen + 1 = r := by omega
            rw [h1, h2]
            exact (htLp.append_right _).append htRp
          · refine hall x ?_
            dsimp only [rest2, rest1]
            by_cases hl : 0 < lLen <;> by_cases hr : 0 < rLen <;> simp [hl, hr, hx_rest]
        · intro hall
          obtain ⟨t, htn, htp⟩ := hall (off, len) List.mem_cons_self
          cases t with
          | nil => simp [BinaryTree.numNodes] at htn; omega
          | node u l rT =>
            cases u
            have htn' : l.numNodes + rT.numNodes + 1 = len := by
              simpa [BinaryTree.numNodes] using htn
            have hfilt_len : (subSI off len).filter (fun p => p.1 == len) =
                [(len, off + l.numNodes + 1)] := by
              have hf := htp.filter (fun p => p.1 == len)
              have hf1 := filter_binSizeItrFrom_size_eq off l rT
              rw [htn'] at hf1
              rw [hf1] at hf
              exact List.Perm.eq_singleton hf.symm
            have hmem_hd : (len, r) ∈ (subSI off len).filter (fun p => p.1 == len) :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hhd_SI, by simp [hr_gt, hr_le]⟩, by simp⟩
            rw [hfilt_len, List.mem_singleton, Prod.mk.injEq] at hmem_hd
            have hr_eq : r = off + l.numNodes + 1 := hmem_hd.2
            have hlLen_eq : lLen = l.numNodes := by omega
            have hrLen_eq : rLen = rT.numNodes := by omega
            have hsp := hsub_split off len r hr_gt hr_le hhd_SI
            have hp_both : (binSizeItrFrom off l ++ [(len, r)] ++ binSizeItrFrom r rT).Perm
                (subSI off lLen ++ [(len, r)] ++ subSI r rLen) := by
              have h1 := htp.trans hsp
              simp only [binSizeItrFrom_node, htn', ← hr_eq] at h1
              exact h1
            have hL_perm : (binSizeItrFrom off l).Perm (subSI off lLen) := by
              have hf := hp_both.filter (fun p => decide (p.2 < r))
              have hL1 : (binSizeItrFrom off l ++ [(len, r)] ++ binSizeItrFrom r rT).filter
                  (fun p => decide (p.2 < r)) = binSizeItrFrom off l := by
                simp only [List.filter_append, List.filter_cons, lt_irrefl, decide_false,
                  Bool.false_eq_true, ↓reduceIte, List.filter_nil]
                have a1 : (binSizeItrFrom off l).filter (fun p => decide (p.2 < r)) =
                    binSizeItrFrom off l := List.filter_eq_self.mpr fun p hp => by
                  have := (mem_binSizeItrFrom_bounds off l hp).2.2.2
                  exact decide_eq_true (by omega)
                have a2 : (binSizeItrFrom r rT).filter (fun p => decide (p.2 < r)) = [] :=
                  List.filter_eq_nil_iff.mpr fun p hp => by
                    have := (mem_binSizeItrFrom_bounds r rT hp).2.2.1
                    simp [show ¬ (p.2 < r) by omega]
                rw [a1, a2, List.append_nil, List.append_nil]
              have hL2 : (subSI off lLen ++ [(len, r)] ++ subSI r rLen).filter
                  (fun p => decide (p.2 < r)) = subSI off lLen := by
                simp only [List.filter_append, List.filter_cons, lt_irrefl, decide_false,
                  Bool.false_eq_true, ↓reduceIte, List.filter_nil]
                have a1 : (subSI off lLen).filter (fun p => decide (p.2 < r)) = subSI off lLen :=
                  List.filter_eq_self.mpr fun p hp => by
                    have h2 := (List.mem_filter.mp hp).2
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                    exact decide_eq_true (by omega)
                have a2 : (subSI r rLen).filter (fun p => decide (p.2 < r)) = [] :=
                  List.filter_eq_nil_iff.mpr fun p hp => by
                    have h2 := (List.mem_filter.mp hp).2
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                    simp [show ¬ (p.2 < r) by omega]
                rw [a1, a2, List.append_nil, List.append_nil]
              rwa [hL1, hL2] at hf
            have hR_perm : (binSizeItrFrom r rT).Perm (subSI r rLen) := by
              have hf := hp_both.filter (fun p => decide (r < p.2))
              have hR1 : (binSizeItrFrom off l ++ [(len, r)] ++ binSizeItrFrom r rT).filter
                  (fun p => decide (r < p.2)) = binSizeItrFrom r rT := by
                simp only [List.filter_append, List.filter_cons, lt_irrefl, decide_false,
                  Bool.false_eq_true, ↓reduceIte, List.filter_nil]
                have a1 : (binSizeItrFrom off l).filter (fun p => decide (r < p.2)) = [] :=
                  List.filter_eq_nil_iff.mpr fun p hp => by
                    have := (mem_binSizeItrFrom_bounds off l hp).2.2.2
                    simp [show ¬ (r < p.2) by omega]
                have a2 : (binSizeItrFrom r rT).filter (fun p => decide (r < p.2)) =
                    binSizeItrFrom r rT := List.filter_eq_self.mpr fun p hp => by
                  have := (mem_binSizeItrFrom_bounds r rT hp).2.2.1; exact decide_eq_true (by omega)
                rw [a1, a2, List.nil_append, List.nil_append]
              have hR2 : (subSI off lLen ++ [(len, r)] ++ subSI r rLen).filter
                  (fun p => decide (r < p.2)) = subSI r rLen := by
                simp only [List.filter_append, List.filter_cons, lt_irrefl, decide_false,
                  Bool.false_eq_true, ↓reduceIte, List.filter_nil]
                have a1 : (subSI off lLen).filter (fun p => decide (r < p.2)) = [] :=
                  List.filter_eq_nil_iff.mpr fun p hp => by
                    have h2 := (List.mem_filter.mp hp).2
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                    simp [show ¬ (r < p.2) by omega]
                have a2 : (subSI r rLen).filter (fun p => decide (r < p.2)) = subSI r rLen :=
                  List.filter_eq_self.mpr fun p hp => by
                    have h2 := (List.mem_filter.mp hp).2
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                    exact decide_eq_true (by omega)
                rw [a1, a2, List.nil_append, List.nil_append]
              rwa [hR1, hR2] at hf
            intro x hx
            dsimp only [rest2, rest1] at hx
            by_cases hl : 0 < lLen <;> by_cases hr : 0 < rLen <;>
              simp only [hl, hr, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.mem_cons] at hx
            · rcases hx with rfl | rfl | hx'
              · exact ⟨l, hlLen_eq.symm, hL_perm⟩
              · exact ⟨rT, hrLen_eq.symm, hR_perm⟩
              · exact hall x (List.mem_cons_of_mem _ hx')
            · rcases hx with rfl | hx'
              · exact ⟨l, hlLen_eq.symm, hL_perm⟩
              · exact hall x (List.mem_cons_of_mem _ hx')
            · rcases hx with rfl | hx'
              · exact ⟨rT, hrLen_eq.symm, hR_perm⟩
              · exact hall x (List.mem_cons_of_mem _ hx')
            · exact hall x (List.mem_cons_of_mem _ hx)

/-- **Section 5.2 (Corollary 5.4, `coro:itr`)**: Synchronized `(subtreeSize, inorderRank)`
realizability for binary trees is in `P`. -/
theorem SyncSizeItrRealizable_mem_P : SyncSizeItrRealizable ∈ P encPairList := by
  let encStack := encList (encPair encUnary encUnary)
  let encSt := encPair encPairList (encPair encBool encStack)
  let initFn : List (ℕ × ℕ) → List (ℕ × ℕ) × (Bool × List (ℕ × ℕ)) := fun SI =>
    (SI, (true, if SI.isEmpty then [] else [(0, SI.length)]))
  let decideItr : List (ℕ × ℕ) → Bool := fun SI =>
    decide (0 < SI.length) &&
    checkPerm (SI.map Prod.snd) ((List.range SI.length).map (· + 1)) &&
    (let res := (itrWorkStep^[SI.length] (initFn SI)).2
     res.1 && res.2.isEmpty)
  rw [mem_P]
  refine ⟨decideItr, ?_, fun SI => ?_⟩
  · unfold decideItr
    have hpos : ComputableInPolyTime (fun SI : List (ℕ × ℕ) => decide (0 < SI.length))
        encPairList encBool := by fun_prop
    have hlen : ComputableInPolyTime (fun SI : List (ℕ × ℕ) => SI.length)
        encPairList encUnary := by fun_prop
    have hsnds : ComputableInPolyTime (fun SI : List (ℕ × ℕ) => SI.map Prod.snd)
        encPairList encNatList :=
      ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encNat)
    have h1n : ComputableInPolyTime (fun SI : List (ℕ × ℕ) => (List.range SI.length).map (· + 1))
        encPairList encNatList :=
      (ComputableInPolyTime.map
        (ComputableInPolyTime.binary_add' ComputableInPolyTime.unary_to_binary
          (ComputableInPolyTime.const 1))).comp' (ComputableInPolyTime.unary_range' hlen)
    have hranksP : ComputableInPolyTime
        (fun SI : List (ℕ × ℕ) => checkPerm (SI.map Prod.snd) ((List.range SI.length).map (· + 1)))
        encPairList encBool :=
      (computableInPolyTime_checkPerm encNat).comp' (hsnds.prod h1n)
    have hinit : ComputableInPolyTime initFn encPairList encSt := by
      unfold initFn
      have hst : ComputableInPolyTime
          (fun SI : List (ℕ × ℕ) => if SI.isEmpty then [] else [(0, SI.length)])
          encPairList encStack :=
        ComputableInPolyTime.ite'
          (ComputableInPolyTime.listIsEmpty' (encPair encNat encNat))
          (ComputableInPolyTime.const [])
          ((ComputableInPolyTime.cons (encPair encUnary encUnary)).comp'
            (((ComputableInPolyTime.const 0).prod hlen).prod (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.id'.prod
        ((ComputableInPolyTime.const (encOut := encBool) true).prod hst)
    have hiter : ComputableInPolyTime (fun SI : List (ℕ × ℕ) => itrWorkStep^[SI.length] (initFn SI))
        encPairList encSt :=
      (ComputableInPolyTime.iterate_spec (encIn := encPairList) (encState := encSt)
        (count := fun SI => SI.length) (init := initFn) (step := itrWorkStep)
        hlen hinit computableInPolyTime_itrWorkStep
        (invariant := fun SI _ st =>
          st.1 = SI ∧
          (∀ x ∈ st.2.2, 0 < x.2 ∧ x.1 + x.2 ≤ SI.length) ∧
          (st.2.2.map Prod.snd).sum ≤ SI.length)
        (fun SI => by
          dsimp only [initFn]
          by_cases he : SI.isEmpty = true
          · simp [he]
          · have hne : SI ≠ [] := fun h => by simp [h] at he
            simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.map_singleton,
              List.sum_singleton]
            exact ⟨trivial,
              fun x hx => by subst hx; exact ⟨List.length_pos_of_ne_nil hne, by omega⟩,
              le_rfl⟩)
        (fun SI _ st _ ⟨h1, h2, h3⟩ => itrWorkStep_invariant SI st h1 h2 h3)
        (size := fun SI => 5 * (encPairList SI).length + 6 * (encPairList SI).length ^ 2 + 16)
        (⟨fun n => 5 * n + 6 * n ^ 2 + 16, by fun_prop, fun _ => le_rfl⟩)
        (fun SI _ st _ ⟨h1, h2, h3⟩ => by
          change (encPair encPairList (encPair encBool encStack) st).length ≤ _
          rw [length_encPair, length_encPair, h1]
          have hstack_len : st.2.2.length ≤ SI.length := by
            have haux : ∀ l : List (ℕ × ℕ),
                (∀ x ∈ l, 0 < x.2) → l.length ≤ (l.map Prod.snd).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons x xs ih =>
                simp only [List.length_cons, List.map_cons, List.sum_cons]
                have := hl x List.mem_cons_self
                have := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
                omega
            exact (haux st.2.2 fun x hx => (h2 x hx).1).trans h3
          have hitem_le : ∀ x ∈ st.2.2,
              (encPair encUnary encUnary x).length ≤ 3 * SI.length + 1 := fun x hx => by
            rw [length_encPair]
            have hu : ∀ m : ℕ, (encUnary m).length = m := fun _ => List.length_replicate
            rw [hu, hu]; have := (h2 x hx).2; omega
          have hst_enc : (encStack st.2.2).length ≤ st.2.2.length * (2 * (3 * SI.length + 1) + 1) :=
            length_encList_le (encPair encUnary encUnary) st.2.2 hitem_le
          have hSI_le : SI.length ≤ (encPairList SI).length :=
            length_le_length_encList (encPair encNat encNat) SI
          have hbool_le : (encBool st.2.1).length = 1 := rfl
          rw [hbool_le]
          have hmul : st.2.2.length * (2 * (3 * SI.length + 1) + 1) ≤
              6 * (encPairList SI).length ^ 2 + 3 * (encPairList SI).length := by
            have h1' : st.2.2.length * (6 * SI.length + 3) ≤
                (encPairList SI).length * (6 * (encPairList SI).length + 3) :=
              Nat.mul_le_mul (hstack_len.trans hSI_le) (by omega)
            nlinarith
          omega)).1
    have hres := (ComputableInPolyTime.snd encPairList (encPair encBool encStack)).comp' hiter
    have hchk := ComputableInPolyTime.bool_and.comp'
      (((ComputableInPolyTime.fst encBool encStack).comp' hres).prod
        ((ComputableInPolyTime.listIsEmpty' (encPair encUnary encUnary)).comp'
          ((ComputableInPolyTime.snd encBool encStack).comp' hres)))
    exact ComputableInPolyTime.bool_and.comp'
      ((ComputableInPolyTime.bool_and.comp' (hpos.prod hranksP)).prod hchk)
  · simp only [decideItr, Bool.and_eq_true, decide_eq_true_eq, checkPerm_eq_true_iff,
      List.isEmpty_iff]
    constructor
    · rintro ⟨t, htne, hperm⟩
      have hlen : t.numNodes = SI.length := by
        rw [← length_binSizeItrFrom 0 t]; exact hperm.length_eq
      have hpos : 0 < SI.length := by
        rw [← hlen]
        cases t with
        | nil => exact absurd rfl htne
        | node _ _ _ => simp [BinaryTree.numNodes]
      have hranks : (SI.map Prod.snd).Perm ((List.range SI.length).map (· + 1)) := by
        have h1 := hperm.symm.map Prod.snd
        rw [binSizeItrList_eq_from_zero, map_snd_binSizeItrFrom, hlen] at h1
        simpa using h1
      refine ⟨⟨hpos, hranks⟩, ?_⟩
      have hne : SI.isEmpty = false := by
        cases SI with | nil => simp at hpos | cons _ _ => rfl
      have hinit_eq : initFn SI = (SI, (true, [(0, SI.length)])) := by
        dsimp only [initFn]; rw [hne]; rfl
      rw [hinit_eq]
      have hspec := (itrWorkStep_spec hranks SI.length [(0, SI.length)]
        (by simp [hpos]) (by simp)).mpr
      have hsub_all :
          SI.filter (fun p => decide (0 < p.2) && decide (p.2 ≤ 0 + SI.length)) = SI := by
        refine List.filter_eq_self.mpr fun p hp => ?_
        have hmem := hranks.subset (List.mem_map_of_mem hp)
        obtain ⟨i, hi, hei⟩ := List.mem_map.mp hmem
        have := List.mem_range.mp hi
        simp [show 0 < p.2 by omega, show p.2 ≤ SI.length by omega]
      have hres := hspec fun x hx => by
        rw [List.mem_singleton] at hx; subst hx
        refine ⟨t, hlen, ?_⟩
        change (binSizeItrFrom 0 t).Perm
          (SI.filter fun p => decide (0 < p.2) && decide (p.2 ≤ 0 + SI.length))
        rw [hsub_all]
        exact hperm
      exact ⟨congrArg Prod.fst hres, congrArg Prod.snd hres⟩
    · rintro ⟨⟨hpos, hranks⟩, hok, hempty⟩
      have hne : SI.isEmpty = false := by
        cases SI with | nil => simp at hpos | cons _ _ => rfl
      have hinit_eq : initFn SI = (SI, (true, [(0, SI.length)])) := by
        dsimp only [initFn]; rw [hne]; rfl
      rw [hinit_eq] at hok hempty
      have hpair : (itrWorkStep^[SI.length] (SI, (true, [(0, SI.length)]))).2 = (true, []) :=
        Prod.ext hok hempty
      have hall := (itrWorkStep_spec hranks SI.length [(0, SI.length)]
        (by simp [hpos]) (by simp)).mp hpair
      obtain ⟨t, htn, htp⟩ := hall (0, SI.length) List.mem_cons_self
      have hsub_all :
          SI.filter (fun p => decide (0 < p.2) && decide (p.2 ≤ 0 + SI.length)) = SI := by
        refine List.filter_eq_self.mpr fun p hp => ?_
        have hmem := hranks.subset (List.mem_map_of_mem hp)
        obtain ⟨i, hi, hei⟩ := List.mem_map.mp hmem
        have := List.mem_range.mp hi
        simp [show 0 < p.2 by omega, show p.2 ≤ SI.length by omega]
      change (binSizeItrFrom 0 t).Perm
        (SI.filter fun p => decide (0 < p.2) && decide (p.2 ≤ 0 + SI.length)) at htp
      rw [hsub_all] at htp
      have htne : t ≠ .nil := fun h => by subst h; simp [BinaryTree.numNodes] at htn; omega
      exact ⟨t, htne, htp⟩

/-! ### Concrete Non-Vacuity Witnesses (Section 1 Example 1 and Main Problems) -/

/-- **Section 1, Example 1**: `{1, 2, 3, 1, 1, 3, 7, 1, 9}` is realizable by a binary tree. -/
theorem example1_subtreeSizeRealizable_witness :
    [1, 2, 3, 1, 1, 3, 7, 1, 9] ∈ SubtreeSizeRealizable 2 := by
  let t : RootedTree :=
    .node
      [ .node
          [ .node [.node [], .node []],
            .node [.node [.node []]] ],
        .node [] ]
  refine ⟨t, by simp [t, RootedTree.isKary_node], ?_⟩
  have h1 : t.subtreeSizes = [9, 7, 3, 1, 1, 3, 2, 1, 1] := by
    simp [t, RootedTree.subtreeSizes_node, RootedTree.numNodes_node]
  rw [h1, List.perm_iff_count]
  intro x
  cases x with
  | zero => decide
  | succ n =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
    | n + 9 =>
      have h1' : [9, 7, 3, 1, 1, 3, 2, 1, 1].count (n + 10) = 0 :=
        List.count_eq_zero.mpr (by simp)
      have h2' : [1, 2, 3, 1, 1, 3, 7, 1, 9].count (n + 10) = 0 :=
        List.count_eq_zero.mpr (by simp)
      rw [h1', h2']

/-- Non-degenerate YES-instance witness for `NMTS` (Theorem 3.1). -/
theorem nmts_witness :
    ({ xs := [1, 2], ys := [3, 4], targets := [5, 5] } : NMTSInstance) ∈ NMTS := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, [1, 2], [4, 3], .refl _, List.Perm.swap 3 4 [],
    by decide⟩

/-- Non-degenerate YES-instance witness for `NMTSK 3` (Section 3.1.1). -/
theorem nmtsk_witness :
    ({ sets := [[1, 2], [3, 4], [5, 6]], targets := [10, 11] } : NMTSKInstance) ∈ NMTSK 3 := by
  refine ⟨rfl, by decide, by decide, [[1, 2], [4, 3], [5, 6]], rfl, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact .refl _
    | 1 => exact List.Perm.swap 3 4 []
    | 2 => exact .refl _
  · intro j hj
    match j with
    | 0 => decide
    | 1 => decide

/-- Non-degenerate YES-instance witness for `KPwT 2` (Section 3.1.2). -/
theorem kpwt_witness :
    ({ elems := [1, 2, 3, 4], targets := [5, 5] } : KPwTInstance) ∈ KPwT 2 := by
  refine ⟨rfl, by decide, by decide, [[1, 4], [2, 3]], rfl, by decide, ?_, ?_⟩
  · change [1, 4, 2, 3].Perm [1, 2, 3, 4]
    refine List.Perm.cons 1 ?_
    exact (List.Perm.swap 2 4 [3]).trans (List.Perm.cons 2 (List.Perm.swap 3 4 []))
  · intro j hj
    match j with
    | 0 => decide
    | 1 => decide

/-- Non-degenerate YES-instance witness for `FullSyncHeightDepthRealizable 2` (and hence
`SyncHeightDepthRealizable 2`). -/
theorem fullSyncHeightDepth_witness :
    [(2, 0), (1, 1), (0, 2), (0, 2), (0, 1)] ∈ FullSyncHeightDepthRealizable 2 := by
  let t : RootedTree := .node [.node [.node [], .node []], .node []]
  refine ⟨t, by simp [t, RootedTree.isFullKary_node], ?_⟩
  have h1 : t.heightDepths = [(2, 0), (1, 1), (0, 2), (0, 2), (0, 1)] := by
    simp [t, RootedTree.heightDepths_eq_heightDepthsFrom, RootedTree.heightDepthsFrom_node,
      RootedTree.height_node_of_ne_nil, listMax_cons]
  rw [h1]

/-- Non-degenerate YES-instance witness for `SyncSizeItrRealizable` (Corollary 5.4). -/
theorem syncSizeItr_witness :
    [(1, 1), (3, 2), (1, 3), (5, 4), (1, 5)] ∈ SyncSizeItrRealizable := by
  let t : BinaryTree Unit :=
    .node () (.node () (.node () .nil .nil) (.node () .nil .nil)) (.node () .nil .nil)
  exact ⟨t, by decide, .refl _⟩

end Papers.arxiv_1510_00958
