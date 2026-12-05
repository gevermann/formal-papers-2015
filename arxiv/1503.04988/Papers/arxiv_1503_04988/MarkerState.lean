module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Sackman, "Perfect Consistent
   Hashing", arXiv:1503.04988, https://arxiv.org/abs/1503.04988. Original paper copyright (c)
   2015 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_1503_04988.Defs
public import Papers.arxiv_1503_04988.NewAlgorithm

import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Section 4b & Section 5: Removed-Slot Markers, Slot Reuse, and Top-`m` Replication

This module formalizes the removed-code marker mechanism, trailing-marker trimming, slot reuse,
canonical marker-list state machine (`main.tex:886-916`), and Section 5's exact top-`m`
replication uniformity (`main.tex:1121-1134`) from Matthew Sackman, *"Perfect Consistent Hashing"*
(`arXiv:1503.04988`).

## Main definitions

* `Papers.arxiv_1503_04988.filteredHashPermWith`: filtering removed-slot markers (`none`) out
  of the permutation produced on `slots : List (Option α)` (`main.tex:886-916`).
* `Papers.arxiv_1503_04988.trimTrailingNone`: strips trailing `none` free-slot markers
  (`main.tex:912-914`).
* `Papers.arxiv_1503_04988.filteredHashHeadWith`: first active hash code returned by
  `filteredHashPermWith` when at least one active hash code exists.
* `Papers.arxiv_1503_04988.HashRingState`, `insertSlot`, `removeSlot`, `HashRingState.addCode`,
  `HashRingState.removeCode`: canonical marker-list state representation with distinct active
  codes and no trailing free-slot markers (`main.tex:908-916`).

## Main results

* `Papers.arxiv_1503_04988.filteredHashPermWith_uniform_perm`,
  `Papers.arxiv_1503_04988.filteredHashHeadWith_uniform`, and
  `Papers.arxiv_1503_04988.filteredHashPermWith_take_uniform`: exact uniformity over surviving
  permutations, heads, and top-`m` replication prefixes under arbitrary removals.
* `Papers.arxiv_1503_04988.filteredHashPermWith_trimTrailingNone`,
  `Papers.arxiv_1503_04988.filteredHashPermWith_remove_slot`,
  `Papers.arxiv_1503_04988.filteredHashPermWith_reuse_slot`: invariance under trailing-marker
  trimming, minimal remapping on removal, and slot reuse (`main.tex:886-916`).
* `Papers.arxiv_1503_04988.HashRingState.filteredPerm_removeCode`,
  `Papers.arxiv_1503_04988.HashRingState.filteredPerm_addCode`,
  `Papers.arxiv_1503_04988.HashRingState.addCode_preserves_existing`, and
  `Papers.arxiv_1503_04988.HashRingState.removeCode_preserves_surviving`: full consistency
  guarantees for the canonical state machine.
-/

public section

namespace Papers.arxiv_1503_04988

open Cslib.Probability.PMF
open scoped ENNReal Nat

local instance instNonemptyFinFactorialMarker (n : ℕ) : Nonempty (Fin (n !)) :=
  ⟨⟨0, Nat.factorial_pos n⟩⟩

/-! ### Removed-code markers and trailing-marker trimming (`main.tex:886-916`) -/

/-- Filtering removed-code markers (`none`) out of the permutation produced on a slot list
`slots : List (Option α)` (`main.tex:886-916`). -/
@[expose]
def filteredHashPermWith {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (slots : List (Option α)) (key : ℕ) : List α :=
  (consistentHashPermWith strat slots key).filterMap id

/-- Filtering `consistentHashErlang slots key` yields `filteredHashPermWith fromStartStrat slots
key` (`fig:code:new`, `main.tex:963-1002`). -/
theorem filteredHashPermWith_fromStart_eq_erlang {α : Type*} (slots : List (Option α))
    (key : ℕ) :
    filteredHashPermWith fromStartStrat slots key =
      (consistentHashErlang slots key).filterMap id := by
  rw [filteredHashPermWith, consistentHashErlang_eq_permWith]

/-- `filteredHashPermWith` always produces a permutation of the active hash codes
`slots.filterMap id`. -/
theorem filteredHashPermWith_perm {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (slots : List (Option α)) (key : ℕ) :
    (filteredHashPermWith strat slots key).Perm (slots.filterMap id) :=
  (consistentHashPermWith_perm strat slots key).filterMap id

/-- Whenever `slots` contains at least one active hash code, `filteredHashPermWith` is nonempty. -/
theorem filteredHashPermWith_ne_nil {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {slots : List (Option α)}
    (hne : slots.filterMap id ≠ []) (key : ℕ) :
    filteredHashPermWith strat slots key ≠ [] := by
  intro h
  have hlen : (slots.filterMap id).length = 0 :=
    (filteredHashPermWith_perm strat slots key).length_eq.symm.trans (by rw [h]; rfl)
  exact hne (List.length_eq_zero_iff.mp hlen)

/-- `filteredHashPermWith` is periodic modulo `slots.length !`. -/
theorem filteredHashPermWith_mod_factorial {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (slots : List (Option α)) (key : ℕ) :
    filteredHashPermWith strat slots (key % slots.length !) =
      filteredHashPermWith strat slots key := by
  simp only [filteredHashPermWith, consistentHashPermWith_mod_factorial]

/-- Appending a removed-slot marker `none` to `slots` does not change `filteredHashPermWith` for
any key (`main.tex:887-889, 912-914`). -/
theorem filteredHashPermWith_append_none {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (slots : List (Option α)) (key : ℕ) :
    filteredHashPermWith strat (slots ++ [none]) key = filteredHashPermWith strat slots key := by
  simp only [filteredHashPermWith, consistentHashPermWith_append]
  set p := consistentHashPermWith strat slots key
  set pos := (strat slots.length ⟨(key / slots.length !) % (slots.length + 1),
    Nat.mod_lt _ (Nat.succ_pos _)⟩).val
  have hle : pos ≤ p.length := by
    rw [consistentHashPermWith_length]
    exact Nat.lt_succ_iff.mp (Fin.isLt _)
  clear_value p pos
  induction p generalizing pos with
  | nil =>
    have h0 : pos = 0 := by simp only [List.length_nil] at hle; omega
    subst h0
    rfl
  | cons x xs ih =>
    cases pos with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hle
      rw [List.insertIdx_succ_cons]
      cases x with
      | none => exact ih k (by omega)
      | some a => exact congrArg (List.cons a) (ih k (by omega))

/-- Trim all trailing `none` free-slot markers from a slot list (`main.tex:912-914`). -/
@[expose]
def trimTrailingNone {α : Type*} : List (Option α) → List (Option α)
  | [] => []
  | x :: xs =>
    match trimTrailingNone xs with
    | [] => match x with
      | none => []
      | some a => [some a]
    | ys => x :: ys

/-- `trimTrailingNone` preserves the active hash codes `filterMap id`. -/
theorem trimTrailingNone_filterMap {α : Type*} (slots : List (Option α)) :
    (trimTrailingNone slots).filterMap id = slots.filterMap id := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    simp only [trimTrailingNone]
    cases h : trimTrailingNone xs with
    | nil =>
      rw [h] at ih
      cases x with
      | none => exact ih
      | some a => exact congrArg (List.cons a) ih
    | cons y ys =>
      rw [h] at ih
      cases x with
      | none => exact ih
      | some a => exact congrArg (List.cons a) ih

/-- `trimTrailingNone` never ends with `none` (`main.tex:913-914`). -/
theorem trimTrailingNone_getLast_ne_none {α : Type*} (slots : List (Option α)) :
    (trimTrailingNone slots).getLast? ≠ some none := by
  induction slots with
  | nil => simp only [trimTrailingNone, List.getLast?_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  | cons x xs ih =>
    simp only [trimTrailingNone]
    cases h : trimTrailingNone xs with
    | nil =>
      cases x with
      | none => simp only [List.getLast?_nil, ne_eq, reduceCtorEq, not_false_eq_true]
      | some a => simp only [List.getLast?_singleton, ne_eq, Option.some.injEq, reduceCtorEq,
          not_false_eq_true]
    | cons y ys =>
      rw [List.getLast?_cons_cons]
      rw [h] at ih
      exact ih

/-- Every slot list equals its `trimTrailingNone` followed by some number of trailing `none`s. -/
theorem eq_trimTrailingNone_append_replicate {α : Type*} (slots : List (Option α)) :
    ∃ k : ℕ, slots = trimTrailingNone slots ++ List.replicate k none := by
  induction slots with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨k, hk⟩
    simp only [trimTrailingNone]
    cases h : trimTrailingNone xs with
    | nil =>
      rw [h, List.nil_append] at hk
      cases x with
      | none =>
        refine ⟨k + 1, ?_⟩
        rw [List.nil_append, List.replicate_succ, hk]
      | some a =>
        refine ⟨k, ?_⟩
        rw [List.singleton_append, hk]
    | cons y ys =>
      refine ⟨k, ?_⟩
      rw [h] at hk
      rw [List.cons_append, hk]

private theorem filteredHashPermWith_append_replicate_none {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (slots : List (Option α)) (k key : ℕ) :
    filteredHashPermWith strat (slots ++ List.replicate k none) key =
      filteredHashPermWith strat slots key := by
  induction k with
  | zero => simp only [List.replicate_zero, List.append_nil]
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, filteredHashPermWith_append_none, ih]

/-- Trimming trailing free-slot markers (`none`) does not change `filteredHashPermWith` for any
key (`main.tex:887-889, 912-914`). -/
theorem filteredHashPermWith_trimTrailingNone {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (slots : List (Option α)) (key : ℕ) :
    filteredHashPermWith strat (trimTrailingNone slots) key =
      filteredHashPermWith strat slots key := by
  obtain ⟨k, hk⟩ := eq_trimTrailingNone_append_replicate slots
  conv_rhs => rw [hk]
  exact (filteredHashPermWith_append_replicate_none strat (trimTrailingNone slots) k key).symm

/-! ### Exact uniformity over filtered permutations, heads, and top-`m` prefixes -/

private theorem list_eq_map_finRange {α : Type*} (l : List α) :
    l = (List.finRange l.length).map (fun i : Fin l.length ↦ l[i.val]) := by
  refine List.ext_getElem (by simp only [List.length_map, List.length_finRange]) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]

private theorem eq_of_getElem_eq_some_of_nodup {α : Type*} :
    ∀ {slots : List (Option α)}, (slots.filterMap id).Nodup →
    ∀ {x : α} {i j : ℕ} (hi : i < slots.length) (hj : j < slots.length),
      slots[i] = some x → slots[j] = some x → i = j
  | [], _, _, _, _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, 0, _, _, _, _ => rfl
  | o :: os, hnd, x, 0, j + 1, _, hj, h0, hj_eq => by
    simp only [List.getElem_cons_zero] at h0
    subst h0
    simp only [List.getElem_cons_succ] at hj_eq
    have hmem : x ∈ os.filterMap id :=
      List.mem_filterMap.mpr ⟨some x, hj_eq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj), rfl⟩
    exact absurd hmem (List.nodup_cons.mp hnd).1
  | o :: os, hnd, x, i + 1, 0, hi, _, hi_eq, h0 => by
    simp only [List.getElem_cons_zero] at h0
    subst h0
    simp only [List.getElem_cons_succ] at hi_eq
    have hmem : x ∈ os.filterMap id :=
      List.mem_filterMap.mpr ⟨some x, hi_eq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi), rfl⟩
    exact absurd hmem (List.nodup_cons.mp hnd).1
  | o :: os, hnd, x, i + 1, j + 1, hi, hj, hi_eq, hj_eq => by
    have hnd' : (os.filterMap id).Nodup := by
      cases o with
      | none => exact hnd
      | some a => exact (List.nodup_cons.mp hnd).2
    simp only [List.getElem_cons_succ] at hi_eq hj_eq
    exact congrArg Nat.succ (eq_of_getElem_eq_some_of_nodup hnd'
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hi_eq hj_eq)

private theorem exists_slot_perm_of_perm {α : Type*}
    {slots : List (Option α)} (hnd : (slots.filterMap id).Nodup)
    (τ : Equiv.Perm α) (hmem_τ : ∀ a ∈ slots.filterMap id, τ a ∈ slots.filterMap id) :
    ∃ g : Equiv.Perm (Fin slots.length),
      ∀ i : Fin slots.length, slots[(g i).val] = (slots[i.val]).map τ := by
  have hex_idx : ∀ a ∈ slots.filterMap id, ∃ j : Fin slots.length, slots[j.val] = some a := by
    intro a ha
    rcases List.mem_filterMap.mp ha with ⟨o, ho, hoid⟩
    cases o with
    | none => simp only [id_eq, reduceCtorEq] at hoid
    | some b =>
      have hba : b = a := Option.some.inj hoid
      subst hba
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ho
      exact ⟨⟨j, hj⟩, hget⟩
  have hmem_some : ∀ {i : Fin slots.length} {a : α}, slots[i.val] = some a →
      a ∈ slots.filterMap id := by
    intro i a hsi
    exact List.mem_filterMap.mpr ⟨some a, hsi ▸ List.getElem_mem i.isLt, rfl⟩
  let gFun : Fin slots.length → Fin slots.length := fun i ↦
    match h : slots[i.val] with
    | none => i
    | some a => (hex_idx (τ a) (hmem_τ a (hmem_some h))).choose
  have hg_none : ∀ {i : Fin slots.length}, slots[i.val] = none → gFun i = i := by
    intro i hi
    dsimp only [gFun]
    split
    · rfl
    · rename_i a ha
      rw [hi] at ha
      cases ha
  have hg_some : ∀ {i : Fin slots.length} {a : α} (ha : slots[i.val] = some a),
      gFun i = (hex_idx (τ a) (hmem_τ a (hmem_some ha))).choose := by
    intro i a ha
    dsimp only [gFun]
    split
    · rename_i hn
      rw [ha] at hn
      cases hn
    · rename_i b hb
      have hba : b = a := Option.some.inj (hb.symm.trans ha)
      subst hba
      rfl
  have hg_spec : ∀ i : Fin slots.length, slots[(gFun i).val] = (slots[i.val]).map τ := by
    intro i
    rcases Option.eq_none_or_eq_some slots[i.val] with hsi | ⟨a, hsi⟩
    · simp only [hg_none hsi, hsi, Option.map_none]
    · simp only [hg_some hsi, hsi, Option.map_some]
      exact (hex_idx (τ a) (hmem_τ a (hmem_some hsi))).choose_spec
  have hg_inj : Function.Injective gFun := by
    intro i j hij
    have hspec_eq : (slots[i.val]).map τ = (slots[j.val]).map τ := by
      rw [← hg_spec i, ← hg_spec j]
      simp only [hij]
    cases hi : slots[i.val] with
    | none =>
      cases hj : slots[j.val] with
      | none =>
        exact (hg_none hi).symm.trans (hij.trans (hg_none hj))
      | some b =>
        rw [hi, hj] at hspec_eq
        simp only [Option.map_none, Option.map_some, reduceCtorEq] at hspec_eq
    | some a =>
      cases hj : slots[j.val] with
      | none =>
        rw [hi, hj] at hspec_eq
        simp only [Option.map_none, Option.map_some, reduceCtorEq] at hspec_eq
      | some b =>
        rw [hi, hj] at hspec_eq
        simp only [Option.map_some, Option.some.injEq] at hspec_eq
        have hab : a = b := τ.injective hspec_eq
        exact Fin.ext (eq_of_getElem_eq_some_of_nodup hnd i.isLt j.isLt hi (hab ▸ hj))
  exact ⟨Equiv.ofBijective gFun (Finite.injective_iff_bijective.mp hg_inj), hg_spec⟩

private theorem exists_perm_map_eq_of_perm {α : Type*}
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hp : l₁.Perm l₂) :
    ∃ τ : Equiv.Perm α, (∀ x ∉ l₁, τ x = x) ∧ l₁.map τ = l₂ := by
  classical
  have hnd2 : l₂.Nodup := hp.nodup_iff.mp hnd
  induction hp with
  | nil => exact ⟨1, fun _ _ ↦ rfl, rfl⟩
  | @cons x s₁ s₂ hp ih =>
    have hnd1' : s₁.Nodup := (List.nodup_cons.mp hnd).2
    have hx1 : x ∉ s₁ := (List.nodup_cons.mp hnd).1
    obtain ⟨τ, hfix, hmap⟩ := ih hnd1' (hp.nodup_iff.mp hnd1')
    refine ⟨τ, fun y hy ↦ hfix y (fun hm ↦ hy (List.mem_cons_of_mem x hm)), ?_⟩
    rw [List.map_cons, hfix x hx1, hmap]
  | @swap x y s =>
    have hy_not : y ∉ s := fun hm ↦ (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem x hm)
    have hx_not : x ∉ s := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    refine ⟨Equiv.swap x y, fun z hz ↦ ?_, ?_⟩
    · have hzx : z ≠ x := fun h ↦ hz (List.mem_cons_of_mem y (h ▸ List.mem_cons_self))
      have hzy : z ≠ y := fun h ↦ hz (h ▸ List.mem_cons_self)
      exact Equiv.swap_apply_of_ne_of_ne hzx hzy
    · simp only [List.map_cons, Equiv.swap_apply_right, Equiv.swap_apply_left]
      congr 2
      refine List.ext_getElem (by simp only [List.length_map]) fun i hi _ ↦ ?_
      rw [List.getElem_map]
      have hm : s[i]'(by rwa [List.length_map] at hi) ∈ s := List.getElem_mem _
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx_not (h ▸ hm)) (fun h ↦ hy_not (h ▸ hm))
  | @trans s₁ s₂ s₃ hp1 hp2 ih1 ih2 =>
    have hnd_s2 : s₂.Nodup := hp1.nodup_iff.mp hnd
    obtain ⟨τ₁, hfix1, hmap1⟩ := ih1 hnd hnd_s2
    obtain ⟨τ₂, hfix2, hmap2⟩ := ih2 hnd_s2 hnd2
    refine ⟨τ₂ * τ₁, fun z hz ↦ ?_, ?_⟩
    · have hz2 : z ∉ s₂ := fun hm ↦ hz (hp1.symm.subset hm)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfix1 z hz, hfix2 z hz2]
    · rw [← hmap2, ← hmap1, List.map_map]
      rfl

/-- **Exact Filtered-Permutation Uniformity Theorem** (`main.tex:886-916`): for any layer strategy
`strat` and any slot list `slots : List (Option α)` whose active hash codes are distinct
(`(slots.filterMap id).Nodup`), pushing `uniformOfFintype (Fin (slots.length !))` forward along
`filteredHashPermWith strat slots` produces the exact uniform distribution over all permutations
of the surviving active hash codes `slots.filterMap id`. -/
theorem filteredHashPermWith_uniform_perm {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {slots : List (Option α)}
    (hnd : (slots.filterMap id).Nodup) :
    IsUniformHash (permFinset (slots.filterMap id)) (permFinset_nonempty (slots.filterMap id))
      (fun k : Fin (slots.length !) ↦ filteredHashPermWith strat slots k.val) := by
  set n := slots.length
  set fIdx : Fin (n !) → List (Fin n) :=
    fun k ↦ consistentHashPermWith strat (List.finRange n) k.val
  have hfin_nd : (List.finRange n).Nodup := List.nodup_finRange n
  have hfin_inj : Function.Injective fIdx := by
    intro k₁ k₂ heq
    have h := consistentHashPermWith_injective strat hfin_nd
      (a₁ := ⟨k₁.val, by rw [List.length_finRange]; exact k₁.isLt⟩)
      (a₂ := ⟨k₂.val, by rw [List.length_finRange]; exact k₂.isLt⟩) heq
    exact Fin.ext (congrArg (Fin.val (n := (List.finRange n).length !)) h)
  have hfin_img : (Finset.univ.image fIdx) = permFinset (List.finRange n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
      exact mem_permFinset_iff.mpr (consistentHashPermWith_perm strat (List.finRange n) k.val)
    · rw [Finset.card_image_of_injective _ hfin_inj, Finset.card_univ, Fintype.card_fin,
        card_permFinset_of_nodup hfin_nd, List.length_finRange]
  let getSlot : Fin n → Option α := fun i ↦ slots[i.val]
  let eval : List (Fin n) → List α := fun q ↦ (q.map getSlot).filterMap id
  have heval_eq : ∀ k : Fin (n !), filteredHashPermWith strat slots k.val = eval (fIdx k) := by
    intro k
    simp only [filteredHashPermWith, eval, fIdx, consistentHashPermWith_map]
    congr 2
    exact list_eq_map_finRange slots
  have hcard_bij_eval : ∀ p : List α,
      (Finset.univ.filter fun k : Fin (n !) ↦ filteredHashPermWith strat slots k.val = p).card =
        ((permFinset (List.finRange n)).filter fun q ↦ eval q = p).card := by
    intro p
    refine Finset.card_bij (fun k _ ↦ fIdx k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨hfin_img ▸ Finset.mem_image_of_mem fIdx (Finset.mem_univ k), ?_⟩
      rw [← heval_eq k]
      exact hk
    · intro k₁ _ k₂ _ heq
      exact hfin_inj heq
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, hq_eq⟩
      have hq_img : q ∈ Finset.univ.image fIdx := hfin_img.symm ▸ hq_mem
      rcases Finset.mem_image.mp hq_img with ⟨k, _, rfl⟩
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
      rw [heval_eq k]
      exact hq_eq
  have hfiber_const : ∀ p ∈ permFinset (slots.filterMap id),
      ((permFinset (List.finRange n)).filter fun q ↦ eval q = p).card =
        ((permFinset (List.finRange n)).filter fun q ↦ eval q = slots.filterMap id).card := by
    intro p hp
    have hperm : (slots.filterMap id).Perm p := (mem_permFinset_iff.mp hp).symm
    obtain ⟨τ, _, hmap_τ⟩ := exists_perm_map_eq_of_perm hnd hperm
    have hmem_τ : ∀ a ∈ slots.filterMap id, τ a ∈ slots.filterMap id := by
      intro a ha
      have hm : τ a ∈ p := hmap_τ ▸ List.mem_map_of_mem ha
      exact hperm.symm.subset hm
    obtain ⟨g, hg⟩ := exists_slot_perm_of_perm hnd τ hmem_τ
    have hmap_eval : ∀ q : List (Fin n), eval (q.map g) = (eval q).map τ := by
      intro q
      simp only [eval, List.map_map]
      have hcomp : getSlot ∘ g = Option.map τ ∘ getSlot := funext hg
      rw [hcomp, ← List.map_map]
      have hfm : ∀ l : List (Option α),
          (l.map (Option.map τ)).filterMap id = (l.filterMap id).map τ := by
        intro l
        induction l with
        | nil => rfl
        | cons o os ih =>
          cases o with
          | none => exact ih
          | some a => exact congrArg (List.cons (τ a)) ih
      exact hfm _
    symm
    refine Finset.card_bij (fun q _ ↦ q.map g) ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, hq_eq⟩
      refine Finset.mem_filter.mpr ⟨mem_permFinset_iff.mpr ?_, ?_⟩
      · have hpg : ((List.finRange n).map g).Perm (List.finRange n) := by
          refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map g.injective)
            (List.nodup_finRange n)).mpr fun i ↦ ?_
          simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
          exact ⟨g.symm i, g.apply_symm_apply i⟩
        exact ((mem_permFinset_iff.mp hq_mem).map g).trans hpg
      · rw [hmap_eval, hq_eq, hmap_τ]
    · intro q₁ _ q₂ _ hq
      exact List.map_injective_iff.mpr g.injective hq
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, hq_eq⟩
      refine ⟨q.map g.symm, Finset.mem_filter.mpr ⟨mem_permFinset_iff.mpr ?_, ?_⟩, ?_⟩
      · have hpg : ((List.finRange n).map g.symm).Perm (List.finRange n) := by
          refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map g.symm.injective)
            (List.nodup_finRange n)).mpr fun i ↦ ?_
          simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
          exact ⟨g i, g.symm_apply_apply i⟩
        exact ((mem_permFinset_iff.mp hq_mem).map g.symm).trans hpg
      · have h1 := hmap_eval (q.map g.symm)
        rw [List.map_map] at h1
        have hid : (g ∘ g.symm) = id := funext g.apply_symm_apply
        rw [hid, List.map_id, hq_eq] at h1
        exact List.map_injective_iff.mpr τ.injective (h1.symm.trans hmap_τ.symm)
      · rw [List.map_map]
        have hid : (g ∘ g.symm) = id := funext g.apply_symm_apply
        rw [hid, List.map_id]
  rw [isUniformHash_iff_card]
  refine ⟨fun k ↦ mem_permFinset_iff.mpr (filteredHashPermWith_perm strat slots k.val),
    fun p hp ↦ ?_⟩
  rw [hcard_bij_eval p, hfiber_const p hp]
  have hsum :
      ∑ q ∈ permFinset (slots.filterMap id),
        ((permFinset (List.finRange n)).filter fun r ↦ eval r = q).card =
      (permFinset (List.finRange n)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hr, _⟩; exact hr
      · intro hr
        refine ⟨eval r, mem_permFinset_iff.mpr ?_, hr, rfl⟩
        have h1 : (r.map getSlot).Perm slots := by
          rw [list_eq_map_finRange slots]
          exact (mem_permFinset_iff.mp hr).map getSlot
        exact h1.filterMap id
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro r _ h1 h2
      exact hne (h1.symm.trans h2)
  have hconst :
      ∑ q ∈ permFinset (slots.filterMap id),
        ((permFinset (List.finRange n)).filter fun r ↦ eval r = q).card =
      (permFinset (slots.filterMap id)).card *
        ((permFinset (List.finRange n)).filter fun r ↦ eval r = slots.filterMap id).card := by
    rw [Finset.sum_congr rfl hfiber_const, Finset.sum_const, smul_eq_mul]
  rw [Nat.mul_comm, ← hconst, hsum, card_permFinset_of_nodup hfin_nd, List.length_finRange,
    Fintype.card_fin]

/-- First active hash code returned by `filteredHashPermWith` whenever `slots` has at least one
active hash code (`slots.filterMap id ≠ []`). -/
@[expose]
def filteredHashHeadWith {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (slots : List (Option α))
    (hne : slots.filterMap id ≠ []) (key : ℕ) : α :=
  (filteredHashPermWith strat slots key).head (filteredHashPermWith_ne_nil strat hne key)

/-- `filteredHashHeadWith` always returns an active hash code in `slots.filterMap id`. -/
theorem filteredHashHeadWith_mem {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {slots : List (Option α)}
    (hne : slots.filterMap id ≠ []) (key : ℕ) :
    filteredHashHeadWith strat slots hne key ∈ slots.filterMap id :=
  (filteredHashPermWith_perm strat slots key).subset (List.head_mem _)

/-- `head?` of `filteredHashPermWith` equals `some (filteredHashHeadWith ...)` when an active code
exists. -/
theorem filteredHashPermWith_head?_eq_some_head {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {slots : List (Option α)}
    (hne : slots.filterMap id ≠ []) (key : ℕ) :
    (filteredHashPermWith strat slots key).head? =
      some (filteredHashHeadWith strat slots hne key) := by
  rw [List.head?_eq_some_head (filteredHashPermWith_ne_nil strat hne key), filteredHashHeadWith]

/-- **Exact First-Element Uniformity with Removed-Code Markers** (`main.tex:869-916`): for any
layer strategy `strat` and any slot list `slots : List (Option α)` with nonempty distinct active
hash codes, `filteredHashHeadWith strat slots hne` is perfectly uniform over
`(slots.filterMap id).toFinset` (probability `1 / k` for each of the `k` surviving codes). -/
theorem filteredHashHeadWith_uniform {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {slots : List (Option α)}
    (hnd : (slots.filterMap id).Nodup) (hne : slots.filterMap id ≠ []) :
    IsUniformHash (slots.filterMap id).toFinset
      (by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        exact ⟨x, List.mem_toFinset.mpr hx⟩)
      (fun k : Fin (slots.length !) ↦ filteredHashHeadWith strat slots hne k.val) :=
  head_uniform_of_perm_uniform hnd hne
    (fun k : Fin (slots.length !) ↦ filteredHashPermWith strat slots k.val)
    (fun k : Fin (slots.length !) ↦ filteredHashHeadWith strat slots hne k.val)
    (fun k ↦ List.head?_eq_some_head (filteredHashPermWith_ne_nil strat hne k.val))
    (filteredHashPermWith_uniform_perm strat hnd)

/-- **Top-`m` Replication / Quorum Uniformity** (`main.tex:1121-1134`): for any replication count
`m ≤ |slots.filterMap id|`, every nodup `m`-element prefix `q` of active hash codes is returned
as `(filteredHashPermWith strat slots k.val).take m` with exact multiplicity
`slots.length ! / k.descFactorial m`. -/
theorem filteredHashPermWith_take_uniform {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {slots : List (Option α)}
    (hnd : (slots.filterMap id).Nodup) {m : ℕ} {q : List α}
    (hq_nd : q.Nodup) (hq_len : q.length = m) (hq_sub : ∀ x ∈ q, x ∈ slots.filterMap id) :
    (Finset.univ.filter fun k : Fin (slots.length !) ↦
        (filteredHashPermWith strat slots k.val).take m = q).card *
      (slots.filterMap id).length.descFactorial m = slots.length ! := by
  have hu_perm := filteredHashPermWith_uniform_perm strat hnd
  let rest : List α := (slots.filterMap id).filter fun x ↦ decide (x ∉ q)
  have hrest_nd : rest.Nodup := hnd.filter _
  have hperm_qr : (q ++ rest).Perm (slots.filterMap id) := by
    have hnd_qr : (q ++ rest).Nodup := by
      rw [List.nodup_append]
      refine ⟨hq_nd, hrest_nd, fun a ha b hb hab ↦ ?_⟩
      subst hab
      have hnot := of_decide_eq_true (List.mem_filter.mp hb).2
      exact hnot ha
    refine (List.perm_ext_iff_of_nodup hnd_qr hnd).mpr fun x ↦ ?_
    simp only [List.mem_append, rest, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (hx | ⟨hx, _⟩)
      · exact hq_sub x hx
      · exact hx
    · intro hx
      by_cases hxq : x ∈ q
      · exact Or.inl hxq
      · exact Or.inr ⟨hx, hxq⟩
  have hm_le : m ≤ (slots.filterMap id).length := by
    have hlen := hperm_qr.length_eq
    rw [List.length_append, hq_len] at hlen
    omega
  have hrest_len : rest.length = (slots.filterMap id).length - m := by
    have hlen := hperm_qr.length_eq
    rw [List.length_append, hq_len] at hlen
    omega
  let Pq : Finset (List α) :=
    (permFinset (slots.filterMap id)).filter fun p ↦ p.take m = q
  have hPq_card : Pq.card = ((slots.filterMap id).length - m)! := by
    have hbij : Pq.card = (permFinset rest).card := by
      refine Finset.card_bij (fun p _ ↦ p.drop m) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_perm, hp_take⟩
        refine mem_permFinset_iff.mpr ?_
        have h1 : (q ++ p.drop m).Perm (q ++ rest) := by
          conv_lhs => rw [← hp_take]
          rw [List.take_append_drop]
          exact (mem_permFinset_iff.mp hp_perm).trans hperm_qr.symm
        exact (List.perm_append_left_iff q).mp h1
      · intro p₁ hp₁ p₂ hp₂ hdrop
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        rw [← List.take_append_drop m p₁, ← List.take_append_drop m p₂, h1, h2, hdrop]
      · intro r hr
        refine ⟨q ++ r, Finset.mem_filter.mpr ⟨mem_permFinset_iff.mpr ?_, ?_⟩, ?_⟩
        · exact ((List.perm_append_left_iff q).mpr (mem_permFinset_iff.mp hr)).trans hperm_qr
        · rw [List.take_append_of_le_length (by omega), ← hq_len, List.take_length]
        · rw [List.drop_append_of_le_length (by omega), ← hq_len, List.drop_length, List.nil_append]
    rw [hbij, card_permFinset_of_nodup hrest_nd, hrest_len]
  have hkeys_eq :
      (Finset.univ.filter fun k : Fin (slots.length !) ↦
        (filteredHashPermWith strat slots k.val).take m = q) =
      Pq.biUnion fun p ↦ Finset.univ.filter fun k : Fin (slots.length !) ↦
        filteredHashPermWith strat slots k.val = p := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Pq]
    constructor
    · intro hk
      exact ⟨filteredHashPermWith strat slots k.val,
        ⟨mem_permFinset_iff.mpr (filteredHashPermWith_perm strat slots k.val), hk⟩, rfl⟩
    · rintro ⟨p, ⟨_, hp_take⟩, hkp⟩
      rw [hkp]
      exact hp_take
  have hdisj : (Pq : Set (List α)).PairwiseDisjoint fun p ↦
      Finset.univ.filter fun k : Fin (slots.length !) ↦
        filteredHashPermWith strat slots k.val = p := by
    intro p₁ _ p₂ _ hne_p
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    exact hne_p (h1.symm.trans h2)
  have hfiber_size : ∀ p ∈ Pq,
      (Finset.univ.filter fun k : Fin (slots.length !) ↦
        filteredHashPermWith strat slots k.val = p).card * (slots.filterMap id).length ! =
      slots.length ! := by
    intro p hp
    have h1 := isUniformHash_fiber_card hu_perm (Finset.mem_filter.mp hp).1
    simpa only [card_permFinset_of_nodup hnd, Fintype.card_fin] using h1
  have hsum_keys :
      (Finset.univ.filter fun k : Fin (slots.length !) ↦
        (filteredHashPermWith strat slots k.val).take m = q).card *
          (slots.filterMap id).length ! =
      Pq.card * slots.length ! := by
    rw [hkeys_eq, Finset.card_biUnion hdisj, Finset.sum_mul]
    rw [Finset.sum_congr rfl hfiber_size, Finset.sum_const, smul_eq_mul]
  have hdesc_fac : (slots.filterMap id).length.descFactorial m *
      ((slots.filterMap id).length - m)! = (slots.filterMap id).length ! := by
    have haux : ∀ (N k : ℕ), k ≤ N → N.descFactorial k * (N - k)! = N ! := by
      intro N k
      induction k with
      | zero => intro _; simp only [Nat.descFactorial_zero, Nat.sub_zero, one_mul]
      | succ k ih =>
        intro hk
        have hsub : N - k = (N - (k + 1)) + 1 := by omega
        have hfac : (N - k) * (N - (k + 1))! = (N - k)! := by
          conv_rhs => rw [hsub, Nat.factorial_succ, ← hsub]
        calc
          N.descFactorial (k + 1) * (N - (k + 1))!
              = ((N - k) * N.descFactorial k) * (N - (k + 1))! := by rw [Nat.descFactorial_succ]
          _ = N.descFactorial k * ((N - k) * (N - (k + 1))!) := by ring
          _ = N.descFactorial k * (N - k)! := by rw [hfac]
          _ = N ! := ih (by omega)
    exact haux _ _ hm_le
  have hfac_pos : 0 < (slots.filterMap id).length ! := Nat.factorial_pos _
  have hmul :
      (Finset.univ.filter fun k : Fin (slots.length !) ↦
          (filteredHashPermWith strat slots k.val).take m = q).card *
        (slots.filterMap id).length.descFactorial m * (slots.filterMap id).length ! =
      slots.length ! * (slots.filterMap id).length ! := by
    calc
      (Finset.univ.filter fun k : Fin (slots.length !) ↦
            (filteredHashPermWith strat slots k.val).take m = q).card *
          (slots.filterMap id).length.descFactorial m * (slots.filterMap id).length !
          = ((Finset.univ.filter fun k : Fin (slots.length !) ↦
              (filteredHashPermWith strat slots k.val).take m = q).card *
              (slots.filterMap id).length !) * (slots.filterMap id).length.descFactorial m := by
            ring
      _ = Pq.card * slots.length ! * (slots.filterMap id).length.descFactorial m := by
            rw [hsum_keys]
      _ = slots.length ! *
            ((slots.filterMap id).length.descFactorial m * ((slots.filterMap id).length - m)!) := by
            rw [hPq_card]; ring
      _ = slots.length ! * (slots.filterMap id).length ! := by rw [hdesc_fac]
  exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul

/-! ### Slot removal and slot reuse (`main.tex:886-916`) -/

private theorem filterMap_map_drop_eq_filter_ne {α : Type*} [DecidableEq α] (c : α)
    (l : List (Option α)) :
    (l.map fun o ↦ if o = some c then none else o).filterMap id =
      (l.filterMap id).filter fun x ↦ decide (x ≠ c) := by
  induction l with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | none => exact ih
    | some x =>
      by_cases hxc : x = c
      · subst hxc
        rw [List.map_cons]
        simp only [↓reduceIte]
        change (os.map fun o ↦ if o = some x then none else o).filterMap id =
          (x :: os.filterMap id).filter fun y ↦ decide (y ≠ x)
        rw [List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      · have hne : (some x : Option α) ≠ some c := fun h ↦ hxc (Option.some.inj h)
        rw [List.map_cons]
        simp only [hne, ↓reduceIte]
        change x :: (os.map fun o ↦ if o = some c then none else o).filterMap id =
          (x :: os.filterMap id).filter fun y ↦ decide (y ≠ c)
        rw [List.filter_cons]
        simp only [ne_eq, hxc, not_false_eq_true, decide_true, ↓reduceIte, ih]

/-- Replacing `some c` at index `j` by `none` filters `c` out of `filteredHashPermWith`
pointwise for every key (`main.tex:886-899`). -/
theorem filteredHashPermWith_remove_slot {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {slots : List (Option α)}
    (hnd : (slots.filterMap id).Nodup) {j : ℕ} (hj : j < slots.length) {c : α}
    (hslot : slots[j] = some c) (key : ℕ) :
    filteredHashPermWith strat (slots.set j none) key =
      (filteredHashPermWith strat slots key).filter fun x ↦ decide (x ≠ c) := by
  have hset_eq : slots.set j none = slots.map (fun o ↦ if o = some c then none else o) := by
    refine List.ext_getElem (by simp only [List.length_set, List.length_map]) fun i hi _ ↦ ?_
    rw [List.length_set] at hi
    rw [List.getElem_set, List.getElem_map]
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte, hslot]
    · simp only [hij, ↓reduceIte]
      cases hsi : slots[i] with
      | none => simp only [reduceCtorEq, ↓reduceIte]
      | some x =>
        have hxc : x ≠ c := fun hx ↦
          hij (eq_of_getElem_eq_some_of_nodup hnd hi hj (hx ▸ hsi) hslot).symm
        have hne : (some x : Option α) ≠ some c := fun h ↦ hxc (Option.some.inj h)
        simp only [hne, ↓reduceIte]
  rw [hset_eq, filteredHashPermWith, ← consistentHashPermWith_map, filteredHashPermWith]
  exact filterMap_map_drop_eq_filter_ne c _

private theorem set_eq_take_append_cons_drop {α : Type*} (l : List α) {j : ℕ} (hj : j < l.length)
    (a : α) : l.set j a = l.take j ++ a :: l.drop (j + 1) := by
  have hlen : (l.set j a).length = (l.take j ++ a :: l.drop (j + 1)).length := by
    simp only [List.length_set, List.length_append, List.length_take, List.length_cons,
      List.length_drop]
    omega
  refine List.ext_getElem hlen fun i hi _ ↦ ?_
  rw [List.length_set] at hi
  rw [List.getElem_set]
  by_cases hlt : i < j
  · have hne : j ≠ i := by omega
    simp only [hne, ↓reduceIte]
    have hlt_take : i < (l.take j).length := by simp only [List.length_take]; omega
    rw [List.getElem_append_left hlt_take, List.getElem_take]
  · by_cases heq : j = i
    · subst heq
      simp only [↓reduceIte]
      have htake : (l.take j).length = j := List.length_take_of_le (by omega)
      rw [List.getElem_append_right (by omega)]
      simp only [htake, Nat.sub_self, List.getElem_cons_zero]
    · simp only [heq, ↓reduceIte]
      have htake : (l.take j).length = j := List.length_take_of_le (by omega)
      rw [List.getElem_append_right (by omega)]
      simp only [htake, List.getElem_cons, show i - j ≠ 0 by omega, ↓reduceDIte, List.getElem_drop]
      congr 1
      omega

/-- Replacing a free-slot marker `none` at index `j` by a fresh hash code `some δ` preserves the
exact relative order of all previously active hash codes (`main.tex:905-916`): filtering `δ` out
of the new filtered permutation recovers the old filtered permutation pointwise for every key. -/
theorem filteredHashPermWith_reuse_slot {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {slots : List (Option α)}
    (hnd : (slots.filterMap id).Nodup) {j : ℕ} (hj : j < slots.length)
    (hfree : slots[j] = none) {δ : α} (hfresh : δ ∉ slots.filterMap id) (key : ℕ) :
    (filteredHashPermWith strat (slots.set j (some δ)) key).filter (fun x ↦ decide (x ≠ δ)) =
      filteredHashPermWith strat slots key := by
  have hnd' : ((slots.set j (some δ)).filterMap id).Nodup := by
    have hperm : ((slots.set j (some δ)).filterMap id).Perm (δ :: slots.filterMap id) := by
      have h1 : slots = slots.take j ++ none :: slots.drop (j + 1) := by
        have h2 := List.take_append_drop (j + 1) slots
        rw [← List.take_append_getElem hj, hfree, List.append_assoc, List.singleton_append] at h2
        exact h2.symm
      rw [set_eq_take_append_cons_drop slots hj (some δ), List.filterMap_append]
      conv_rhs => rw [h1, List.filterMap_append]
      exact List.perm_middle
    exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hfresh, hnd⟩)
  have hback : (slots.set j (some δ)).set j none = slots := by
    refine List.ext_getElem (by simp only [List.length_set]) fun i hi _ ↦ ?_
    rw [List.length_set, List.length_set] at hi
    rw [List.getElem_set, List.getElem_set]
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte, hfree]
    · simp only [hij, ↓reduceIte]
  have hj' : j < (slots.set j (some δ)).length := by rwa [List.length_set]
  have hget' : (slots.set j (some δ))[j]'hj' = some δ := by
    simp only [List.getElem_set_self]
  have hrem := filteredHashPermWith_remove_slot strat hnd' hj' hget' key
  rw [hback] at hrem
  exact hrem.symm

/-- Reusing a free slot `none` for a fresh hash code `δ` satisfies `PreservesExistingOnAdd` on the
first active hash code (`main.tex:905-916`). -/
theorem filteredHashHeadWith_reuse_slot_preserves_existing {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {slots : List (Option α)}
    (hnd : (slots.filterMap id).Nodup) (hne : slots.filterMap id ≠ [])
    {j : ℕ} (hj : j < slots.length) (hfree : slots[j] = none)
    {δ : α} (hfresh : δ ∉ slots.filterMap id)
    (hne' : (slots.set j (some δ)).filterMap id ≠ []) :
    PreservesExistingOnAdd
      (filteredHashHeadWith strat slots hne)
      (filteredHashHeadWith strat (slots.set j (some δ)) hne') δ := by
  classical
  rw [preservesExistingOnAdd_iff]
  intro key
  have hfilt := filteredHashPermWith_reuse_slot strat hnd hj hfree hfresh key
  set p' := filteredHashPermWith strat (slots.set j (some δ)) key
  have hp'_ne : p' ≠ [] := filteredHashPermWith_ne_nil strat hne' key
  cases hp' : p' with
  | nil => exact absurd hp' hp'_ne
  | cons x xs =>
    by_cases hxδ : x = δ
    · right
      simp only [filteredHashHeadWith, p', hp', List.head_cons, hxδ]
    · left
      simp only [hp', List.filter_cons, decide_eq_true hxδ, ↓reduceIte] at hfilt
      simp only [filteredHashHeadWith, p', hp', ← hfilt, List.head_cons]

/-! ### Canonical marker-list state machine (`main.tex:908-916`) -/

/-- Canonical state representation for the new algorithm (`main.tex:908-916`): a list of active
hash codes interspersed with `none` free-slot markers, maintaining distinct active codes and no
trailing `none` marker. -/
@[ext]
structure HashRingState (α : Type*) where
  /-- Slot array containing active hash codes (`some c`) and removed-code markers (`none`). -/
  slots : List (Option α)
  /-- Active hash codes are pairwise distinct. -/
  active_nodup : (slots.filterMap id).Nodup
  /-- No trailing free-slot marker at the end of the list (`main.tex:913-914`). -/
  no_trailing_none : slots.getLast? ≠ some none

/-- Fill the first `none` slot with `some c` if one exists, otherwise append `some c` at the end
(`main.tex:905-916`). -/
@[expose]
def insertSlot {α : Type*} (c : α) : List (Option α) → List (Option α)
  | [] => [some c]
  | none :: xs => some c :: xs
  | some a :: xs => some a :: insertSlot c xs

private theorem insertSlot_filterMap_perm {α : Type*} (c : α) (slots : List (Option α)) :
    ((insertSlot c slots).filterMap id).Perm (c :: slots.filterMap id) := by
  induction slots with
  | nil => exact List.Perm.refl [c]
  | cons o os ih =>
    cases o with
    | none => exact List.Perm.refl _
    | some a => exact ((List.perm_cons a).mpr ih).trans (List.Perm.swap c a _)

private theorem insertSlot_getLast_ne_none {α : Type*} (c : α) (slots : List (Option α))
    (hlast : slots.getLast? ≠ some none) :
    (insertSlot c slots).getLast? ≠ some none := by
  induction slots with
  | nil =>
    simp only [insertSlot, List.getLast?_singleton, ne_eq, Option.some.injEq, reduceCtorEq,
      not_false_eq_true]
  | cons o os ih =>
    cases o with
    | none =>
      cases os with
      | nil =>
        simp only [List.getLast?_singleton, ne_eq, not_true_eq_false] at hlast
      | cons y ys =>
        simp only [insertSlot, List.getLast?_cons_cons]
        simpa only [List.getLast?_cons_cons] using hlast
    | some a =>
      cases os with
      | nil =>
        simp only [insertSlot, List.getLast?_cons_cons, List.getLast?_singleton, ne_eq,
          Option.some.injEq, reduceCtorEq, not_false_eq_true]
      | cons y ys =>
        have hlast' : (y :: ys).getLast? ≠ some none := by
          simpa only [List.getLast?_cons_cons] using hlast
        have hne : insertSlot c (y :: ys) ≠ [] := by
          cases y <;> simp only [insertSlot, ne_eq, reduceCtorEq, not_false_eq_true]
        cases hres : insertSlot c (y :: ys) with
        | nil => exact absurd hres hne
        | cons z zs =>
          simp only [insertSlot, hres, List.getLast?_cons_cons]
          have h1 := ih hlast'
          rwa [hres] at h1

/-- Add a fresh hash code `c` to a `HashRingState` by reusing the first free slot or appending at
the end (`main.tex:905-916`). -/
def HashRingState.addCode {α : Type*} (st : HashRingState α) (c : α)
    (hfresh : c ∉ st.slots.filterMap id) : HashRingState α where
  slots := insertSlot c st.slots
  active_nodup := (insertSlot_filterMap_perm c st.slots).nodup_iff.mpr
    (List.nodup_cons.mpr ⟨hfresh, st.active_nodup⟩)
  no_trailing_none := insertSlot_getLast_ne_none c st.slots st.no_trailing_none

/-- The slot list of `st.addCode c hfresh` is `insertSlot c st.slots`. -/
theorem HashRingState.addCode_slots {α : Type*} (st : HashRingState α) (c : α)
    (hfresh : c ∉ st.slots.filterMap id) :
    (st.addCode c hfresh).slots = insertSlot c st.slots := by
  rfl

/-- Replace `some c` by `none` throughout a slot list and trim any trailing `none` markers
(`main.tex:908-916`). -/
@[expose]
def removeSlot {α : Type*} [DecidableEq α] (c : α) (slots : List (Option α)) : List (Option α) :=
  trimTrailingNone (slots.map fun o ↦ if o = some c then none else o)

private theorem removeSlot_filterMap {α : Type*} [DecidableEq α] (c : α)
    (slots : List (Option α)) :
    (removeSlot c slots).filterMap id = (slots.filterMap id).filter fun x ↦ decide (x ≠ c) := by
  rw [removeSlot, trimTrailingNone_filterMap]
  exact filterMap_map_drop_eq_filter_ne c slots

/-- Remove hash code `c` from a `HashRingState`, replacing its slot with `none` and trimming
trailing free-slot markers (`main.tex:908-916`). -/
def HashRingState.removeCode {α : Type*} [DecidableEq α] (st : HashRingState α) (c : α) :
    HashRingState α where
  slots := removeSlot c st.slots
  active_nodup := by
    rw [removeSlot_filterMap]
    exact st.active_nodup.filter _
  no_trailing_none := trimTrailingNone_getLast_ne_none _

/-- The slot list of `st.removeCode c` is `removeSlot c st.slots`. -/
theorem HashRingState.removeCode_slots {α : Type*} [DecidableEq α] (st : HashRingState α) (c : α) :
    (st.removeCode c).slots = removeSlot c st.slots := by
  rfl

/-- Removing `c` via `HashRingState.removeCode` filters `c` out of `filteredHashPermWith`
pointwise for every key (`main.tex:886-916`). -/
theorem HashRingState.filteredPerm_removeCode {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (st : HashRingState α) (c : α) (key : ℕ) :
    filteredHashPermWith strat (st.removeCode c).slots key =
      (filteredHashPermWith strat st.slots key).filter fun x ↦ decide (x ≠ c) := by
  simp only [HashRingState.removeCode, removeSlot, filteredHashPermWith_trimTrailingNone]
  rw [filteredHashPermWith, ← consistentHashPermWith_map, filteredHashPermWith]
  exact filterMap_map_drop_eq_filter_ne c _

private theorem insertSlot_eq_set_of_mem_none {α : Type*} (c : α) :
    ∀ (slots : List (Option α)), none ∈ slots →
      ∃ j : ℕ, ∃ hj : j < slots.length,
        slots[j] = none ∧ insertSlot c slots = slots.set j (some c)
  | [], hnone => absurd hnone (List.not_mem_nil)
  | none :: _, _ => ⟨0, Nat.succ_pos _, rfl, rfl⟩
  | some a :: os, hnone => by
    have hnone' : none ∈ os := by
      rcases List.mem_cons.mp hnone with h | h
      · simp only [reduceCtorEq] at h
      · exact h
    obtain ⟨j, hj, hget, hset⟩ := insertSlot_eq_set_of_mem_none c os hnone'
    exact ⟨j + 1, Nat.succ_lt_succ hj, hget,
      by simp only [insertSlot, hset, List.set_cons_succ]⟩

private theorem insertSlot_eq_append_of_not_mem_none {α : Type*} (c : α) :
    ∀ (slots : List (Option α)), none ∉ slots → insertSlot c slots = slots ++ [some c]
  | [], _ => rfl
  | none :: _, hnone => absurd List.mem_cons_self hnone
  | some a :: os, hnone => by
    have hnone' : none ∉ os := fun hm ↦ hnone (List.mem_cons_of_mem (some a) hm)
    simp only [insertSlot, insertSlot_eq_append_of_not_mem_none c os hnone', List.cons_append]

private theorem filter_ne_insertIdx_some {α : Type*} [DecidableEq α] {c : α} :
    ∀ (p : List (Option α)) (pos : ℕ), c ∉ p.filterMap id → pos ≤ p.length →
      ((p.insertIdx pos (some c)).filterMap id).filter (fun x ↦ decide (x ≠ c)) = p.filterMap id
  | [], pos, _, hle => by
    have h0 : pos = 0 := by simp only [List.length_nil] at hle; omega
    subst h0
    change [c].filter (fun x ↦ decide (x ≠ c)) = []
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, List.filter_nil]
  | o :: os, 0, hc_not, _ => by
    simp only [List.insertIdx_zero]
    change (c :: (o :: os).filterMap id).filter (fun x ↦ decide (x ≠ c)) = (o :: os).filterMap id
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (fun h ↦ hc_not (h ▸ hx))
  | o :: os, k + 1, hc_not, hle => by
    simp only [List.length_cons] at hle
    rw [List.insertIdx_succ_cons]
    cases o with
    | none =>
      exact filter_ne_insertIdx_some os k hc_not (by omega)
    | some a =>
      have hac : a ≠ c := fun h ↦ hc_not (h ▸ List.mem_cons_self)
      have hc_os : c ∉ os.filterMap id := fun hm ↦ hc_not (List.mem_cons_of_mem a hm)
      change (a :: (os.insertIdx k (some c)).filterMap id).filter (fun x ↦ decide (x ≠ c)) =
        a :: os.filterMap id
      simp only [List.filter_cons, ne_eq, hac, not_false_eq_true, decide_true, ↓reduceIte]
      exact congrArg (List.cons a) (filter_ne_insertIdx_some os k hc_os (by omega))

/-- Adding a fresh hash code `c` via `HashRingState.addCode` preserves the exact relative order
of all existing hash codes (`main.tex:905-916`): filtering `c` out of the new permutation recovers
the previous permutation pointwise for every key. -/
theorem HashRingState.filteredPerm_addCode {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (st : HashRingState α) (c : α)
    (hfresh : c ∉ st.slots.filterMap id) (key : ℕ) :
    (filteredHashPermWith strat (st.addCode c hfresh).slots key).filter
        (fun x ↦ decide (x ≠ c)) =
      filteredHashPermWith strat st.slots key := by
  by_cases hnone : none ∈ st.slots
  · obtain ⟨j, hj, hfree, hins⟩ := insertSlot_eq_set_of_mem_none c st.slots hnone
    change (filteredHashPermWith strat (insertSlot c st.slots) key).filter _ = _
    rw [hins]
    exact filteredHashPermWith_reuse_slot strat st.active_nodup hj hfree hfresh key
  · have happ := insertSlot_eq_append_of_not_mem_none c st.slots hnone
    change (filteredHashPermWith strat (insertSlot c st.slots) key).filter _ = _
    rw [happ, filteredHashPermWith, consistentHashPermWith_append, filteredHashPermWith]
    have hc_not_p : c ∉ (consistentHashPermWith strat st.slots key).filterMap id := fun hm ↦
      hfresh ((consistentHashPermWith_perm strat st.slots key).filterMap id |>.subset hm)
    have hle : (strat st.slots.length ⟨(key / st.slots.length !) % (st.slots.length + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩).val ≤
        (consistentHashPermWith strat st.slots key).length := by
      rw [consistentHashPermWith_length]
      exact Nat.lt_succ_iff.mp (Fin.isLt _)
    exact filter_ne_insertIdx_some (consistentHashPermWith strat st.slots key) _ hc_not_p hle

/-- Adding a fresh hash code `c` to a nonempty `HashRingState` satisfies `PreservesExistingOnAdd`
on the first active hash code (`main.tex:905-916`). -/
theorem HashRingState.addCode_preserves_existing {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (st : HashRingState α)
    (hne : st.slots.filterMap id ≠ []) (c : α) (hfresh : c ∉ st.slots.filterMap id)
    (hne' : (st.addCode c hfresh).slots.filterMap id ≠ []) :
    PreservesExistingOnAdd
      (filteredHashHeadWith strat st.slots hne)
      (filteredHashHeadWith strat (st.addCode c hfresh).slots hne') c := by
  classical
  rw [preservesExistingOnAdd_iff]
  intro key
  have hfilt := st.filteredPerm_addCode strat c hfresh key
  set p' := filteredHashPermWith strat (st.addCode c hfresh).slots key
  have hp'_ne : p' ≠ [] := filteredHashPermWith_ne_nil strat hne' key
  cases hp' : p' with
  | nil => exact absurd hp' hp'_ne
  | cons x xs =>
    by_cases hxc : x = c
    · right
      simp only [filteredHashHeadWith, p', hp', List.head_cons, hxc]
    · left
      simp only [hp', List.filter_cons, decide_eq_true hxc, ↓reduceIte] at hfilt
      simp only [filteredHashHeadWith, p', hp', ← hfilt, List.head_cons]

/-- Removing a hash code `c` from a `HashRingState` (with at least one surviving code) satisfies
`PreservesSurvivingOnRemove` on the first active hash code (`main.tex:886-916`). -/
theorem HashRingState.removeCode_preserves_surviving {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (st : HashRingState α)
    (hne : st.slots.filterMap id ≠ []) (c : α)
    (hne' : (st.removeCode c).slots.filterMap id ≠ []) :
    PreservesSurvivingOnRemove ((st.removeCode c).slots.filterMap id).toFinset
      (filteredHashHeadWith strat st.slots hne)
      (filteredHashHeadWith strat (st.removeCode c).slots hne') := by
  rw [preservesSurvivingOnRemove_iff]
  intro key hsurv
  have hne_c : filteredHashHeadWith strat st.slots hne key ≠ c := by
    have hm := List.mem_toFinset.mp hsurv
    change filteredHashHeadWith strat st.slots hne key ∈ (removeSlot c st.slots).filterMap id at hm
    rw [removeSlot_filterMap] at hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hfilt := st.filteredPerm_removeCode strat c key
  set p := filteredHashPermWith strat st.slots key
  have hp_ne : p ≠ [] := filteredHashPermWith_ne_nil strat hne key
  cases hp : p with
  | nil => exact absurd hp hp_ne
  | cons x xs =>
    have hxc : x ≠ c := by
      simpa only [filteredHashHeadWith, p, hp, List.head_cons] using hne_c
    simp only [filteredHashHeadWith, p, hp, List.head_cons]
    simp only [hfilt, hp, List.filter_cons, decide_eq_true hxc, ↓reduceIte, List.head_cons]

end Papers.arxiv_1503_04988
