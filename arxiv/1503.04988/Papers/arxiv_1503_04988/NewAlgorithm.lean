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

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Section 4a: The New Factorial-Tree Consistent Hashing Algorithm

This module formalizes Section 4 ("New algorithm", `main.tex:758-885, 963-1003`) of Matthew
Sackman, *"Perfect Consistent Hashing"* (`arXiv:1503.04988`): the factorial-tree permutation
algorithm parameterized by an arbitrary per-layer uniform insertion strategy, its exact
equivalence with the Erlang listing `fig:code:new`, exact verification of `fig:tree-3-table`,
exact uniformity over all `|C|!` permutations and over first elements, minimal remapping and
exact `|C| / (|C| + 1)` retention on addition, and non-commutativity of hash-code addition.

Removed-slot markers, trailing-marker trimming, top-`m` replication uniformity, and the canonical
`HashRingState` state machine are formalized in `Papers.arxiv_1503_04988.MarkerState`.

## Main definitions

* `Papers.arxiv_1503_04988.insertAt`: exact translation of the tail-recursive Erlang `insert_at`
  function (`fig:code:new`, `main.tex:977-983`).
* `Papers.arxiv_1503_04988.consistentHashPermWith`: the factorial permutation-tree algorithm
  parameterized by an arbitrary per-layer deterministic uniform insertion strategy
  `strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))` (`main.tex:854-868`).
* `Papers.arxiv_1503_04988.consistentHashPermFromEnd`: distance-from-end variant matching
  `fig:tree-2-add` and `fig:tree-3-table` (`main.tex:783-852`).
* `Papers.arxiv_1503_04988.consistentHashErlang`: exact Erlang implementation from
  `fig:code:new` (`main.tex:963-989`, distance from start).
* `Papers.arxiv_1503_04988.permFinset`: finite set of all permutations of a list.

## Main results

* `Papers.arxiv_1503_04988.insertAt_eq_insertIdx` and
  `Papers.arxiv_1503_04988.consistentHashErlang_eq_permWith`: exact agreement of the Erlang
  listing (`fig:code:new`) with the general strategy-parameterized algorithm.
* `Papers.arxiv_1503_04988.fig_tree_3_table`: exact verification of all 6 rows of
  `fig:tree-3-table` (`main.tex:840-848`).
* `Papers.arxiv_1503_04988.consistentHashPermWith_uniform_perm` and
  `Papers.arxiv_1503_04988.consistentHashPermWith_head_uniform`: exact permutation uniformity
  and `1 / |C|` first-element uniformity for any layer strategy `strat`.
* `Papers.arxiv_1503_04988.consistentHashPermWith_append_preserves_existing` and
  `Papers.arxiv_1503_04988.consistentHashPermWith_append_conditional_retention`: minimal
  remapping and exact `|C| / (|C| + 1)` retention on addition (`main.tex:854-885`).
* `Papers.arxiv_1503_04988.consistentHashPermWith_noncommutative`: addition is non-commutative
  (`main.tex:899-903`).
-/

public section

namespace Papers.arxiv_1503_04988

open Cslib.Probability.PMF
open scoped ENNReal Nat

local instance instNonemptyFinFactorialNew (n : ℕ) : Nonempty (Fin (n !)) :=
  ⟨⟨0, Nat.factorial_pos n⟩⟩

local instance instNonemptyFinFactorialMul (n : ℕ) : Nonempty (Fin (n ! * (n + 1))) :=
  ⟨⟨0, Nat.mul_pos (Nat.factorial_pos n) (Nat.succ_pos n)⟩⟩

/-! ### Exact Erlang `insert_at` and equivalence with `List.insertIdx` (`main.tex:977-983`) -/

/-- Tail-recursive helper matching Erlang `insert_at(E, N, HeadRev, Tail)` (`fig:code:new`,
`main.tex:980-983`). -/
@[expose]
def insertAtAux {α : Type*} (e : α) : ℕ → List α → List α → List α
  | 0, headRev, tail => headRev.reverseAux (e :: tail)
  | n + 1, headRev, elem :: tail => insertAtAux e n (elem :: headRev) tail
  | _ + 1, headRev, [] => headRev.reverseAux [e]

/-- Exact translation of Erlang `insert_at(List, E, Nth)` (`fig:code:new`, `main.tex:977-978`). -/
@[expose]
def insertAt {α : Type*} (l : List α) (e : α) (nth : ℕ) : List α :=
  insertAtAux e nth [] l

private theorem insertAtAux_eq_reverse_append_insertIdx {α : Type*} (e : α) :
    ∀ (nth : ℕ) (headRev tail : List α), nth ≤ tail.length →
      insertAtAux e nth headRev tail = headRev.reverse ++ tail.insertIdx nth e := by
  intro nth
  induction nth with
  | zero =>
    intro headRev tail _
    simp only [insertAtAux, List.reverseAux_eq, List.insertIdx_zero]
  | succ n ih =>
    intro headRev tail hle
    cases tail with
    | nil =>
      simp only [List.length_nil] at hle
      omega
    | cons elem tl =>
      simp only [List.length_cons] at hle
      simp only [insertAtAux, List.insertIdx_succ_cons]
      rw [ih (elem :: headRev) tl (by omega), List.reverse_cons, List.append_assoc]
      rfl

/-- The Erlang tail-recursive `insertAt` coincides with `List.insertIdx` whenever
`nth ≤ l.length` (`main.tex:977-983`). -/
theorem insertAt_eq_insertIdx {α : Type*} (l : List α) (e : α) {nth : ℕ} (h : nth ≤ l.length) :
    insertAt l e nth = l.insertIdx nth e := by
  simpa only [insertAt, List.reverse_nil, List.nil_append] using
    insertAtAux_eq_reverse_append_insertIdx e nth [] l h

/-! ### General strategy-parameterized permutation algorithm (`main.tex:767-868, 963-1003`) -/

/-- Layer-by-layer insertion loop (`main.tex:854-868`) parameterized by a per-layer permutation
`strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))` determining the insertion index at layer `base`
(0-indexed, dividing `key` by `base + 1`). -/
@[expose]
def consistentHashPermWithAux {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1)))
    (perm : List α) (key : ℕ) : List α → ℕ → List α
  | [], _ => perm
  | hc :: hcs, base =>
    let pos := (strat base ⟨key % (base + 1), Nat.mod_lt key (Nat.succ_pos base)⟩).val
    consistentHashPermWithAux strat (perm.insertIdx pos hc) (key / (base + 1)) hcs (base + 1)

/-- The new permutation-returning consistent hashing algorithm parameterized by an arbitrary
deterministic uniform insertion strategy per layer (`main.tex:854-868`). -/
@[expose]
def consistentHashPermWith {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (hcs : List α) (key : ℕ) : List α :=
  consistentHashPermWithAux strat [] key hcs 0

/-- The distance-from-end insertion strategy used in `fig:tree-2-add` and `fig:tree-3-table`
(`main.tex:783-863`). -/
@[expose]
def fromEndStrat (k : ℕ) : Equiv.Perm (Fin (k + 1)) :=
  Fin.revPerm

/-- The distance-from-start insertion strategy used in the Erlang listing `fig:code:new`
(`main.tex:963-1002`). -/
@[expose]
def fromStartStrat (k : ℕ) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.refl (Fin (k + 1))

/-- The tree algorithm inserting at distance from the *end* (`fig:tree-2-add`,
`fig:tree-3-table`, `main.tex:783-863`). -/
@[expose]
def consistentHashPermFromEnd {α : Type*} (hcs : List α) (key : ℕ) : List α :=
  consistentHashPermWith fromEndStrat hcs key

/-- Exact translation of the Erlang 4-argument helper in `fig:code:new` (`main.tex:969-975`). -/
@[expose]
def consistentHashErlangAux {α : Type*} (perm : List α) (key : ℕ) : List α → ℕ → List α
  | [], _ => perm
  | hc :: hcs, currentBase =>
    let pos := key % currentBase
    let perm1 := insertAt perm hc pos
    consistentHashErlangAux perm1 (key / currentBase) hcs (currentBase + 1)

/-- Exact translation of the Erlang entry point `consistent_hash(HashCodes, Key)` in
`fig:code:new` (`main.tex:966-967`). -/
@[expose]
def consistentHashErlang {α : Type*} (hcs : List α) (key : ℕ) : List α :=
  consistentHashErlangAux [] key hcs 1

private theorem consistentHashErlangAux_eq_permWithAux {α : Type*} :
    ∀ (hcs perm : List α) (key base : ℕ), perm.length = base →
      consistentHashErlangAux perm key hcs (base + 1) =
        consistentHashPermWithAux fromStartStrat perm key hcs base := by
  intro hcs
  induction hcs with
  | nil => intro perm key base _; rfl
  | cons hc hcs ih =>
    intro perm key base hlen
    simp only [consistentHashErlangAux, consistentHashPermWithAux, fromStartStrat,
      Equiv.refl_apply]
    have hlt : key % (base + 1) ≤ perm.length := by
      have hm := Nat.mod_lt key (by omega : 0 < base + 1)
      omega
    rw [insertAt_eq_insertIdx perm hc hlt]
    apply ih
    rw [List.length_insertIdx_of_le_length hlt, hlen]

/-- The Erlang implementation `fig:code:new` (`main.tex:963-989`) computes the exact same
permutation as `consistentHashPermWith fromStartStrat`. -/
theorem consistentHashErlang_eq_permWith {α : Type*} (hcs : List α) (key : ℕ) :
    consistentHashErlang hcs key = consistentHashPermWith fromStartStrat hcs key :=
  consistentHashErlangAux_eq_permWithAux hcs [] key 0 rfl

/-- First-step reduction of `consistentHashErlang` on a nonempty list `hc :: hcs`: the first hash
code is placed in the singleton `[hc]` and iteration proceeds at base `2` (`main.tex:966-975`). -/
theorem consistentHashErlang_cons {α : Type*} (hc : α) (hcs : List α) (key : ℕ) :
    consistentHashErlang (hc :: hcs) key = consistentHashErlangAux [hc] key hcs 2 := by
  simp only [consistentHashErlang, consistentHashErlangAux, Nat.mod_one, Nat.div_one,
    insertAt, insertAtAux, List.reverseAux_nil]

/-- Exact verification of all 6 rows of `fig:tree-3-table` (`main.tex:840-848`) and the
2-to-3-code transition (`main.tex:869-884`). -/
theorem fig_tree_3_table {α : Type*} (a b c : α) :
    consistentHashPermFromEnd [a, b, c] 0 = [a, b, c] ∧
    consistentHashPermFromEnd [a, b, c] 1 = [b, a, c] ∧
    consistentHashPermFromEnd [a, b, c] 2 = [a, c, b] ∧
    consistentHashPermFromEnd [a, b, c] 3 = [b, c, a] ∧
    consistentHashPermFromEnd [a, b, c] 4 = [c, a, b] ∧
    consistentHashPermFromEnd [a, b, c] 5 = [c, b, a] ∧
    consistentHashPermFromEnd [a, b] 0 = [a, b] ∧
    consistentHashPermFromEnd [a, b] 1 = [b, a] := by
  simp only [consistentHashPermFromEnd, consistentHashPermWith, consistentHashPermWithAux,
    fromEndStrat, Fin.revPerm_apply, Fin.rev, List.insertIdx]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Structural properties of `consistentHashPermWith` -/

private theorem consistentHashPermWithAux_append {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) :
    ∀ (hcs₁ hcs₂ perm : List α) (key base : ℕ),
      consistentHashPermWithAux strat perm key (hcs₁ ++ hcs₂) base =
        consistentHashPermWithAux strat
          (consistentHashPermWithAux strat perm key hcs₁ base)
          (key / (∏ i ∈ Finset.range hcs₁.length, (base + i + 1)))
          hcs₂ (base + hcs₁.length) := by
  intro hcs₁
  induction hcs₁ with
  | nil =>
    intro hcs₂ perm key base
    simp only [List.nil_append, List.length_nil, Finset.range_zero, Finset.prod_empty,
      Nat.div_one, Nat.add_zero, consistentHashPermWithAux]
  | cons hc hcs₁ ih =>
    intro hcs₂ perm key base
    simp only [List.cons_append, consistentHashPermWithAux, List.length_cons]
    rw [ih hcs₂ _ (key / (base + 1)) (base + 1)]
    have hprod : ∏ i ∈ Finset.range (hcs₁.length + 1), (base + i + 1) =
        (base + 1) * ∏ i ∈ Finset.range hcs₁.length, (base + 1 + i + 1) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.add_zero, Nat.mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      omega
    have hdiv : key / (base + 1) / (∏ i ∈ Finset.range hcs₁.length, (base + 1 + i + 1)) =
        key / (∏ i ∈ Finset.range (hcs₁.length + 1), (base + i + 1)) := by
      rw [hprod, Nat.div_div_eq_div_mul]
    have hbase : base + 1 + hcs₁.length = base + (hcs₁.length + 1) := by omega
    rw [hdiv, hbase]

private theorem prod_range_succ_eq_factorial (n : ℕ) :
    ∏ i ∈ Finset.range n, (0 + i + 1) = n ! := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, Nat.factorial_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.zero_add, Nat.factorial_succ, Nat.mul_comm]

/-- Appending a new hash code `c` to `hcs` inserts `c` into the existing permutation
`consistentHashPermWith strat hcs key` at layer `hcs.length`, leaving the relative order of all
existing hash codes untouched (`main.tex:854-868`). -/
theorem consistentHashPermWith_append {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (hcs : List α) (c : α) (key : ℕ) :
    consistentHashPermWith strat (hcs ++ [c]) key =
      (consistentHashPermWith strat hcs key).insertIdx
        (strat hcs.length ⟨(key / hcs.length !) % (hcs.length + 1),
          Nat.mod_lt _ (Nat.succ_pos _)⟩).val c := by
  simp only [consistentHashPermWith]
  rw [consistentHashPermWithAux_append strat hcs [c] [] key 0, prod_range_succ_eq_factorial,
    Nat.zero_add]
  rfl

/-- Appending `c` to `hcs` under `consistentHashPermFromEnd` inserts `c` at distance
`(key / |hcs|!) mod (|hcs| + 1)` from the end (`fig:tree-2-add`, `main.tex:783-863`). -/
theorem consistentHashPermFromEnd_append {α : Type*} (hcs : List α) (c : α) (key : ℕ) :
    consistentHashPermFromEnd (hcs ++ [c]) key =
      (consistentHashPermFromEnd hcs key).insertIdx
        (hcs.length - (key / hcs.length !) % (hcs.length + 1)) c := by
  simp only [consistentHashPermFromEnd, consistentHashPermWith_append, fromEndStrat,
    Fin.revPerm_apply, Fin.rev]
  congr 1
  omega

/-- Appending `c` to `hcs` under `consistentHashErlang` inserts `c` at index
`(key / |hcs|!) mod (|hcs| + 1)` from the start (`fig:code:new`, `main.tex:963-1002`). -/
theorem consistentHashErlang_append {α : Type*} (hcs : List α) (c : α) (key : ℕ) :
    consistentHashErlang (hcs ++ [c]) key =
      (consistentHashErlang hcs key).insertIdx ((key / hcs.length !) % (hcs.length + 1)) c := by
  simp only [consistentHashErlang_eq_permWith, consistentHashPermWith_append, fromStartStrat,
    Equiv.refl_apply]

/-- Every output of `consistentHashPermWith` is a permutation of `hcs`. -/
theorem consistentHashPermWith_perm {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (hcs : List α) (key : ℕ) :
    (consistentHashPermWith strat hcs key).Perm hcs := by
  induction hcs using List.reverseRecOn with
  | nil => exact List.Perm.refl []
  | append_singleton hcs c ih =>
    rw [consistentHashPermWith_append]
    have hpos_le : (strat hcs.length ⟨(key / hcs.length !) % (hcs.length + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩).val ≤ (consistentHashPermWith strat hcs key).length := by
      rw [ih.length_eq]
      exact Nat.lt_succ_iff.mp (Fin.isLt _)
    exact (List.perm_insertIdx c _ hpos_le).trans
      ((List.Perm.cons c ih).trans (List.perm_append_singleton c hcs).symm)

/-- The output of `consistentHashPermWith` has the same length as `hcs`. -/
theorem consistentHashPermWith_length {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (hcs : List α) (key : ℕ) :
    (consistentHashPermWith strat hcs key).length = hcs.length :=
  (consistentHashPermWith_perm strat hcs key).length_eq

/-- Whenever `hcs` is nonempty, `consistentHashPermWith strat hcs key` is nonempty. -/
theorem consistentHashPermWith_ne_nil {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {hcs : List α} (hne : hcs ≠ []) (key : ℕ) :
    consistentHashPermWith strat hcs key ≠ [] := by
  intro h
  have hlen : hcs.length = 0 :=
    (consistentHashPermWith_length strat hcs key).symm.trans (by rw [h]; rfl)
  exact hne (List.length_eq_zero_iff.mp hlen)

/-- Functoriality: `consistentHashPermWith` commutes with `List.map`. -/
theorem consistentHashPermWith_map {α β : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (f : α → β) (hcs : List α) (key : ℕ) :
    (consistentHashPermWith strat hcs key).map f =
      consistentHashPermWith strat (hcs.map f) key := by
  induction hcs using List.reverseRecOn with
  | nil => rfl
  | append_singleton hcs c ih =>
    rw [List.map_append, List.map_singleton, consistentHashPermWith_append,
      consistentHashPermWith_append, List.map_insertIdx, ih, List.length_map]

/-- Periodicity modulo `|hcs|!`: `consistentHashPermWith` depends only on `key mod |hcs|!`
(`main.tex:824-852, 939-945`). -/
theorem consistentHashPermWith_mod_factorial {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (hcs : List α) (key : ℕ) :
    consistentHashPermWith strat hcs (key % hcs.length !) =
      consistentHashPermWith strat hcs key := by
  induction hcs using List.reverseRecOn generalizing key with
  | nil => rfl
  | append_singleton hcs c ih =>
    have hlen : (hcs ++ [c]).length = hcs.length + 1 := by
      simp only [List.length_append, List.length_singleton]
    have hfac : (hcs ++ [c]).length ! = (hcs.length + 1) * hcs.length ! := by
      rw [hlen, Nat.factorial_succ]
    rw [consistentHashPermWith_append, consistentHashPermWith_append]
    have hmod_low : (key % (hcs ++ [c]).length !) % hcs.length ! = key % hcs.length ! := by
      rw [hfac, Nat.mul_comm]
      exact Nat.mod_mul_right_mod key hcs.length ! (hcs.length + 1)
    have hfirst : consistentHashPermWith strat hcs (key % (hcs ++ [c]).length !) =
        consistentHashPermWith strat hcs key := by
      rw [← ih (key % (hcs ++ [c]).length !), hmod_low, ih key]
    have hdiv_mod : (key % (hcs ++ [c]).length ! / hcs.length !) % (hcs.length + 1) =
        (key / hcs.length !) % (hcs.length + 1) := by
      rw [hfac]
      have h1 : key % ((hcs.length + 1) * hcs.length !) / hcs.length ! =
          (key / hcs.length !) % (hcs.length + 1) := by
        rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
      rw [h1, Nat.mod_mod]
    have hfin : (⟨(key % (hcs ++ [c]).length ! / hcs.length !) % (hcs.length + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (hcs.length + 1)) =
        ⟨(key / hcs.length !) % (hcs.length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
      Fin.ext hdiv_mod
    rw [hfirst, hfin]

/-! ### Exact bijection and uniformity over permutations (`main.tex:767-885`) -/

/-- The finite set of all permutations of a list `hcs`. -/
def permFinset {α : Type*} [DecidableEq α] (hcs : List α) : Finset (List α) :=
  hcs.permutations.toFinset

/-- Membership in `permFinset hcs` is equivalent to `List.Perm · hcs`. -/
theorem mem_permFinset_iff {α : Type*} [DecidableEq α] {hcs p : List α} :
    p ∈ permFinset hcs ↔ p.Perm hcs := by
  simp only [permFinset, List.mem_toFinset, List.mem_permutations]

/-- `permFinset hcs` is always nonempty (containing `hcs`). -/
theorem permFinset_nonempty {α : Type*} [DecidableEq α] (hcs : List α) :
    (permFinset hcs).Nonempty :=
  ⟨hcs, mem_permFinset_iff.mpr (List.Perm.refl hcs)⟩

/-- When `hcs` has no duplicates, `permFinset hcs` has cardinality `hcs.length !`. -/
theorem card_permFinset_of_nodup {α : Type*} [DecidableEq α] {hcs : List α} (hnd : hcs.Nodup) :
    (permFinset hcs).card = hcs.length ! := by
  rw [permFinset, List.toFinset_card_of_nodup (List.nodup_permutations hcs hnd),
    List.length_permutations]

private theorem insertIdx_eq_insertIdx_of_notMem {α : Type*} {p₁ p₂ : List α} {c : α}
    {i₁ i₂ : ℕ} (hc₁ : c ∉ p₁) (hc₂ : c ∉ p₂)
    (hi₁ : i₁ ≤ p₁.length) (hi₂ : i₂ ≤ p₂.length)
    (heq : p₁.insertIdx i₁ c = p₂.insertIdx i₂ c) :
    i₁ = i₂ ∧ p₁ = p₂ := by
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlen1 : i₁ < (p₁.insertIdx i₁ c).length := by
        rw [List.length_insertIdx_of_le_length hi₁]; omega
      have hlen2 : i₁ < (p₂.insertIdx i₂ c).length := heq ▸ hlen1
      have h1 : (p₁.insertIdx i₁ c)[i₁]'hlen1 = c := by
        simp only [List.getElem_insertIdx_self]
      have h2 : (p₂.insertIdx i₂ c)[i₁]'hlen2 = p₂[i₁]'(by omega) := by
        simp only [List.getElem_insertIdx_of_lt hlt]
      have helem : (p₁.insertIdx i₁ c)[i₁]'hlen1 = (p₂.insertIdx i₂ c)[i₁]'hlen2 := by
        congr 1
      rw [h1, h2] at helem
      exact hc₂ (helem ▸ List.getElem_mem _)
    · have hlen2 : i₂ < (p₂.insertIdx i₂ c).length := by
        rw [List.length_insertIdx_of_le_length hi₂]; omega
      have hlen1 : i₂ < (p₁.insertIdx i₁ c).length := heq.symm ▸ hlen2
      have h2 : (p₂.insertIdx i₂ c)[i₂]'hlen2 = c := by
        simp only [List.getElem_insertIdx_self]
      have h1 : (p₁.insertIdx i₁ c)[i₂]'hlen1 = p₁[i₂]'(by omega) := by
        simp only [List.getElem_insertIdx_of_lt hgt]
      have helem : (p₁.insertIdx i₁ c)[i₂]'hlen1 = (p₂.insertIdx i₂ c)[i₂]'hlen2 := by
        congr 1
      rw [h1, h2] at helem
      exact hc₁ (helem ▸ List.getElem_mem _)
  subst hi_eq
  exact ⟨rfl, List.insertIdx_injective i₁ c heq⟩

/-- Injectivity of `consistentHashPermWith strat hcs` on `Fin (hcs.length !)` whenever `hcs.Nodup`
(`main.tex:767-868`). -/
theorem consistentHashPermWith_injective {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {hcs : List α} (hnd : hcs.Nodup) :
    Function.Injective (fun k : Fin (hcs.length !) ↦ consistentHashPermWith strat hcs k.val) := by
  induction hcs using List.reverseRecOn with
  | nil =>
    intro k₁ k₂ _
    exact Fin.ext (by
      have h1 := k₁.isLt; have h2 := k₂.isLt
      simp only [List.length_nil, Nat.factorial_zero] at h1 h2
      omega)
  | append_singleton hcs c ih =>
    intro k₁ k₂ heq
    dsimp only at heq
    have hnd_hcs : hcs.Nodup := (List.nodup_append.mp hnd).1
    have hc_not : c ∉ hcs := fun hm ↦ (List.nodup_append.mp hnd).2.2 c hm c List.mem_cons_self rfl
    rw [consistentHashPermWith_append, consistentHashPermWith_append] at heq
    have hc1 : c ∉ consistentHashPermWith strat hcs k₁.val := fun hm ↦
      hc_not ((consistentHashPermWith_perm strat hcs k₁.val).subset hm)
    have hc2 : c ∉ consistentHashPermWith strat hcs k₂.val := fun hm ↦
      hc_not ((consistentHashPermWith_perm strat hcs k₂.val).subset hm)
    have hl1 : (strat hcs.length ⟨(k₁.val / hcs.length !) % (hcs.length + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩).val ≤ (consistentHashPermWith strat hcs k₁.val).length := by
      rw [consistentHashPermWith_length]
      exact Nat.lt_succ_iff.mp (Fin.isLt _)
    have hl2 : (strat hcs.length ⟨(k₂.val / hcs.length !) % (hcs.length + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩).val ≤ (consistentHashPermWith strat hcs k₂.val).length := by
      rw [consistentHashPermWith_length]
      exact Nat.lt_succ_iff.mp (Fin.isLt _)
    obtain ⟨hpos_eq, hp_eq⟩ := insertIdx_eq_insertIdx_of_notMem hc1 hc2 hl1 hl2 heq
    have hmod_eq : k₁.val % hcs.length ! = k₂.val % hcs.length ! := by
      have hp_mod : consistentHashPermWith strat hcs (k₁.val % hcs.length !) =
          consistentHashPermWith strat hcs (k₂.val % hcs.length !) := by
        rw [consistentHashPermWith_mod_factorial, consistentHashPermWith_mod_factorial, hp_eq]
      have hfin := ih hnd_hcs
        (a₁ := ⟨k₁.val % hcs.length !, Nat.mod_lt _ (Nat.factorial_pos _)⟩)
        (a₂ := ⟨k₂.val % hcs.length !, Nat.mod_lt _ (Nat.factorial_pos _)⟩) hp_mod
      exact congrArg Fin.val hfin
    have hdiv_mod_eq : (k₁.val / hcs.length !) % (hcs.length + 1) =
        (k₂.val / hcs.length !) % (hcs.length + 1) := by
      have hfin := (strat hcs.length).injective (Fin.ext hpos_eq)
      exact congrArg Fin.val hfin
    have hlen_app : (hcs ++ [c]).length = hcs.length + 1 := by
      simp only [List.length_append, List.length_singleton]
    have hfac_app : (hcs ++ [c]).length ! = hcs.length ! * (hcs.length + 1) := by
      rw [hlen_app, Nat.factorial_succ, Nat.mul_comm]
    have hd1_lt : k₁.val / hcs.length ! < hcs.length + 1 :=
      Nat.div_lt_of_lt_mul (by rw [← hfac_app]; exact k₁.isLt)
    have hd2_lt : k₂.val / hcs.length ! < hcs.length + 1 :=
      Nat.div_lt_of_lt_mul (by rw [← hfac_app]; exact k₂.isLt)
    rw [Nat.mod_eq_of_lt hd1_lt, Nat.mod_eq_of_lt hd2_lt] at hdiv_mod_eq
    apply Fin.ext
    rw [← Nat.div_add_mod k₁.val hcs.length !, ← Nat.div_add_mod k₂.val hcs.length !,
      hdiv_mod_eq, hmod_eq]

/-- **Exact Permutation Uniformity Theorem** (`main.tex:767-885`): for any layer insertion strategy
`strat` and any nodup list of hash codes `hcs`, pushing the uniform distribution on
`Fin (|hcs|!)` forward along `consistentHashPermWith strat hcs` yields the exact uniform
distribution over all `|hcs|!` permutations of `hcs`. -/
theorem consistentHashPermWith_uniform_perm {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {hcs : List α} (hnd : hcs.Nodup) :
    IsUniformHash (permFinset hcs) (permFinset_nonempty hcs)
      (fun k : Fin (hcs.length !) ↦ consistentHashPermWith strat hcs k.val) := by
  rw [isUniformHash_iff_card]
  refine ⟨fun k ↦ mem_permFinset_iff.mpr (consistentHashPermWith_perm strat hcs k.val),
    fun p hp ↦ ?_⟩
  rw [card_permFinset_of_nodup hnd, Fintype.card_fin]
  have hinj := consistentHashPermWith_injective strat hnd
  have hmem_img : (Finset.univ.image fun k : Fin (hcs.length !) ↦
      consistentHashPermWith strat hcs k.val) = permFinset hcs := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
      exact mem_permFinset_iff.mpr (consistentHashPermWith_perm strat hcs k.val)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        card_permFinset_of_nodup hnd]
  have hp_img : p ∈ Finset.univ.image fun k : Fin (hcs.length !) ↦
      consistentHashPermWith strat hcs k.val := hmem_img ▸ hp
  rcases Finset.mem_image.mp hp_img with ⟨k₀, _, hk₀⟩
  have hfilt : (Finset.univ.filter fun k : Fin (hcs.length !) ↦
      consistentHashPermWith strat hcs k.val = p) = {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk ↦ hinj (hk.trans hk₀.symm), fun hk ↦ hk ▸ hk₀⟩
  rw [hfilt, Finset.card_singleton, one_mul]

/-- Any hash function whose output is uniform over all permutations of a nonempty nodup list `l`
has a perfectly uniform first element over `l.toFinset`. -/
theorem head_uniform_of_perm_uniform {K α : Type*} [Fintype K] [Nonempty K] [DecidableEq α]
    {l : List α} (hnd : l.Nodup) (hne : l ≠ [])
    (f : K → List α) (fhead : K → α) (hhead : ∀ k, (f k).head? = some (fhead k))
    (hu : IsUniformHash (permFinset l) (permFinset_nonempty l) f) :
    IsUniformHash l.toFinset
      (by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        exact ⟨x, List.mem_toFinset.mpr hx⟩)
      fhead := by
  classical
  rw [isUniformHash_iff_card]
  refine ⟨fun k ↦ ?_, fun σ hσ ↦ ?_⟩
  · have hperm : (f k).Perm l := mem_permFinset_iff.mp (isUniformHash_mem hu k)
    have hmem : fhead k ∈ f k := by
      have hh := hhead k
      cases hfk : f k with
      | nil => simp only [hfk, List.head?_nil, reduceCtorEq] at hh
      | cons x xs =>
        simp only [hfk, List.head?_cons, Option.some.injEq] at hh
        exact hh ▸ List.mem_cons_self
    exact List.mem_toFinset.mpr (hperm.subset hmem)
  · rw [List.toFinset_card_of_nodup hnd]
    have hσL : σ ∈ l := List.mem_toFinset.mp hσ
    let Pσ : Finset (List α) := (permFinset l).filter fun p ↦ p.head? = some σ
    have hkeys_eq :
        (Finset.univ.filter fun k : K ↦ fhead k = σ) =
        Pσ.biUnion fun p ↦ Finset.univ.filter fun k : K ↦ f k = p := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Pσ]
      constructor
      · intro hk
        exact ⟨f k, ⟨isUniformHash_mem hu k, hk ▸ hhead k⟩, rfl⟩
      · rintro ⟨p, ⟨_, hp_head⟩, hkp⟩
        have h1 : some (fhead k) = some σ := (hhead k).symm.trans (hkp ▸ hp_head)
        exact Option.some.inj h1
    have hdisj : (Pσ : Set (List α)).PairwiseDisjoint fun p ↦
        Finset.univ.filter fun k : K ↦ f k = p := by
      intro p₁ _ p₂ _ hne_p
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro k _ h1 h2
      exact hne_p (h1.symm.trans h2)
    have hfiber_size : ∀ p ∈ Pσ,
        (Finset.univ.filter fun k : K ↦ f k = p).card * l.length ! = Fintype.card K := by
      intro p hp
      have h1 := isUniformHash_fiber_card hu (Finset.mem_filter.mp hp).1
      simpa only [card_permFinset_of_nodup hnd] using h1
    have hPσ_card : Pσ.card * l.length = l.length ! := by
      have hbij : Pσ.card = (permFinset (l.erase σ)).card := by
        refine Finset.card_bij (fun p _ ↦ p.tail) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_perm, hp_head⟩
          cases p with
          | nil => simp only [List.head?_nil, reduceCtorEq] at hp_head
          | cons x xs =>
            simp only [List.head?_cons, Option.some.injEq] at hp_head
            subst hp_head
            refine mem_permFinset_iff.mpr ?_
            have h1 : (x :: xs).Perm (x :: l.erase x) :=
              (mem_permFinset_iff.mp hp_perm).trans (List.perm_cons_erase hσL)
            exact (List.perm_cons x).mp h1
        · intro p₁ hp₁ p₂ hp₂ htail
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          cases p₁ with
          | nil => simp only [List.head?_nil, reduceCtorEq] at h1
          | cons x₁ xs₁ =>
            cases p₂ with
            | nil => simp only [List.head?_nil, reduceCtorEq] at h2
            | cons x₂ xs₂ =>
              simp only [List.head?_cons, Option.some.injEq] at h1 h2
              simp only [List.tail_cons] at htail
              rw [h1, h2, htail]
        · intro q hq
          refine ⟨σ :: q, Finset.mem_filter.mpr ⟨mem_permFinset_iff.mpr ?_, rfl⟩, rfl⟩
          exact ((List.perm_cons σ).mpr (mem_permFinset_iff.mp hq)).trans
            (List.perm_cons_erase hσL).symm
      have herase_nd : (l.erase σ).Nodup := hnd.erase σ
      have herase_len : (l.erase σ).length = l.length - 1 := List.length_erase_of_mem hσL
      have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
      rw [hbij, card_permFinset_of_nodup herase_nd, herase_len, Nat.mul_comm]
      have h1 : l.length - 1 + 1 = l.length := by omega
      conv_rhs => rw [← h1, Nat.factorial_succ, h1]
    have hsum_keys :
        (Finset.univ.filter fun k : K ↦ fhead k = σ).card * l.length ! =
        Pσ.card * Fintype.card K := by
      rw [hkeys_eq, Finset.card_biUnion hdisj, Finset.sum_mul, Finset.sum_congr rfl hfiber_size,
        Finset.sum_const, smul_eq_mul]
    have hfac_pos : 0 < l.length ! := Nat.factorial_pos _
    have hmul :
        (Finset.univ.filter fun k : K ↦ fhead k = σ).card * l.length * l.length ! =
        Fintype.card K * l.length ! := by
      calc
        (Finset.univ.filter fun k : K ↦ fhead k = σ).card * l.length * l.length !
            = ((Finset.univ.filter fun k : K ↦ fhead k = σ).card * l.length !) * l.length := by ring
        _ = Pσ.card * Fintype.card K * l.length := by rw [hsum_keys]
        _ = Fintype.card K * (Pσ.card * l.length) := by ring
        _ = Fintype.card K * l.length ! := by rw [hPσ_card]
    exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul

/-- Lifting uniformity of an `M`-periodic function from `Fin M` to `Fin (M * m)`. -/
theorem isUniformHash_mod_mul {α : Type*} {C : Finset α} {hC : C.Nonempty}
    {M m : ℕ} [Nonempty (Fin M)] [Nonempty (Fin (M * m))]
    (f : ℕ → α) (hper : ∀ k, f (k % M) = f k)
    (hu : IsUniformHash C hC (fun k : Fin M ↦ f k.val)) :
    IsUniformHash C hC (fun k : Fin (M * m) ↦ f k.val) := by
  classical
  have hM : 0 < M := Fin.pos (Classical.arbitrary (Fin M))
  rw [isUniformHash_iff_card]
  refine ⟨fun k ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [← hper k.val]
    exact isUniformHash_mem hu ⟨k.val % M, Nat.mod_lt k.val hM⟩
  · rw [Fintype.card_fin]
    have hbij :
        (Finset.univ.filter fun k : Fin (M * m) ↦ f k.val = σ).card =
        ((Finset.univ.filter fun r : Fin M ↦ f r.val = σ) ×ˢ
          (Finset.univ : Finset (Fin m))).card := by
      refine Finset.card_bij
        (fun k _ ↦ (⟨k.val % M, Nat.mod_lt k.val hM⟩, ⟨k.val / M, Nat.div_lt_of_lt_mul k.isLt⟩))
        ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hk ⊢
        exact ⟨by rwa [hper k.val], trivial⟩
      · intro k₁ _ k₂ _ heq
        have h1 : k₁.val % M = k₂.val % M := congrArg (fun p : Fin M × Fin m ↦ p.1.val) heq
        have h2 : k₁.val / M = k₂.val / M := congrArg (fun p : Fin M × Fin m ↦ p.2.val) heq
        apply Fin.ext
        rw [← Nat.div_add_mod k₁.val M, ← Nat.div_add_mod k₂.val M, h2, h1]
      · rintro ⟨r, q⟩ hrq
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hrq
        have hlt : r.val + q.val * M < M * m := by
          calc r.val + q.val * M
              < M + q.val * M := Nat.add_lt_add_right r.isLt _
            _ = (q.val + 1) * M := by ring
            _ ≤ m * M := Nat.mul_le_mul_right M q.isLt
            _ = M * m := Nat.mul_comm _ _
        refine ⟨⟨r.val + q.val * M, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [← hper (r.val + q.val * M), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          exact hrq.1
        · ext
          · change (r.val + q.val * M) % M = r.val
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          · change (r.val + q.val * M) / M = q.val
            rw [Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    have hcardM : (Finset.univ.filter fun r : Fin M ↦ f r.val = σ).card * C.card = M := by
      simpa only [Fintype.card_fin] using isUniformHash_fiber_card hu hσ
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc
      (Finset.univ.filter fun r : Fin M ↦ f r.val = σ).card * m * C.card
          = ((Finset.univ.filter fun r : Fin M ↦ f r.val = σ).card * C.card) * m := by ring
      _ = M * m := by rw [hcardM]

/-- Exact first-element uniformity for `consistentHashPermWith` without markers
(`main.tex:869-885`). -/
theorem consistentHashPermWith_head_uniform {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (c : α) (cs : List α) (hnd : (c :: cs).Nodup) :
    IsUniformHash (c :: cs).toFinset ⟨c, List.mem_toFinset.mpr List.mem_cons_self⟩
      (fun k : Fin ((c :: cs).length !) ↦
        (consistentHashPermWith strat (c :: cs) k.val).head
          (consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k.val)) :=
  head_uniform_of_perm_uniform hnd (List.cons_ne_nil c cs)
    (fun k : Fin ((c :: cs).length !) ↦ consistentHashPermWith strat (c :: cs) k.val)
    (fun k : Fin ((c :: cs).length !) ↦
      (consistentHashPermWith strat (c :: cs) k.val).head
        (consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k.val))
    (fun _ ↦ List.head?_eq_some_head _)
    (consistentHashPermWith_uniform_perm strat hnd)

/-- Appending a new hash code `τ` to `c :: cs` satisfies `PreservesExistingOnAdd` on the first
element (`main.tex:854-885`): every key either stays at its old first hash code or moves to `τ`. -/
theorem consistentHashPermWith_append_preserves_existing {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (c : α) (cs : List α) (τ : α) :
    PreservesExistingOnAdd
      (fun k : ℕ ↦ (consistentHashPermWith strat (c :: cs) k).head
        (consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k))
      (fun k : ℕ ↦ (consistentHashPermWith strat ((c :: cs) ++ [τ]) k).head
        (consistentHashPermWith_ne_nil strat
          (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil c cs) [τ]) k)) τ := by
  rw [preservesExistingOnAdd_iff]
  intro k
  set p := consistentHashPermWith strat (c :: cs) k
  have hp_ne : p ≠ [] := consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k
  set pos := (strat (c :: cs).length ⟨(k / (c :: cs).length !) % ((c :: cs).length + 1),
    Nat.mod_lt _ (Nat.succ_pos _)⟩).val
  have happ : consistentHashPermWith strat ((c :: cs) ++ [τ]) k = p.insertIdx pos τ :=
    consistentHashPermWith_append strat (c :: cs) τ k
  cases hpos : pos with
  | zero =>
    right
    simp only [happ, hpos, List.insertIdx_zero, List.head_cons]
  | succ m =>
    left
    cases hpeq : p with
    | nil => exact absurd hpeq hp_ne
    | cons x xs =>
      simp only [happ, hpos, hpeq, List.insertIdx_succ_cons, List.head_cons]
      have h1 : (consistentHashPermWith strat (c :: cs) k).head
          (consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k) = x := by
        simp only [show consistentHashPermWith strat (c :: cs) k = x :: xs from hpeq,
          List.head_cons]
      exact h1.symm

/-- Exact retention and remapping probabilities when appending a fresh hash code `τ` to `c :: cs`
(`main.tex:854-885`): over `Fin (((c :: cs) ++ [τ]).length !)`, every existing code retains exact
conditional fraction `|C| / (|C| + 1)` of its keys, donates exact fraction `1 / (|C| + 1)` to `τ`,
and the overall remapping fraction is `1 / (|C| + 1)`. -/
theorem consistentHashPermWith_append_conditional_retention {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) (c : α) (cs : List α) {τ : α}
    (hnd : (c :: cs).Nodup) (hτ : τ ∉ c :: cs) :
    let h₁ : Fin (((c :: cs) ++ [τ]).length !) → α := fun k ↦
      (consistentHashPermWith strat (c :: cs) k.val).head
        (consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k.val)
    let h₂ : Fin (((c :: cs) ++ [τ]).length !) → α := fun k ↦
      (consistentHashPermWith strat ((c :: cs) ++ [τ]) k.val).head
        (consistentHashPermWith_ne_nil strat
          (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil c cs) [τ]) k.val)
    let C := (c :: cs).toFinset
    (∀ σ ∈ C,
      ((Finset.univ.filter fun k ↦ h₁ k = σ ∧ h₂ k = σ).card : ℝ) /
        ((Finset.univ.filter fun k ↦ h₁ k = σ).card : ℝ) =
        (C.card : ℝ) / ((insert τ C).card : ℝ)) ∧
    (∀ σ ∈ C,
      ((Finset.univ.filter fun k ↦ h₁ k = σ ∧ h₂ k = τ).card : ℝ) /
        ((Finset.univ.filter fun k ↦ h₁ k = σ).card : ℝ) =
        1 / ((insert τ C).card : ℝ)) ∧
    (((Finset.univ.filter fun k ↦ h₂ k = h₁ k).card : ℝ) /
      ((((c :: cs) ++ [τ]).length ! : ℕ) : ℝ) =
      (C.card : ℝ) / ((insert τ C).card : ℝ)) ∧
    (((Finset.univ.filter fun k ↦ h₂ k = τ).card : ℝ) /
      ((((c :: cs) ++ [τ]).length ! : ℕ) : ℝ) =
      1 / ((insert τ C).card : ℝ)) := by
  have hC : (c :: cs).toFinset.Nonempty := ⟨c, List.mem_toFinset.mpr List.mem_cons_self⟩
  have hτ_fin : τ ∉ (c :: cs).toFinset := by rwa [List.mem_toFinset]
  have hnd2 : ((c :: cs) ++ [τ]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton τ, fun a ha b hb hab ↦ ?_⟩
    subst hab
    exact hτ ((List.mem_singleton.mp hb) ▸ ha)
  have htoFinset_eq : ((c :: cs) ++ [τ]).toFinset = insert τ (c :: cs).toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert, or_comm]
  have hfac_eq : ((c :: cs) ++ [τ]).length ! = (c :: cs).length ! * ((c :: cs).length + 1) := by
    simp only [List.length_append, List.length_singleton, Nat.factorial_succ, Nat.mul_comm]
  have hu₁ : IsUniformHash (c :: cs).toFinset hC
      (fun k : Fin (((c :: cs) ++ [τ]).length !) ↦
        (consistentHashPermWith strat (c :: cs) k.val).head
          (consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k.val)) := by
    have hbase := consistentHashPermWith_head_uniform strat c cs hnd
    have hmul := isUniformHash_mod_mul (M := (c :: cs).length !) (m := (c :: cs).length + 1)
      (fun k : ℕ ↦ (consistentHashPermWith strat (c :: cs) k).head
        (consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k))
      (fun k ↦ by simp only [consistentHashPermWith_mod_factorial]) hbase
    let hcast : Fin ((c :: cs).length ! * ((c :: cs).length + 1)) ≃
        Fin (((c :: cs) ++ [τ]).length !) := finCongr hfac_eq.symm
    exact isUniformHash_iff.mpr (by
      rw [← uniformOfFintype_map_equiv hcast, PMF.map_comp]
      have hcomp :
          (fun k : Fin (((c :: cs) ++ [τ]).length !) ↦
            (consistentHashPermWith strat (c :: cs) k.val).head
              (consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k.val)) ∘ hcast =
          (fun k : Fin ((c :: cs).length ! * ((c :: cs).length + 1)) ↦
            (consistentHashPermWith strat (c :: cs) k.val).head
              (consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k.val)) := by
        funext k
        simp only [Function.comp_apply, hcast, finCongr_apply, Fin.val_cast]
      rw [hcomp]
      exact isUniformHash_iff.mp hmul)
  have hu₂ : IsUniformHash (insert τ (c :: cs).toFinset)
      (Finset.insert_nonempty τ (c :: cs).toFinset)
      (fun k : Fin (((c :: cs) ++ [τ]).length !) ↦
        (consistentHashPermWith strat ((c :: cs) ++ [τ]) k.val).head
          (consistentHashPermWith_ne_nil strat
            (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil c cs) [τ]) k.val)) := by
    have h2 := head_uniform_of_perm_uniform hnd2
      (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil c cs) [τ])
      (fun k : Fin (((c :: cs) ++ [τ]).length !) ↦
        consistentHashPermWith strat ((c :: cs) ++ [τ]) k.val)
      (fun k : Fin (((c :: cs) ++ [τ]).length !) ↦
        (consistentHashPermWith strat ((c :: cs) ++ [τ]) k.val).head
          (consistentHashPermWith_ne_nil strat
            (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil c cs) [τ]) k.val))
      (fun k ↦ List.head?_eq_some_head _)
      (consistentHashPermWith_uniform_perm strat hnd2)
    simpa only [htoFinset_eq] using h2
  have hrem : PreservesExistingOnAdd
      (fun k : Fin (((c :: cs) ++ [τ]).length !) ↦
        (consistentHashPermWith strat (c :: cs) k.val).head
          (consistentHashPermWith_ne_nil strat (List.cons_ne_nil c cs) k.val))
      (fun k : Fin (((c :: cs) ++ [τ]).length !) ↦
        (consistentHashPermWith strat ((c :: cs) ++ [τ]) k.val).head
          (consistentHashPermWith_ne_nil strat
            (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil c cs) [τ]) k.val)) τ := by
    rw [preservesExistingOnAdd_iff]
    intro k
    exact (preservesExistingOnAdd_iff.mp
      (consistentHashPermWith_append_preserves_existing strat c cs τ)) k.val
  simpa only [Fintype.card_fin] using
    consistent_add_conditional_retention hC hτ_fin hu₁ hu₂ hrem

/-- Non-commutativity of hash-code addition (`main.tex:899-903`): swapping the order in which two
distinct hash codes `a ≠ b` are added changes the permutation produced at `key = 0`. -/
theorem consistentHashPermWith_noncommutative {α : Type*}
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {a b : α} (hab : a ≠ b) :
    consistentHashPermWith strat [a, b] 0 ≠ consistentHashPermWith strat [b, a] 0 := by
  simp only [consistentHashPermWith, consistentHashPermWithAux, Nat.zero_mod, Nat.zero_div]
  have h0 : (strat 0 ⟨0, by decide⟩).val = 0 := by
    have := (strat 0 ⟨0, by decide⟩).isLt
    omega
  rw [h0]
  simp only [List.insertIdx_zero]
  have h1 := (strat 1 ⟨0, by decide⟩).isLt
  have hcases : (strat 1 ⟨0, by decide⟩).val = 0 ∨ (strat 1 ⟨0, by decide⟩).val = 1 := by omega
  rcases hcases with hv0 | hv1
  · rw [hv0]
    simp only [List.insertIdx_zero, ne_eq, List.cons.injEq, not_and]
    intro hba
    exact absurd hba.symm hab
  · rw [hv1]
    simp only [List.insertIdx_succ_cons, List.insertIdx_zero, ne_eq, List.cons.injEq, not_and]
    intro h
    exact absurd h hab

end Papers.arxiv_1503_04988
