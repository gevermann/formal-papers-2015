module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Space
public import Papers.arxiv_1512_08168.Defs
public import Papers.arxiv_1512_08168.Hardness

import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.Hardness
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# PSPACE Membership of NFA Universality and NFA Pangram-Cover

Disjoint union of NFAs (`NFAInstance.union`), Savitch reachability membership
`NFAUniversality ∈ PSPACE encNFA`, and the reduction `NFAPangramCover ≤_p NFAUniversality`
placing `NFAPangramCover ∈ PSPACE encNFA`.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.Complexity Cslib.Reachability Turing.MultiTapeTM ComputableInPolyTime

/-! ### Disjoint Union of NFAs -/

/-- Disjoint union of two `NFAInstance`s over the same alphabet (shifting `n₂`'s states by
`n₁.numStates`). -/
@[expose] def NFAInstance.union (n₁ n₂ : NFAInstance) : NFAInstance where
  alphaSize := n₁.alphaSize
  numStates := n₁.numStates + n₂.numStates
  start := n₁.start.filter (fun q => decide (q < n₁.numStates)) ++
    (n₂.start.filter (fun q => decide (q < n₂.numStates))).map (· + n₁.numStates)
  accept := n₁.accept.filter (fun q => decide (q < n₁.numStates)) ++
    (n₂.accept.filter (fun q => decide (q < n₂.numStates))).map (· + n₁.numStates)
  trans :=
    n₁.trans.filter (fun t => decide (t.1 < n₁.numStates) && decide (t.2.2 < n₁.numStates)) ++
    (n₂.trans.filter (fun t => decide (t.1 < n₂.numStates) && decide (t.2.2 < n₂.numStates))).map
      fun t => (t.1 + n₁.numStates, t.2.1, t.2.2 + n₁.numStates)

/-- `(n₁.union n₂).language = n₁.language ∪ n₂.language` whenever `n₁.alphaSize = n₂.alphaSize`. -/
theorem NFAInstance.union_language (n₁ n₂ : NFAInstance) (hα : n₁.alphaSize = n₂.alphaSize) :
    (n₁.union n₂).language = n₁.language ∪ (hα ▸ n₂.language) := by
  rcases n₁ with ⟨a₁, q₁, s₁, acc₁, tr₁⟩
  rcases n₂ with ⟨a₂, q₂, s₂, acc₂, tr₂⟩
  dsimp only at hα ⊢
  subst hα
  let n₁ : NFAInstance := ⟨a₁, q₁, s₁, acc₁, tr₁⟩
  let n₂ : NFAInstance := ⟨a₁, q₂, s₂, acc₂, tr₂⟩
  change (n₁.union n₂).language = n₁.language ∪ n₂.language
  let N := n₁.union n₂
  have hNnum : N.numStates = n₁.numStates + n₂.numStates := rfl
  have hstep1 : ∀ (q : Fin n₁.numStates) (a : Fin a₁)
      (q' : Fin N.numStates),
      q' ∈ N.toNFA.step ⟨q.val, by rw [hNnum]; omega⟩ a ↔
        ∃ h : q'.val < n₁.numStates, ⟨q'.val, h⟩ ∈ n₁.toNFA.step q a := by
    intro q a q'
    refine (N.mem_toNFA_step _ _ _).trans ?_
    simp only [N, NFAInstance.union, List.mem_append, List.mem_filter, List.mem_map,
      Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨ht, _, hlt⟩ | ⟨t, _, h1, _, _⟩)
      · exact ⟨hlt, (n₁.mem_toNFA_step q ⟨q'.val, hlt⟩ a).mpr ht⟩
      · omega
    · rintro ⟨hlt, ht⟩
      exact Or.inl ⟨(n₁.mem_toNFA_step q ⟨q'.val, hlt⟩ a).mp ht, q.isLt, hlt⟩
  have hstep2 : ∀ (q : Fin n₂.numStates) (a : Fin a₁)
      (q' : Fin N.numStates),
      q' ∈ N.toNFA.step ⟨q.val + n₁.numStates, by rw [hNnum]; omega⟩ a ↔
        ∃ h : n₁.numStates ≤ q'.val,
          ⟨q'.val - n₁.numStates, by have := q'.isLt; omega⟩ ∈ n₂.toNFA.step q a := by
    intro q a q'
    refine (N.mem_toNFA_step _ _ _).trans ?_
    simp only [N, NFAInstance.union, List.mem_append, List.mem_filter, List.mem_map,
      Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨_, hlt, _⟩ | ⟨t, ⟨ht, ht1, ht2⟩, h1, h2, h3⟩)
      · omega
      · have hge : n₁.numStates ≤ q'.val := by omega
        refine ⟨hge, (n₂.mem_toNFA_step q _ a).mpr ?_⟩
        have hq : t.1 = q.val := by omega
        have hq' : t.2.2 = q'.val - n₁.numStates := by omega
        rcases t with ⟨t1, t2, t3⟩
        simp only at hq h2 hq'
        subst hq; subst h2; subst hq'
        exact ht
    · rintro ⟨hge, ht⟩
      right
      refine ⟨(q.val, a.val, q'.val - n₁.numStates),
        ⟨(n₂.mem_toNFA_step q _ a).mp ht, q.isLt, ?_⟩, rfl, rfl, ?_⟩
      · dsimp; have := q'.isLt; omega
      · dsimp; omega
  have hmem_evalFrom : ∀ {α σ : Type} (M : NFA α σ) (S : Set σ) (w : List α) (q : σ),
      q ∈ M.evalFrom S w ↔ ∃ s ∈ S, q ∈ M.evalFrom {s} w := by
    intro α σ M S w q
    rw [NFA.evalFrom_eq_biUnion_singleton]
    simp only [Set.mem_iUnion, exists_prop]
  have hmem_cons : ∀ {α σ : Type} (M : NFA α σ) (q : σ) (a : α) (w : List α) (qf : σ),
      qf ∈ M.evalFrom {q} (a :: w) ↔ ∃ mid ∈ M.step q a, qf ∈ M.evalFrom {mid} w := by
    intro α σ M q a w qf
    rw [NFA.evalFrom_cons, hmem_evalFrom]
    simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left]
  have heval1 : ∀ (w : List (Fin a₁)) (q : Fin n₁.numStates)
      (qf : Fin N.numStates),
      qf ∈ N.toNFA.evalFrom {⟨q.val, by rw [hNnum]; omega⟩} w ↔
        ∃ h : qf.val < n₁.numStates, ⟨qf.val, h⟩ ∈ n₁.toNFA.evalFrom {q} w := by
    intro w
    induction w with
    | nil =>
      intro q qf
      change qf ∈ ({⟨q.val, by rw [hNnum]; omega⟩} : Set (Fin N.numStates)) ↔
        ∃ h : qf.val < n₁.numStates, ⟨qf.val, h⟩ ∈ ({q} : Set (Fin n₁.numStates))
      simp only [Set.mem_singleton_iff, Fin.ext_iff]
      exact ⟨fun h => ⟨h ▸ q.isLt, h⟩, fun ⟨_, h⟩ => h⟩
    | cons a w ih =>
      intro q qf
      refine (hmem_cons N.toNFA _ a w qf).trans ?_
      constructor
      · rintro ⟨mid, hmid, hrest⟩
        obtain ⟨hmlt, hm1⟩ := (hstep1 q a mid).mp hmid
        have hmid_eq : mid = ⟨mid.val, mid.isLt⟩ := Fin.ext rfl
        rw [hmid_eq] at hrest
        obtain ⟨hflt, hf1⟩ := (ih ⟨mid.val, hmlt⟩ qf).mp hrest
        exact ⟨hflt, (hmem_cons n₁.toNFA q a w ⟨qf.val, hflt⟩).mpr ⟨⟨mid.val, hmlt⟩, hm1, hf1⟩⟩
      · rintro ⟨hflt, hf⟩
        obtain ⟨mid, hm1, hf1⟩ := (hmem_cons n₁.toNFA q a w ⟨qf.val, hflt⟩).mp hf
        refine ⟨⟨mid.val, by rw [hNnum]; omega⟩, (hstep1 q a _).mpr ⟨mid.isLt, hm1⟩, ?_⟩
        exact (ih mid qf).mpr ⟨hflt, hf1⟩
  have heval2 : ∀ (w : List (Fin a₁)) (q : Fin n₂.numStates)
      (qf : Fin N.numStates),
      qf ∈ N.toNFA.evalFrom {⟨q.val + n₁.numStates, by rw [hNnum]; omega⟩} w ↔
        ∃ h : n₁.numStates ≤ qf.val,
          ⟨qf.val - n₁.numStates, by have := qf.isLt; omega⟩ ∈ n₂.toNFA.evalFrom {q} w := by
    intro w
    induction w with
    | nil =>
      intro q qf
      change qf ∈ ({⟨q.val + n₁.numStates, by rw [hNnum]; omega⟩} : Set (Fin N.numStates)) ↔
        ∃ h : n₁.numStates ≤ qf.val,
          ⟨qf.val - n₁.numStates, by have := qf.isLt; omega⟩ ∈ ({q} : Set (Fin n₂.numStates))
      simp only [Set.mem_singleton_iff, Fin.ext_iff]
      exact ⟨fun h => ⟨by omega, by omega⟩, fun ⟨hge, h⟩ => by omega⟩
    | cons a w ih =>
      intro q qf
      refine (hmem_cons N.toNFA _ a w qf).trans ?_
      constructor
      · rintro ⟨mid, hmid, hrest⟩
        obtain ⟨hmge, hm2⟩ := (hstep2 q a mid).mp hmid
        have hmid_eq : mid = ⟨(mid.val - n₁.numStates) + n₁.numStates, by
            have := mid.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hmid_eq] at hrest
        obtain ⟨hfge, hf2⟩ := (ih ⟨mid.val - n₁.numStates, by have := mid.isLt; omega⟩ qf).mp hrest
        exact ⟨hfge, (hmem_cons n₂.toNFA q a w _).mpr
          ⟨⟨mid.val - n₁.numStates, by have := mid.isLt; omega⟩, hm2, hf2⟩⟩
      · rintro ⟨hfge, hf⟩
        obtain ⟨mid, hm2, hf2⟩ := (hmem_cons n₂.toNFA q a w _).mp hf
        refine ⟨⟨mid.val + n₁.numStates, by rw [hNnum]; omega⟩,
          (hstep2 q a _).mpr ⟨by dsimp; omega, by simpa using hm2⟩, ?_⟩
        exact (ih mid qf).mpr ⟨hfge, hf2⟩
  refine Set.ext fun (w : List (Fin a₁)) => ?_
  have hL : (w : List (Fin N.alphaSize)) ∈ N.language ↔
      ∃ qf ∈ N.toNFA.accept, qf ∈ N.toNFA.evalFrom N.toNFA.start w :=
    (N.mem_language_iff w).trans (NFA.mem_accepts (M := N.toNFA) (x := w))
  have hR1 : (w : List (Fin n₁.alphaSize)) ∈ n₁.language ↔
      ∃ qf ∈ n₁.toNFA.accept, qf ∈ n₁.toNFA.evalFrom n₁.toNFA.start w :=
    (n₁.mem_language_iff w).trans (NFA.mem_accepts (M := n₁.toNFA) (x := w))
  have hR2 : (w : List (Fin n₂.alphaSize)) ∈ n₂.language ↔
      ∃ qf ∈ n₂.toNFA.accept, qf ∈ n₂.toNFA.evalFrom n₂.toNFA.start w :=
    (n₂.mem_language_iff w).trans (NFA.mem_accepts (M := n₂.toNFA) (x := w))
  refine hL.trans (Iff.trans ?_ (Iff.or hR1 hR2).symm)
  constructor
  · rintro ⟨qf, hqfa, hqfe⟩
    obtain ⟨q0, hq0s, hqfe'⟩ := (hmem_evalFrom N.toNFA N.toNFA.start w qf).mp hqfe
    replace hq0s := (N.mem_toNFA_start q0).mp hq0s
    replace hqfa := (N.mem_toNFA_accept qf).mp hqfa
    simp only [N, NFAInstance.union, List.mem_append, List.mem_filter, List.mem_map,
      decide_eq_true_eq] at hq0s hqfa
    rcases hq0s with ⟨hs1, hlt1⟩ | ⟨q2, ⟨hs2, hlt2⟩, hq0eq⟩
    · have hq0_eq : q0 = ⟨q0.val, q0.isLt⟩ := Fin.ext rfl
      rw [hq0_eq] at hqfe'
      obtain ⟨hflt, hf1⟩ := (heval1 w ⟨q0.val, hlt1⟩ qf).mp hqfe'
      left
      refine ⟨⟨qf.val, hflt⟩, ?_, ?_⟩
      · refine (n₁.mem_toNFA_accept _).mpr ?_
        rcases hqfa with ⟨ha1, _⟩ | ⟨_, _, hge⟩
        · exact ha1
        · omega
      · exact (hmem_evalFrom n₁.toNFA n₁.toNFA.start w _).mpr
          ⟨⟨q0.val, hlt1⟩, (n₁.mem_toNFA_start _).mpr hs1, hf1⟩
    · have hq0_eq : q0 = ⟨q2 + n₁.numStates, by rw [hNnum]; omega⟩ := Fin.ext hq0eq.symm
      rw [hq0_eq] at hqfe'
      obtain ⟨hfge, hf2⟩ := (heval2 w ⟨q2, hlt2⟩ qf).mp hqfe'
      right
      refine ⟨⟨qf.val - n₁.numStates, by have := qf.isLt; omega⟩, ?_, ?_⟩
      · refine (n₂.mem_toNFA_accept _).mpr ?_
        rcases hqfa with ⟨_, hlt⟩ | ⟨q2', ⟨ha2, _⟩, hqfeq⟩
        · omega
        · have : qf.val - n₁.numStates = q2' := by omega
          exact this ▸ ha2
      · exact (hmem_evalFrom n₂.toNFA n₂.toNFA.start w _).mpr
          ⟨⟨q2, hlt2⟩, (n₂.mem_toNFA_start _).mpr hs2, hf2⟩
  · rintro (⟨qf, hqfa, hqfe⟩ | ⟨qf, hqfa, hqfe⟩)
    · obtain ⟨q0, hq0s, hqfe'⟩ := (hmem_evalFrom n₁.toNFA n₁.toNFA.start w qf).mp hqfe
      refine ⟨⟨qf.val, by rw [hNnum]; omega⟩, ?_, ?_⟩
      · refine (N.mem_toNFA_accept _).mpr ?_
        simp only [N, NFAInstance.union, List.mem_append, List.mem_filter, decide_eq_true_eq]
        exact Or.inl ⟨(n₁.mem_toNFA_accept qf).mp hqfa, qf.isLt⟩
      · have hq0s' : (⟨q0.val, by rw [hNnum]; omega⟩ : Fin N.numStates) ∈ N.toNFA.start := by
          refine (N.mem_toNFA_start _).mpr ?_
          simp only [N, NFAInstance.union, List.mem_append, List.mem_filter, decide_eq_true_eq]
          exact Or.inl ⟨(n₁.mem_toNFA_start q0).mp hq0s, q0.isLt⟩
        exact (hmem_evalFrom N.toNFA N.toNFA.start w _).mpr
          ⟨⟨q0.val, by rw [hNnum]; omega⟩, hq0s',
            (heval1 w q0 ⟨qf.val, by rw [hNnum]; omega⟩).mpr ⟨qf.isLt, hqfe'⟩⟩
    · obtain ⟨q0, hq0s, hqfe'⟩ := (hmem_evalFrom n₂.toNFA n₂.toNFA.start w qf).mp hqfe
      refine ⟨⟨qf.val + n₁.numStates, by rw [hNnum]; omega⟩, ?_, ?_⟩
      · refine (N.mem_toNFA_accept _).mpr ?_
        simp only [N, NFAInstance.union, List.mem_append, List.mem_filter, List.mem_map,
          decide_eq_true_eq]
        exact Or.inr ⟨qf.val, ⟨(n₂.mem_toNFA_accept qf).mp hqfa, qf.isLt⟩, rfl⟩
      · have hq0s' : (⟨q0.val + n₁.numStates, by rw [hNnum]; omega⟩ :
            Fin N.numStates) ∈ N.toNFA.start := by
          refine (N.mem_toNFA_start _).mpr ?_
          simp only [N, NFAInstance.union, List.mem_append, List.mem_filter, List.mem_map,
            decide_eq_true_eq]
          exact Or.inr ⟨q0.val, ⟨(n₂.mem_toNFA_start q0).mp hq0s, q0.isLt⟩, rfl⟩
        exact (hmem_evalFrom N.toNFA N.toNFA.start w _).mpr
          ⟨⟨q0.val + n₁.numStates, by rw [hNnum]; omega⟩, hq0s',
            (heval2 w q0 ⟨qf.val + n₁.numStates, by rw [hNnum]; omega⟩).mpr
              ⟨by dsimp; omega, by simpa using hqfe'⟩⟩

/-- `NFAInstance.union` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nfa_union :
    ComputableInPolyTime (fun p : NFAInstance × NFAInstance => p.1.union p.2)
      (encPair encNFA encNFA) encNFA := by
  unfold NFAInstance.union
  have ha : ComputableInPolyTime (fun p : NFAInstance × NFAInstance => p.1.alphaSize)
      (encPair encNFA encNFA) encUnary := computableInPolyTime_nfa_alphaSize.comp (fst _ _)
  have hq1 : ComputableInPolyTime (fun p : NFAInstance × NFAInstance => p.1.numStates)
      (encPair encNFA encNFA) encUnary := computableInPolyTime_nfa_numStates.comp (fst _ _)
  have hq2 : ComputableInPolyTime (fun p : NFAInstance × NFAInstance => p.2.numStates)
      (encPair encNFA encNFA) encUnary := computableInPolyTime_nfa_numStates.comp (snd _ _)
  have hq1b := unary_to_binary.comp hq1
  have hq2b := unary_to_binary.comp hq2
  have hst1 := filterWith (binary_lt' (snd _ _) (fst _ _)) hq1b
    (computableInPolyTime_nfa_start.comp (fst _ _))
  have hst2 := mapWith (binary_add' (snd _ _) (fst _ _)) hq1b
    (filterWith (binary_lt' (snd _ _) (fst _ _)) hq2b
      (computableInPolyTime_nfa_start.comp (snd _ _)))
  have hacc1 := filterWith (binary_lt' (snd _ _) (fst _ _)) hq1b
    (computableInPolyTime_nfa_accept.comp (fst _ _))
  have hacc2 := mapWith (binary_add' (snd _ _) (fst _ _)) hq1b
    (filterWith (binary_lt' (snd _ _) (fst _ _)) hq2b
      (computableInPolyTime_nfa_accept.comp (snd _ _)))
  let encT := encPair encNat (encPair encNat encNat)
  have htr1 := filterWith
    (bool_and' (binary_lt' (snd _ _).fst' (fst _ _)) (binary_lt' (snd _ _).snd'.snd' (fst _ _)))
    hq1b (computableInPolyTime_nfa_trans.comp (fst _ _))
  have htr2 := mapWith
    ((binary_add' (snd _ _).fst' (fst _ _)).prod
      ((snd _ _).snd'.fst'.prod (binary_add' (snd _ _).snd'.snd' (fst _ _))))
    hq1b
    (filterWith
      (bool_and' (binary_lt' (snd _ _).fst' (fst _ _)) (binary_lt' (snd _ _).snd'.snd' (fst _ _)))
      hq2b (computableInPolyTime_nfa_trans.comp (snd _ _)))
  exact computableInPolyTime_nfa_mk ha (unary_add' hq1 hq2)
    (hst1.listAppend' hst2) (hacc1.listAppend' hacc2) (htr1.listAppend' htr2)

/-! ### Part 1: `NFAUniversality ∈ PSPACE` via Savitch Reachability -/

/-- One subset-automaton step on bitvectors of length `n.numStates` for letter `a`. -/
def nfaStepBits (n : NFAInstance) (S : List Bool) (a : ℕ) : List Bool :=
  (List.range n.numStates).map fun q' =>
    n.trans.any fun t =>
      decide (t.1 < n.numStates) && S.getD (min n.numStates t.1) false &&
        (t.2.1 == a) && (t.2.2 == q')

/-- Edge relation on `(n.numStates + 1)`-bit configurations for Savitch reachability:
`false :: S` represents state subset `S ⊆ Fin n.numStates`; `true :: 0^Q` is the target sink
reached from any rejecting subset (`S ∩ accept = ∅`). -/
def nfaSubsetEdge (n : NFAInstance) (u v : List Bool) : Bool :=
  let Q := n.numStates
  decide (u.length = Q + 1) && decide (v.length = Q + 1) &&
    !(u.headD true) &&
    if v.headD false then
      decide (v.tail = List.replicate Q false) &&
        !(n.accept.any fun q => decide (q < Q) && u.tail.getD (min Q q) false)
    else
      (List.range n.alphaSize).any fun a =>
        decide (v.tail = nfaStepBits n u.tail a)

/-- Initial subset configuration `false :: startBits`. -/
def nfaSubsetSrc (n : NFAInstance) : List Bool :=
  false :: (List.range n.numStates).map fun q => n.start.any (· == q)

/-- Target sink configuration `true :: 0^Q`. -/
def nfaSubsetDst (n : NFAInstance) : List Bool :=
  true :: List.replicate n.numStates false

private def setToBits (Q : ℕ) (S : Set (Fin Q)) [DecidablePred (· ∈ S)] : List Bool :=
  (List.range Q).map fun q => if h : q < Q then decide (⟨q, h⟩ ∈ S) else false

private def bitsToSet (Q : ℕ) (b : List Bool) : Set (Fin Q) :=
  {q : Fin Q | b.getD q.val false = true}

private theorem nfaStepBits_eq_setToBits (n : NFAInstance) (S : List Bool) (a : Fin n.alphaSize) :
    bitsToSet n.numStates (nfaStepBits n S a.val) =
      n.toNFA.stepSet (bitsToSet n.numStates S) a := by
  ext q'
  simp only [bitsToSet, Set.mem_ofPred_eq, NFA.mem_stepSet, NFAInstance.mem_toNFA_step]
  rw [List.getD_eq_getElem _ false (by simp [nfaStepBits, q'.isLt])]
  simp only [nfaStepBits, List.getElem_map, List.getElem_range, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨t1, t2, t3, ht, ⟨⟨h1, hS⟩, rfl⟩, rfl⟩
    rw [Nat.min_eq_right (Nat.le_of_lt h1)] at hS
    exact ⟨⟨t1, h1⟩, hS, ht⟩
  · rintro ⟨q, hq, ht⟩
    refine ⟨q.val, a.val, q'.val, ht, ⟨⟨q.isLt, ?_⟩, rfl⟩, rfl⟩
    rw [Nat.min_eq_right (Nat.le_of_lt q.isLt)]
    exact hq

private theorem nfa_evalFrom_append {α σ : Type*} (M : NFA α σ) (S : Set σ) (u v : List α) :
    M.evalFrom S (u ++ v) = M.evalFrom (M.evalFrom S u) v := by
  induction u generalizing S with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, NFA.evalFrom_cons]
    exact ih (M.stepSet S a)

/-- Every non-universal NFA rejects some word of length `< 2 ^ n.numStates`. -/
private theorem exists_short_notMem_nfa (n : NFAInstance) {w : List (Fin n.alphaSize)}
    (hw : w ∉ n.language) :
    ∃ w' : List (Fin n.alphaSize), w' ∉ n.language ∧ w'.length < 2 ^ n.numStates := by
  classical
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases hlt : w.length < 2 ^ n.numStates
    · exact ⟨w, hw, hlt⟩
    · have hcard : Fintype.card (Finset (Fin n.numStates)) < Fintype.card (Fin (w.length + 1)) := by
        simp only [Fintype.card_finset, Fintype.card_fin]
        omega
      let f : Fin (w.length + 1) → Finset (Fin n.numStates) := fun i =>
        Finset.univ.filter fun q => q ∈ n.toNFA.eval (w.take i.val)
      obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      wlog hlt_ij : i.val < j.val generalizing i j
      · exact this j i hij.symm hfij.symm (Ne.symm hne) (by omega)
      have heval_eq : n.toNFA.eval (w.take i.val) = n.toNFA.eval (w.take j.val) := by
        ext q
        have hmem : q ∈ f i ↔ q ∈ f j := by rw [hfij]
        simpa [f] using hmem
      let w' := w.take i.val ++ w.drop j.val
      have hw'_len : w'.length < k := by
        simp only [w', List.length_append, List.length_take, List.length_drop]
        omega
      have hw'_eval : n.toNFA.eval w' = n.toNFA.eval w := by
        calc n.toNFA.eval w'
            = n.toNFA.evalFrom (n.toNFA.eval (w.take i.val)) (w.drop j.val) :=
                nfa_evalFrom_append n.toNFA n.toNFA.start (w.take i.val) (w.drop j.val)
          _ = n.toNFA.evalFrom (n.toNFA.eval (w.take j.val)) (w.drop j.val) := by rw [heval_eq]
          _ = n.toNFA.eval (w.take j.val ++ w.drop j.val) :=
                (nfa_evalFrom_append n.toNFA n.toNFA.start (w.take j.val) (w.drop j.val)).symm
          _ = n.toNFA.eval w := by rw [List.take_append_drop]
      have hw'_notMem : w' ∉ n.language := by
        intro hmem
        apply hw
        rw [NFAInstance.mem_language_iff, NFA.mem_accepts] at hmem ⊢
        change n.toNFA.evalFrom n.toNFA.start w' = n.toNFA.evalFrom n.toNFA.start w at hw'_eval
        rwa [← hw'_eval]
      exact ih w'.length hw'_len hw'_notMem rfl

/-- Savitch reachability on `nfaSubsetEdge` decides `NFA` non-universality. -/
private theorem savitch_nfaSubsetEdge_iff (n : NFAInstance) :
    savitch (nfaSubsetEdge n) (n.numStates + 1) (n.numStates + 1)
      (nfaSubsetSrc n) (nfaSubsetDst n) = true ↔ n ∉ NFAUniversality := by
  have hsrc_len : (nfaSubsetSrc n).length = n.numStates + 1 := by simp [nfaSubsetSrc]
  have hdst_len : (nfaSubsetDst n).length = n.numStates + 1 := by simp [nfaSubsetDst]
  rw [savitch_iff hsrc_len hdst_len]
  have hsrc_set : bitsToSet n.numStates (nfaSubsetSrc n).tail = n.toNFA.start := by
    ext q
    simp only [bitsToSet, nfaSubsetSrc, List.tail_cons, Set.mem_ofPred_eq,
      NFAInstance.mem_toNFA_start]
    rw [List.getD_eq_getElem _ false (by simp [q.isLt])]
    simp [List.any_eq_true]
  constructor
  · intro hrel
    -- Extract a word from the path to `nfaSubsetDst n`.
    have hpath : ∀ (u : List Bool),
        Relation.ReflTransGen
          (fun a b => a.length = n.numStates + 1 ∧ b.length = n.numStates + 1 ∧
            nfaSubsetEdge n a b = true)
          u (nfaSubsetDst n) →
        u.length = n.numStates + 1 → u.headD true = false →
        ∃ w : List (Fin n.alphaSize),
          Disjoint (n.toNFA.evalFrom (bitsToSet n.numStates u.tail) w) n.toNFA.accept := by
      intro u h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro _ hu0
        simp [nfaSubsetDst] at hu0
      | @head a b hstep _ ih =>
        intro _ _
        obtain ⟨_, hvlen, hedge⟩ := hstep
        simp only [nfaSubsetEdge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hedge
        obtain ⟨⟨⟨_, _⟩, _⟩, hbranch⟩ := hedge
        cases hvh : b.headD false with
        | true =>
          simp only [hvh, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            List.any_eq_false] at hbranch
          refine ⟨[], Set.disjoint_left.mpr fun q hqS hqA => ?_⟩
          rw [NFA.evalFrom_nil] at hqS
          have hno := hbranch.2 q.val ((n.mem_toNFA_accept q).mp hqA)
          simp only [not_and] at hno
          have hf := hno q.isLt
          rw [Nat.min_eq_right (Nat.le_of_lt q.isLt)] at hf
          exact hf hqS
        | false =>
          simp only [hvh, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
            decide_eq_true_eq] at hbranch
          obtain ⟨c, hc, hvtail⟩ := hbranch
          have hv0 : b.headD true = false := by
            cases b with
            | nil => simp at hvlen
            | cons x xs => simpa using hvh
          obtain ⟨w, hw⟩ := ih hvlen hv0
          refine ⟨⟨c, hc⟩ :: w, ?_⟩
          rw [NFA.evalFrom_cons, ← nfaStepBits_eq_setToBits n a.tail ⟨c, hc⟩, ← hvtail]
          exact hw
    obtain ⟨w, hdisj⟩ := hpath (nfaSubsetSrc n) hrel.reflTransGen hsrc_len rfl
    rw [hsrc_set] at hdisj
    intro huniv
    have hmem : w ∈ n.language := by rw [mem_nfaUniversality_iff.mp huniv]; trivial
    rw [NFAInstance.mem_language_iff, NFA.mem_accepts] at hmem
    obtain ⟨q, hqa, hqe⟩ := hmem
    exact Set.disjoint_left.mp hdisj hqe hqa
  · intro hnotUniv
    have hex : ∃ w : List (Fin n.alphaSize), w ∉ n.language := by
      by_contra hall
      push Not at hall
      exact hnotUniv (mem_nfaUniversality_iff.mpr (Set.eq_univ_iff_forall.mpr hall))
    obtain ⟨w0, hw0⟩ := hex
    obtain ⟨w, hw, hwlen⟩ := exists_short_notMem_nfa n hw0
    classical
    have hwalk : ∀ (u : List Bool) (hu_len : u.length = n.numStates + 1)
        (hu0 : u.headD true = false) (v : List (Fin n.alphaSize)),
        ∃ u' : List Bool, u'.length = n.numStates + 1 ∧ u'.headD true = false ∧
          bitsToSet n.numStates u'.tail = n.toNFA.evalFrom (bitsToSet n.numStates u.tail) v ∧
          Relation.RelatesWithinSteps
            (fun a b => a.length = n.numStates + 1 ∧ b.length = n.numStates + 1 ∧
              nfaSubsetEdge n a b = true)
            u u' v.length := by
      intro u hu_len hu0 v
      induction v generalizing u with
      | nil =>
        exact ⟨u, hu_len, hu0, by simp, Relation.RelatesWithinSteps.refl u⟩
      | cons a v ih =>
        let next : List Bool := false :: nfaStepBits n u.tail a.val
        have hnext_len : next.length = n.numStates + 1 := by simp [next, nfaStepBits]
        have hedge : nfaSubsetEdge n u next = true := by
          simp only [nfaSubsetEdge, hu_len, hnext_len, decide_true, hu0, Bool.not_false,
            Bool.and_self, Bool.true_and, next, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.any_eq_true, List.mem_range]
          exact ⟨a.val, a.isLt, decide_eq_true rfl⟩
        obtain ⟨u', hu'len, hu'0, hu'set, hsteps⟩ := ih next hnext_len rfl
        refine ⟨u', hu'len, hu'0, ?_, ?_⟩
        · rw [hu'set, NFA.evalFrom_cons]
          congr 1
          exact nfaStepBits_eq_setToBits n u.tail a
        · have h1 := (Relation.RelatesWithinSteps.single ⟨hu_len, hnext_len, hedge⟩).trans hsteps
          simpa [Nat.add_comm] using h1
    obtain ⟨u', hu'len, hu'0, hu'set, hsteps⟩ := hwalk (nfaSubsetSrc n) hsrc_len rfl w
    rw [hsrc_set] at hu'set
    have hlast_edge : nfaSubsetEdge n u' (nfaSubsetDst n) = true := by
      unfold nfaSubsetEdge
      rw [hu'len, hdst_len, hu'0]
      simp only [nfaSubsetDst, List.headD_cons, ↓reduceIte, List.tail_cons, decide_true,
        Bool.not_false, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
      intro q hq
      by_cases hlt : q < n.numStates
      · simp only [hlt, decide_true, Bool.true_and, Nat.min_eq_right (Nat.le_of_lt hlt)]
        cases hb : u'.tail.getD q false with
        | false => decide
        | true =>
          exfalso
          apply hw
          rw [NFAInstance.mem_language_iff, NFA.mem_accepts]
          refine ⟨⟨q, hlt⟩, (n.mem_toNFA_accept _).mpr hq, ?_⟩
          rw [← hu'set]
          exact hb
      · simp [hlt]
    have hfull : Relation.RelatesWithinSteps
        (fun a b => a.length = n.numStates + 1 ∧ b.length = n.numStates + 1 ∧
          nfaSubsetEdge n a b = true)
        (nfaSubsetSrc n) (nfaSubsetDst n) (w.length + 1) :=
      hsteps.trans (Relation.RelatesWithinSteps.single ⟨hu'len, hdst_len, hlast_edge⟩)
    have hpow : w.length + 1 ≤ 2 ^ (n.numStates + 1) := by
      rw [Nat.pow_succ]; omega
    exact hfull.mono hpow

private theorem computableInPolyTime_nfaStepBits :
    ComputableInPolyTime (fun p : (NFAInstance × List Bool) × ℕ => nfaStepBits p.1.1 p.1.2 p.2)
      (encPair (encPair encNFA encBits) encUnary) encBits := by
  unfold nfaStepBits
  have hQ : ComputableInPolyTime
      (fun p : (NFAInstance × List Bool) × ℕ => p.1.1.numStates)
      (encPair (encPair encNFA encBits) encUnary) encUnary :=
    computableInPolyTime_nfa_numStates.comp (fst _ _).fst'
  refine mapToBitsWithInput (ComputableInPolyTime.range.comp hQ) ?_
  let encP := encPair (encPair (encPair encNFA encBits) encUnary) encUnary
  have htr : ComputableInPolyTime
      (fun r : ((NFAInstance × List Bool) × ℕ) × ℕ => r.1.1.1.trans)
      encP (encList (encPair encNat (encPair encNat encNat))) :=
    computableInPolyTime_nfa_trans.comp (fst _ _).fst'.fst'
  let encInnerPar := encPair encUnary (encPair encBits (encPair encNat encNat))
  refine anyWith
    (test := fun x : (ℕ × List Bool × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      decide (x.2.1 < x.1.1) && x.1.2.1.getD (min x.1.1 x.2.1) false &&
        (x.2.2.1 == x.1.2.2.1) && (x.2.2.2 == x.1.2.2.2))
    (par := fun r : ((NFAInstance × List Bool) × ℕ) × ℕ =>
      (r.1.1.1.numStates, r.1.1.2, r.1.2, r.2)) ?_
    ((hQ.comp (fst _ _)).prod
      (((fst _ _).fst'.snd').prod
        ((unary_to_binary.comp (fst _ _).snd').prod (unary_to_binary.comp (snd _ _))))) htr
  let encT := encPair encInnerPar (encPair encNat (encPair encNat encNat))
  have hQ' : ComputableInPolyTime
      (fun x : (ℕ × List Bool × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.1) encT encUnary := (fst _ _).fst'
  have hS' : ComputableInPolyTime
      (fun x : (ℕ × List Bool × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.1) encT encBits :=
    (fst _ _).snd'.fst'
  have ha' : ComputableInPolyTime
      (fun x : (ℕ × List Bool × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.2.1) encT encNat :=
    (fst _ _).snd'.snd'.fst'
  have hq' : ComputableInPolyTime
      (fun x : (ℕ × List Bool × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.2.2) encT encNat :=
    (fst _ _).snd'.snd'.snd'
  have ht1 : ComputableInPolyTime
      (fun x : (ℕ × List Bool × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.1) encT encNat := (snd _ _).fst'
  have ht2 : ComputableInPolyTime
      (fun x : (ℕ × List Bool × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.1) encT encNat := (snd _ _).snd'.fst'
  have ht3 : ComputableInPolyTime
      (fun x : (ℕ × List Bool × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.2) encT encNat := (snd _ _).snd'.snd'
  exact bool_and'
    (bool_and'
      (bool_and'
        (binary_lt' ht1 (unary_to_binary.comp hQ'))
        (bitsGetDWithInput hS' (binary_min_unary' hQ' ht1) false))
      (decide_eq' ht2 ha'))
    (decide_eq' ht3 hq')

private theorem computableInPolyTime_nfaSubsetEdge :
    ComputableInPolyTime
      (fun q : NFAInstance × List Bool × List Bool => nfaSubsetEdge q.1 q.2.1 q.2.2)
      (encEdgeArgs encNFA) encBool := by
  unfold nfaSubsetEdge encEdgeArgs
  let encIn := encPair encNFA (encPair encBits encBits)
  have hQ : ComputableInPolyTime (fun q : NFAInstance × List Bool × List Bool => q.1.numStates)
      encIn encUnary := computableInPolyTime_nfa_numStates.comp (fst _ _)
  have hQ1 := unary_add' hQ (const 1)
  have hu : ComputableInPolyTime (fun q : NFAInstance × List Bool × List Bool => q.2.1)
      encIn encBits := (snd _ _).fst'
  have hv : ComputableInPolyTime (fun q : NFAInstance × List Bool × List Bool => q.2.2)
      encIn encBits := (snd _ _).snd'
  have hulen : ComputableInPolyTime (fun q : NFAInstance × List Bool × List Bool => q.2.1.length)
      encIn encUnary := (length (enc := encBool) (encL := encBits)).comp hu
  have hvlen : ComputableInPolyTime (fun q : NFAInstance × List Bool × List Bool => q.2.2.length)
      encIn encUnary := (length (enc := encBool) (encL := encBits)).comp hv
  have huTail : ComputableInPolyTime (fun q : NFAInstance × List Bool × List Bool => q.2.1.tail)
      encIn encBits := (tail (encA := encBool) (encL := encBits)).comp hu
  have hvTail : ComputableInPolyTime (fun q : NFAInstance × List Bool × List Bool => q.2.2.tail)
      encIn encBits := (tail (encA := encBool) (encL := encBits)).comp hv
  have huHead :
      ComputableInPolyTime (fun q : NFAInstance × List Bool × List Bool => q.2.1.headD true)
      encIn encBool := (headD (encA := encBool) (encL := encBits) true).comp hu
  have hvHead :
      ComputableInPolyTime (fun q : NFAInstance × List Bool × List Bool => q.2.2.headD false)
      encIn encBool := (headD (encA := encBool) (encL := encBits) false).comp hv
  have hbranchTrue : ComputableInPolyTime
      (fun q : NFAInstance × List Bool × List Bool =>
        decide (q.2.2.tail = List.replicate q.1.numStates false) &&
          !(q.1.accept.any fun s =>
            decide (s < q.1.numStates) && q.2.1.tail.getD (min q.1.numStates s) false))
      encIn encBool := by
    refine bool_and' (decide_eq' hvTail ((bitsReplicate false).comp hQ)) ?_
    have hacc : ComputableInPolyTime (fun q : NFAInstance × List Bool × List Bool => q.1.accept)
        encIn (encList encNat) := computableInPolyTime_nfa_accept.comp (fst _ _)
    refine bool_not.comp (anyWith
      (test := fun x : (ℕ × List Bool) × ℕ =>
        decide (x.2 < x.1.1) && x.1.2.getD (min x.1.1 x.2) false)
      (par := fun q : NFAInstance × List Bool × List Bool => (q.1.numStates, q.2.1.tail)) ?_
      (hQ.prod huTail) hacc)
    exact bool_and'
      (binary_lt' (snd _ _) (unary_to_binary.comp (fst _ _).fst'))
      (bitsGetDWithInput (fst _ _).snd' (binary_min_unary' (fst _ _).fst' (snd _ _)) false)
  have hbranchFalse : ComputableInPolyTime
      (fun q : NFAInstance × List Bool × List Bool =>
        (List.range q.1.alphaSize).any fun a =>
          decide (q.2.2.tail = nfaStepBits q.1 q.2.1.tail a))
      encIn encBool := by
    have hrA : ComputableInPolyTime
        (fun q : NFAInstance × List Bool × List Bool => List.range q.1.alphaSize)
        encIn (encList encUnary) :=
      ComputableInPolyTime.range.comp (computableInPolyTime_nfa_alphaSize.comp (fst _ _))
    refine anyWith
      (test := fun x : (NFAInstance × List Bool × List Bool) × ℕ =>
        decide (x.1.2.2 = nfaStepBits x.1.1 x.1.2.1 x.2))
      (par := fun q : NFAInstance × List Bool × List Bool => (q.1, q.2.1.tail, q.2.2.tail)) ?_
      ((fst _ _).prod (huTail.prod hvTail)) hrA
    exact decide_eq' (fst _ _).snd'.snd'
      (computableInPolyTime_nfaStepBits.comp
        (((fst _ _).fst'.prod (fst _ _).snd'.fst').prod (snd _ _)))
  exact bool_and'
    (bool_and' (bool_and' (decide_eq' hulen hQ1) (decide_eq' hvlen hQ1)) (bool_not.comp huHead))
    (ComputableInPolyTime.ite' hvHead hbranchTrue hbranchFalse)

/-- `NFAUniversality` is in `PSPACE` (via Savitch's algorithm and complement closure). -/
theorem nfaUniversality_mem_PSPACE :
    NFAUniversality ∈ PSPACE encNFA := by
  have hQ1 : ComputableInPolyTime (fun n : NFAInstance => n.numStates + 1) encNFA encUnary :=
    unary_add' computableInPolyTime_nfa_numStates (const 1)
  have hsrc : ComputableInPolyTime nfaSubsetSrc encNFA encBits := by
    unfold nfaSubsetSrc
    have hbits : ComputableInPolyTime
        (fun n : NFAInstance => (List.range n.numStates).map fun q => n.start.any (· == q))
        encNFA encBits := by
      refine mapToBitsWithInput
        (ComputableInPolyTime.range.comp computableInPolyTime_nfa_numStates) ?_
      exact anyWith (decide_eq' (snd _ _) (fst _ _)) (unary_to_binary.comp (snd _ _))
        (computableInPolyTime_nfa_start.comp (fst _ _))
    exact bitsAppend (const [false]) hbits |>.of_enc_eq fun _ => rfl
  have hdst : ComputableInPolyTime nfaSubsetDst encNFA encBits := by
    unfold nfaSubsetDst
    exact (bitsAppend (const [true])
      ((bitsReplicate false).comp computableInPolyTime_nfa_numStates)).of_enc_eq fun _ => rfl
  have hin : ComputableInPolyTime
      (fun n : NFAInstance => (n, n.numStates + 1, n.numStates + 1, nfaSubsetSrc n, nfaSubsetDst n))
      encNFA (encArgs encNFA) :=
    id'.prod (hQ1.prod (hQ1.prod (hsrc.prod hdst)))
  obtain ⟨t, s, hs, hcomp⟩ := exists_polyBounded_space_savitch computableInPolyTime_nfaSubsetEdge
    hin (fun n => by simp [nfaSubsetSrc]) (fun n => by simp [nfaSubsetDst])
  have hcompl : NFAUniversalityᶜ ∈ PSPACE encNFA :=
    mem_PSPACE_of_computableInTimeAndSpace hs hcomp fun n => (savitch_nfaSubsetEdge_iff n).symm
  simpa using compl_mem_PSPACE hcompl

/-! ### Part 2: `NFAPangramCover ∈ PSPACE` -/

/-- Polynomial-size NFA recognizing `P_Σᶜ = ⋃_{a ∈ Σ} (Σ \ {a})*` (`main.tex:322-324`). -/
@[expose] def nonPangramNFA (a : ℕ) : NFAInstance where
  alphaSize := a
  numStates := a
  start := List.range a
  accept := List.range a
  trans := (List.range a).flatMap fun q =>
    ((List.range a).filter (fun c => decide (c ≠ q))).map fun c => (q, c, q)

/-- `(nonPangramNFA a).language = (pangramLanguage (Fin a))ᶜ`. -/
theorem nonPangramNFA_language (a : ℕ) :
    (nonPangramNFA a).language = (pangramLanguage (Fin a))ᶜ := by
  have heval : ∀ (q : Fin (nonPangramNFA a).numStates) (w : List (Fin (nonPangramNFA a).alphaSize)),
      (nonPangramNFA a).toNFA.evalFrom {q} w =
        if q.val ∈ w.map Fin.val then ∅ else {q} := by
    intro q w
    induction w with
    | nil => simp
    | cons c w ih =>
      rw [NFA.evalFrom_cons]
      have hstep : (nonPangramNFA a).toNFA.stepSet {q} c =
          if c.val = q.val then ∅ else {q} := by
        refine Set.ext fun q' => ?_
        rw [NFA.mem_stepSet]
        simp only [Set.mem_singleton_iff, exists_eq_left]
        refine ((nonPangramNFA a).mem_toNFA_step q q' c).trans ?_
        simp only [nonPangramNFA, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
        by_cases hcq : c.val = q.val
        · simp only [hcq, ↓reduceIte]
          constructor
          · rintro ⟨q0, _, c0, ⟨_, hne⟩, h1, h2, _⟩
            exact hne (h2.trans h1.symm)
          · intro h; exact h.elim
        · simp only [hcq, ↓reduceIte]
          constructor
          · rintro ⟨q0, _, c0, ⟨_, _⟩, h1, _, h3⟩
            exact Fin.ext (h3.symm.trans h1)
          · intro hq'
            have hqeq : q' = q := Set.mem_singleton_iff.mp hq'
            subst hqeq
            exact ⟨q'.val, q'.isLt, c.val, ⟨c.isLt, hcq⟩, rfl, rfl, rfl⟩
      rw [hstep]
      by_cases hcq : c.val = q.val
      · simp only [hcq, ↓reduceIte, List.map_cons, List.mem_cons, true_or]
        have hempty : ∀ u : List (Fin (nonPangramNFA a).alphaSize),
            (nonPangramNFA a).toNFA.evalFrom ∅ u = ∅ := by
          intro u
          induction u with
          | nil => rfl
          | cons d ds ihu =>
            rw [NFA.evalFrom_cons]
            have hs0 : (nonPangramNFA a).toNFA.stepSet ∅ d = ∅ := by
              ext x; simp
            rw [hs0]; exact ihu
        exact hempty w
      · simp only [hcq, ↓reduceIte, ih, List.map_cons, List.mem_cons, Ne.symm hcq, false_or]
  have hmem_evalFrom : ∀ {α σ : Type} (M : NFA α σ) (S : Set σ) (w : List α) (q : σ),
      q ∈ M.evalFrom S w ↔ ∃ s ∈ S, q ∈ M.evalFrom {s} w := by
    intro α σ M S w q
    rw [NFA.evalFrom_eq_biUnion_singleton]
    simp only [Set.mem_iUnion, exists_prop]
  refine Set.ext fun (w : List (Fin a)) => ?_
  have hL : (w : List (Fin (nonPangramNFA a).alphaSize)) ∈ (nonPangramNFA a).language ↔
      ∃ qf ∈ (nonPangramNFA a).toNFA.accept,
        qf ∈ (nonPangramNFA a).toNFA.evalFrom (nonPangramNFA a).toNFA.start w :=
    ((nonPangramNFA a).mem_language_iff w).trans
      (NFA.mem_accepts (M := (nonPangramNFA a).toNFA) (x := w))
  have hR : w ∉ pangramLanguage (Fin a) ↔ ∃ q : Fin a, q ∉ w := by
    rw [mem_pangramLanguage_iff, not_forall]
  refine hL.trans (Iff.trans ?_ hR.symm)
  constructor
  · rintro ⟨qf, _, hqfe⟩
    obtain ⟨q, _, hqfe'⟩ :=
      (hmem_evalFrom (nonPangramNFA a).toNFA (nonPangramNFA a).toNFA.start w qf).mp hqfe
    have hqfe'' : qf ∈ if q.val ∈ (w : List (Fin (nonPangramNFA a).alphaSize)).map Fin.val
        then (∅ : Set (Fin (nonPangramNFA a).numStates)) else {q} :=
      heval q w ▸ hqfe'
    by_cases hmem : q.val ∈ w.map Fin.val
    · have : q.val ∈ (w : List (Fin (nonPangramNFA a).alphaSize)).map Fin.val := hmem
      simp only [this, ↓reduceIte] at hqfe''
      exact hqfe''.elim
    · refine ⟨⟨q.val, q.isLt⟩, fun h => hmem (List.mem_map.mpr ⟨⟨q.val, q.isLt⟩, h, rfl⟩)⟩
  · rintro ⟨q, hnot⟩
    let q_n : Fin (nonPangramNFA a).numStates := ⟨q.val, q.isLt⟩
    refine ⟨q_n, ?_, ?_⟩
    · refine ((nonPangramNFA a).mem_toNFA_accept q_n).mpr ?_
      simp [nonPangramNFA, q_n, q.isLt]
    · have hqs : q_n ∈ (nonPangramNFA a).toNFA.start :=
        ((nonPangramNFA a).mem_toNFA_start q_n).mpr (by simp [nonPangramNFA, q_n, q.isLt])
      refine (hmem_evalFrom (nonPangramNFA a).toNFA (nonPangramNFA a).toNFA.start w q_n).mpr
        ⟨q_n, hqs, ?_⟩
      have hnotm : q_n.val ∉ (w : List (Fin (nonPangramNFA a).alphaSize)).map Fin.val := by
        intro hm
        obtain ⟨c, hcw, hceq⟩ := List.mem_map.mp hm
        have hce : (⟨c.val, c.isLt⟩ : Fin a) = q := Fin.ext hceq
        exact hnot (hce ▸ (hcw : (⟨c.val, c.isLt⟩ : Fin a) ∈ w))
      have hmem_if : q_n ∈ if q_n.val ∈ (w : List (Fin (nonPangramNFA a).alphaSize)).map Fin.val
          then (∅ : Set (Fin (nonPangramNFA a).numStates)) else {q_n} := by
        simp only [hnotm, ↓reduceIte, Set.mem_singleton_iff]
      exact (heval q_n w).symm ▸ hmem_if

/-- `nonPangramNFA` is computable in polynomial time from unary `a`. -/
@[fun_prop]
theorem computableInPolyTime_nonPangramNFA :
    ComputableInPolyTime nonPangramNFA encUnary encNFA := by
  unfold nonPangramNFA
  have hrange : ComputableInPolyTime (fun a : ℕ => List.range a) encUnary (encList encNat) :=
    ((map unary_to_binary).comp ComputableInPolyTime.range).of_enc_eq fun _ => by simp
  have htr : ComputableInPolyTime
      (fun a : ℕ => (List.range a).flatMap fun q =>
        ((List.range a).filter (fun c => decide (c ≠ q))).map fun c => (q, c, q))
      encUnary (encList (encPair encNat (encPair encNat encNat))) := by
    refine flatMapWithInput ComputableInPolyTime.range ?_
    have hpred : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 ≠ p.1))
        (encPair encUnary encUnary) encBool :=
      (bool_not.comp (unary_beq (snd _ _) (fst _ _))).of_enc_eq fun p => by
        dsimp [Function.comp]
        by_cases h : p.2 = p.1 <;> simp [h]
    have hrl : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1)
        (encPair encUnary encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp (fst _ _)
    have hfilt : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range p.1).filter (fun c => decide (c ≠ p.2)))
        (encPair encUnary encUnary) (encList encUnary) :=
      filterWith (test := fun p : ℕ × ℕ => decide (p.2 ≠ p.1)) hpred (snd _ _) hrl
    refine mapWith (f := fun x : ℕ × ℕ => (x.1, x.2, x.1)) (par := Prod.snd) ?_ (snd _ _) hfilt
    exact (unary_to_binary.comp (fst _ _)).prod
      ((unary_to_binary.comp (snd _ _)).prod (unary_to_binary.comp (fst _ _)))
  exact computableInPolyTime_nfa_mk id' id' hrange hrange htr

/-- Reduction `N ↦ N ∪ P_Σᶜ` from `NFAPangramCover` to `NFAUniversality` (`main.tex:321-326`). -/
@[expose] def nfaCoverToUniv (n : NFAInstance) : NFAInstance :=
  n.union (nonPangramNFA n.alphaSize)

/-- `NFAPangramCover` reduces in polynomial time to `NFAUniversality`. -/
theorem polyTimeReducible_nfaPangramCover_nfaUniversality :
    PolyTimeReducible encNFA encNFA NFAPangramCover NFAUniversality := by
  refine ⟨nfaCoverToUniv,
    computableInPolyTime_nfa_union.comp
      (id'.prod (computableInPolyTime_nonPangramNFA.comp computableInPolyTime_nfa_alphaSize)),
    fun n => ?_⟩
  rw [mem_nfaPangramCover_iff, mem_nfaUniversality_iff]
  change pangramLanguage (Fin n.alphaSize) ⊆ n.language ↔
    (n.union (nonPangramNFA n.alphaSize)).language = Set.univ
  rw [n.union_language (nonPangramNFA n.alphaSize) rfl, nonPangramNFA_language]
  constructor
  · intro hsub
    refine Set.eq_univ_iff_forall.mpr fun w => ?_
    by_cases hw : w ∈ pangramLanguage (Fin n.alphaSize)
    · exact Or.inl (hsub hw)
    · exact Or.inr hw
  · intro huniv w hw
    have hmem : w ∈ n.language ∪ (pangramLanguage (Fin n.alphaSize))ᶜ := by rw [huniv]; trivial
    exact hmem.resolve_right (not_not.mpr hw)

/-- `NFAPangramCover ∈ PSPACE encNFA` (Theorem 4.2, `main.tex:321-326`). -/
theorem nfaPangramCover_mem_PSPACE :
    NFAPangramCover ∈ PSPACE encNFA :=
  PolyTimeReducible.mem_PSPACE polyTimeReducible_nfaPangramCover_nfaUniversality
    nfaUniversality_mem_PSPACE

end Papers.arxiv_1512_08168
