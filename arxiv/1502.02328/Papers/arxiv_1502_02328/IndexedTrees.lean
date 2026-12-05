module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Graehl, "Context-free Algorithms",
   arXiv:1502.02328, https://arxiv.org/abs/1502.02328. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1502_02328.Trees

import Mathlib.Data.List.Induction
import Mathlib.Data.List.Zip

/-!
# Indexed Trees $T_\Sigma(X)$ and Nonterminal Yields

This module formalizes indexed ordered trees $T_\Sigma(X)$
(`main.tex`, Section 2.3, lines 202–203 and 316, `arXiv:1502.02328`):

- `LabeledTree.IsIndexedTree`: trees in $T_\Sigma(X)$ where only leaves may carry labels from $X$.
- `LabeledTree.indexedEmptyEquiv`: the canonical bijection $T_\Sigma(\emptyset) \simeq T_\Sigma$.
- `LabeledTree.nontermPaths` and `LabeledTree.yieldN`: left-to-right nonterminal leaf paths and
  yields, ordered strictly by `pathLex` and pairwise prefix-independent.
- `LabeledTree.unwrapTerminal` and substitution invariance lemmas used by weighted regular tree
  grammars.
-/

public section

namespace Papers.arxiv_1502_02328

universe u v w

namespace LabeledTree

private theorem flatMap_attach_eq' {γ : Type u} {δ : Type v} (l : List γ) (f : γ → List δ) :
    l.attach.flatMap (fun x ↦ f x.1) = l.flatMap f := by
  rw [List.flatMap, List.flatMap, List.map_attach_eq_pmap]
  exact congrArg List.flatten (List.pmap_eq_map _)

private theorem mem_of_mem_zipIdx_one' {γ : Type u} {l : List γ} {x : γ} {i : ℕ}
    (h : (x, i) ∈ l.zipIdx 1) : x ∈ l ∧ 1 ≤ i ∧ l[i - 1]? = some x := by
  rcases List.getElem_of_mem h with ⟨k, hk, hget⟩
  have hk' : k < l.length := by simpa using hk
  rw [List.getElem_zipIdx] at hget
  rcases Prod.mk.inj hget with ⟨rfl, rfl⟩
  refine ⟨List.getElem_mem hk', by omega, ?_⟩
  have hsub : 1 + k - 1 = k := by omega
  rw [hsub, List.getElem?_eq_getElem hk']

private theorem mem_zipIdx_one_of_getElem?' {γ : Type u} {l : List γ} {x : γ} {k : ℕ}
    (h : l[k]? = some x) : (x, k + 1) ∈ l.zipIdx 1 := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hk, rfl⟩
  have hk' : k < (l.zipIdx 1).length := by simpa using hk
  have hget : (l.zipIdx 1)[k] = (l[k], k + 1) := by
    rw [List.getElem_zipIdx]
    exact Prod.ext rfl (Nat.add_comm 1 k)
  rw [← hget]
  exact List.getElem_mem hk'

/-- Predicate expressing that `t ∈ T_Σ(X)`: only leaves may carry labels from `X`
(`main.tex:202-203`). -/
def IsIndexedTree {T : Type u} {X : Type v} : LabeledTree (T ⊕ X) → Prop
  | .node (.inl _) cs => ∀ c ∈ cs, IsIndexedTree c
  | .node (.inr _) cs => cs = []

/-- An internal/terminal node is indexed iff all its children are indexed. -/
@[simp]
theorem isIndexedTree_inl {T : Type u} {X : Type v} (a : T)
    (cs : List (LabeledTree (T ⊕ X))) :
    IsIndexedTree (node (.inl a) cs) ↔ ∀ c ∈ cs, IsIndexedTree c := by
  rw [IsIndexedTree]

/-- A nonterminal/variable node is indexed iff it is a leaf. -/
@[simp]
theorem isIndexedTree_inr {T : Type u} {X : Type v} (x : X)
    (cs : List (LabeledTree (T ⊕ X))) :
    IsIndexedTree (node (.inr x) cs) ↔ cs = [] := by
  rw [IsIndexedTree]

/-- A nonterminal leaf is always indexed. -/
@[simp]
theorem isIndexedTree_leaf_inr {T : Type u} {X : Type v} (x : X) :
    IsIndexedTree (leaf (.inr x) : LabeledTree (T ⊕ X)) := by
  rw [leaf_eq_node, isIndexedTree_inr]

/-- Every pure terminal tree `t.map Sum.inl` is indexed. -/
theorem isIndexedTree_map_inl {T : Type u} {X : Type v} (t : LabeledTree T) :
    IsIndexedTree (t.map (Sum.inl : T → T ⊕ X)) := by
  cases t with
  | node a cs =>
    rw [map_node, isIndexedTree_inl]
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    exact isIndexedTree_map_inl c'
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc'
  simp_wf
  omega

/-- Unwrap an `Empty`-indexed tree to a plain `LabeledTree T`. -/
private def unwrapEmpty {T : Type u} : LabeledTree (T ⊕ Empty) → LabeledTree T
  | .node (.inl a) cs => .node a (cs.attach.map fun ⟨c, _⟩ ↦ unwrapEmpty c)
  | .node (.inr e) _ => Empty.elim e

private theorem map_inl_unwrapEmpty {T : Type u} (u : LabeledTree (T ⊕ Empty)) :
    (unwrapEmpty u).map Sum.inl = u := by
  cases u with
  | node lbl cs =>
    cases lbl with
    | inr e => exact Empty.elim e
    | inl a =>
      unfold unwrapEmpty
      rw [map_node, List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map]
      congr 1
      have h : cs.map (map Sum.inl ∘ unwrapEmpty) = cs.map id := by
        apply List.map_congr_left
        intro c hc
        exact map_inl_unwrapEmpty c
      simpa using h
termination_by sizeOf u
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

private theorem unwrapEmpty_map_inl {T : Type u} (u : LabeledTree T) :
    unwrapEmpty (u.map Sum.inl) = u := by
  cases u with
  | node a cs =>
    rw [map_node]
    unfold unwrapEmpty
    rw [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map]
    congr 1
    have h : cs.map (unwrapEmpty ∘ map Sum.inl) = cs.map id := by
      apply List.map_congr_left
      intro c hc
      exact unwrapEmpty_map_inl c
    simpa using h
termination_by sizeOf u
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

/-- Canonical bijection $T_\Sigma(\emptyset) \simeq T_\Sigma$ (`main.tex:203`). -/
def indexedEmptyEquiv (T : Type u) :
    { t : LabeledTree (T ⊕ Empty) // t.IsIndexedTree } ≃ LabeledTree T where
  toFun t := unwrapEmpty t.1
  invFun t := ⟨t.map Sum.inl, isIndexedTree_map_inl t⟩
  left_inv t := Subtype.ext (map_inl_unwrapEmpty t.1)
  right_inv t := unwrapEmpty_map_inl t

/-- Left-to-right list of `(path, nonterminal)` pairs at `Sum.inr` leaves of an indexed tree. -/
def nontermPaths {T : Type u} {N : Type v} : LabeledTree (T ⊕ N) → List (TreePath × N)
  | .node (.inr n) [] => [([], n)]
  | .node (.inr _) (_ :: _) => []
  | .node (.inl _) cs =>
    (cs.zipIdx 1).attach.flatMap fun ⟨⟨c, i⟩, _h⟩ ↦
      c.nontermPaths.map fun ⟨p, n⟩ ↦ (i :: p, n)
termination_by t => sizeOf t
decreasing_by
  have hmem : c ∈ cs := (mem_of_mem_zipIdx_one' _h).1
  have hlt := List.sizeOf_lt_of_mem hmem
  simp_wf
  omega

/-- Equation lemma for `nontermPaths` on `.node (.inl a) cs`. -/
theorem nontermPaths_inl {T : Type u} {N : Type v} (a : T)
    (cs : List (LabeledTree (T ⊕ N))) :
    (node (.inl a) cs).nontermPaths =
      (cs.zipIdx 1).flatMap fun ci ↦ ci.1.nontermPaths.map fun pn ↦ (ci.2 :: pn.1, pn.2) := by
  rw [nontermPaths]
  exact flatMap_attach_eq' (cs.zipIdx 1) fun ci ↦
    ci.1.nontermPaths.map fun pn ↦ (ci.2 :: pn.1, pn.2)

/-- `nontermPaths` of a nonterminal leaf. -/
@[simp]
theorem nontermPaths_inr_leaf {T : Type u} {N : Type v} (n : N) :
    (leaf (.inr n) : LabeledTree (T ⊕ N)).nontermPaths = [([], n)] := by
  rw [leaf_eq_node, nontermPaths]

/-- `yield_N(t)`: left-to-right list of nonterminal leaves of `t ∈ T_Σ(N)` (`main.tex:316, 435`). -/
@[expose]
def yieldN {T : Type u} {N : Type v} (t : LabeledTree (T ⊕ N)) : List N :=
  t.nontermPaths.map Prod.snd

/-- Expresses `t.yieldN` as `t.nontermPaths.map Prod.snd`. -/
theorem yieldN_eq_map_snd {T : Type u} {N : Type v} (t : LabeledTree (T ⊕ N)) :
    t.yieldN = t.nontermPaths.map Prod.snd := rfl

/-- The length of `t.yieldN` equals the length of `t.nontermPaths`. -/
@[simp]
theorem length_yieldN {T : Type u} {N : Type v} (t : LabeledTree (T ⊕ N)) :
    t.yieldN.length = t.nontermPaths.length :=
  List.length_map ..

/-- A terminal leaf has empty nonterminal yield. -/
@[simp]
theorem yieldN_inl_nil {T : Type u} {N : Type v} (a : T) :
    (node (.inl a) ([] : List (LabeledTree (T ⊕ N)))).yieldN = [] := by
  simp [yieldN, nontermPaths_inl]

/-- `nontermPaths` of a terminal-only tree `t.map Sum.inl` is empty. -/
@[simp]
theorem nontermPaths_map_inl {T : Type u} {N : Type v} (t : LabeledTree T) :
    (t.map (Sum.inl : T → T ⊕ N)).nontermPaths = [] := by
  cases t with
  | node a cs =>
    rw [map_node, nontermPaths_inl, List.flatMap_eq_nil_iff]
    intro ci hci
    have hc : ci.1 ∈ cs.map (map Sum.inl) := (mem_of_mem_zipIdx_one' hci).1
    rw [List.mem_map] at hc
    rcases hc with ⟨c', hc', heq⟩
    rw [← heq, nontermPaths_map_inl c']
    rfl
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc'
  simp_wf
  omega

/-- `yieldN` of a terminal-only tree is `[]`. -/
@[simp]
theorem yieldN_map_inl {T : Type u} {N : Type v} (t : LabeledTree T) :
    (t.map (Sum.inl : T → T ⊕ N)).yieldN = [] := by
  simp [yieldN]

/-- Characterization of membership in `nontermPaths` for an indexed tree. -/
theorem mem_nontermPaths_iff {T : Type u} {N : Type v} :
    ∀ {t : LabeledTree (T ⊕ N)}, t.IsIndexedTree → ∀ (p : TreePath) (n : N),
    (p, n) ∈ t.nontermPaths ↔ p ∈ t.paths ∧ t.labelAt p = some (.inr n)
  | .node (.inr m) cs, ht, p, n => by
      rw [isIndexedTree_inr] at ht
      subst ht
      cases p with
      | nil =>
        change ([], n) ∈ (leaf (.inr m) : LabeledTree (T ⊕ N)).nontermPaths ↔ _
        simp [labelAt, paths_node, eq_comm]
      | cons i p' =>
        change (i :: p', n) ∈ (leaf (.inr m) : LabeledTree (T ⊕ N)).nontermPaths ↔ _
        simp only [nontermPaths_inr_leaf, List.mem_singleton, Prod.mk.injEq, List.cons_ne_nil,
          false_and, false_iff, not_and]
        intro hp
        rw [mem_paths_iff_isSome_subtree] at hp
        cases i <;> simp at hp
  | .node (.inl a) cs, ht, p, n => by
      rw [isIndexedTree_inl] at ht
      rw [nontermPaths_inl, List.mem_flatMap]
      cases p with
      | nil => simp
      | cons i p' =>
        cases i with
        | zero =>
          constructor
          · rintro ⟨ci, hci, hmem⟩
            rw [List.mem_map] at hmem
            rcases hmem with ⟨pn, _, heq⟩
            have hpos : 1 ≤ ci.2 := (mem_of_mem_zipIdx_one' hci).2.1
            have hzero : ci.2 = 0 := (List.cons.inj (Prod.mk.inj heq).1).1
            omega
          · rintro ⟨hp, _⟩
            rw [mem_paths_iff_isSome_subtree] at hp
            simp at hp
        | succ k =>
          simp only [mem_paths_iff_isSome_subtree, labelAt_succ_cons, subtree_succ_cons]
          constructor
          · rintro ⟨ci, hci, hmem⟩
            rw [List.mem_map] at hmem
            rcases hmem with ⟨⟨q, m⟩, hqm, heq⟩
            rcases Prod.mk.inj heq with ⟨hpq, rfl⟩
            rcases List.cons.inj hpq with ⟨hjk, rfl⟩
            have hget : cs[k]? = some ci.1 := by
              have := (mem_of_mem_zipIdx_one' hci).2.2
              rw [hjk] at this
              simpa using this
            have hc : ci.1 ∈ cs := (mem_of_mem_zipIdx_one' hci).1
            have ih := (mem_nontermPaths_iff (ht ci.1 hc) q m).mp hqm
            rw [hget, Option.bind_some]
            exact ⟨(mem_paths_iff_isSome_subtree ci.1 q).mp ih.1, ih.2⟩
          · rintro ⟨hsome, hlbl⟩
            cases hget : cs[k]? with
            | none => simp [hget] at hsome
            | some c =>
              rw [hget, Option.bind_some] at hsome hlbl
              have hc : c ∈ cs := by
                rcases List.getElem?_eq_some_iff.mp hget with ⟨hk, rfl⟩
                exact List.getElem_mem hk
              have hmem := (mem_nontermPaths_iff (ht c hc) p' n).mpr
                ⟨(mem_paths_iff_isSome_subtree c p').mpr hsome, hlbl⟩
              refine ⟨(c, k + 1), mem_zipIdx_one_of_getElem?' hget, ?_⟩
              rw [List.mem_map]
              exact ⟨(p', n), hmem, rfl⟩
termination_by t _ _ _ => sizeOf t
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem hc
    simp_wf
    omega
  · have hlt := List.sizeOf_lt_of_mem hc
    simp_wf
    omega

/-- The paths in `t.nontermPaths` are strictly increasing in `pathLex` and pairwise
prefix-independent. -/
theorem pairwise_nontermPaths {T : Type u} {N : Type v} (t : LabeledTree (T ⊕ N)) :
    t.nontermPaths.Pairwise (fun x y ↦ pathLex x.1 y.1 ∧ ¬ x.1 <+: y.1 ∧ ¬ y.1 <+: x.1) := by
  cases t with
  | node lbl cs =>
    cases lbl with
    | inr n =>
      cases cs with
      | nil =>
        change (leaf (.inr n) : LabeledTree (T ⊕ N)).nontermPaths.Pairwise _
        simp
      | cons c cs' =>
        rw [nontermPaths]
        simp
    | inl a =>
      rw [nontermPaths_inl, List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro ci hci
        have hc : ci.1 ∈ cs := (mem_of_mem_zipIdx_one' hci).1
        rw [List.pairwise_map]
        refine (pairwise_nontermPaths ci.1).imp ?_
        intro x y ⟨hlex, hnp₁, hnp₂⟩
        exact ⟨List.Lex.cons hlex,
          fun h ↦ hnp₁ (List.cons_prefix_cons.mp h).2,
          fun h ↦ hnp₂ (List.cons_prefix_cons.mp h).2⟩
      · have hpw : (cs.zipIdx 1).Pairwise (fun x y ↦ x.2 < y.2) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp [List.getElem_zipIdx, hij]
        refine hpw.imp ?_
        intro x y hxy p hp q hq
        rw [List.mem_map] at hp hq
        rcases hp with ⟨p', _, rfl⟩
        rcases hq with ⟨q', _, rfl⟩
        refine ⟨List.Lex.rel hxy, ?_, ?_⟩
        · intro h
          have heq := (List.cons_prefix_cons.mp h).1
          omega
        · intro h
          have heq := (List.cons_prefix_cons.mp h).1
          omega
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

/-- Unwrap a purely terminal indexed tree (`nontermPaths = []`) into `LabeledTree T`. -/
def unwrapTerminal {T : Type u} {N : Type v} :
    (t : LabeledTree (T ⊕ N)) → t.IsIndexedTree → t.nontermPaths = [] → LabeledTree T
  | .node (.inl a) cs, ht, hnt =>
    .node a (cs.attach.map fun ⟨c, hc⟩ ↦
      unwrapTerminal c ((isIndexedTree_inl a cs).mp ht c hc) (by
        rw [nontermPaths_inl, List.flatMap_eq_nil_iff] at hnt
        rcases List.getElem_of_mem hc with ⟨k, hk, rfl⟩
        have hmem : (cs[k], k + 1) ∈ cs.zipIdx 1 :=
          mem_zipIdx_one_of_getElem?' (List.getElem?_eq_getElem hk)
        exact List.map_eq_nil_iff.mp (hnt _ hmem)))
  | .node (.inr n) [], _, hnt =>
    False.elim (by
      have h1 : (node (.inr n) [] : LabeledTree (T ⊕ N)).nontermPaths = [([], n)] :=
        nontermPaths_inr_leaf n
      rw [h1] at hnt
      exact List.cons_ne_nil _ _ hnt)
  | .node (.inr _) (_ :: _), ht, _ =>
    False.elim (by rw [isIndexedTree_inr] at ht; exact List.cons_ne_nil _ _ ht)
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

/-- Mapping `Sum.inl` over `unwrapTerminal` recovers the original tree. -/
theorem map_inl_unwrapTerminal {T : Type u} {N : Type v} :
    ∀ (t : LabeledTree (T ⊕ N)) (ht : t.IsIndexedTree) (hnt : t.nontermPaths = []),
    (unwrapTerminal t ht hnt).map Sum.inl = t
  | .node (.inr n) [], _, hnt => by
    have h1 : (node (.inr n) [] : LabeledTree (T ⊕ N)).nontermPaths = [([], n)] :=
      nontermPaths_inr_leaf n
    rw [h1] at hnt
    exact (List.cons_ne_nil _ _ hnt).elim
  | .node (.inr _) (_ :: _), ht, _ => by
    rw [isIndexedTree_inr] at ht
    exact (List.cons_ne_nil _ _ ht).elim
  | .node (.inl a) cs, ht, hnt => by
    rw [unwrapTerminal, map_node, List.map_map]
    congr 1
    have h : (cs.attach.map fun x ↦
        (unwrapTerminal x.1 ((isIndexedTree_inl a cs).mp ht x.1 x.2)
          (by
            rw [nontermPaths_inl, List.flatMap_eq_nil_iff] at hnt
            rcases List.getElem_of_mem x.2 with ⟨k, hk, heq⟩
            have hmem : (cs[k], k + 1) ∈ cs.zipIdx 1 :=
              mem_zipIdx_one_of_getElem?' (List.getElem?_eq_getElem hk)
            rw [← heq]
            exact List.map_eq_nil_iff.mp (hnt _ hmem))).map Sum.inl) =
        cs.attach.map Subtype.val := by
      apply List.map_congr_left
      intro x _
      exact map_inl_unwrapTerminal x.1 _ _
    have hval : cs.attach.map Subtype.val = cs := by
      rw [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_id']
    simpa only [Function.comp_def] using h.trans hval
termination_by t _ _ => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem x.2
  simp_wf
  omega

/-- `subst` preserves `IsIndexedTree` when the replacement is indexed. -/
theorem isIndexedTree_subst {T : Type u} {N : Type v} {t s : LabeledTree (T ⊕ N)}
    (ht : t.IsIndexedTree) (hs : s.IsIndexedTree) (p : TreePath) :
    (t.subst p s).IsIndexedTree := by
  induction p generalizing t with
  | nil =>
    rw [subst_nil]
    exact hs
  | cons i p' ih =>
    cases i with
    | zero =>
      rw [subst_zero_cons]
      exact ht
    | succ k =>
      cases t with
      | node lbl cs =>
        cases lbl with
        | inr n =>
          rw [isIndexedTree_inr] at ht
          subst ht
          rw [subst_succ_cons_eq_node, isIndexedTree_inr]
          apply List.eq_nil_of_length_eq_zero
          simp
        | inl a =>
          rw [isIndexedTree_inl] at ht
          rw [subst_succ_cons_eq_node, isIndexedTree_inl]
          intro c hc
          rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
          have hj' : j < cs.length := by simpa using hj
          by_cases hjk : j = k
          · subst hjk
            have hget := children_subst_succ_cons_getElem?_eq (.inl a) cs j p' s
            rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.map_some,
              Option.some.injEq] at hget
            rw [hget]
            exact ih (ht cs[j] (List.getElem_mem hj'))
          · have hget := children_subst_succ_cons_getElem?_ne (.inl a) cs hjk p' s
            rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
              Option.some.injEq] at hget
            rw [hget]
            exact ht cs[j] (List.getElem_mem hj')

/-- Substituting a nonterminal leaf with itself leaves an indexed tree unchanged. -/
theorem subst_leaf_inr_self {T : Type u} {N : Type v} {t : LabeledTree (T ⊕ N)}
    (ht : t.IsIndexedTree) {p : TreePath} {n : N}
    (hp : p ∈ t.paths) (hlbl : t.labelAt p = some (.inr n)) :
    t.subst p (.leaf (.inr n)) = t := by
  induction p generalizing t with
  | nil =>
    cases t with
    | node lbl cs =>
      simp only [labelAt_nil, root_node, Option.some.injEq] at hlbl
      subst hlbl
      rw [isIndexedTree_inr] at ht
      subst ht
      exact subst_nil _ _
  | cons i p' ih =>
    cases i with
    | zero =>
      rw [mem_paths_iff_isSome_subtree] at hp
      simp at hp
    | succ k =>
      cases t with
      | node lbl cs =>
        rw [mem_paths_iff_isSome_subtree, subtree_succ_cons] at hp
        cases hget : cs[k]? with
        | none => simp [hget] at hp
        | some c =>
          rw [hget, Option.bind_some] at hp
          simp only [labelAt_succ_cons, hget, Option.bind_some] at hlbl
          have hc : c ∈ cs := by
            rcases List.getElem?_eq_some_iff.mp hget with ⟨hk, rfl⟩
            exact List.getElem_mem hk
          have hct : c.IsIndexedTree := by
            cases lbl with
            | inr m =>
              rw [isIndexedTree_inr] at ht
              subst ht
              simp at hc
            | inl a => exact (isIndexedTree_inl a cs).mp ht c hc
          rw [subst_succ_cons_eq_node]
          congr 1
          apply List.ext_getElem?
          intro j
          by_cases hjk : j = k
          · subst hjk
            rw [children_subst_succ_cons_getElem?_eq, hget, Option.map_some]
            congr 1
            exact ih hct ((mem_paths_iff_isSome_subtree c p').mpr hp) hlbl
          · rw [children_subst_succ_cons_getElem?_ne _ _ hjk]

/-- Subtree at `p` of an indexed tree whose label at `p` is `Sum.inr n` is `.leaf (.inr n)`. -/
theorem subtree_eq_leaf_of_labelAt_inr {T : Type u} {N : Type v} {t : LabeledTree (T ⊕ N)}
    (ht : t.IsIndexedTree) {p : TreePath} {n : N} (hlbl : t.labelAt p = some (.inr n)) :
    t.subtree p = some (.leaf (.inr n)) := by
  induction p generalizing t with
  | nil =>
    cases t with
    | node lbl cs =>
      simp only [labelAt_nil, root_node, Option.some.injEq] at hlbl
      subst hlbl
      rw [isIndexedTree_inr] at ht
      subst ht
      exact subtree_nil _
  | cons i p' ih =>
    cases i with
    | zero => simp at hlbl
    | succ k =>
      cases t with
      | node lbl cs =>
        simp only [labelAt_succ_cons] at hlbl
        cases hget : cs[k]? with
        | none => simp [hget] at hlbl
        | some c =>
          rw [hget, Option.bind_some] at hlbl
          have hc : c ∈ cs := by
            rcases List.getElem?_eq_some_iff.mp hget with ⟨hk, rfl⟩
            exact List.getElem_mem hk
          have hct : c.IsIndexedTree := by
            cases lbl with
            | inr m =>
              rw [isIndexedTree_inr] at ht
              subst ht
              simp at hc
            | inl a => exact (isIndexedTree_inl a cs).mp ht c hc
          rw [subtree_succ_cons, hget, Option.bind_some]
          exact ih hct hlbl

/-- Substituting a terminal tree at a nonterminal leaf removes it from `nontermPaths`. -/
theorem nontermPaths_subst_terminal {T : Type u} {N : Type v} {t : LabeledTree (T ⊕ N)}
    (ht : t.IsIndexedTree) {p : TreePath} {n : N} (hp : (p, n) ∈ t.nontermPaths)
    (u : LabeledTree T) :
    (t.subst p (u.map Sum.inl)).nontermPaths = t.nontermPaths.filter (fun x ↦ x.1 ≠ p) := by
  induction p generalizing t with
  | nil =>
    cases t with
    | node lbl cs =>
      cases lbl with
      | inl a =>
        rw [nontermPaths_inl, List.mem_flatMap] at hp
        rcases hp with ⟨ci, _, hmem⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨pn, _, heq⟩
        exact absurd (Prod.mk.inj heq).1 (List.cons_ne_nil _ _)
      | inr m =>
        rw [isIndexedTree_inr] at ht
        subst ht
        change ((leaf (.inr m) : LabeledTree (T ⊕ N)).subst [] (u.map Sum.inl)).nontermPaths =
          (leaf (.inr m) : LabeledTree (T ⊕ N)).nontermPaths.filter (fun x ↦ decide (x.1 ≠ []))
        simp
  | cons i p' ih =>
    cases i with
    | zero =>
      have hp' := (mem_nontermPaths_iff ht (0 :: p') n).mp hp
      rw [mem_paths_iff_isSome_subtree] at hp'
      simp at hp'
    | succ k =>
      cases t with
      | node lbl cs =>
        cases lbl with
        | inr m =>
          rw [isIndexedTree_inr] at ht
          subst ht
          change ((k + 1) :: p', n) ∈ (leaf (.inr m) : LabeledTree (T ⊕ N)).nontermPaths at hp
          simp at hp
        | inl a =>
          rw [isIndexedTree_inl] at ht
          rw [subst_succ_cons_eq_node, nontermPaths_inl, nontermPaths_inl, List.filter_flatMap]
          set cs' := ((node (.inl a) cs).subst ((k + 1) :: p') (u.map Sum.inl)).children
          have hlen : cs'.length = cs.length := length_children_subst_succ_cons _ _ _ _ _
          rw [List.flatMap, List.flatMap]
          congr 1
          apply List.ext_getElem (by simp [hlen])
          intro j hj₁ hj₂
          have hj : j < cs.length := by simpa [hlen] using hj₁
          simp only [List.getElem_map, List.getElem_zipIdx]
          by_cases hjk : j = k
          · subst hjk
            have hget := children_subst_succ_cons_getElem?_eq (.inl a) cs j p' (u.map Sum.inl)
            rw [List.getElem?_eq_getElem (by simpa [hlen] using hj),
              List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hget
            change cs'[j] = cs[j].subst p' (u.map Sum.inl) at hget
            rw [hget]
            have hmem_c : (p', n) ∈ cs[j].nontermPaths := by
              have h1 := (mem_nontermPaths_iff ((isIndexedTree_inl a cs).mpr ht)
                ((j + 1) :: p') n).mp hp
              rw [mem_paths_iff_isSome_subtree, subtree_succ_cons,
                List.getElem?_eq_getElem hj, Option.bind_some] at h1
              simp only [labelAt_succ_cons, List.getElem?_eq_getElem hj,
                Option.bind_some] at h1
              exact (mem_nontermPaths_iff (ht cs[j] (List.getElem_mem hj)) p' n).mpr
                ⟨(mem_paths_iff_isSome_subtree _ _).mpr h1.1, h1.2⟩
            rw [ih (ht cs[j] (List.getElem_mem hj)) hmem_c, List.filter_map]
            congr 1
            apply List.filter_congr
            intro x _
            simp [Nat.add_comm 1 j]
          · have hget := children_subst_succ_cons_getElem?_ne (.inl a) cs hjk p' (u.map Sum.inl)
            rw [List.getElem?_eq_getElem (by simpa [hlen] using hj),
              List.getElem?_eq_getElem hj, Option.some.injEq] at hget
            change cs'[j] = cs[j] at hget
            rw [hget, List.filter_map]
            have hfilt : cs[j].nontermPaths.filter
                (fun x ↦ decide ((1 + j) :: x.1 ≠ (k + 1) :: p')) = cs[j].nontermPaths := by
              apply List.filter_eq_self.mpr
              intro x _
              simp only [ne_eq, List.cons.injEq, not_and, decide_eq_true_eq]
              intro h
              omega
            simpa [Function.comp_def] using congrArg (List.map fun pn ↦ ((1 + j) :: pn.1, pn.2))
              hfilt.symm

end LabeledTree

end Papers.arxiv_1502_02328
