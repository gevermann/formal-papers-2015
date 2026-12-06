module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Graehl, "Context-free Algorithms",
   arXiv:1502.02328, https://arxiv.org/abs/1502.02328. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Multiset.Count

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Zip
import Mathlib.Tactic.Linarith

/-!
# Strings, Multisets, and Ordered Labeled Finite Trees

This module formalizes Section 2.1–2.3 (`main.tex`, lines 116–263,
`arXiv:1502.02328`) of Jonathan Graehl's *Context-free Algorithms*:

- **Section 2.1–2.2 (Strings and multisets)**: index-sequence selection `indexBySeq` and
  sequence-to-multiset multiplicity counts (`count_listToMultiset`).
- **Section 2.3 (Ordered labeled finite trees)**: `LabeledTree`, 1-indexed node paths `TreePath`,
  subtrees, lexicographic path order `pathLex`, frontiers, single-path substitution `subst`,
  order-independent frontier mass substitution (`massSubst_eq_foldl_subst`), leaf yields `leaves`
  and `yieldFilter`, and monadic strings/subtrees (`mstring`, `mpathsRel`, `subtreesAlong`,
  `subtreesAlong_getElem?_eq_mpathsRel`).
-/

public section

namespace Papers.arxiv_1502_02328

universe u v w

/-! ### Section 2.1–2.2: Strings and Multisets -/

/-- Indexing a string `s` by a sequence of valid positions `f`, corresponding to
`s[(f_1, ..., f_n)] = (s[f[1]], ..., s[f[n]])` (`main.tex:125-126`). -/
@[expose]
def indexBySeq {α : Type u} (s : List α) (f : List (Fin s.length)) : List α :=
  f.map s.get

/-- Length of `indexBySeq s f` equals `f.length`. -/
@[simp]
theorem length_indexBySeq {α : Type u} (s : List α) (f : List (Fin s.length)) :
    (indexBySeq s f).length = f.length := by
  simp [indexBySeq]

/-- Interpreting a sequence `s : List α` as a multiset (`main.tex:171-174`). -/
@[expose]
def listToMultiset {α : Type u} (s : List α) : Multiset α :=
  Multiset.ofList s

/-- Multiplicity of `x` in `listToMultiset s` equals the number of positions `i` with `s[i] = x`
(`main.tex:172-173`). -/
theorem count_listToMultiset {α : Type u} [DecidableEq α] (s : List α) (x : α) :
    (listToMultiset s).count x =
      (List.finRange s.length).countP (fun i ↦ decide (s.get i = x)) := by
  rw [listToMultiset, Multiset.coe_count, List.count_eq_countP]
  induction s with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons, List.finRange_succ, List.get_eq_getElem,
      List.countP_map, Function.comp_def, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, eq_comm] at ih ⊢
    by_cases hax : x = a
    · subst hax
      simp [ih]
    · have hxa : a ≠ x := Ne.symm hax
      simp [hax, hxa, ih]

/-! ### Section 2.3: Ordered Labeled Finite Trees -/

/-- Rooted, ordered, labeled, finite trees over alphabet `α`, representing $T_\alpha$
(`main.tex:199-200`). -/
inductive LabeledTree (α : Type u) : Type u
  /-- A node with label `label` and ordered finite list of child subtrees `children`. -/
  | node (label : α) (children : List (LabeledTree α))

/-- Computable decidable equality on `LabeledTree α`. -/
def LabeledTree.decEq {α : Type u} [DecidableEq α] :
    (t₁ t₂ : LabeledTree α) → Decidable (t₁ = t₂)
  | .node a₁ cs₁, .node a₂ cs₂ =>
    if ha : a₁ = a₂ then
      match decEqList cs₁ cs₂ with
      | isTrue hcs => isTrue (by rw [ha, hcs])
      | isFalse hcs => isFalse (fun h ↦ by cases h; exact hcs rfl)
    else isFalse (fun h ↦ by cases h; exact ha rfl)
where
  decEqList : (l₁ l₂ : List (LabeledTree α)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h ↦ by cases h)
    | _ :: _, [] => isFalse (fun h ↦ by cases h)
    | x :: xs, y :: ys =>
      match decEq x y, decEqList xs ys with
      | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
      | isFalse hx, _ => isFalse (fun h ↦ by cases h; exact hx rfl)
      | _, isFalse hxs => isFalse (fun h ↦ by cases h; exact hxs rfl)

/-- `DecidableEq` instance for `LabeledTree α`. -/
instance instDecidableEqLabeledTree {α : Type u} [DecidableEq α] : DecidableEq (LabeledTree α) :=
  LabeledTree.decEq

/-- A 1-indexed path from the root of a tree (`paths = ℕ*`, `main.tex:206`). -/
abbrev TreePath : Type := List ℕ

/-- The strict lexicographic order $<_{\mathrm{lex}}$ on tree paths (`main.tex:300`, footnote):
`[] < [a]`, `[a₁] < [a₂] ↔ a₁ < a₂`, and `(a₁ :: b₁) < (a₂ :: b₂) ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂)`.
-/
@[expose]
def pathLex (p q : TreePath) : Prop :=
  List.Lex (· < ·) p q

/-- Computable decidability of `pathLex`. -/
instance instDecidableRelPathLex : DecidableRel pathLex :=
  fun p q ↦ inferInstanceAs (Decidable (List.Lex (· < ·) p q))

/-- `[]` is strictly less than any nonempty path under `pathLex`. -/
@[simp]
theorem pathLex_nil_cons (a : ℕ) (p : TreePath) : pathLex [] (a :: p) :=
  List.Lex.nil

/-- No path is strictly less than `[]` under `pathLex`. -/
@[simp]
theorem not_pathLex_nil (p : TreePath) : ¬ pathLex p [] := by
  intro h
  cases h

/-- Recursive characterization of `pathLex` on nonempty paths. -/
theorem pathLex_cons_cons {a b : ℕ} {p q : TreePath} :
    pathLex (a :: p) (b :: q) ↔ a < b ∨ (a = b ∧ pathLex p q) := by
  constructor
  · intro h
    cases h with
    | rel hab => exact Or.inl hab
    | cons hpq => exact Or.inr ⟨rfl, hpq⟩
  · rintro (hab | ⟨rfl, hpq⟩)
    · exact List.Lex.rel hab
    · exact List.Lex.cons hpq

/-- `pathLex` is irreflexive. -/
theorem pathLex_irrefl (p : TreePath) : ¬ pathLex p p := by
  induction p with
  | nil => exact not_pathLex_nil []
  | cons a t ih =>
    rw [pathLex_cons_cons]
    rintro (h | ⟨_, h⟩)
    · exact Nat.lt_irrefl a h
    · exact ih h

/-- `pathLex` is transitive. -/
theorem pathLex_trans {p q r : TreePath} (hpq : pathLex p q) (hqr : pathLex q r) :
    pathLex p r := by
  induction p generalizing q r with
  | nil =>
    cases q with
    | nil => exact (not_pathLex_nil [] hpq).elim
    | cons b q' =>
      cases r with
      | nil => exact (not_pathLex_nil _ hqr).elim
      | cons c r' => exact List.Lex.nil
  | cons a p' ih =>
    cases q with
    | nil => exact (not_pathLex_nil _ hpq).elim
    | cons b q' =>
      cases r with
      | nil => exact (not_pathLex_nil _ hqr).elim
      | cons c r' =>
        rw [pathLex_cons_cons] at hpq hqr ⊢
        rcases hpq with hab | ⟨rfl, hpq'⟩
        · rcases hqr with hbc | ⟨rfl, _⟩
          · exact Or.inl (Nat.lt_trans hab hbc)
          · exact Or.inl hab
        · rcases hqr with hbc | ⟨rfl, hqr'⟩
          · exact Or.inl hbc
          · exact Or.inr ⟨rfl, ih hpq' hqr'⟩

/-- `pathLex` is asymmetric. -/
theorem pathLex_asymm {p q : TreePath} (h : pathLex p q) : ¬ pathLex q p :=
  fun h' ↦ pathLex_irrefl p (pathLex_trans h h')

/-- `pathLex` is trichotomous (total strict order). -/
theorem pathLex_trichotomous (p q : TreePath) : pathLex p q ∨ p = q ∨ pathLex q p := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b q' => exact Or.inl List.Lex.nil
  | cons a p' ih =>
    cases q with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons b q' =>
      rcases Nat.lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (List.Lex.rel hab)
      · rcases ih q' with h | rfl | h
        · exact Or.inl (List.Lex.cons h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel hba))

/-- `¬ pathLex q p` is transitive (non-strict lexicographic preorder). -/
theorem not_pathLex_trans {p q r : TreePath} (hpq : ¬ pathLex q p) (hqr : ¬ pathLex r q) :
    ¬ pathLex r p := by
  intro hrp
  rcases pathLex_trichotomous p q with h1 | rfl | h1
  · exact hqr (pathLex_trans hrp h1)
  · exact hqr hrp
  · exact hpq h1

/-- Every proper prefix is strictly less than its extension under `pathLex`. -/
theorem pathLex_append_of_ne_nil (p q : TreePath) (hq : q ≠ []) : pathLex p (p ++ q) := by
  induction p with
  | nil =>
    cases q with
    | nil => exact (hq rfl).elim
    | cons a t => exact List.Lex.nil
  | cons a t ih => exact List.Lex.cons ih

/-- Prepending a common prefix preserves `pathLex`. -/
theorem pathLex_append_left (r : TreePath) {p q : TreePath} (h : pathLex p q) :
    pathLex (r ++ p) (r ++ q) := by
  induction r with
  | nil => exact h
  | cons a t ih => exact List.Lex.cons ih

/-- Prefix-independent `pathLex` comparison is preserved under arbitrary suffixes. -/
theorem pathLex_append_right_of_not_prefix {p q : TreePath} (hpq : pathLex p q)
    (hnp : ¬ p <+: q) (s₁ s₂ : TreePath) : pathLex (p ++ s₁) (q ++ s₂) := by
  induction p generalizing q with
  | nil => exact (hnp (List.nil_prefix)).elim
  | cons a p' ih =>
    cases q with
    | nil => exact (not_pathLex_nil _ hpq).elim
    | cons b q' =>
      rw [pathLex_cons_cons] at hpq
      rcases hpq with hab | ⟨rfl, hpq'⟩
      · exact List.Lex.rel hab
      · apply List.Lex.cons
        apply ih hpq'
        intro hpref
        exact hnp (List.cons_prefix_cons.mpr ⟨rfl, hpref⟩)

namespace LabeledTree

variable {α : Type u} {β : Type v}

/-- The root label of a tree (`main.tex:211`). -/
@[expose]
def root : LabeledTree α → α
  | .node a _ => a

/-- The ordered list of immediate child subtrees of a tree (`main.tex:218`). -/
@[expose]
def children : LabeledTree α → List (LabeledTree α)
  | .node _ cs => cs

/-- The rank (number of children) at the root of a tree (`main.tex:210`). -/
@[expose]
def rank (t : LabeledTree α) : ℕ :=
  t.children.length

/-- A leaf node with label `a` and no children (`main.tex:203`). -/
@[expose]
def leaf (a : α) : LabeledTree α :=
  .node a []

/-- A leaf node equals `.node a []`. -/
theorem leaf_eq_node (a : α) : leaf a = node a [] := rfl

/-- Root of `.node a cs` is `a`. -/
@[simp] theorem root_node (a : α) (cs : List (LabeledTree α)) : (node a cs).root = a := rfl

/-- Children of `.node a cs` are `cs`. -/
@[simp] theorem children_node (a : α) (cs : List (LabeledTree α)) :
    (node a cs).children = cs := rfl

/-- Rank of `.node a cs` is `cs.length`. -/
@[simp] theorem rank_node (a : α) (cs : List (LabeledTree α)) :
    (node a cs).rank = cs.length := rfl

/-- Root of a leaf is its label. -/
@[simp] theorem root_leaf (a : α) : (leaf a).root = a := rfl

/-- Children of a leaf are empty. -/
@[simp] theorem children_leaf (a : α) : (leaf a).children = [] := rfl

/-- Rank of a leaf is `0`. -/
@[simp] theorem rank_leaf (a : α) : (leaf a).rank = 0 := rfl

/-- Total number of nodes in a tree. -/
def size : LabeledTree α → ℕ
  | .node _ cs => 1 + (cs.attach.map fun ⟨c, _⟩ ↦ c.size).sum

/-- Map a function over all labels of a tree. -/
def map (f : α → β) : LabeledTree α → LabeledTree β
  | .node a cs => .node (f a) (cs.attach.map fun ⟨c, _⟩ ↦ c.map f)

/-- Equation lemma for `LabeledTree.map` on `.node`. -/
@[simp]
theorem map_node (f : α → β) (a : α) (cs : List (LabeledTree α)) :
    (node a cs).map f = node (f a) (cs.map (map f)) := by
  unfold map
  congr 1
  rw [List.map_attach_eq_pmap, List.pmap_eq_map]

/-- Equation lemma for `LabeledTree.map` on `.leaf`. -/
@[simp]
theorem map_leaf (f : α → β) (a : α) : (leaf a).map f = leaf (f a) := by
  simp [leaf]

/-- Mapping the identity function fixes any tree. -/
@[simp]
theorem map_id (t : LabeledTree α) : t.map id = t := by
  cases t with
  | node a cs =>
    rw [map_node]
    have h : cs.map (map id) = cs := by
      have h1 : cs.map (map id) = cs.map id := by
        apply List.map_congr_left
        intro c hc
        exact map_id c
      simpa using h1
    simp [h]
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

/-- Composition law for `LabeledTree.map`. -/
theorem map_map {γ : Type w} (g : β → γ) (f : α → β) (t : LabeledTree α) :
    (t.map f).map g = t.map (g ∘ f) := by
  cases t with
  | node a cs =>
    rw [map_node, map_node, map_node, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    exact map_map g f c
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

private theorem map_injective_aux {f : α → β} (hf : Function.Injective f) :
    ∀ t₁ t₂ : LabeledTree α, t₁.map f = t₂.map f → t₁ = t₂
  | .node a₁ cs₁, .node a₂ cs₂, h => by
    rw [map_node, map_node] at h
    injection h with ha hcs
    have ha' : a₁ = a₂ := hf ha
    subst ha'
    congr 1
    have hlen : cs₁.length = cs₂.length := by
      simpa using congrArg List.length hcs
    apply List.ext_getElem hlen
    intro i hi₁ hi₂
    have hget := congrArg (fun l ↦ l[i]?) hcs
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.map_some, Option.some.injEq] at hget
    exact map_injective_aux hf cs₁[i] cs₂[i] hget
termination_by t₁ _ _ => sizeOf t₁
decreasing_by
  have hmem : cs₁[i] ∈ cs₁ := List.getElem_mem hi₁
  have hlt := List.sizeOf_lt_of_mem hmem
  simp_wf
  omega

/-- Injectivity of `LabeledTree.map` when the label map is injective. -/
theorem map_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (LabeledTree.map f) :=
  fun t₁ t₂ h ↦ map_injective_aux hf t₁ t₂ h

/-- Subtree $t \downarrow p$ at 1-indexed path `p` (`main.tex:215-217`), returning `none` if `p` is
not a valid path in `t`. -/
def subtree : LabeledTree α → TreePath → Option (LabeledTree α)
  | t, [] => some t
  | _, 0 :: _ => none
  | .node _ cs, (k + 1) :: p =>
    match cs[k]? with
    | none => none
    | some c => c.subtree p

/-- The subtree at the empty path is the tree itself. -/
@[simp] theorem subtree_nil (t : LabeledTree α) : t.subtree [] = some t := by rfl

/-- Any path starting with `0` has no subtree (1-indexed children). -/
@[simp] theorem subtree_zero_cons (t : LabeledTree α) (p : TreePath) :
    t.subtree (0 :: p) = none := by rfl

/-- Subtree at `(k + 1) :: p` descends into child `k`. -/
@[simp]
theorem subtree_succ_cons (a : α) (cs : List (LabeledTree α)) (k : ℕ) (p : TreePath) :
    (node a cs).subtree ((k + 1) :: p) = (cs[k]?).bind (fun c ↦ c.subtree p) := by
  simp only [subtree]
  cases cs[k]? <;> rfl

/-- `subtree` composes over path concatenation: $(t \downarrow p) \downarrow q = t \downarrow
(p \cdot q)$. -/
theorem subtree_append (t : LabeledTree α) (p q : TreePath) :
    t.subtree (p ++ q) = (t.subtree p).bind (fun s ↦ s.subtree q) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p' ih =>
    cases i with
    | zero => rfl
    | succ k =>
      cases t with
      | node a cs =>
        simp only [List.cons_append, subtree_succ_cons]
        cases cs[k]? with
        | none => rfl
        | some c => exact ih c

/-- `subtree` commutes with `LabeledTree.map`. -/
theorem subtree_map (f : α → β) (t : LabeledTree α) (p : TreePath) :
    (t.map f).subtree p = (t.subtree p).map (LabeledTree.map f) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p' ih =>
    cases i with
    | zero => rfl
    | succ k =>
      cases t with
      | node a cs =>
        simp only [map_node, subtree_succ_cons, List.getElem?_map]
        cases cs[k]? with
        | none => rfl
        | some c => exact ih c

private theorem flatMap_attach_eq {γ : Type u} {δ : Type v} (l : List γ) (f : γ → List δ) :
    l.attach.flatMap (fun x ↦ f x.1) = l.flatMap f := by
  rw [List.flatMap, List.flatMap, List.map_attach_eq_pmap, List.pmap_eq_map]

private theorem mem_of_mem_zipIdx_one {γ : Type u} {l : List γ} {x : γ} {i : ℕ}
    (h : (x, i) ∈ l.zipIdx 1) : x ∈ l ∧ 1 ≤ i ∧ l[i - 1]? = some x := by
  rcases List.getElem_of_mem h with ⟨k, hk, hget⟩
  have hk' : k < l.length := by simpa using hk
  rw [List.getElem_zipIdx] at hget
  rcases Prod.mk.inj hget with ⟨rfl, rfl⟩
  refine ⟨List.getElem_mem hk', by omega, ?_⟩
  have hsub : 1 + k - 1 = k := by omega
  rw [hsub, List.getElem?_eq_getElem hk']

private theorem mem_zipIdx_one_of_getElem? {γ : Type u} {l : List γ} {x : γ} {k : ℕ}
    (h : l[k]? = some x) : (x, k + 1) ∈ l.zipIdx 1 := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hk, rfl⟩
  have hk' : k < (l.zipIdx 1).length := by simpa using hk
  have hget : (l.zipIdx 1)[k] = (l[k], k + 1) := by
    rw [List.getElem_zipIdx]
    exact Prod.ext rfl (Nat.add_comm 1 k)
  rw [← hget]
  exact List.getElem_mem hk'

/-- The list of all valid 1-indexed node paths `paths_t` of `t` in strict lexicographic
(preorder) order (`main.tex:205-208`). -/
def paths : LabeledTree α → List TreePath
  | .node _ cs =>
    [] :: (cs.zipIdx 1).attach.flatMap fun ⟨⟨c, i⟩, _h⟩ ↦ (c.paths).map (i :: ·)
termination_by t => sizeOf t
decreasing_by
  have hmem : c ∈ cs := (mem_of_mem_zipIdx_one _h).1
  have hlt := List.sizeOf_lt_of_mem hmem
  simp_wf
  omega

/-- Equation lemma for `paths` on `.node`. -/
theorem paths_node (a : α) (cs : List (LabeledTree α)) :
    (node a cs).paths = [] :: (cs.zipIdx 1).flatMap fun ci ↦ ci.1.paths.map (ci.2 :: ·) := by
  rw [paths]
  congr 1
  exact flatMap_attach_eq (cs.zipIdx 1) fun ci ↦ ci.1.paths.map (ci.2 :: ·)

/-- A path `p` belongs to `t.paths` iff `t.subtree p` is `some`. -/
theorem mem_paths_iff_isSome_subtree (t : LabeledTree α) (p : TreePath) :
    p ∈ t.paths ↔ (t.subtree p).isSome := by
  cases t with
  | node a cs =>
    rw [paths_node]
    cases p with
    | nil => simp
    | cons i p' =>
      simp only [List.mem_cons, reduceCtorEq, List.mem_flatMap, List.mem_map, false_or]
      cases i with
      | zero =>
        simp only [subtree_zero_cons, Option.isSome_none, Bool.false_eq_true, iff_false, not_exists,
          not_and]
        intro ci hci q _ hq
        have hpos : 1 ≤ ci.2 := (mem_of_mem_zipIdx_one hci).2.1
        have hzero : ci.2 = 0 := by
          have := congrArg List.head? hq
          simpa using this
        omega
      | succ k =>
        simp only [subtree_succ_cons]
        constructor
        · rintro ⟨⟨c, j⟩, hcj, q, hq, heq⟩
          injection heq with hjk hqp
          subst hjk hqp
          have hget : cs[k]? = some c := by
            have := (mem_of_mem_zipIdx_one hcj).2.2
            simpa using this
          rw [hget, Option.bind_some]
          exact (mem_paths_iff_isSome_subtree c q).mp hq
        · intro hsome
          cases hget : cs[k]? with
          | none => simp [hget] at hsome
          | some c =>
            rw [hget, Option.bind_some] at hsome
            exact ⟨(c, k + 1), mem_zipIdx_one_of_getElem? hget, p',
              (mem_paths_iff_isSome_subtree c p').mpr hsome, rfl⟩
termination_by sizeOf t
decreasing_by
  · have hmem : c ∈ cs := (mem_of_mem_zipIdx_one hcj).1
    have hlt := List.sizeOf_lt_of_mem hmem
    simp_wf
    omega
  · have hmem : c ∈ cs := by
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hk, rfl⟩
      exact List.getElem_mem hk
    have hlt := List.sizeOf_lt_of_mem hmem
    simp_wf
    omega

/-- The root path `[]` always belongs to `t.paths`. -/
@[simp]
theorem nil_mem_paths (t : LabeledTree α) : [] ∈ t.paths := by
  rw [mem_paths_iff_isSome_subtree]
  rfl

/-- `paths` is invariant under `LabeledTree.map`. -/
theorem paths_map (f : α → β) (t : LabeledTree α) : (t.map f).paths = t.paths := by
  cases t with
  | node a cs =>
    rw [map_node, paths_node, paths_node]
    congr 1
    rw [List.zipIdx_map, List.flatMap_map]
    apply List.flatMap_congr
    intro ci hci
    have hc : ci.1 ∈ cs := (mem_of_mem_zipIdx_one hci).1
    change (ci.1.map f).paths.map (ci.2 :: ·) = ci.1.paths.map (ci.2 :: ·)
    rw [paths_map f ci.1]
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

/-- `t.paths` is strictly sorted in lexicographic order `pathLex`. -/
theorem pairwise_pathLex_paths (t : LabeledTree α) : t.paths.Pairwise pathLex := by
  cases t with
  | node a cs =>
    rw [paths_node]
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨ci, _, q, _, rfl⟩
      exact List.Lex.nil
    · rw [List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro ci hci
        have hc : ci.1 ∈ cs := (mem_of_mem_zipIdx_one hci).1
        rw [List.pairwise_map]
        exact (pairwise_pathLex_paths ci.1).imp fun h ↦ List.Lex.cons h
      · have hpw : (cs.zipIdx 1).Pairwise (fun x y ↦ x.2 < y.2) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp [List.getElem_zipIdx, hij]
        refine hpw.imp ?_
        intro x y hxy p hp q hq
        simp only [List.mem_map] at hp hq
        rcases hp with ⟨p', _, rfl⟩
        rcases hq with ⟨q', _, rfl⟩
        exact List.Lex.rel hxy
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

/-- `t.paths` has no duplicates. -/
theorem nodup_paths (t : LabeledTree α) : t.paths.Nodup :=
  List.Pairwise.imp (fun h heq ↦ by subst heq; exact pathLex_irrefl _ h) (pairwise_pathLex_paths t)

/-- Label `label_t(p)` at path `p` (`main.tex:211`). -/
@[expose]
def labelAt (t : LabeledTree α) (p : TreePath) : Option α :=
  (t.subtree p).map LabeledTree.root

/-- Expresses `t.labelAt p` as the root of `t.subtree p`. -/
theorem labelAt_eq_map_root (t : LabeledTree α) (p : TreePath) :
    t.labelAt p = (t.subtree p).map LabeledTree.root := rfl

/-- Label at the empty path is `some t.root`. -/
@[simp] theorem labelAt_nil (t : LabeledTree α) : t.labelAt [] = some t.root := by
  simp [labelAt]

/-- Label at a `0 :: p` path is `none`. -/
@[simp] theorem labelAt_zero_cons (t : LabeledTree α) (p : TreePath) :
    t.labelAt (0 :: p) = none := by
  simp [labelAt]

/-- Label at `(k + 1) :: p` descends into the `k`-th child. -/
theorem labelAt_succ_cons (a : α) (cs : List (LabeledTree α)) (k : ℕ) (p : TreePath) :
    (node a cs).labelAt ((k + 1) :: p) = (cs[k]?).bind fun c ↦ c.labelAt p := by
  simp only [labelAt, subtree_succ_cons]
  cases cs[k]? <;> rfl

/-- Any nonempty path in a leaf has no subtree. -/
@[simp] theorem subtree_leaf_cons (a : α) (i : ℕ) (p : TreePath) :
    (leaf a).subtree (i :: p) = none := by
  cases i <;> rfl

/-- Rank `rank_t(p)` at path `p` (`main.tex:210`). -/
@[expose]
def rankAt (t : LabeledTree α) (p : TreePath) : Option ℕ :=
  (t.subtree p).map LabeledTree.rank

/-- Ranked label `labelandrank_t(p)` at path `p` (`main.tex:213`). -/
@[expose]
def labelAndRankAt (t : LabeledTree α) (p : TreePath) : Option (α × ℕ) :=
  (t.subtree p).map fun s ↦ (s.root, s.rank)

/-- Paths in `t` whose label lies in `X`, corresponding to `paths_t(X)` (`main.tex:221`). -/
@[expose]
def pathsTo (t : LabeledTree α) (X : Set α) : Set TreePath :=
  { p | p ∈ t.paths ∧ ∃ x ∈ X, t.labelAt p = some x }

/-- A set of paths `f` is a *frontier* iff its elements are pairwise prefix-independent
(`main.tex:222-226`). -/
@[expose]
def IsFrontier (f : Set TreePath) : Prop :=
  ∀ p₁ ∈ f, ∀ p₂ ∈ f, p₂ <+: p₁ → p₁ = p₂

/-- A *frontier of `t`* is a frontier contained in `t.paths` (`main.tex:229`). -/
@[expose]
def IsFrontierOf (t : LabeledTree α) (f : Set TreePath) : Prop :=
  IsFrontier f ∧ ∀ p ∈ f, p ∈ t.paths

/-- Helper modifying the `k`-th element of a list. -/
private def modifyAt {γ : Type u} : List γ → ℕ → (γ → γ) → List γ
  | [], _, _ => []
  | x :: xs, 0, f => f x :: xs
  | x :: xs, k + 1, f => x :: modifyAt xs k f

private theorem length_modifyAt {γ : Type u} (l : List γ) (k : ℕ) (f : γ → γ) :
    (modifyAt l k f).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [modifyAt, ih]

private theorem getElem?_modifyAt_eq {γ : Type u} (l : List γ) (k : ℕ) (f : γ → γ) :
    (modifyAt l k f)[k]? = l[k]?.map f := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [modifyAt, ih]

private theorem getElem?_modifyAt_ne {γ : Type u} (l : List γ) {j k : ℕ} (hjk : j ≠ k)
    (f : γ → γ) : (modifyAt l k f)[j]? = l[j]? := by
  induction l generalizing j k with
  | nil => rfl
  | cons x xs ih =>
    cases j with
    | zero =>
      cases k with
      | zero => exact (hjk rfl).elim
      | succ k' => rfl
    | succ j' =>
      cases k with
      | zero => rfl
      | succ k' => exact ih (fun h ↦ hjk (congrArg Nat.succ h))

private theorem modifyAt_comm {γ : Type u} (l : List γ) {j k : ℕ} (hjk : j ≠ k)
    (f g : γ → γ) : modifyAt (modifyAt l j f) k g = modifyAt (modifyAt l k g) j f := by
  apply List.ext_getElem?
  intro i
  by_cases hij : i = j
  · subst hij
    rw [getElem?_modifyAt_ne _ hjk, getElem?_modifyAt_eq, getElem?_modifyAt_eq,
      getElem?_modifyAt_ne _ hjk]
  · by_cases hik : i = k
    · subst hik
      rw [getElem?_modifyAt_eq, getElem?_modifyAt_ne _ (Ne.symm hjk),
        getElem?_modifyAt_ne _ (Ne.symm hjk), getElem?_modifyAt_eq]
    · rw [getElem?_modifyAt_ne _ hik, getElem?_modifyAt_ne _ hij,
        getElem?_modifyAt_ne _ hij, getElem?_modifyAt_ne _ hik]

private theorem modifyAt_same {γ : Type u} (l : List γ) (k : ℕ) (f g : γ → γ) :
    modifyAt (modifyAt l k f) k g = modifyAt l k (g ∘ f) := by
  apply List.ext_getElem?
  intro i
  by_cases hik : i = k
  · subst hik
    simp [getElem?_modifyAt_eq, Option.map_map]
  · simp [getElem?_modifyAt_ne _ hik]

/-- Single-path subtree substitution $t[p \leftarrow s]$ (`main.tex:231-233`). If `p` is not a valid
path in `t`, `t` is returned unchanged. -/
def subst : LabeledTree α → TreePath → LabeledTree α → LabeledTree α
  | _, [], s => s
  | t, 0 :: _, _ => t
  | .node a cs, (k + 1) :: p, s => .node a (modifyAt cs k fun c ↦ c.subst p s)

/-- Substitution at `[]` replaces the whole tree. -/
@[simp] theorem subst_nil (t s : LabeledTree α) : t.subst [] s = s := by rfl

/-- Substitution at an invalid `0 :: p` path leaves the tree unchanged. -/
@[simp] theorem subst_zero_cons (t s : LabeledTree α) (p : TreePath) :
    t.subst (0 :: p) s = t := by rfl

/-- Private equation lemma for `subst` at `(k + 1) :: p`. -/
private theorem subst_succ_cons (a : α) (cs : List (LabeledTree α)) (k : ℕ) (p : TreePath)
    (s : LabeledTree α) :
    (node a cs).subst ((k + 1) :: p) s = node a (modifyAt cs k fun c ↦ c.subst p s) := rfl

/-- `subst` commutes with `LabeledTree.map`. -/
theorem map_subst (f : α → β) (t s : LabeledTree α) (p : TreePath) :
    (t.subst p s).map f = (t.map f).subst p (s.map f) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p' ih =>
    cases i with
    | zero => rfl
    | succ k =>
      cases t with
      | node a cs =>
        rw [subst_succ_cons, map_node, map_node, subst_succ_cons]
        congr 1
        apply List.ext_getElem?
        intro j
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem?_map, getElem?_modifyAt_eq, Option.map_map]
          cases cs[j]? with
          | none => rfl
          | some c =>
            simp only [Option.map_some, Function.comp_apply]
            exact congrArg some (ih c)
        · simp [List.getElem?_map, getElem?_modifyAt_ne _ hjk]

/-- Subtree at `p` after substituting `s` at valid path `p ∈ t.paths` is `some s`. -/
theorem subtree_subst_self {t : LabeledTree α} {p : TreePath} (hp : p ∈ t.paths)
    (s : LabeledTree α) : (t.subst p s).subtree p = some s := by
  induction p generalizing t with
  | nil => rfl
  | cons i p' ih =>
    cases i with
    | zero =>
      rw [mem_paths_iff_isSome_subtree] at hp
      simp at hp
    | succ k =>
      cases t with
      | node a cs =>
        rw [mem_paths_iff_isSome_subtree, subtree_succ_cons] at hp
        cases hget : cs[k]? with
        | none => simp [hget] at hp
        | some c =>
          rw [hget, Option.bind_some] at hp
          rw [subst_succ_cons, subtree_succ_cons, getElem?_modifyAt_eq, hget, Option.map_some,
            Option.bind_some]
          exact ih ((mem_paths_iff_isSome_subtree c p').mpr hp)

/-- Subtree at `q` is unaffected by substitution at a prefix-independent path `p`. -/
theorem subtree_subst_of_not_prefix (t s : LabeledTree α) {p q : TreePath}
    (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) :
    (t.subst p s).subtree q = t.subtree q := by
  induction p generalizing t q with
  | nil => exact (hpq List.nil_prefix).elim
  | cons i p' ih =>
    cases q with
    | nil => exact (hqp List.nil_prefix).elim
    | cons j q' =>
      cases i with
      | zero => rfl
      | succ k =>
        cases j with
        | zero => rfl
        | succ m =>
          cases t with
          | node a cs =>
            rw [subst_succ_cons, subtree_succ_cons, subtree_succ_cons]
            by_cases hmk : m = k
            · subst hmk
              rw [getElem?_modifyAt_eq]
              cases hget : cs[m]? with
              | none => rfl
              | some c =>
                simp only [Option.map_some, Option.bind_some]
                exact ih c (fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
                  (fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            · rw [getElem?_modifyAt_ne _ hmk]

/-- Substitutions at two prefix-independent paths commute (`main.tex:233-236`). -/
theorem subst_comm (t s₁ s₂ : LabeledTree α) {p₁ p₂ : TreePath}
    (h₁₂ : ¬ p₁ <+: p₂) (h₂₁ : ¬ p₂ <+: p₁) :
    (t.subst p₁ s₁).subst p₂ s₂ = (t.subst p₂ s₂).subst p₁ s₁ := by
  induction p₁ generalizing t p₂ with
  | nil => exact (h₁₂ List.nil_prefix).elim
  | cons i p₁' ih =>
    cases p₂ with
    | nil => exact (h₂₁ List.nil_prefix).elim
    | cons j p₂' =>
      cases i with
      | zero => rfl
      | succ k =>
        cases j with
        | zero => rfl
        | succ m =>
          cases t with
          | node a cs =>
            simp only [subst_succ_cons]
            congr 1
            by_cases hkm : k = m
            · subst hkm
              rw [modifyAt_same, modifyAt_same]
              apply List.ext_getElem?
              intro r
              by_cases hrk : r = k
              · subst hrk
                simp only [getElem?_modifyAt_eq]
                cases cs[r]? with
                | none => rfl
                | some c =>
                  simp only [Option.map_some, Function.comp_apply]
                  congr 1
                  exact ih c (fun h ↦ h₁₂ (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
                    (fun h ↦ h₂₁ (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
              · simp [getElem?_modifyAt_ne _ hrk]
            · exact modifyAt_comm cs hkm _ _

/-- Shift a finite frontier down to child `i` by keeping all suffixes `q` with `i :: q ∈ f`. -/
private def shiftFrontier (f : Finset TreePath) (i : ℕ) : Finset TreePath :=
  (f.filter fun p ↦ p.head? = some i).image List.tail

private theorem mem_shiftFrontier {f : Finset TreePath} {i : ℕ} {q : TreePath} :
    q ∈ shiftFrontier f i ↔ i :: q ∈ f := by
  simp only [shiftFrontier, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hhead⟩, rfl⟩
    cases p with
    | nil => simp at hhead
    | cons j p' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact hp
  · intro h
    exact ⟨i :: q, ⟨h, rfl⟩, rfl⟩

/-- Mass substitution $t[p \leftarrow \sigma(p), \forall p \in f]$ over a finite frontier `f`
(`main.tex:233-236`). -/
def massSubst (t : LabeledTree α) (f : Finset TreePath)
    (σ : TreePath → LabeledTree α) : LabeledTree α :=
  if [] ∈ f then σ []
  else match t with
    | .node a cs =>
      .node a ((cs.zipIdx 1).attach.map fun ⟨⟨c, i⟩, _h⟩ ↦
        c.massSubst (shiftFrontier f i) (fun p ↦ σ (i :: p)))
termination_by sizeOf t
decreasing_by
  have hmem : c ∈ cs := (mem_of_mem_zipIdx_one _h).1
  have hlt := List.sizeOf_lt_of_mem hmem
  simp_wf
  omega

private theorem massSubst_node_of_notMem (a : α) (cs : List (LabeledTree α))
    (f : Finset TreePath) (hf : [] ∉ f) (σ : TreePath → LabeledTree α) :
    (node a cs).massSubst f σ =
      node a ((cs.zipIdx 1).map fun ci ↦
        ci.1.massSubst (shiftFrontier f ci.2) (fun p ↦ σ (ci.2 :: p))) := by
  rw [massSubst]
  simp only [hf, ↓reduceIte]
  congr 1
  rw [List.map_attach_eq_pmap]
  dsimp only
  exact List.pmap_eq_map _

/-- Empty frontier mass substitution is the identity. -/
theorem massSubst_empty (t : LabeledTree α) (σ : TreePath → LabeledTree α) :
    t.massSubst ∅ σ = t := by
  cases t with
  | node a cs =>
    rw [massSubst_node_of_notMem _ _ _ (Finset.notMem_empty [])]
    congr 1
    have hshift : ∀ i, shiftFrontier ∅ i = ∅ := by
      intro i
      ext q
      simp [mem_shiftFrontier]
    apply List.ext_getElem (by simp)
    intro k hk₁ hk₂
    simp only [List.getElem_map, List.getElem_zipIdx, hshift]
    exact massSubst_empty cs[k] _
termination_by sizeOf t
decreasing_by
  have hmem : cs[k] ∈ cs := List.getElem_mem hk₂
  have hlt := List.sizeOf_lt_of_mem hmem
  simp_wf
  omega

/-- Adding one path `p` to a frontier corresponds to applying `subst` at `p`. -/
theorem subst_massSubst_of_insert_frontier (t : LabeledTree α) (f : Finset TreePath)
    (σ : TreePath → LabeledTree α) {p : TreePath} (hp : p ∉ f)
    (hfront : IsFrontier (insert p (f : Set TreePath))) :
    (t.massSubst f σ).subst p (σ p) = t.massSubst (insert p f) σ := by
  cases p with
  | nil =>
    rw [subst_nil]
    unfold massSubst
    simp
  | cons i p' =>
    have hnil_not_ins : [] ∉ insert (i :: p') f := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact List.cons_ne_nil _ _ h.symm
      · have heq := hfront (i :: p') (Set.mem_insert _ _) [] (Set.mem_insert_of_mem _ h)
          List.nil_prefix
        exact List.cons_ne_nil _ _ heq
    have hnil_not_f : [] ∉ f := fun h ↦ hnil_not_ins (Finset.mem_insert_of_mem h)
    cases i with
    | zero =>
      cases t with
      | node a cs =>
        rw [subst_zero_cons, massSubst_node_of_notMem _ _ _ hnil_not_f,
          massSubst_node_of_notMem _ _ _ hnil_not_ins]
        congr 1
        apply List.map_congr_left
        intro ci hci
        have hpos : ci.2 ≠ 0 := by
          have := (mem_of_mem_zipIdx_one hci).2.1
          omega
        have hsh : shiftFrontier (insert (0 :: p') f) ci.2 = shiftFrontier f ci.2 := by
          ext q
          simp [mem_shiftFrontier, hpos]
        rw [hsh]
    | succ k =>
      cases t with
      | node a cs =>
        rw [massSubst_node_of_notMem _ _ _ hnil_not_f,
          massSubst_node_of_notMem _ _ _ hnil_not_ins, subst_succ_cons]
        congr 1
        apply List.ext_getElem?
        intro j
        by_cases hjk : j = k
        · subst hjk
          rw [getElem?_modifyAt_eq]
          by_cases hlt : j < cs.length
          · have hsh : shiftFrontier (insert ((j + 1) :: p') f) (j + 1) =
                insert p' (shiftFrontier f (j + 1)) := by
              ext q
              simp [mem_shiftFrontier]
            have hfront' : IsFrontier (insert p' (shiftFrontier f (j + 1) : Set TreePath)) := by
              intro q₁ hq₁ q₂ hq₂ hpref
              have h1 : (j + 1) :: q₁ ∈ insert ((j + 1) :: p') (f : Set TreePath) := by
                rcases hq₁ with rfl | hq₁
                · exact Set.mem_insert _ _
                · exact Set.mem_insert_of_mem _ (mem_shiftFrontier.mp hq₁)
              have h2 : (j + 1) :: q₂ ∈ insert ((j + 1) :: p') (f : Set TreePath) := by
                rcases hq₂ with rfl | hq₂
                · exact Set.mem_insert _ _
                · exact Set.mem_insert_of_mem _ (mem_shiftFrontier.mp hq₂)
              have heq := hfront _ h1 _ h2 (List.cons_prefix_cons.mpr ⟨rfl, hpref⟩)
              exact (List.cons.inj heq).2
            have hp' : p' ∉ shiftFrontier f (j + 1) := by rwa [mem_shiftFrontier]
            have hrec := subst_massSubst_of_insert_frontier cs[j] (shiftFrontier f (j + 1))
              (fun q ↦ σ ((j + 1) :: q)) hp' hfront'
            rw [List.getElem?_eq_getElem (by simp [hlt]),
              List.getElem?_eq_getElem (by simp [hlt])]
            simp only [List.getElem_map, List.getElem_zipIdx, Option.map_some, Nat.add_comm 1 j,
              hsh]
            exact congrArg some hrec
          · rw [List.getElem?_eq_none (by simp; omega),
              List.getElem?_eq_none (by simp; omega), Option.map_none]
        · rw [getElem?_modifyAt_ne _ hjk]
          by_cases hlt : j < cs.length
          · have hsh : shiftFrontier (insert ((k + 1) :: p') f) (j + 1) =
                shiftFrontier f (j + 1) := by
              ext q
              simp [mem_shiftFrontier, hjk]
            rw [List.getElem?_eq_getElem (by simp [hlt]),
              List.getElem?_eq_getElem (by simp [hlt])]
            simp [List.getElem_zipIdx, Nat.add_comm 1 j, hsh]
          · rw [List.getElem?_eq_none (by simp; omega),
              List.getElem?_eq_none (by simp; omega)]
termination_by sizeOf t
decreasing_by
  have hmem : cs[j] ∈ cs := List.getElem_mem hlt
  have hlt_sz := List.sizeOf_lt_of_mem hmem
  simp_wf
  omega

/-- **Mass Substitution Theorem (`main.tex:233-236`)**: mass substitution over a finite frontier `f`
is equivalent to applying single-path substitutions `t[p ← σ p]` serially in any order `l`. -/
theorem massSubst_eq_foldl_subst (t : LabeledTree α) (f : Finset TreePath)
    (hfront : IsFrontier (f : Set TreePath)) (σ : TreePath → LabeledTree α)
    (l : List TreePath) (hnodup : l.Nodup) (hmem : ∀ p, p ∈ l ↔ p ∈ f) :
    l.foldl (fun acc p ↦ acc.subst p (σ p)) t = t.massSubst f σ := by
  induction l generalizing f with
  | nil =>
    have hf : f = ∅ := by
      ext p
      simpa using (hmem p).symm
    subst hf
    exact (massSubst_empty t σ).symm
  | cons p₀ rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp₀_not_rest, hnodup_rest⟩
    let f' : Finset TreePath := f.erase p₀
    have hp₀_mem_f : p₀ ∈ f := (hmem p₀).mp (List.mem_cons_self ..)
    have hf_eq : insert p₀ f' = f := Finset.insert_erase hp₀_mem_f
    have hfront' : IsFrontier (f' : Set TreePath) := by
      intro p₁ hp₁ p₂ hp₂ hpref
      exact hfront p₁ (Finset.erase_subset p₀ f hp₁) p₂ (Finset.erase_subset p₀ f hp₂) hpref
    have hmem' : ∀ p, p ∈ rest ↔ p ∈ f' := by
      intro p
      simp only [f', Finset.mem_erase, ← hmem p, List.mem_cons]
      constructor
      · intro hp
        exact ⟨fun h ↦ hp₀_not_rest (h ▸ hp), Or.inr hp⟩
      · rintro ⟨hne, rfl | hp⟩
        · exact (hne rfl).elim
        · exact hp
    have hcomm_fold : ∀ (l' : List TreePath) (u : LabeledTree α),
        (∀ q ∈ l', ¬ p₀ <+: q ∧ ¬ q <+: p₀) →
        l'.foldl (fun acc q ↦ acc.subst q (σ q)) (u.subst p₀ (σ p₀)) =
        (l'.foldl (fun acc q ↦ acc.subst q (σ q)) u).subst p₀ (σ p₀) := by
      intro l'
      induction l' with
      | nil => intro _ _; rfl
      | cons q₀ qs ih' =>
        intro u hdisj
        simp only [List.foldl_cons]
        have hq₀ := hdisj q₀ (List.mem_cons_self ..)
        rw [subst_comm u (σ p₀) (σ q₀) hq₀.1 hq₀.2]
        exact ih' (u.subst q₀ (σ q₀)) (fun q hq ↦ hdisj q (List.mem_cons_of_mem _ hq))
    rw [List.foldl_cons, hcomm_fold rest t, ih f' hfront' hnodup_rest hmem']
    · have hfront_ins : IsFrontier (insert p₀ (f' : Set TreePath)) := by
        simpa only [← Finset.coe_insert, hf_eq] using hfront
      rw [subst_massSubst_of_insert_frontier t f' σ (Finset.notMem_erase p₀ f) hfront_ins, hf_eq]
    · intro q hq
      have hqf : q ∈ f := (hmem q).mp (List.mem_cons_of_mem _ hq)
      have hne : q ≠ p₀ := fun h ↦ hp₀_not_rest (h ▸ hq)
      exact ⟨fun h ↦ hne (hfront q hqf p₀ hp₀_mem_f h),
        fun h ↦ hne (hfront p₀ hp₀_mem_f q hqf h).symm⟩

/-- Left-to-right list of leaf labels of a tree (`yield_t`, `main.tex:238-247`). -/
def leaves : LabeledTree α → List α
  | .node a [] => [a]
  | .node _ (c :: cs) =>
    ((c :: cs).attach.flatMap fun ⟨ch, _⟩ ↦ ch.leaves)

/-- Leaves of a leaf node. -/
@[simp] theorem leaves_leaf (a : α) : (leaf a).leaves = [a] := by
  unfold leaf leaves
  rfl

/-- Leaves of a node with no children. -/
@[simp] theorem leaves_node_nil (a : α) : (node a []).leaves = [a] := by
  unfold leaves
  rfl

/-- Leaves of a node with at least one child. -/
theorem leaves_node_cons (a : α) (c : LabeledTree α) (cs : List (LabeledTree α)) :
    (node a (c :: cs)).leaves = (c :: cs).flatMap leaves := by
  rw [leaves]
  exact flatMap_attach_eq (c :: cs) leaves

/-- `yield_t(X)` via a boolean membership filter (`main.tex:238-245`). -/
@[expose]
def yieldFilter (P : α → Bool) (t : LabeledTree α) : List α :=
  t.leaves.filter P

/-- Root of `(node a cs).subst ((k + 1) :: p) s` is `a`. -/
@[simp]
theorem root_subst_succ_cons (a : α) (cs : List (LabeledTree α)) (k : ℕ) (p : TreePath)
    (s : LabeledTree α) : ((node a cs).subst ((k + 1) :: p) s).root = a := by rfl

/-- Number of children of `(node a cs).subst ((k + 1) :: p) s` equals `cs.length`. -/
@[simp]
theorem length_children_subst_succ_cons (a : α) (cs : List (LabeledTree α)) (k : ℕ)
    (p : TreePath) (s : LabeledTree α) :
    ((node a cs).subst ((k + 1) :: p) s).children.length = cs.length :=
  length_modifyAt cs k _

/-- Child `k` of `(node a cs).subst ((k + 1) :: p) s` is modified by `subst p s`. -/
theorem children_subst_succ_cons_getElem?_eq (a : α) (cs : List (LabeledTree α)) (k : ℕ)
    (p : TreePath) (s : LabeledTree α) :
    ((node a cs).subst ((k + 1) :: p) s).children[k]? = cs[k]?.map fun c ↦ c.subst p s :=
  getElem?_modifyAt_eq cs k _

/-- Child `j ≠ k` of `(node a cs).subst ((k + 1) :: p) s` is unchanged. -/
theorem children_subst_succ_cons_getElem?_ne (a : α) (cs : List (LabeledTree α)) {j k : ℕ}
    (hjk : j ≠ k) (p : TreePath) (s : LabeledTree α) :
    ((node a cs).subst ((k + 1) :: p) s).children[j]? = cs[j]? :=
  getElem?_modifyAt_ne cs hjk _

/-- Substituting at `(k + 1) :: p` yields a `.node a` with children equal to
`((node a cs).subst ((k + 1) :: p) s).children`. -/
theorem subst_succ_cons_eq_node (a : α) (cs : List (LabeledTree α)) (k : ℕ) (p : TreePath)
    (s : LabeledTree α) :
    (node a cs).subst ((k + 1) :: p) s =
      node a ((node a cs).subst ((k + 1) :: p) s).children := by rfl

/-- `subst` at `p` followed by `subst` at `p ++ q` collapses to `subst` at `p` of the inner
substitution. -/
theorem subst_subst_append (u v w : LabeledTree α) (p q : TreePath) :
    (u.subst p v).subst (p ++ q) w = u.subst p (v.subst q w) := by
  induction p generalizing u with
  | nil => rfl
  | cons i p' ih =>
    cases i with
    | zero => rfl
    | succ k =>
      cases u with
      | node x cs =>
        simp only [List.cons_append, subst_succ_cons]
        congr 1
        rw [modifyAt_same]
        apply List.ext_getElem?
        intro j
        by_cases hjk : j = k
        · subst hjk
          simp only [getElem?_modifyAt_eq]
          cases cs[j]? with
          | none => rfl
          | some c =>
            simp only [Option.map_some, Function.comp_apply]
            exact congrArg some (ih c)
        · simp [getElem?_modifyAt_ne _ hjk]

/-- The monadic string `mstring_t(p)` along path `p` from the root down (`main.tex:253`). -/
def mstring : LabeledTree α → TreePath → List α
  | .node a _, [] => [a]
  | .node a _, 0 :: _ => [a]
  | .node a cs, (k + 1) :: p =>
    match cs[k]? with
    | none => [a]
    | some c => a :: c.mstring p

/-- Paths in `t` (in lexicographic order) whose monadic string matches `s` pointwise under `r`,
representing `mpaths_t^\approx(s)` (`main.tex:251-252`). -/
@[expose]
def mpathsRel (r : α → β → Prop) [DecidableRel r] (t : LabeledTree α) (s : List β) :
    List TreePath :=
  t.paths.filter fun p ↦ decide (List.Forall₂ r (t.mstring p) s)

/-- All monadic strings `mstrings_t` of `t` (`main.tex:254`). -/
@[expose]
def mstrings (t : LabeledTree α) : Set (List α) :=
  { s | ∃ p ∈ t.paths, t.mstring p = s }

/-- Sequence of subtrees $t \downarrow^\approx s$ along monadic string `s` in lexicographic path
order (`main.tex:255-260`). -/
@[expose]
def subtreesAlong (r : α → β → Prop) [DecidableRel r] (t : LabeledTree α) (s : List β) :
    List (LabeledTree α) :=
  (t.mpathsRel r s).filterMap t.subtree

/-- Every path in `mpathsRel r t s` is a valid path of `t` whose monadic string matches `s`
(`main.tex:254`). -/
theorem mem_mpathsRel_iff (r : α → β → Prop) [DecidableRel r] (t : LabeledTree α) (s : List β)
    (p : TreePath) :
    p ∈ t.mpathsRel r s ↔ p ∈ t.paths ∧ List.Forall₂ r (t.mstring p) s := by
  simp [mpathsRel]

/-- `mpathsRel r t s` is strictly sorted in lexicographic path order. -/
theorem pairwise_pathLex_mpathsRel (r : α → β → Prop) [DecidableRel r] (t : LabeledTree α)
    (s : List β) : (t.mpathsRel r s).Pairwise pathLex :=
  (pairwise_pathLex_paths t).filter _

/-- The `i`-th element of `t.subtreesAlong r s` is the subtree at the `i`-th path in
`t.mpathsRel r s` (`main.tex:261-262`). -/
theorem subtreesAlong_getElem?_eq_mpathsRel (r : α → β → Prop) [DecidableRel r]
    (t : LabeledTree α) (s : List β) (i : ℕ) :
    (t.subtreesAlong r s)[i]? = ((t.mpathsRel r s)[i]?).bind t.subtree := by
  have hsome : ∀ p ∈ t.mpathsRel r s, (t.subtree p).isSome := fun p hp ↦
    (mem_paths_iff_isSome_subtree t p).mp ((mem_mpathsRel_iff r t s p).mp hp).1
  suffices h : ∀ (l : List TreePath), (∀ p ∈ l, (t.subtree p).isSome) →
      (l.filterMap t.subtree)[i]? = (l[i]?).bind t.subtree from h _ hsome
  intro l hl
  induction l generalizing i with
  | nil => simp
  | cons p ps ih =>
    cases hst : t.subtree p with
    | none =>
      have := hl p (List.mem_cons_self ..)
      simp [hst] at this
    | some u =>
      simp only [List.filterMap_cons, hst]
      cases i with
      | zero => simp [hst]
      | succ i' =>
        simp only [List.getElem?_cons_succ]
        exact ih i' (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))

end LabeledTree

end Papers.arxiv_1502_02328
