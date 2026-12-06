module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Graehl, "Context-free Algorithms",
   arXiv:1502.02328, https://arxiv.org/abs/1502.02328. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_1502_02328.IndexedTrees

import Mathlib.Data.Finset.Image
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Zip
import Mathlib.Tactic.Linarith

/-!
# Weighted Regular Tree Grammars and Derivation Trees

This module formalizes Section 2.4 (`main.tex`, lines 276–319,
`arXiv:1502.02328`) of Jonathan Graehl's *Context-free Algorithms*:

- **Weighted regular tree grammars (wRTG)**: `RTGProduction`, `WeightedRTG`, derivation histories
  `DerivHistory`, multiplicative weights `historyWeight`, leftmost histories `IsLeftmost`,
  single-step/multi-step/leftmost derivation relations (`SingleStepDerives`, `Derives`,
  `LeftmostDerives`), derivation and tree weights (`derivationWeight`, `treeWeight`), and the
  weighted tree language `language`.
- **Derivation tree grammar $DG(G)$ and exact bijection**: `derivTreeGrammar`, `DerivTree`, and
  `derivTreeEquivLeftmostDerivation`, establishing the exact weight-preserving bijection between
  derivation trees of $DG(G)$ and leftmost tree-producing derivations in $G$ (`main.tex:314-319`).
-/

public section

namespace Papers.arxiv_1502_02328

universe u v

/-! ### Weighted Regular Tree Grammars (wRTG) -/

/-- A weighted production rule `(lhs, rhs, weight)` in a weighted regular tree grammar, with
`rhs ∈ T_Σ(N)` and `weight > 0` (`main.tex:281-283`). -/
@[ext]
structure RTGProduction (T : Type u) (N : Type v) where
  /-- Left-hand side nonterminal `l ∈ N`. -/
  lhs : N
  /-- Right-hand side indexed tree `r ∈ T_Σ(N)`. -/
  rhs : LabeledTree (T ⊕ N)
  /-- Only leaves of `rhs` may be labeled by nonterminals. -/
  rhs_indexed : rhs.IsIndexedTree
  /-- Strictly positive rule weight `w ∈ ℝ⁺`. -/
  weight : ℝ
  /-- Positivity witness `0 < w`. -/
  weight_pos : 0 < weight

/-- A weighted regular tree grammar (wRTG) $G = (\Sigma, N, S, P)$ (`main.tex:278-283`). -/
@[ext]
structure WeightedRTG (T : Type u) (N : Type v) where
  /-- Finite set of nonterminals `N`. -/
  nonterminals : Finset N
  /-- Start nonterminal `S ∈ N`. -/
  start : N
  /-- Membership of start nonterminal in `nonterminals`. -/
  start_mem : start ∈ nonterminals
  /-- Finite set of weighted productions `P`. -/
  rules : Finset (RTGProduction T N)
  /-- All left-hand and right-hand nonterminals of every production belong to `nonterminals`. -/
  rules_valid : ∀ p ∈ rules, p.lhs ∈ nonterminals ∧ ∀ n ∈ p.rhs.yieldN, n ∈ nonterminals

/-- A derivation history is a finite log of `(path, production)` rewrite steps (`main.tex:285`). -/
abbrev DerivHistory (T : Type u) (N : Type v) : Type (max u v) :=
  List (TreePath × RTGProduction T N)

/-- Weight $w(h) = \prod_{i=1}^n w_i$ of a derivation history (`main.tex:300`). -/
@[expose]
def historyWeight {T : Type u} {N : Type v} (h : DerivHistory T N) : ℝ :=
  (h.map fun step ↦ step.2.weight).prod

/-- Empty derivation history has weight `1`. -/
@[simp]
theorem historyWeight_nil {T : Type u} {N : Type v} :
    historyWeight ([] : DerivHistory T N) = 1 := rfl

/-- Weight of a concatenated derivation history is the product of weights. -/
@[simp]
theorem historyWeight_append {T : Type u} {N : Type v} (h₁ h₂ : DerivHistory T N) :
    historyWeight (h₁ ++ h₂) = historyWeight h₁ * historyWeight h₂ := by
  simp [historyWeight]

/-- Weight of a cons derivation history. -/
@[simp]
theorem historyWeight_cons {T : Type u} {N : Type v} (step : TreePath × RTGProduction T N)
    (h : DerivHistory T N) : historyWeight (step :: h) = step.2.weight * historyWeight h := by
  simp [historyWeight]

private theorem list_prod_pos : ∀ l : List ℝ, (∀ r ∈ l, 0 < r) → 0 < l.prod
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.prod_cons]
    exact mul_pos (h x (List.mem_cons_self ..))
      (list_prod_pos xs fun r hr ↦ h r (List.mem_cons_of_mem _ hr))

/-- Every derivation history has strictly positive weight. -/
theorem historyWeight_pos {T : Type u} {N : Type v} (h : DerivHistory T N) :
    0 < historyWeight h := by
  apply list_prod_pos
  intro r hr
  rw [List.mem_map] at hr
  rcases hr with ⟨s, _, rfl⟩
  exact s.2.weight_pos

/-- A derivation history `h` is *leftmost* iff no step occurs at a path lexicographically strictly
before its predecessor: $\forall 1 \le i < n,\; p_{i+1} \not<_{\mathrm{lex}} p_i$ (`main.tex:300`).
-/
def IsLeftmost {T : Type u} {N : Type v} : DerivHistory T N → Prop
  | [] => True
  | [_] => True
  | s₁ :: s₂ :: rest => ¬ pathLex s₂.1 s₁.1 ∧ IsLeftmost (s₂ :: rest)

/-- The empty derivation history is leftmost. -/
@[simp]
theorem isLeftmost_nil {T : Type u} {N : Type v} : IsLeftmost ([] : DerivHistory T N) := by
  rw [IsLeftmost]; trivial

/-- Any singleton derivation history is leftmost. -/
@[simp]
theorem isLeftmost_singleton {T : Type u} {N : Type v} (s : TreePath × RTGProduction T N) :
    IsLeftmost [s] := by
  rw [IsLeftmost]; trivial

/-- Characterization of `IsLeftmost` on a two-or-more element history. -/
theorem isLeftmost_cons_cons {T : Type u} {N : Type v}
    (s₁ s₂ : TreePath × RTGProduction T N) (rest : DerivHistory T N) :
    IsLeftmost (s₁ :: s₂ :: rest) ↔ ¬ pathLex s₂.1 s₁.1 ∧ IsLeftmost (s₂ :: rest) := by
  rw [IsLeftmost]

/-- Single-step derivation relation $\Rightarrow_G$ on pairs `(tree, history)`
(`main.tex:284-293`). -/
@[expose]
def SingleStepDerives {T : Type u} {N : Type v} (G : WeightedRTG T N) :
    (LabeledTree (T ⊕ N) × DerivHistory T N) →
    (LabeledTree (T ⊕ N) × DerivHistory T N) → Prop :=
  fun s₁ s₂ ↦
    ∃ p ∈ G.rules, ∃ loc ∈ s₁.1.paths,
      s₁.1.labelAt loc = some (.inr p.lhs) ∧
      s₂.1 = s₁.1.subst loc p.rhs ∧
      s₂.2 = s₁.2 ++ [(loc, p)]

/-- Multi-step derivation relation $\Rightarrow_G^\star$, the reflexive-transitive closure of
`SingleStepDerives G` (`main.tex:302-303`). -/
@[expose]
def Derives {T : Type u} {N : Type v} (G : WeightedRTG T N) :
    (LabeledTree (T ⊕ N) × DerivHistory T N) →
    (LabeledTree (T ⊕ N) × DerivHistory T N) → Prop :=
  Relation.ReflTransGen (SingleStepDerives G)

/-- Leftmost derivation relation $\Rightarrow_G^{L\star}$ from `(a, [])` to `(b, h)`
(`main.tex:304-305`). -/
@[expose]
def LeftmostDerives {T : Type u} {N : Type v} (G : WeightedRTG T N)
    (a b : LabeledTree (T ⊕ N)) (h : DerivHistory T N) : Prop :=
  Derives G (a, []) (b, h) ∧ IsLeftmost h

/-- Weight $w_G(a, b)$ of deriving `b` from `a` in `G` (`main.tex:307-309`). -/
noncomputable def derivationWeight {T : Type u} {N : Type v} (G : WeightedRTG T N)
    (a b : LabeledTree (T ⊕ N)) : ℝ :=
  ∑' h : { h : DerivHistory T N // LeftmostDerives G a b h }, historyWeight h.1

/-- Weight $W_G(t) = w_G(S, t)$ of a terminal tree `t ∈ T_Σ` in `G` (`main.tex:309-310`). -/
noncomputable def treeWeight {T : Type u} {N : Type v} (G : WeightedRTG T N) (t : LabeledTree T) :
    ℝ :=
  derivationWeight G (.leaf (.inr G.start)) (t.map Sum.inl)

/-- Weighted regular tree language $L_G \subseteq T_\Sigma \times \mathbb{R}^+$ produced by `G`
(`main.tex:310-312`). -/
def language {T : Type u} {N : Type v} (G : WeightedRTG T N) : Set (LabeledTree T × ℝ) :=
  { tw | 0 < tw.2 ∧ treeWeight G tw.1 = tw.2 }

/-- The production $l \to^w p(\mathrm{yield}_N(r))$ in the derivation tree grammar $DG(G)$
(`main.tex:314-318`). -/
def RTGProduction.toDerivRule {T : Type u} {N : Type v} (p : RTGProduction T N) :
    RTGProduction (RTGProduction T N) N where
  lhs := p.lhs
  rhs := .node (.inl p) (p.rhs.yieldN.map fun n ↦ .leaf (.inr n))
  rhs_indexed := by
    rw [LabeledTree.isIndexedTree_inl]
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨n, _, rfl⟩
    exact LabeledTree.isIndexedTree_leaf_inr n
  weight := p.weight
  weight_pos := p.weight_pos

@[simp]
theorem RTGProduction.toDerivRule_lhs {T : Type u} {N : Type v} (p : RTGProduction T N) :
    p.toDerivRule.lhs = p.lhs := by rfl

theorem RTGProduction.toDerivRule_rhs {T : Type u} {N : Type v} (p : RTGProduction T N) :
    p.toDerivRule.rhs = .node (.inl p) (p.rhs.yieldN.map fun n ↦ .leaf (.inr n)) := by rfl

@[simp]
theorem RTGProduction.toDerivRule_weight {T : Type u} {N : Type v} (p : RTGProduction T N) :
    p.toDerivRule.weight = p.weight := by rfl

theorem RTGProduction.toDerivRule_injective {T : Type u} {N : Type v} :
    Function.Injective (RTGProduction.toDerivRule (T := T) (N := N)) := fun _ _ h ↦
  Sum.inl.inj (congrArg (fun q ↦ q.rhs.root) h)

private theorem nontermPaths_map_leaf_inr_aux {T : Type u} {N : Type v} :
    ∀ (l : List N) (k : ℕ),
      ((l.map fun m ↦ LabeledTree.leaf (Sum.inr m : T ⊕ N)).zipIdx k).flatMap
          (fun ci ↦ ci.1.nontermPaths.map fun pn ↦ (ci.2 :: pn.1, pn.2)) =
        (List.range l.length).zipWith (fun i n ↦ ([i + k], n)) l
  | [], _ => rfl
  | m :: ms, k => by
    rw [List.map_cons, List.zipIdx_cons, List.flatMap_cons, LabeledTree.nontermPaths_inr_leaf,
      List.map_singleton, List.singleton_append, nontermPaths_map_leaf_inr_aux ms (k + 1),
      List.length_cons, List.range_succ_eq_map, List.zipWith_cons_cons, List.zipWith_map_left]
    congr 1
    · simp
    · apply List.ext_getElem (by simp)
      intro i hi₁ _; simp; omega

theorem RTGProduction.toDerivRule_nontermPaths {T : Type u} {N : Type v}
    (p : RTGProduction T N) :
    p.toDerivRule.rhs.nontermPaths =
      (List.range p.rhs.yieldN.length).zipWith (fun i n ↦ ([i + 1], n)) p.rhs.yieldN := by
  simp only [RTGProduction.toDerivRule, LabeledTree.nontermPaths_inl]
  exact nontermPaths_map_leaf_inr_aux p.rhs.yieldN 1

@[simp]
theorem RTGProduction.toDerivRule_yieldN {T : Type u} {N : Type v} (p : RTGProduction T N) :
    p.toDerivRule.rhs.yieldN = p.rhs.yieldN := by
  rw [LabeledTree.yieldN_eq_map_snd, p.toDerivRule_nontermPaths]
  have aux : ∀ (l : List N) (k : ℕ),
      ((List.range l.length).zipWith (fun i n ↦ ([i + k], n)) l).map Prod.snd = l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro k
      rw [List.length_cons, List.range_succ_eq_map, List.zipWith_cons_cons,
        List.zipWith_map_left, List.map_cons]
      congr 1
      have h := ih (k + 1)
      simpa [Nat.add_assoc, Nat.add_comm] using h
  exact aux p.rhs.yieldN 1

/-- The derivation tree grammar $DG(G) = (P, N, S, P')$ of a wRTG $G$ (`main.tex:314-318`). -/
noncomputable def derivTreeGrammar {T : Type u} {N : Type v} (G : WeightedRTG T N) :
    WeightedRTG (RTGProduction T N) N := by
  classical
  exact
    { nonterminals := G.nonterminals
      start := G.start
      start_mem := G.start_mem
      rules := G.rules.image RTGProduction.toDerivRule
      rules_valid := by
        intro q hq
        rw [Finset.mem_image] at hq
        rcases hq with ⟨p, hp, rfl⟩
        have hv := G.rules_valid p hp
        refine ⟨hv.1, ?_⟩
        intro n hn
        rw [p.toDerivRule_yieldN] at hn
        exact hv.2 n hn }

theorem mem_derivTreeGrammar_rules {T : Type u} {N : Type v} {G : WeightedRTG T N}
    {p : RTGProduction T N} (hp : p ∈ G.rules) :
    p.toDerivRule ∈ (derivTreeGrammar G).rules := by
  classical
  simp only [derivTreeGrammar]
  exact Finset.mem_image_of_mem _ hp

/-- A derivation tree for nonterminal `A` in a wRTG `G`: each node is labeled by a production
`p ∈ G.rules` with `p.lhs = A` and has one child derivation tree for each nonterminal occurrence
in `p.rhs.yieldN` (`main.tex:314-319`). -/
inductive DerivTree {T : Type u} {N : Type v} (G : WeightedRTG T N) : N → Type (max u v)
  /-- Root production `p ∈ G.rules` and child derivation trees for every nonterminal leaf of
  `p.rhs`. -/
  | mk (p : RTGProduction T N) (hp : p ∈ G.rules)
      (children : ∀ j : Fin p.rhs.yieldN.length, DerivTree G (p.rhs.yieldN.get j)) :
      DerivTree G p.lhs

namespace DerivTree

variable {T : Type u} {N : Type v} {G : WeightedRTG T N}

/-- Underlying production-labeled tree in $T_P$ produced by $DG(G)$ (`main.tex:314-319`). -/
def toLabeledTree {A : N} : DerivTree G A → LabeledTree (RTGProduction T N)
  | .mk p _ ch =>
    .node p ((List.finRange p.rhs.yieldN.length).map fun j ↦ (ch j).toLabeledTree)

/-- Equation lemma for `DerivTree.toLabeledTree` on `.mk`. -/
@[simp]
theorem toLabeledTree_mk (p : RTGProduction T N) (hp : p ∈ G.rules)
    (ch : ∀ j : Fin p.rhs.yieldN.length, DerivTree G (p.rhs.yieldN.get j)) :
    (DerivTree.mk p hp ch).toLabeledTree =
      .node p ((List.finRange p.rhs.yieldN.length).map fun j ↦ (ch j).toLabeledTree) := by rfl

/-- Multiplicative weight of a derivation tree (product of all production weights in the tree). -/
def weight {A : N} : DerivTree G A → ℝ
  | .mk p _ ch =>
    p.weight * ((List.finRange p.rhs.yieldN.length).map fun j ↦ (ch j).weight).prod

/-- Equation lemma for `DerivTree.weight` on `.mk`. -/
@[simp]
theorem weight_mk (p : RTGProduction T N) (hp : p ∈ G.rules)
    (ch : ∀ j : Fin p.rhs.yieldN.length, DerivTree G (p.rhs.yieldN.get j)) :
    (DerivTree.mk p hp ch).weight =
      p.weight * ((List.finRange p.rhs.yieldN.length).map fun j ↦ (ch j).weight).prod := by rfl

/-- Every derivation tree has strictly positive weight. -/
theorem weight_pos {A : N} (d : DerivTree G A) : 0 < d.weight := by
  induction d with
  | mk p _ ch ih =>
    simp only [weight]
    apply mul_pos p.weight_pos
    apply list_prod_pos
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨j, _, rfl⟩
    exact ih j

/-- Evaluate a `DerivTree` as a terminal tree in $T_\Sigma$ by substituting child trees at
`p.rhs.nontermPaths`. -/
def eval {A : N} : DerivTree G A → LabeledTree T
  | .mk p _ ch =>
    let pairs : List (TreePath × LabeledTree T) :=
      (List.finRange p.rhs.yieldN.length).map fun j ↦
        ((p.rhs.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1, (ch j).eval)
    let res : LabeledTree (T ⊕ N) :=
      pairs.foldl (fun acc pt ↦ acc.subst pt.1 (pt.2.map Sum.inl)) p.rhs
    have hidx : res.IsIndexedTree := by
      have aux : ∀ (l : List (TreePath × LabeledTree T)) (u : LabeledTree (T ⊕ N)),
          u.IsIndexedTree →
          (l.foldl (fun acc pt ↦ acc.subst pt.1 (pt.2.map Sum.inl)) u).IsIndexedTree := by
        intro l
        induction l with
        | nil => intro _ hu; exact hu
        | cons x xs ih =>
          intro u hu
          exact ih _
            (LabeledTree.isIndexedTree_subst hu (LabeledTree.isIndexedTree_map_inl x.2) x.1)
      exact aux pairs p.rhs p.rhs_indexed
    have hnt : res.nontermPaths = [] := by
      have aux : ∀ (l : List (TreePath × LabeledTree T)) (u : LabeledTree (T ⊕ N)),
          u.IsIndexedTree →
          (∀ x ∈ l, ∃ n, (x.1, n) ∈ u.nontermPaths) →
          l.Pairwise (fun x y ↦ x.1 ≠ y.1) →
          (l.foldl (fun acc pt ↦ acc.subst pt.1 (pt.2.map Sum.inl)) u).nontermPaths =
            u.nontermPaths.filter fun pn ↦ ∀ x ∈ l, pn.1 ≠ x.1 := by
        intro l
        induction l with
        | nil => intro u _ _ _; simp
        | cons x xs ih =>
          intro u hu hmem hpw
          rw [List.pairwise_cons] at hpw
          rcases hmem x (List.mem_cons_self ..) with ⟨n, hn⟩
          have hu' : (u.subst x.1 (x.2.map Sum.inl)).IsIndexedTree :=
            LabeledTree.isIndexedTree_subst hu (LabeledTree.isIndexedTree_map_inl x.2) x.1
          have hnt' := LabeledTree.nontermPaths_subst_terminal hu hn x.2
          rw [List.foldl_cons, ih _ hu']
          · rw [hnt', List.filter_filter]
            apply List.filter_congr
            intro pn _
            by_cases h1 : pn.1 ≠ x.1
            · simp [h1]
            · simp [h1]
          · intro y hy
            rcases hmem y (List.mem_cons_of_mem _ hy) with ⟨m, hm⟩
            refine ⟨m, ?_⟩
            rw [hnt', List.mem_filter]
            exact ⟨hm, decide_eq_true (Ne.symm (hpw.1 y hy))⟩
          · exact hpw.2
      have hpw_pairs : pairs.Pairwise (fun x y ↦ x.1 ≠ y.1) := by
        rw [List.pairwise_map]
        have hpw_nt := LabeledTree.pairwise_nontermPaths p.rhs
        refine (List.pairwise_lt_finRange _).imp ?_
        intro j₁ j₂ hlt heq
        have hpair := List.pairwise_iff_getElem.mp hpw_nt j₁.1 j₂.1
          (by simpa using j₁.2)
          (by simpa using j₂.2) hlt
        exact pathLex_irrefl _ (heq ▸ hpair.1)
      have hmem_pairs : ∀ x ∈ pairs, ∃ n, (x.1, n) ∈ p.rhs.nontermPaths := by
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨j, _, rfl⟩
        exact ⟨(p.rhs.nontermPaths.get ⟨j.1, by simpa using j.2⟩).2,
          List.get_mem _ _⟩
      rw [aux pairs p.rhs p.rhs_indexed hmem_pairs hpw_pairs, List.filter_eq_nil_iff]
      intro pn hpn
      simp only [decide_eq_true_eq, not_forall, not_not]
      rcases List.getElem_of_mem hpn with ⟨k, hk, hget⟩
      have hk' : k < p.rhs.yieldN.length := by simpa using hk
      refine ⟨(pn.1, (ch ⟨k, hk'⟩).eval), ?_, rfl⟩
      rw [List.mem_map]
      refine ⟨⟨k, hk'⟩, List.mem_finRange _, ?_⟩
      simp [← hget]
    LabeledTree.unwrapTerminal res hidx hnt

/-- Equation relating `d.eval.map Sum.inl` to folding substitutions over `p.rhs.nontermPaths`. -/
theorem map_inl_eval_mk (p : RTGProduction T N) (hp : p ∈ G.rules)
    (ch : ∀ j : Fin p.rhs.yieldN.length, DerivTree G (p.rhs.yieldN.get j)) :
    ((DerivTree.mk p hp ch).eval).map Sum.inl =
      ((List.finRange p.rhs.yieldN.length).map fun j ↦
        ((p.rhs.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1,
          (ch j).eval)).foldl (fun acc pt ↦ acc.subst pt.1 (pt.2.map Sum.inl)) p.rhs := by
  change (LabeledTree.unwrapTerminal
      (((List.finRange p.rhs.yieldN.length).map fun j ↦
        ((p.rhs.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1, (ch j).eval)).foldl
          (fun acc pt ↦ acc.subst pt.1 (pt.2.map Sum.inl)) p.rhs) _ _).map Sum.inl = _
  exact LabeledTree.map_inl_unwrapTerminal _ _ _

private theorem eval_cast {A B : N} (h : A = B) (d : DerivTree G A) :
    (h ▸ d).eval = d.eval := by
  subst h
  rfl

/-- Preorder leftmost derivation history of a derivation tree anchored at prefix `pre`. -/
def toHistoryAt {A : N} (pre : TreePath) : DerivTree G A → DerivHistory T N
  | .mk p _ ch =>
    (pre, p) :: (List.finRange p.rhs.yieldN.length).flatMap fun j ↦
      (ch j).toHistoryAt (pre ++ (p.rhs.nontermPaths.get ⟨j.1, by
        simpa using j.2⟩).1)

/-- The canonical leftmost derivation history of a derivation tree (`pre = []`). -/
@[expose]
def toLeftmostHistory {A : N} (d : DerivTree G A) : DerivHistory T N :=
  d.toHistoryAt []

private theorem toHistoryAt_cast {A B : N} (h : A = B) (pre : TreePath) (d : DerivTree G A) :
    (h ▸ d).toHistoryAt pre = d.toHistoryAt pre := by
  subst h
  rfl

/-- The weight of `d.toHistoryAt pre` equals `d.weight`. -/
theorem historyWeight_toHistoryAt {A : N} (pre : TreePath) (d : DerivTree G A) :
    historyWeight (d.toHistoryAt pre) = d.weight := by
  induction d generalizing pre with
  | mk p hp ch ih =>
    simp only [toHistoryAt, historyWeight_cons, DerivTree.weight]
    congr 1
    simp only [historyWeight, List.map_flatMap]
    rw [List.flatMap, List.prod_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    exact ih j _

/-- The weight of `d.toLeftmostHistory` equals `d.weight`. -/
theorem historyWeight_toLeftmostHistory {A : N} (d : DerivTree G A) :
    historyWeight d.toLeftmostHistory = d.weight :=
  d.historyWeight_toHistoryAt []

/-- Every step in `d.toHistoryAt pre` occurs at a path extending `pre`. -/
theorem prefix_of_mem_toHistoryAt {A : N} (pre : TreePath) (d : DerivTree G A) :
    ∀ step ∈ d.toHistoryAt pre, pre <+: step.1 := by
  induction d generalizing pre with
  | mk p hp ch ih =>
    intro step hstep
    simp only [toHistoryAt, List.mem_cons, List.mem_flatMap] at hstep
    rcases hstep with rfl | ⟨j, _, hj⟩
    · exact List.prefix_refl pre
    · exact (List.prefix_append pre _).trans (ih j _ step hj)

/-- Shifting `toHistoryAt` by prepending a prefix `pre`. -/
theorem toHistoryAt_eq_map_append {A : N} (pre : TreePath) (d : DerivTree G A) :
    d.toHistoryAt pre = d.toLeftmostHistory.map fun s ↦ (pre ++ s.1, s.2) := by
  induction d generalizing pre with
  | mk p hp ch ih =>
    simp only [toLeftmostHistory, toHistoryAt, List.map_cons, List.append_nil, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro j _
    rw [ih j, ih j, List.map_map]
    apply List.map_congr_left
    intro s _
    simp [List.append_assoc]

private theorem isLeftmost_append_of_forall {h₁ h₂ : DerivHistory T N}
    (h1 : IsLeftmost h₁) (h2 : IsLeftmost h₂)
    (h12 : ∀ a ∈ h₁, ∀ b ∈ h₂, ¬ pathLex b.1 a.1) :
    IsLeftmost (h₁ ++ h₂) := by
  induction h₁ with
  | nil => exact h2
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases h₂ with
      | nil => exact isLeftmost_singleton x
      | cons y ys =>
        rw [List.singleton_append, isLeftmost_cons_cons]
        exact ⟨h12 x (List.mem_cons_self ..) y (List.mem_cons_self ..), h2⟩
    | cons x' xs' =>
      rw [List.cons_append, List.cons_append, isLeftmost_cons_cons]
      rw [isLeftmost_cons_cons] at h1
      refine ⟨h1.1, ih h1.2 ?_⟩
      intro a ha b hb
      exact h12 a (List.mem_cons_of_mem _ ha) b hb

/-- `d.toHistoryAt pre` is always leftmost (`IsLeftmost`). -/
theorem isLeftmost_toHistoryAt {A : N} (pre : TreePath) (d : DerivTree G A) :
    IsLeftmost (d.toHistoryAt pre) := by
  induction d generalizing pre with
  | mk p hp ch ih =>
    rw [toHistoryAt]
    have hrest :
        IsLeftmost ((List.finRange p.rhs.yieldN.length).flatMap fun j ↦
          (ch j).toHistoryAt (pre ++ (p.rhs.nontermPaths.get ⟨j.1, by
            simpa using j.2⟩).1)) := by
      have hpw := LabeledTree.pairwise_nontermPaths p.rhs
      have hgen : ∀ (js : List (Fin p.rhs.yieldN.length)),
          js.Pairwise (· < ·) →
          IsLeftmost (js.flatMap fun j ↦
            (ch j).toHistoryAt (pre ++ (p.rhs.nontermPaths.get ⟨j.1, by
              simpa using j.2⟩).1)) := by
        intro js hjs
        induction js with
        | nil => exact isLeftmost_nil
        | cons j₀ js' ihjs =>
          rw [List.pairwise_cons] at hjs
          rw [List.flatMap_cons]
          apply isLeftmost_append_of_forall (ih j₀ _) (ihjs hjs.2)
          intro a ha b hb
          rw [List.mem_flatMap] at hb
          rcases hb with ⟨j₁, hj₁, hb₁⟩
          have hjlt : j₀.1 < j₁.1 := hjs.1 j₁ hj₁
          have hpair := List.pairwise_iff_getElem.mp hpw j₀.1 j₁.1
            (by simpa using j₀.2)
            (by simpa using j₁.2) hjlt
          have hpre_a := prefix_of_mem_toHistoryAt _ (ch j₀) a ha
          have hpre_b := prefix_of_mem_toHistoryAt _ (ch j₁) b hb₁
          rcases hpre_a with ⟨sa, hsa⟩
          rcases hpre_b with ⟨sb, hsb⟩
          rw [← hsa, ← hsb, List.append_assoc, List.append_assoc]
          exact pathLex_asymm (pathLex_append_left pre
            (pathLex_append_right_of_not_prefix hpair.1 hpair.2.1 sa sb))
      exact hgen (List.finRange _) (List.pairwise_lt_finRange _)
    have hhead : ∀ b ∈ ((List.finRange p.rhs.yieldN.length).flatMap fun j ↦
        (ch j).toHistoryAt (pre ++ (p.rhs.nontermPaths.get ⟨j.1, by
          simpa using j.2⟩).1)), ¬ pathLex b.1 pre := by
      intro b hb
      rw [List.mem_flatMap] at hb
      rcases hb with ⟨j, _, hbj⟩
      have hpre_b := (List.prefix_append pre _).trans (prefix_of_mem_toHistoryAt _ (ch j) b hbj)
      rcases hpre_b with ⟨s, hs⟩
      rw [← hs]
      cases s with
      | nil =>
        rw [List.append_nil]
        exact pathLex_irrefl pre
      | cons x xs =>
        exact pathLex_asymm (pathLex_append_of_ne_nil pre (x :: xs) (List.cons_ne_nil _ _))
    exact isLeftmost_append_of_forall (h₁ := [(pre, p)]) (isLeftmost_singleton _) hrest
      (fun a ha b hb ↦ by rw [List.mem_singleton.mp ha]; exact hhead b hb)

end DerivTree

/-! ### Derivation Structural Lemmas and Exact Bijection (`main.tex:314-319`) -/

section DerivationBijection

variable {T : Type u} {N : Type v} {G : WeightedRTG T N}

/-- Appending an arbitrary history prefix preserves `Derives`. -/
theorem derives_append_history {a b : LabeledTree (T ⊕ N)} {h₀ h₁ h₂ : DerivHistory T N}
    (hd : Derives G (a, h₁) (b, h₂)) :
    Derives G (a, h₀ ++ h₁) (b, h₀ ++ h₂) := by
  have aux : ∀ s₁ s₂, Derives G s₁ s₂ → Derives G (s₁.1, h₀ ++ s₁.2) (s₂.1, h₀ ++ s₂.2) := by
    intro s₁ s₂ hder
    induction hder with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨p, hp, loc, hloc, hlbl, hsub, hhist⟩
      exact ih.tail ⟨p, hp, loc, hloc, hlbl, hsub, by rw [hhist, List.append_assoc]⟩
  exact aux (a, h₁) (b, h₂) hd

private theorem derives_history_prefix {s₁ s₂ : LabeledTree (T ⊕ N) × DerivHistory T N}
    (hd : Derives G s₁ s₂) : s₁.2 <+: s₂.2 := by
  induction hd with
  | refl => exact List.prefix_refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨_, _, _, _, _, _, hh⟩
    exact ih.trans ⟨_, hh.symm⟩

/-- Stripping a common history prefix from `Derives`. -/
private theorem derives_strip_history_prefix {a b : LabeledTree (T ⊕ N)}
    {h₀ h₁ h₂ : DerivHistory T N} (hd : Derives G (a, h₀ ++ h₁) (b, h₀ ++ h₂)) :
    Derives G (a, h₁) (b, h₂) := by
  have aux : ∀ s₁ s₂, Derives G s₁ s₂ →
      ∀ h₀' h₁' h₂', s₁.2 = h₀' ++ h₁' → s₂.2 = h₀' ++ h₂' →
      Derives G (s₁.1, h₁') (s₂.1, h₂') := by
    intro s₁ s₂ hder
    induction hder with
    | refl =>
      intro h₀' h₁' h₂' h1 h2
      have heq : h₁' = h₂' := List.append_cancel_left (h1.symm.trans h2)
      subst heq
      exact Relation.ReflTransGen.refl
    | @tail s₂ s₃ hder12 hstep ih =>
      intro h₀' h₁' h₂' h1 h2
      rcases hstep with ⟨p, hp, loc, hloc, hlbl, hsub, hhist⟩
      have h0_pref : h₀' <+: s₂.2 :=
        (h1 ▸ List.prefix_append h₀' h₁').trans (derives_history_prefix hder12)
      rcases h0_pref with ⟨k, hk⟩
      have h3 : h₀' ++ h₂' = h₀' ++ (k ++ [(loc, p)]) := by
        rw [← h2, hhist, ← hk, List.append_assoc]
      have h2' : h₂' = k ++ [(loc, p)] := List.append_cancel_left h3
      exact (ih h₀' h₁' k h1 hk.symm).tail ⟨p, hp, loc, hloc, hlbl, hsub, h2'⟩
  exact aux (a, h₀ ++ h₁) (b, h₀ ++ h₂) hd h₀ h₁ h₂ rfl rfl

/-- `Derives` with empty history holds iff the two trees are equal. -/
theorem derives_nil_iff {a b : LabeledTree (T ⊕ N)} :
    Derives G (a, []) (b, []) ↔ a = b := by
  constructor
  · intro hd
    rcases Relation.ReflTransGen.cases_tail hd with h | ⟨s, _, hstep⟩
    · exact (Prod.mk.inj h).1.symm
    · rcases hstep with ⟨_, _, _, _, _, _, hhist⟩
      simp at hhist
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- Decomposing `Derives G (a, []) (b, step :: rest)` at the first step. -/
theorem derives_cons_iff {a b : LabeledTree (T ⊕ N)}
    {step : TreePath × RTGProduction T N} {rest : DerivHistory T N} :
    Derives G (a, []) (b, step :: rest) ↔
      step.2 ∈ G.rules ∧ step.1 ∈ a.paths ∧ a.labelAt step.1 = some (.inr step.2.lhs) ∧
      Derives G (a.subst step.1 step.2.rhs, []) (b, rest) := by
  constructor
  · intro hd
    rcases Relation.ReflTransGen.cases_head hd with h | ⟨s, hstep, htail⟩
    · have := (Prod.mk.inj h).2
      simp at this
    · rcases hstep with ⟨p, hp, loc, hloc, hlbl, hsub, hhist⟩
      simp only [List.nil_append] at hhist
      have h1 := derives_history_prefix htail
      rw [hhist] at h1
      rcases h1 with ⟨k, hk⟩
      simp only [List.singleton_append, List.cons.injEq] at hk
      rcases hk with ⟨rfl, rfl⟩
      refine ⟨hp, hloc, hlbl, ?_⟩
      have htail' : Derives G (s.1, [(loc, p)] ++ []) (b, [(loc, p)] ++ k) := by
        cases s with
        | mk t₁ h₁ =>
          simp only at hhist ⊢
          rw [List.append_nil, List.singleton_append, ← hhist]
          exact htail
      rw [← hsub]
      exact derives_strip_history_prefix htail'
  · rintro ⟨hp, hloc, hlbl, htail⟩
    have h1 : SingleStepDerives G (a, []) (a.subst step.1 step.2.rhs, [step]) :=
      ⟨step.2, hp, step.1, hloc, hlbl, rfl, rfl⟩
    have h2 : Derives G (a.subst step.1 step.2.rhs, [step]) (b, step :: rest) := by
      simpa using derives_append_history (h₀ := [step]) htail
    exact Relation.ReflTransGen.head h1 h2

/-- Splitting `Derives G (a, []) (b, h₁ ++ h₂)` at an intermediate tree. -/
theorem derives_append_iff {a b : LabeledTree (T ⊕ N)} {h₁ h₂ : DerivHistory T N} :
    Derives G (a, []) (b, h₁ ++ h₂) ↔
      ∃ c, Derives G (a, []) (c, h₁) ∧ Derives G (c, []) (b, h₂) := by
  induction h₁ generalizing a with
  | nil =>
    simp only [List.nil_append, derives_nil_iff]
    exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
  | cons s hs ih =>
    simp only [List.cons_append, derives_cons_iff]
    constructor
    · rintro ⟨hp, hloc, hlbl, hrest⟩
      rcases (ih.mp hrest) with ⟨c, hc₁, hc₂⟩
      exact ⟨c, ⟨hp, hloc, hlbl, hc₁⟩, hc₂⟩
    · rintro ⟨c, ⟨hp, hloc, hlbl, hc₁⟩, hc₂⟩
      exact ⟨hp, hloc, hlbl, ih.mpr ⟨c, hc₁, hc₂⟩⟩

/-- `Derives` preserves `IsIndexedTree`. -/
theorem derives_preserves_isIndexedTree {a b : LabeledTree (T ⊕ N)} {h : DerivHistory T N}
    (ha : a.IsIndexedTree) (hd : Derives G (a, []) (b, h)) : b.IsIndexedTree := by
  induction h generalizing a with
  | nil =>
    rw [derives_nil_iff] at hd
    rwa [← hd]
  | cons s hs ih =>
    rw [derives_cons_iff] at hd
    exact ih (LabeledTree.isIndexedTree_subst ha s.2.rhs_indexed s.1) hd.2.2.2

/-- Shifting a derivation to occur inside a subtree at valid path `pre`. -/
theorem derives_subst_context (t : LabeledTree (T ⊕ N)) (pre : TreePath) (hpre : pre ∈ t.paths)
    {a b : LabeledTree (T ⊕ N)} {h : DerivHistory T N}
    (hd : Derives G (a, []) (b, h)) :
    Derives G (t.subst pre a, []) (t.subst pre b, h.map fun s ↦ (pre ++ s.1, s.2)) := by
  induction h generalizing a with
  | nil =>
    rw [derives_nil_iff] at hd
    subst hd
    exact Relation.ReflTransGen.refl
  | cons s hs ih =>
    rw [derives_cons_iff] at hd
    rcases hd with ⟨hp, hloc, hlbl, htail⟩
    rw [List.map_cons, derives_cons_iff]
    refine ⟨hp, ?_, ?_, ?_⟩
    · rw [LabeledTree.mem_paths_iff_isSome_subtree, LabeledTree.subtree_append,
        LabeledTree.subtree_subst_self hpre, Option.bind_some]
      exact (LabeledTree.mem_paths_iff_isSome_subtree a s.1).mp hloc
    · simp only [LabeledTree.labelAt_eq_map_root, LabeledTree.subtree_append,
        LabeledTree.subtree_subst_self hpre, Option.bind_some]
      exact hlbl
    · rw [LabeledTree.subst_subst_append]
      exact ih htail

/-- Forward soundness: every `DerivTree G A` produces a valid leftmost derivation of `d.eval`. -/
theorem DerivTree.leftmostDerives_toLeftmostHistory {A : N} (d : DerivTree G A) :
    LeftmostDerives G (.leaf (.inr A)) (d.eval.map Sum.inl) d.toLeftmostHistory := by
  refine ⟨?_, d.isLeftmost_toHistoryAt []⟩
  induction d with
  | mk p hp ch ih =>
    rw [toLeftmostHistory, toHistoryAt, derives_cons_iff]
    refine ⟨hp, LabeledTree.nil_mem_paths _, by simp, ?_⟩
    rw [LabeledTree.subst_nil, map_inl_eval_mk]
    have hfold : ∀ (js : List (Fin p.rhs.yieldN.length)) (u : LabeledTree (T ⊕ N)),
        u.IsIndexedTree →
        js.Pairwise (· < ·) →
        (∀ j ∈ js,
          let q := (p.rhs.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1
          q ∈ u.paths ∧ u.labelAt q = some (.inr (p.rhs.yieldN.get j))) →
        Derives G (u, [])
          ((js.map fun j ↦
            ((p.rhs.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1,
              (ch j).eval)).foldl (fun acc pt ↦ acc.subst pt.1 (pt.2.map Sum.inl)) u,
            js.flatMap fun j ↦ (ch j).toHistoryAt
              ((p.rhs.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1)) := by
      intro js
      induction js with
      | nil => intro u _ _ _; exact Relation.ReflTransGen.refl
      | cons j₀ js' ihjs =>
        intro u hu hpw hmem
        rw [List.pairwise_cons] at hpw
        rw [List.map_cons, List.foldl_cons, List.flatMap_cons, derives_append_iff]
        set q₀ := (p.rhs.nontermPaths.get ⟨j₀.1, by simpa using j₀.2⟩).1
        have hq₀ := hmem j₀ (List.mem_cons_self ..)
        have hsub_self : u.subst q₀ (.leaf (.inr (p.rhs.yieldN.get j₀))) = u :=
          LabeledTree.subst_leaf_inr_self hu hq₀.1 hq₀.2
        have hstep₀ : Derives G (u, [])
            (u.subst q₀ ((ch j₀).eval.map Sum.inl), (ch j₀).toHistoryAt q₀) := by
          have := derives_subst_context u q₀ hq₀.1 (ih j₀)
          rw [hsub_self, ← toHistoryAt_eq_map_append] at this
          exact this
        refine ⟨u.subst q₀ ((ch j₀).eval.map Sum.inl), hstep₀, ?_⟩
        apply ihjs _ (LabeledTree.isIndexedTree_subst hu (LabeledTree.isIndexedTree_map_inl _) q₀)
          hpw.2
        intro j₁ hj₁
        have hq₁ := hmem j₁ (List.mem_cons_of_mem _ hj₁)
        have hlt : j₀.1 < j₁.1 := hpw.1 j₁ hj₁
        have hpair := List.pairwise_iff_getElem.mp (LabeledTree.pairwise_nontermPaths p.rhs)
          j₀.1 j₁.1 (by simpa using j₀.2)
          (by simpa using j₁.2) hlt
        have hst :
            (u.subst q₀ ((ch j₀).eval.map Sum.inl)).subtree
              (p.rhs.nontermPaths.get ⟨j₁.1, by simpa using j₁.2⟩).1 =
            u.subtree
              (p.rhs.nontermPaths.get ⟨j₁.1, by simpa using j₁.2⟩).1 := by
          simpa only [q₀, List.get_eq_getElem] using
            LabeledTree.subtree_subst_of_not_prefix u ((ch j₀).eval.map Sum.inl)
              hpair.2.1 hpair.2.2
        refine ⟨?_, ?_⟩
        · rw [LabeledTree.mem_paths_iff_isSome_subtree, hst]
          exact (LabeledTree.mem_paths_iff_isSome_subtree _ _).mp hq₁.1
        · simp only [LabeledTree.labelAt_eq_map_root, hst]
          exact hq₁.2
    have hres := hfold (List.finRange p.rhs.yieldN.length) p.rhs p.rhs_indexed
      (List.pairwise_lt_finRange _) (by
        intro j _
        have hmem_nt : p.rhs.nontermPaths.get ⟨j.1, by simpa using j.2⟩ ∈
            p.rhs.nontermPaths := List.get_mem _ _
        have heq_n :
            (p.rhs.nontermPaths.get ⟨j.1, by simpa using j.2⟩).2 =
            p.rhs.yieldN.get j := by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          simp [LabeledTree.yieldN_eq_map_snd]
        rw [← heq_n]
        exact (LabeledTree.mem_nontermPaths_iff p.rhs_indexed _ _).mp hmem_nt)
    simpa only [List.nil_append] using hres

/-- A nonterminal leaf at `q` is preserved across any derivation whose steps never rewrite a prefix
of `q`. -/
private theorem subtree_leaf_preserved {a b : LabeledTree (T ⊕ N)} {h : DerivHistory T N}
    {q : TreePath} {B : N}
    (hq : a.subtree q = some (.leaf (.inr B)))
    (hd : Derives G (a, []) (b, h))
    (hnp : ∀ s ∈ h, ¬ s.1 <+: q) :
    b.subtree q = some (.leaf (.inr B)) := by
  induction h generalizing a with
  | nil =>
    rw [derives_nil_iff] at hd
    rwa [← hd]
  | cons s hs ih =>
    rw [derives_cons_iff] at hd
    rcases hd with ⟨_, hloc, _, htail⟩
    have hns : ¬ s.1 <+: q := hnp s (List.mem_cons_self ..)
    have hnq : ¬ q <+: s.1 := by
      intro hpref
      rcases hpref with ⟨r, hr⟩
      cases r with
      | nil =>
        rw [List.append_nil] at hr
        exact hns (hr ▸ List.prefix_refl q)
      | cons i r' =>
        rw [LabeledTree.mem_paths_iff_isSome_subtree, ← hr, LabeledTree.subtree_append, hq,
          Option.bind_some] at hloc
        cases i <;> simp [LabeledTree.leaf_eq_node] at hloc
    have hst : (a.subst s.1 s.2.rhs).subtree q = some (.leaf (.inr B)) := by
      rw [LabeledTree.subtree_subst_of_not_prefix a s.2.rhs hns hnq, hq]
    exact ih hst htail (fun x hx ↦ hnp x (List.mem_cons_of_mem _ hx))

private theorem not_pathLex_of_isLeftmost_cons {s₀ : TreePath × RTGProduction T N}
    {hs : DerivHistory T N} (hleft : IsLeftmost (s₀ :: hs)) :
    ∀ s ∈ hs, ¬ pathLex s.1 s₀.1 := by
  induction hs generalizing s₀ with
  | nil => intro _ h; simp at h
  | cons s₁ hs' ih =>
    rw [isLeftmost_cons_cons] at hleft
    intro s hs_mem
    rw [List.mem_cons] at hs_mem
    rcases hs_mem with rfl | hs_mem
    · exact hleft.1
    · exact not_pathLex_trans hleft.1 (ih hleft.2 s hs_mem)

private theorem first_step_eq_head_nontermPaths {u : LabeledTree (T ⊕ N)} (hu : u.IsIndexedTree)
    {q₀ : TreePath} {B : N} {restNT : List (TreePath × N)}
    (hnt : u.nontermPaths = (q₀, B) :: restNT)
    {t : LabeledTree T} {h : DerivHistory T N}
    (hder : LeftmostDerives G u (t.map Sum.inl) h) :
    ∃ p h', h = (q₀, p) :: h' ∧ p ∈ G.rules ∧ p.lhs = B := by
  rcases hder with ⟨hd, hleft⟩
  cases h with
  | nil =>
    rw [derives_nil_iff] at hd
    have hnil := LabeledTree.nontermPaths_map_inl (N := N) t
    rw [← hd, hnt] at hnil
    simp at hnil
  | cons s hs =>
    have hd' := derives_cons_iff.mp hd
    rcases hd' with ⟨hp, hloc, hlbl, _⟩
    have hmem : (s.1, s.2.lhs) ∈ u.nontermPaths :=
      (LabeledTree.mem_nontermPaths_iff hu s.1 s.2.lhs).mpr ⟨hloc, hlbl⟩
    rw [hnt, List.mem_cons] at hmem
    rcases hmem with heq | hmem_rest
    · rcases Prod.mk.inj heq with ⟨hl, hb⟩
      cases s with
      | mk loc p =>
        simp only at hl hb
        subst hl
        exact ⟨p, hs, rfl, hp, hb⟩
    · have hpw := LabeledTree.pairwise_nontermPaths u
      rw [hnt, List.pairwise_cons] at hpw
      have hpair := hpw.1 (s.1, s.2.lhs) hmem_rest
      have hq₀_mem := (LabeledTree.mem_nontermPaths_iff hu q₀ B).mp (by rw [hnt]; simp)
      have hq₀_leaf : u.subtree q₀ = some (.leaf (.inr B)) :=
        LabeledTree.subtree_eq_leaf_of_labelAt_inr hu hq₀_mem.2
      have hnp : ∀ x ∈ s :: hs, ¬ x.1 <+: q₀ := by
        intro x hx hpref
        have hx_ge : ¬ pathLex x.1 s.1 := by
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact pathLex_irrefl _
          · exact not_pathLex_of_isLeftmost_cons hleft x hx
        rcases hpref with ⟨r, hr⟩
        cases r with
        | nil =>
          rw [List.append_nil] at hr
          exact hx_ge (hr ▸ hpair.1)
        | cons i r' =>
          have hlt : pathLex x.1 q₀ := hr ▸ pathLex_append_of_ne_nil x.1 (i :: r')
            (List.cons_ne_nil _ _)
          exact hx_ge (pathLex_trans hlt hpair.1)
      have hsurv := subtree_leaf_preserved hq₀_leaf hd hnp
      rw [LabeledTree.subtree_map] at hsurv
      cases ht : t.subtree q₀ with
      | none => simp [ht] at hsurv
      | some w =>
        rw [ht, Option.map_some, Option.some.injEq] at hsurv
        cases w with
        | node a cs =>
          rw [LabeledTree.map_node] at hsurv
          simp [LabeledTree.leaf_eq_node] at hsurv

private theorem subst_subtree_self (w : LabeledTree (T ⊕ N)) (p : TreePath)
    (s : LabeledTree (T ⊕ N)) (h : w.subtree p = some s) : w.subst p s = w := by
  induction p generalizing w with
  | nil =>
    rw [LabeledTree.subtree_nil, Option.some.injEq] at h
    rw [LabeledTree.subst_nil, h]
  | cons i p' ihp =>
    cases i with
    | zero => simp at h
    | succ k =>
      cases w with
      | node x cs =>
        rw [LabeledTree.subtree_succ_cons] at h
        cases hget : cs[k]? with
        | none => simp [hget] at h
        | some c =>
          rw [hget, Option.bind_some] at h
          rw [LabeledTree.subst_succ_cons_eq_node]
          congr 1
          apply List.ext_getElem?
          intro j
          by_cases hjk : j = k
          · subst hjk
            rw [LabeledTree.children_subst_succ_cons_getElem?_eq, hget, Option.map_some]
            exact congrArg some (ihp c h)
          · rw [LabeledTree.children_subst_succ_cons_getElem?_ne _ _ hjk]

private theorem derives_strip_path_prefix {u v : LabeledTree (T ⊕ N)} {q₀ : TreePath}
    {a : LabeledTree (T ⊕ N)} {h : DerivHistory T N}
    (hq₀ : u.subtree q₀ = some a)
    (hpref : ∀ s ∈ h, q₀ <+: s.1)
    (hd : Derives G (u, []) (v, h)) :
    ∃ (b : LabeledTree (T ⊕ N)) (h' : DerivHistory T N),
      v = u.subst q₀ b ∧
      h = h'.map (fun s ↦ (q₀ ++ s.1, s.2)) ∧
      Derives G (a, []) (b, h') := by
  induction h generalizing u a with
  | nil =>
    rw [derives_nil_iff] at hd
    subst hd
    exact ⟨a, [], (subst_subtree_self u q₀ a hq₀).symm, rfl, Relation.ReflTransGen.refl⟩
  | cons s hs ih =>
    rw [derives_cons_iff] at hd
    rcases hd with ⟨hp, hloc, hlbl, htail⟩
    rcases hpref s (List.mem_cons_self ..) with ⟨r, hr⟩
    have hloc_a : r ∈ a.paths := by
      rw [LabeledTree.mem_paths_iff_isSome_subtree] at hloc ⊢
      rw [← hr, LabeledTree.subtree_append, hq₀, Option.bind_some] at hloc
      exact hloc
    have hlbl_a : a.labelAt r = some (.inr s.2.lhs) := by
      simp only [LabeledTree.labelAt_eq_map_root] at hlbl ⊢
      rw [← hr, LabeledTree.subtree_append, hq₀, Option.bind_some] at hlbl
      exact hlbl
    have hq₀_in_u : q₀ ∈ u.paths := by
      rw [LabeledTree.mem_paths_iff_isSome_subtree, hq₀]; rfl
    have hsub_u : u.subst s.1 s.2.rhs = u.subst q₀ (a.subst r s.2.rhs) := by
      rw [← hr]
      conv_lhs => rw [← subst_subtree_self u q₀ a hq₀]
      exact LabeledTree.subst_subst_append u a s.2.rhs q₀ r
    have hst_next : (u.subst s.1 s.2.rhs).subtree q₀ = some (a.subst r s.2.rhs) := by
      rw [hsub_u, LabeledTree.subtree_subst_self hq₀_in_u]
    rcases ih hst_next (fun x hx ↦ hpref x (List.mem_cons_of_mem _ hx)) htail with
      ⟨b, hs', hv, hhs, hder_a⟩
    refine ⟨b, (r, s.2) :: hs', ?_, ?_, derives_cons_iff.mpr ⟨hp, hloc_a, hlbl_a, hder_a⟩⟩
    · rw [hv, hsub_u]
      have hself := LabeledTree.subst_subst_append u (a.subst r s.2.rhs) b q₀ []
      simpa using hself
    · rw [List.map_cons, hhs]
      congr 1
      cases s with
      | mk loc prod =>
        simp only at hr ⊢
        exact Prod.ext hr.symm rfl

private theorem isLeftmost_append_left {h₁ h₂ : DerivHistory T N} (h : IsLeftmost (h₁ ++ h₂)) :
    IsLeftmost h₁ := by
  induction h₁ with
  | nil => exact isLeftmost_nil
  | cons x xs ih =>
    cases xs with
    | nil => exact isLeftmost_singleton x
    | cons y ys =>
      rw [List.cons_append, List.cons_append, isLeftmost_cons_cons] at h
      rw [isLeftmost_cons_cons]
      exact ⟨h.1, ih h.2⟩

private theorem isLeftmost_append_right {h₁ h₂ : DerivHistory T N} (h : IsLeftmost (h₁ ++ h₂)) :
    IsLeftmost h₂ := by
  induction h₁ with
  | nil => exact h
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases h₂ with
      | nil => exact isLeftmost_nil
      | cons y ys =>
        rw [List.singleton_append, isLeftmost_cons_cons] at h
        exact h.2
    | cons y ys =>
      rw [List.cons_append, List.cons_append, isLeftmost_cons_cons] at h
      exact ih h.2

private theorem isLeftmost_of_map_append {q₀ : TreePath} {h : DerivHistory T N}
    (hleft : IsLeftmost (h.map fun s ↦ (q₀ ++ s.1, s.2))) : IsLeftmost h := by
  induction h with
  | nil => exact isLeftmost_nil
  | cons x xs ih =>
    cases xs with
    | nil => exact isLeftmost_singleton x
    | cons y ys =>
      rw [List.map_cons, List.map_cons, isLeftmost_cons_cons] at hleft
      rw [isLeftmost_cons_cons]
      exact ⟨fun hlex ↦ hleft.1 (pathLex_append_left q₀ hlex), ih hleft.2⟩

private theorem mem_takeWhile_pred {γ : Type*} {p : γ → Bool} {l : List γ} {x : γ}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.takeWhile_cons] at hx
    cases hpa : p a with
    | false => simp [hpa] at hx
    | true =>
      simp only [hpa, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpa
      · exact ih hx

private theorem dropWhile_cons_not_pred {γ : Type*} {p : γ → Bool} {l : List γ}
    {a : γ} {as : List γ} (h : l.dropWhile p = a :: as) : p a = false := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.dropWhile_cons] at h
    cases hpx : p x with
    | true =>
      simp only [hpx, ↓reduceIte] at h
      exact ih h
    | false =>
      simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      rw [← h.1, hpx]

private theorem split_leftmost_derivation {u : LabeledTree (T ⊕ N)} (hu : u.IsIndexedTree)
    {q₀ : TreePath} {B : N} {restNT : List (TreePath × N)}
    (hnt : u.nontermPaths = (q₀, B) :: restNT)
    {t : LabeledTree T} {h : DerivHistory T N}
    (hder : LeftmostDerives G u (t.map Sum.inl) h) :
    ∃ (t₀ : LabeledTree T) (h₁ h₂ : DerivHistory T N),
      h = (h₁.map fun s ↦ (q₀ ++ s.1, s.2)) ++ h₂ ∧
      h₁ ≠ [] ∧
      LeftmostDerives G (.leaf (.inr B)) (t₀.map Sum.inl) h₁ ∧
      LeftmostDerives G (u.subst q₀ (t₀.map Sum.inl)) (t.map Sum.inl) h₂ := by
  rcases first_step_eq_head_nontermPaths hu hnt hder with ⟨p₀, hrest, h_eq, _, _⟩
  let pred : TreePath × RTGProduction T N → Bool := fun s ↦ decide (q₀ <+: s.1)
  let hPref := h.takeWhile pred
  let hSuf := h.dropWhile pred
  have hsplit : hPref ++ hSuf = h := List.takeWhile_append_dropWhile
  have hPref_ne : hPref ≠ [] := by
    simp only [hPref, h_eq, List.takeWhile_cons, pred, List.prefix_refl, decide_true,
      ↓reduceIte, ne_eq, List.cons_ne_nil, not_false_eq_true]
  have hPref_all : ∀ s ∈ hPref, q₀ <+: s.1 := fun s hs ↦
    of_decide_eq_true (mem_takeWhile_pred (p := pred) hs)
  have hSuf_disj : ∀ s ∈ hSuf, ¬ q₀ <+: s.1 ∧ ¬ s.1 <+: q₀ := by
    cases hS : hSuf with
    | nil => intro _ hs; simp at hs
    | cons sStar hs' =>
      have hsStar_not_pref : ¬ q₀ <+: sStar.1 := by
        have hfalse := dropWhile_cons_not_pred (p := pred) (l := h) hS
        simpa [pred] using hfalse
      have hsStar_ge : ¬ pathLex sStar.1 q₀ := by
        have hmem_h : sStar ∈ h := by
          rw [← hsplit, hS]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        rw [h_eq, List.mem_cons] at hmem_h
        rcases hmem_h with rfl | hmem_rest
        · exact pathLex_irrefl _
        · exact not_pathLex_of_isLeftmost_cons (h_eq ▸ hder.2) sStar hmem_rest
      have hq₀_lt_sStar : pathLex q₀ sStar.1 := by
        rcases pathLex_trichotomous q₀ sStar.1 with h1 | h2 | h3
        · exact h1
        · exact (hsStar_not_pref (h2 ▸ List.prefix_refl q₀)).elim
        · exact (hsStar_ge h3).elim
      have hleft_suf : IsLeftmost (sStar :: hs') := by
        rw [← hS]
        exact isLeftmost_append_right (hsplit.symm ▸ hder.2)
      intro s hs
      have hs_ge_sStar : ¬ pathLex s.1 sStar.1 := by
        rw [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact pathLex_irrefl _
        · exact not_pathLex_of_isLeftmost_cons hleft_suf s hs
      refine ⟨?_, ?_⟩
      · intro hq_pref
        rcases hq_pref with ⟨r, hr⟩
        have hlt := pathLex_append_right_of_not_prefix hq₀_lt_sStar hsStar_not_pref r []
        rw [hr, List.append_nil] at hlt
        exact hs_ge_sStar hlt
      · intro hs_pref
        rcases hs_pref with ⟨r, hr⟩
        cases r with
        | nil =>
          rw [List.append_nil] at hr
          exact hs_ge_sStar (hr ▸ hq₀_lt_sStar)
        | cons i r' =>
          have hlt := hr ▸ pathLex_append_of_ne_nil s.1 (i :: r') (List.cons_ne_nil _ _)
          exact hs_ge_sStar (pathLex_trans hlt hq₀_lt_sStar)
  have hd_split := derives_append_iff.mp (hsplit.symm ▸ hder.1)
  rcases hd_split with ⟨u₁, hd₁, hd₂⟩
  have hq₀_mem := (LabeledTree.mem_nontermPaths_iff hu q₀ B).mp (by rw [hnt]; simp)
  have hq₀_leaf : u.subtree q₀ = some (.leaf (.inr B)) :=
    LabeledTree.subtree_eq_leaf_of_labelAt_inr hu hq₀_mem.2
  rcases derives_strip_path_prefix hq₀_leaf hPref_all hd₁ with ⟨b, h₁, hu₁_eq, hPref_eq, hder₁⟩
  have hb_idx : b.IsIndexedTree :=
    derives_preserves_isIndexedTree (LabeledTree.isIndexedTree_leaf_inr B) hder₁
  have hb_nt_nil : b.nontermPaths = [] := by
    cases hbn : b.nontermPaths with
    | nil => rfl
    | cons pn _ =>
      have hpn_mem := (LabeledTree.mem_nontermPaths_iff hb_idx pn.1 pn.2).mp (by rw [hbn]; simp)
      have hb_leaf : b.subtree pn.1 = some (.leaf (.inr pn.2)) :=
        LabeledTree.subtree_eq_leaf_of_labelAt_inr hb_idx hpn_mem.2
      have hu₁_leaf : u₁.subtree (q₀ ++ pn.1) = some (.leaf (.inr pn.2)) := by
        rw [hu₁_eq, LabeledTree.subtree_append, LabeledTree.subtree_subst_self hq₀_mem.1,
          Option.bind_some, hb_leaf]
      have hnp_ext : ∀ s ∈ hSuf, ¬ s.1 <+: q₀ ++ pn.1 := by
        intro s hs hpref_ext
        have hsd := hSuf_disj s hs
        rcases List.prefix_or_prefix_of_prefix hpref_ext (List.prefix_append q₀ pn.1) with h1 | h2
        · exact hsd.2 h1
        · exact hsd.1 h2
      have hsurv := subtree_leaf_preserved hu₁_leaf hd₂ hnp_ext
      rw [LabeledTree.subtree_map] at hsurv
      cases ht : t.subtree (q₀ ++ pn.1) with
      | none => simp [ht] at hsurv
      | some w =>
        rw [ht, Option.map_some, Option.some.injEq] at hsurv
        cases w with
        | node a cs =>
          rw [LabeledTree.map_node] at hsurv
          simp [LabeledTree.leaf_eq_node] at hsurv
  let t₀ := LabeledTree.unwrapTerminal b hb_idx hb_nt_nil
  have ht₀_eq : t₀.map Sum.inl = b := LabeledTree.map_inl_unwrapTerminal b hb_idx hb_nt_nil
  have h₁_ne : h₁ ≠ [] := by
    intro heq
    rw [heq, List.map_nil] at hPref_eq
    exact hPref_ne hPref_eq
  refine ⟨t₀, h₁, hSuf, ?_, h₁_ne, ?_, ?_⟩
  · rw [← hsplit, hPref_eq]
  · refine ⟨ht₀_eq.symm ▸ hder₁, ?_⟩
    exact isLeftmost_of_map_append (hPref_eq ▸ isLeftmost_append_left (hsplit.symm ▸ hder.2))
  · refine ⟨?_, isLeftmost_append_right (hsplit.symm ▸ hder.2)⟩
    rwa [ht₀_eq, ← hu₁_eq]

private noncomputable def splitAllAux {k : ℕ}
    (fRec : ∀ {A : N} {t' : LabeledTree T} {h' : DerivHistory T N},
      h'.length ≤ k → LeftmostDerives G (.leaf (.inr A)) (t'.map Sum.inl) h' →
      { d : DerivTree G A // d.eval = t' ∧ d.toLeftmostHistory = h' })
    {t : LabeledTree T} :
    ∀ (m : ℕ) (u : LabeledTree (T ⊕ N)), u.nontermPaths.length = m → u.IsIndexedTree →
      ∀ (hs : DerivHistory T N), hs.length ≤ k → LeftmostDerives G u (t.map Sum.inl) hs →
      { ch : ∀ j : Fin u.yieldN.length, DerivTree G (u.yieldN.get j) //
        ((List.finRange u.yieldN.length).map fun j ↦
          ((u.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1,
            (ch j).eval)).foldl (fun acc pt ↦ acc.subst pt.1 (pt.2.map Sum.inl)) u =
          t.map Sum.inl ∧
        (List.finRange u.yieldN.length).flatMap (fun j ↦ (ch j).toHistoryAt
          ((u.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1)) = hs }
  | 0, u, hm, hu, hs, _, hhs_der => by
    have hnt : u.nontermPaths = [] := List.eq_nil_of_length_eq_zero hm
    have hlen0 : u.yieldN.length = 0 := by simp [LabeledTree.yieldN_eq_map_snd, hnt]
    have hnil_hs : hs = [] := by
      cases hs with
      | nil => rfl
      | cons s _ =>
        have hd := derives_cons_iff.mp hhs_der.1
        have hmem := (LabeledTree.mem_nontermPaths_iff hu s.1 s.2.lhs).mpr ⟨hd.2.1, hd.2.2.1⟩
        rw [hnt] at hmem
        simp at hmem
    exact ⟨fun j ↦ Fin.elim0 (hlen0 ▸ j), by
      have heq : u = t.map Sum.inl := derives_nil_iff.mp (hnil_hs ▸ hhs_der.1)
      have hfin0 : List.finRange u.yieldN.length = [] := by rw [hlen0]; rfl
      rw [hfin0]
      exact ⟨heq, hnil_hs.symm⟩⟩
  | m + 1, u, hm, hu, hs, hhs_len, hhs_der => by
    classical
    have hex : ∃ q₀ B restNT, u.nontermPaths = (q₀, B) :: restNT := by
      cases hnt : u.nontermPaths with
      | nil => simp [hnt] at hm
      | cons headNT restNT => exact ⟨headNT.1, headNT.2, restNT, rfl⟩
    let q₀ := Classical.choose hex
    have hq₀_spec := Classical.choose_spec hex
    let B := Classical.choose hq₀_spec
    have hB_spec := Classical.choose_spec hq₀_spec
    let restNT := Classical.choose hB_spec
    have hnt : u.nontermPaths = (q₀, B) :: restNT := Classical.choose_spec hB_spec
    have hsp := split_leftmost_derivation hu hnt hhs_der
    let t₀ := Classical.choose hsp
    have hsp1 := Classical.choose_spec hsp
    let h₁ := Classical.choose hsp1
    have hsp2 := Classical.choose_spec hsp1
    let h₂ := Classical.choose hsp2
    have hsp3 := Classical.choose_spec hsp2
    have hhs_eq : hs = (h₁.map fun s ↦ (q₀ ++ s.1, s.2)) ++ h₂ := hsp3.1
    have hder₁ : LeftmostDerives G (.leaf (.inr B)) (t₀.map Sum.inl) h₁ := hsp3.2.2.1
    have hder₂ : LeftmostDerives G (u.subst q₀ (t₀.map Sum.inl)) (t.map Sum.inl) h₂ :=
      hsp3.2.2.2
    have h₁_len : h₁.length ≤ k := by
      have : hs.length = h₁.length + h₂.length := by simp [hhs_eq]
      omega
    have h₂_len : h₂.length ≤ k := by
      have : hs.length = h₁.length + h₂.length := by simp [hhs_eq]
      omega
    let d₀ := fRec h₁_len hder₁
    let u' := u.subst q₀ (t₀.map Sum.inl)
    have hu' : u'.IsIndexedTree :=
      LabeledTree.isIndexedTree_subst hu (LabeledTree.isIndexedTree_map_inl t₀) q₀
    have hnt_u' : u'.nontermPaths = restNT := by
      have hmem0 : (q₀, B) ∈ u.nontermPaths := by rw [hnt]; exact List.mem_cons_self ..
      have h1 := LabeledTree.nontermPaths_subst_terminal hu hmem0 t₀
      rw [hnt, List.filter_cons] at h1
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
      have hpw := LabeledTree.pairwise_nontermPaths u
      rw [hnt, List.pairwise_cons] at hpw
      rw [h1]
      apply List.filter_eq_self.mpr
      intro pn hpn
      simp only [decide_eq_true_eq]
      intro heq
      have hlex := (hpw.1 pn hpn).1
      rw [heq] at hlex
      exact pathLex_irrefl _ hlex
    have hm' : u'.nontermPaths.length = m := by
      rw [hnt_u']
      rw [hnt, List.length_cons] at hm
      omega
    let restRec := splitAllAux fRec m u' hm' hu' h₂ h₂_len hder₂
    have hy_u : u.yieldN = B :: restNT.map Prod.snd := by
      simp [LabeledTree.yieldN_eq_map_snd, hnt]
    have hy_u' : u'.yieldN = restNT.map Prod.snd := by
      simp [LabeledTree.yieldN_eq_map_snd, hnt_u']
    let chFun : ∀ j : Fin u.yieldN.length, DerivTree G (u.yieldN.get j) := fun j ↦
      match hj : j.1 with
      | 0 =>
        have hB : B = u.yieldN.get j := by
          rw [List.get_eq_getElem]
          simp [LabeledTree.yieldN_eq_map_snd, hnt, hj]
        hB ▸ d₀.1
      | r + 1 =>
        have hr : r < u'.yieldN.length := by
          have : j.1 < u.yieldN.length := j.2
          simp only [hy_u, hy_u', List.length_cons, List.length_map] at this ⊢
          omega
        have hget_eq : u'.yieldN.get ⟨r, hr⟩ = u.yieldN.get j := by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          simp [LabeledTree.yieldN_eq_map_snd, hnt, hnt_u', hj]
        hget_eq ▸ restRec.1 ⟨r, hr⟩
    exact ⟨chFun, by
      have hlen_u : u.yieldN.length = u'.yieldN.length + 1 := by simp [hy_u, hy_u']
      have hfin_split :
          (List.finRange u.yieldN.length) =
            ⟨0, by omega⟩ :: (List.finRange u'.yieldN.length).map fun j ↦
              ⟨j.1 + 1, by omega⟩ := by
        apply List.ext_getElem (by simp [hlen_u])
        intro i hi₁ hi₂
        cases i with
        | zero => simp
        | succ r => simp
      have hd₀_eval : (chFun ⟨0, by omega⟩).eval = t₀ := by
        dsimp only [chFun]
        rw [DerivTree.eval_cast]
        exact d₀.2.1
      have hd₀_hist : (chFun ⟨0, by omega⟩).toHistoryAt q₀ =
          h₁.map fun s ↦ (q₀ ++ s.1, s.2) := by
        dsimp only [chFun]
        rw [DerivTree.toHistoryAt_cast, DerivTree.toHistoryAt_eq_map_append, d₀.2.2]
      have hsucc_eval : ∀ j : Fin u'.yieldN.length,
          (chFun ⟨j.1 + 1, by omega⟩).eval = (restRec.1 j).eval := by
        intro j
        dsimp only [chFun]
        rw [DerivTree.eval_cast]
      have hsucc_hist : ∀ j : Fin u'.yieldN.length, ∀ pre,
          (chFun ⟨j.1 + 1, by omega⟩).toHistoryAt pre = (restRec.1 j).toHistoryAt pre := by
        intro j pre
        dsimp only [chFun]
        rw [DerivTree.toHistoryAt_cast]
      have hget0 : (u.nontermPaths.get ⟨0, by
          have : 0 < u.yieldN.length := by omega
          simpa using this⟩).1 = q₀ := by
        rw [List.get_eq_getElem]
        simp [hnt]
      have hgetS : ∀ j : Fin u'.yieldN.length,
          (u.nontermPaths.get ⟨j.1 + 1, by
            have : j.1 + 1 < u.yieldN.length := by omega
            simpa using this⟩).1 =
          (u'.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1 := by
        intro j
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp [hnt, hnt_u']
      constructor
      · rw [hfin_split, List.map_cons, List.foldl_cons, hget0, hd₀_eval, List.map_map]
        have hmap_eq :
            (List.finRange u'.yieldN.length).map
              ((fun j : Fin u.yieldN.length ↦
                ((u.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1,
                  (chFun j).eval)) ∘ fun j : Fin u'.yieldN.length ↦ ⟨j.1 + 1, by omega⟩) =
            (List.finRange u'.yieldN.length).map fun j ↦
              ((u'.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1,
                (restRec.1 j).eval) := by
          apply List.map_congr_left
          intro j _
          exact Prod.ext (hgetS j) (hsucc_eval j)
        rw [hmap_eq]
        exact restRec.2.1
      · rw [hfin_split, List.flatMap_cons, hget0, hd₀_hist, List.flatMap_map]
        conv_rhs => rw [hhs_eq]
        congr 1
        have hfm_eq :
            (List.finRange u'.yieldN.length).flatMap
              ((fun j : Fin u.yieldN.length ↦
                (chFun j).toHistoryAt
                  (u.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1) ∘
                fun j : Fin u'.yieldN.length ↦ ⟨j.1 + 1, by omega⟩) =
            (List.finRange u'.yieldN.length).flatMap
              (fun j : Fin u'.yieldN.length ↦
                (restRec.1 j).toHistoryAt
                  (u'.nontermPaths.get ⟨j.1, by simpa using j.2⟩).1) := by
          apply List.flatMap_congr
          intro j _
          dsimp only [Function.comp_apply]
          rw [hgetS j, hsucc_hist j]
        exact hfm_eq.trans restRec.2.2⟩

/-- Reconstruct a `DerivTree G A` from a leftmost terminal derivation of bounded history length. -/
private noncomputable def ofLeftmostAux :
    (n : ℕ) → ∀ {A : N} {t : LabeledTree T} {h : DerivHistory T N},
      h.length ≤ n → LeftmostDerives G (.leaf (.inr A)) (t.map Sum.inl) h →
      { d : DerivTree G A // d.eval = t ∧ d.toLeftmostHistory = h }
  | 0, A, t, h, hlen, hder => by
    have hnil : h = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    have heq := derives_nil_iff.mp hder.1
    cases t with
    | node a cs =>
      rw [LabeledTree.map_node] at heq
      simp [LabeledTree.leaf_eq_node] at heq
  | n + 1, A, t, h, hlen, hder => by
    classical
    have hfirst := first_step_eq_head_nontermPaths (u := .leaf (.inr A))
      (LabeledTree.isIndexedTree_leaf_inr A) (LabeledTree.nontermPaths_inr_leaf A) hder
    let p := Classical.choose hfirst
    have hp_spec := Classical.choose_spec hfirst
    let h' := Classical.choose hp_spec
    have hh'_spec := Classical.choose_spec hp_spec
    have h_eq : h = ([], p) :: h' := hh'_spec.1
    have hp_mem : p ∈ G.rules := hh'_spec.2.1
    have hp_lhs : p.lhs = A := hh'_spec.2.2
    have hder' : LeftmostDerives G p.rhs (t.map Sum.inl) h' := by
      have hd1 := derives_cons_iff.mp (h_eq ▸ hder.1)
      refine ⟨by simpa [LabeledTree.subst_nil] using hd1.2.2.2, ?_⟩
      exact isLeftmost_append_right (h₁ := [([], p)]) (by simpa [h_eq] using hder.2)
    have hh'_len : h'.length ≤ n := by
      have : h.length = h'.length + 1 := by simp [h_eq]
      omega
    let res := splitAllAux (ofLeftmostAux n) p.rhs.nontermPaths.length p.rhs rfl
      p.rhs_indexed h' hh'_len hder'
    let d : DerivTree G p.lhs := .mk p hp_mem res.1
    exact ⟨hp_lhs ▸ d, by
      refine ⟨?_, ?_⟩
      · rw [DerivTree.eval_cast]
        apply LabeledTree.map_injective Sum.inl_injective
        rw [DerivTree.map_inl_eval_mk]
        exact res.2.1
      · rw [DerivTree.toLeftmostHistory, DerivTree.toHistoryAt_cast, DerivTree.toHistoryAt, h_eq]
        congr 1
        simpa only [List.nil_append] using res.2.2⟩

private theorem toHistoryAt_injective_aux {A₁ A₂ : N} (hA : A₁ = A₂) (pre : TreePath)
    (d₁ : DerivTree G A₁) (d₂ : DerivTree G A₂)
    (h : d₁.toHistoryAt pre = d₂.toHistoryAt pre) : hA ▸ d₁ = d₂ := by
  induction d₁ generalizing pre A₂ with
  | mk p₁ hp₁ ch₁ ih =>
    cases d₂ with
    | mk p₂ hp₂ ch₂ =>
      simp only [DerivTree.toHistoryAt, List.cons.injEq, Prod.mk.injEq, true_and] at h
      rcases h with ⟨hp_eq, hrest⟩
      subst hp_eq
      have hhA : hA = rfl := Subsingleton.elim _ _
      rw [hhA]
      dsimp only
      congr 1
      funext j
      have hfm : ∀ (js : List (Fin p₁.rhs.yieldN.length)),
          js.Pairwise (· < ·) →
          (js.flatMap fun k ↦ (ch₁ k).toHistoryAt
            (pre ++ (p₁.rhs.nontermPaths.get ⟨k.1, by
              simpa using k.2⟩).1)) =
          (js.flatMap fun k ↦ (ch₂ k).toHistoryAt
            (pre ++ (p₁.rhs.nontermPaths.get ⟨k.1, by
              simpa using k.2⟩).1)) →
          ∀ k ∈ js, ch₁ k = ch₂ k := by
        intro js
        induction js with
        | nil => intro _ _ _ hk; simp at hk
        | cons k₀ ks ihks =>
          intro hpw heq k hk
          rw [List.pairwise_cons] at hpw
          rw [List.flatMap_cons, List.flatMap_cons] at heq
          set q₀ := pre ++ (p₁.rhs.nontermPaths.get ⟨k₀.1, by
            simpa using k₀.2⟩).1
          have h1_pref : ∀ s ∈ (ch₁ k₀).toHistoryAt q₀, q₀ <+: s.1 :=
            DerivTree.prefix_of_mem_toHistoryAt q₀ (ch₁ k₀)
          have h2_pref : ∀ s ∈ (ch₂ k₀).toHistoryAt q₀, q₀ <+: s.1 :=
            DerivTree.prefix_of_mem_toHistoryAt q₀ (ch₂ k₀)
          have htail_not : ∀ (ch : ∀ i : Fin p₁.rhs.yieldN.length,
              DerivTree G (p₁.rhs.yieldN.get i)),
              ∀ s ∈ ks.flatMap (fun i ↦ (ch i).toHistoryAt
                (pre ++ (p₁.rhs.nontermPaths.get ⟨i.1, by
                  simpa using i.2⟩).1)), ¬ q₀ <+: s.1 := by
            intro ch s hs hpref
            rw [List.mem_flatMap] at hs
            rcases hs with ⟨k₁, hk₁, hs₁⟩
            have hlt : k₀.1 < k₁.1 := hpw.1 k₁ hk₁
            have hpair := List.pairwise_iff_getElem.mp (LabeledTree.pairwise_nontermPaths p₁.rhs)
              k₀.1 k₁.1 (by simpa using k₀.2)
              (by simpa using k₁.2) hlt
            have hs_pref := DerivTree.prefix_of_mem_toHistoryAt _ (ch k₁) s hs₁
            rcases List.prefix_or_prefix_of_prefix hpref hs_pref with h1 | h2
            · exact hpair.2.1 ((List.prefix_append_right_inj pre).mp h1)
            · exact hpair.2.2 ((List.prefix_append_right_inj pre).mp h2)
          have htake : ∀ (l₁ l₂ : DerivHistory T N),
              (∀ s ∈ l₁, q₀ <+: s.1) → (∀ s ∈ l₂, ¬ q₀ <+: s.1) →
              (l₁ ++ l₂).takeWhile (fun s ↦ decide (q₀ <+: s.1)) = l₁ ∧
              (l₁ ++ l₂).dropWhile (fun s ↦ decide (q₀ <+: s.1)) = l₂ := by
            intro l₁ l₂ hl₁ hl₂
            induction l₁ with
            | nil =>
              cases l₂ with
              | nil => simp
              | cons y ys =>
                have hy : ¬ q₀ <+: y.1 := hl₂ y (List.mem_cons_self ..)
                simp [hy]
            | cons x xs ihl =>
              have hx : q₀ <+: x.1 := hl₁ x (List.mem_cons_self ..)
              have ih' := ihl (fun s hs ↦ hl₁ s (List.mem_cons_of_mem _ hs))
              simp [hx, ih'.1, ih'.2]
          have hL := htake _ _ h1_pref (htail_not ch₁)
          have hR := htake _ _ h2_pref (htail_not ch₂)
          have heq₀ : (ch₁ k₀).toHistoryAt q₀ = (ch₂ k₀).toHistoryAt q₀ := by
            rw [← hL.1, heq, hR.1]
          have heq_rest := hL.2.symm.trans ((congrArg (List.dropWhile _) heq).trans hR.2)
          rw [List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact ih k rfl q₀ (ch₂ k) heq₀
          · exact ihks hpw.2 heq_rest k hk
      exact hfm (List.finRange _) (List.pairwise_lt_finRange _) hrest j (List.mem_finRange j)

/-- Injectivity of `DerivTree.toHistoryAt pre`: two derivation trees with the same leftmost
derivation history are equal. -/
theorem DerivTree.toHistoryAt_injective {A : N} (pre : TreePath) {d₁ d₂ : DerivTree G A}
    (h : d₁.toHistoryAt pre = d₂.toHistoryAt pre) : d₁ = d₂ :=
  toHistoryAt_injective_aux rfl pre d₁ d₂ h

/-- **Derivation Tree Bijection Theorem (`main.tex:314-319`)**: for any weighted regular tree
grammar $G = (\Sigma, N, S, P)$, derivation trees of $DG(G)$ rooted at $S$ correspond one-to-one
with leftmost tree-producing derivations in $G$, preserving derived trees and weights. -/
noncomputable def derivTreeEquivLeftmostDerivation (G : WeightedRTG T N) :
    DerivTree G G.start ≃
      { th : LabeledTree T × DerivHistory T N //
        LeftmostDerives G (.leaf (.inr G.start)) (th.1.map Sum.inl) th.2 } where
  toFun d := ⟨(d.eval, d.toLeftmostHistory), d.leftmostDerives_toLeftmostHistory⟩
  invFun x := (ofLeftmostAux x.1.2.length (Nat.le_refl _) x.2).1
  left_inv d := by
    apply DerivTree.toHistoryAt_injective []
    exact (ofLeftmostAux d.toLeftmostHistory.length (Nat.le_refl _)
      d.leftmostDerives_toLeftmostHistory).2.2
  right_inv x := by
    apply Subtype.ext
    have h := (ofLeftmostAux x.1.2.length (Nat.le_refl _) x.2).2
    exact Prod.ext h.1 h.2

/-- The bijection `derivTreeEquivLeftmostDerivation` preserves multiplicative weights
(`main.tex:300, 314-319`). -/
theorem derivTreeEquivLeftmostDerivation_weight (G : WeightedRTG T N)
    (d : DerivTree G G.start) :
    historyWeight (derivTreeEquivLeftmostDerivation G d).1.2 = d.weight :=
  DerivTree.historyWeight_toLeftmostHistory (G := G) d

/-- The bijection `derivTreeEquivLeftmostDerivation` preserves the derived terminal tree. -/
theorem derivTreeEquivLeftmostDerivation_eval (G : WeightedRTG T N)
    (d : DerivTree G G.start) :
    (derivTreeEquivLeftmostDerivation G d).1.1 = d.eval := by rfl

end DerivationBijection

end Papers.arxiv_1502_02328
