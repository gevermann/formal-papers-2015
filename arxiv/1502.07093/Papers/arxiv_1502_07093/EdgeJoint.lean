module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C, and Sunny Joseph
Kalayathankal, "A Note on the Gutman Index of Jaco Graphs", arXiv:1502.07093 (2015 LaTeX
source, https://arxiv.org/abs/1502.07093). Original paper copyright (c) 2015 the author(s),
distributed under the Creative Commons Attribution 4.0 International License (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1502_07093.Defs
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Edge-Joints of Simple Graphs and the Gutman Index of Jaco Edge-Joints

This module formalizes the edge-joint construction $G \rightsquigarrow_{vu} H$ between simple
undirected graphs, its bridge-cut and isometric distance decomposition, the general Gutman index
formula for an edge-joint of arbitrary finite connected simple graphs, and the specialization to the
trivial edge-joint $J^*_n(x) \rightsquigarrow_{v_1 u_1} J^*_m(x)$ of underlying Jaco graphs under
standard Lean axioms.

## Main declarations

- `edgeJoint`, `edgeJoint_adj_inl_inl`, `edgeJoint_adj_inr_inr`,
  `Papers.arxiv_1502_07093.edgeJoint_adj_inl_inr`, `Papers.arxiv_1502_07093.edgeJoint_adj_inr_inl`,
  `instDecidableRelEdgeJointAdj`, `edgeJointSymmIso`,
  `Papers.arxiv_1502_07093.edgeJointInduceInlIso`
- `IsTrivialJacoEdgeJoint`, `isTrivialJacoEdgeJoint_iff`,
  `Papers.arxiv_1502_07093.not_isTrivialJacoEdgeJoint_iff`
- `Papers.arxiv_1502_07093.isBridgeCut_edgeJoint`, `Papers.arxiv_1502_07093.isBridge_edgeJoint`,
  `bridgeReachSet_edgeJoint_inl`, `bridgeReachSet_edgeJoint_inr`,
  `Papers.arxiv_1502_07093.preconnected_edgeJoint`, `Papers.arxiv_1502_07093.connected_edgeJoint`
- `degree_edgeJoint_inl_self`, `degree_edgeJoint_inl_of_ne`,
  `degree_edgeJoint_inr_self`, `degree_edgeJoint_inr_of_ne`,
  `dist_edgeJoint_inl_inl`, `dist_edgeJoint_inr_inr`,
  `Papers.arxiv_1502_07093.dist_edgeJoint_inl_inr`, `Papers.arxiv_1502_07093.dist_edgeJoint_inr_inl`
- `Papers.arxiv_1502_07093.gutmanIndex_edgeJoint`
- `Papers.arxiv_1502_07093.printedEdgeJointRHS`, `Papers.arxiv_1502_07093.repairedEdgeJointRHS`,
  `Papers.arxiv_1502_07093.repairedEdgeJointRHS_eq_add_degree_one_sum`,
  `Papers.arxiv_1502_07093.gutmanIndex_edgeJoint_jacoGraph`,
  `Papers.arxiv_1502_07093.gutmanIndex_edgeJoint_jacoGraph_of_le`,
  `Papers.arxiv_1502_07093.gutmanIndex_edgeJoint_jacoGraph_two_two`,
  `Papers.arxiv_1502_07093.printedEdgeJointRHS_add_four_le_gutmanIndex_edgeJoint`,
  `Papers.arxiv_1502_07093.printedEdgeJointRHS_lt_gutmanIndex_edgeJoint`

## Source correspondence

- `arXiv:1502.07093` (2015 LaTeX source), Section 3, Definition 3.1 and accompanying prose
  (`main.tex`, lines 108–112): the edge-joint $G \rightsquigarrow_{vu} H = G \cup H + vu$
  (`Papers.arxiv_1502_07093.edgeJoint`), trivial vs non-trivial Jaco edge-joints
  (`IsTrivialJacoEdgeJoint`, `not_isTrivialJacoEdgeJoint_iff`), and the
  bridge/degree/metric structure of $G \rightsquigarrow_{vu} H$ (`isBridge_edgeJoint`,
  `degree_edgeJoint_inl_self`, `dist_edgeJoint_inl_inr`,
  `Papers.arxiv_1502_07093.gutmanIndex_edgeJoint`).
- `arXiv:1502.07093` (2015 LaTeX source), Section 3, Theorem 3.1 (`main.tex`, lines 113–145):
  literal printed expression (`printedEdgeJointRHS`), repaired right-hand side restoring
  the omitted cross-sum (`Papers.arxiv_1502_07093.repairedEdgeJointRHS`,
  `gutmanIndex_edgeJoint_jacoGraph`, `gutmanIndex_edgeJoint_jacoGraph_of_le`),
  minimal counterexample at $n = m = 2$ (`gutmanIndex_edgeJoint_jacoGraph_two_two`), and
  universal strict inequality for all $n, m \ge 2$
  (`Papers.arxiv_1502_07093.printedEdgeJointRHS_lt_gutmanIndex_edgeJoint`).

## Formalization Notes

- In Section 3, Theorem 3.1 (`main.tex`, lines 115 and 120), when partitioning all cross-component
  vertex pairs $(v_k, u_t)$ ($1 \le k \le n$, $1 \le t \le m$) of
  $J^*_n(x) \rightsquigarrow_{v_1 u_1} J^*_m(x)$, line 120 writes
  $\sum_{k=1}^n \sum_{t=2}^m + (v_1, u_1)$, omitting the pairs $(v_k, u_1)$ for $2 \le k \le n$.
  Because $d_{J^{\rightsquigarrow}}(u_1) = d_{J^*_m(x)}(u_1) + 1 = 2$ for $m \ge 2$, the missing
  contribution equals $\sum_{k=2}^n 2 \, d_{J^*_n(x)}(v_k) (d_{J^*_n(x)}(v_1, v_k) + 1) \ge 4$.
  For $n = m = 2$, $J^*_2(x) \rightsquigarrow_{v_1 u_1} J^*_2(x) \cong P_4$ has Gutman index `19`,
  whereas the printed formula evaluates to `15`
  (`gutmanIndex_edgeJoint_jacoGraph_two_two`); moreover, the printed expression is
  strictly smaller than the true Gutman index by at least `4` for all $n, m \ge 2$
  (`Papers.arxiv_1502_07093.printedEdgeJointRHS_add_four_le_gutmanIndex_edgeJoint`,
  `Papers.arxiv_1502_07093.printedEdgeJointRHS_lt_gutmanIndex_edgeJoint`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1502_07093

/-! ### 1. Edge-Joint Construction, Adjacency, and Bridge-Metric Structure -/

section EdgeJointStructure

variable {V W : Type*}

/-- The edge-joint $G \rightsquigarrow_{vu} H$ of two simple graphs `G : SimpleGraph V` and
`H : SimpleGraph W` along vertices `v : V` and `u : W`, formed by adding the linking edge between
`Sum.inl v` and `Sum.inr u` to their disjoint sum `G ⊕g H`. -/
def edgeJoint (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W) :
    SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ SimpleGraph.edge (.inl v) (.inr u)

lemma edgeJoint_def (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W) :
    edgeJoint G H v u = (G ⊕g H) ⊔ SimpleGraph.edge (.inl v) (.inr u) := rfl

@[simp]
theorem edgeJoint_adj_inl_inl (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W)
    (x₁ x₂ : V) :
    (edgeJoint G H v u).Adj (.inl x₁) (.inl x₂) ↔ G.Adj x₁ x₂ := by
  simp [edgeJoint_def, SimpleGraph.edge_adj]

@[simp]
theorem edgeJoint_adj_inr_inr (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W)
    (y₁ y₂ : W) :
    (edgeJoint G H v u).Adj (.inr y₁) (.inr y₂) ↔ H.Adj y₁ y₂ := by
  simp [edgeJoint_def, SimpleGraph.edge_adj]

@[simp]
theorem edgeJoint_adj_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W)
    (x : V) (y : W) :
    (edgeJoint G H v u).Adj (.inl x) (.inr y) ↔ x = v ∧ y = u := by
  simp [edgeJoint_def, SimpleGraph.edge_adj, eq_comm]

@[simp]
theorem edgeJoint_adj_inr_inl (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W)
    (y : W) (x : V) :
    (edgeJoint G H v u).Adj (.inr y) (.inl x) ↔ y = u ∧ x = v := by
  rw [SimpleGraph.adj_comm, edgeJoint_adj_inl_inr, and_comm]

/-- Decidability of adjacency in `edgeJoint G H v u` when vertex equality and component adjacencies
are decidable. -/
instance instDecidableRelEdgeJointAdj [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (v : V) (u : W) : DecidableRel (edgeJoint G H v u).Adj
  | .inl x₁, .inl x₂ => decidable_of_iff (G.Adj x₁ x₂) (edgeJoint_adj_inl_inl G H v u x₁ x₂).symm
  | .inr y₁, .inr y₂ => decidable_of_iff (H.Adj y₁ y₂) (edgeJoint_adj_inr_inr G H v u y₁ y₂).symm
  | .inl x, .inr y => decidable_of_iff (x = v ∧ y = u) (edgeJoint_adj_inl_inr G H v u x y).symm
  | .inr y, .inl x => decidable_of_iff (y = u ∧ x = v) (edgeJoint_adj_inr_inl G H v u y x).symm

/-- Symmetry of the edge-joint under `Equiv.sumComm V W`: swapping the two factors gives a canonical
graph isomorphism `edgeJoint G H v u ≃g edgeJoint H G u v`. -/
def edgeJointSymmIso (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W) :
    edgeJoint G H v u ≃g edgeJoint H G u v where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by rintro (x₁ | y₁) (x₂ | y₂) <;> simp

@[simp]
theorem edgeJointSymmIso_apply_inl (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W)
    (x : V) :
    edgeJointSymmIso G H v u (.inl x) = .inr x := rfl

@[simp]
theorem edgeJointSymmIso_apply_inr (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W)
    (y : W) :
    edgeJointSymmIso G H v u (.inr y) = .inl y := rfl

/-- Canonical graph isomorphism between `G` and the subgraph of `edgeJoint G H v u` induced on
`Set.range Sum.inl`. -/
def edgeJointInduceInlIso (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W) :
    G ≃g (edgeJoint G H v u).induce (Set.range Sum.inl) where
  toFun x := ⟨.inl x, x, rfl⟩
  invFun
    | ⟨.inl x, _⟩ => x
    | ⟨.inr _, h⟩ => False.elim (by obtain ⟨_, hx⟩ := h; cases hx)
  left_inv _ := rfl
  right_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, h⟩ => False.elim (by obtain ⟨_, hx⟩ := h; cases hx)
  map_rel_iff' := by intro _ _; simp

@[simp]
theorem edgeJointInduceInlIso_apply_coe (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W)
    (x : V) :
    ((edgeJointInduceInlIso G H v u x : Set.range (Sum.inl : V → V ⊕ W)) : V ⊕ W) = .inl x :=
  rfl

/-- Predicate characterizing when an edge-joint between two Jaco graphs on `Fin n` and `Fin m`
(`0 < n`, `0 < m`) is *trivial*, namely when it links the initial vertices `⟨0, hn⟩` ($v_1$) and
`⟨0, hm⟩` ($u_1$). -/
def IsTrivialJacoEdgeJoint {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n) (u : Fin m) : Prop :=
  v = ⟨0, hn⟩ ∧ u = ⟨0, hm⟩

lemma isTrivialJacoEdgeJoint_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n) (u : Fin m) :
    IsTrivialJacoEdgeJoint hn hm v u ↔ v = ⟨0, hn⟩ ∧ u = ⟨0, hm⟩ := .rfl

@[simp]
theorem isTrivialJacoEdgeJoint_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n) (u : Fin m) :
    IsTrivialJacoEdgeJoint hn hm v u ↔ v.1 = 0 ∧ u.1 = 0 := by
  rw [isTrivialJacoEdgeJoint_def, Fin.ext_iff, Fin.ext_iff]

/-- An edge-joint between Jaco graphs on `Fin n` and `Fin m` is *non-trivial* if and only if
`v ≠ ⟨0, hn⟩` or `u ≠ ⟨0, hm⟩`. -/
theorem not_isTrivialJacoEdgeJoint_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : Fin n) (u : Fin m) :
    ¬ IsTrivialJacoEdgeJoint hn hm v u ↔ v ≠ ⟨0, hn⟩ ∨ u ≠ ⟨0, hm⟩ := by
  rw [isTrivialJacoEdgeJoint_def, not_and_or]

/-- `Set.range Sum.inl` is a bridge cut for `(Sum.inl v, Sum.inr u)` in `edgeJoint G H v u`. -/
theorem isBridgeCut_edgeJoint (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W) :
    (edgeJoint G H v u).IsBridgeCut (Set.range Sum.inl) (.inl v) (.inr u) := by
  rw [SimpleGraph.isBridgeCut_def]
  refine ⟨(edgeJoint_adj_inl_inr G H v u v u).mpr ⟨rfl, rfl⟩, ⟨v, rfl⟩, by simp, ?_⟩
  rintro _ b hadj ⟨x, rfl⟩ hb
  rcases b with x' | y'
  · exact (hb ⟨x', rfl⟩).elim
  · obtain ⟨rfl, rfl⟩ := (edgeJoint_adj_inl_inr G H v u x y').mp hadj
    exact ⟨rfl, rfl⟩

/-- The linking edge `s(Sum.inl v, Sum.inr u)` is a bridge of `edgeJoint G H v u`. -/
theorem isBridge_edgeJoint (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W) :
    (edgeJoint G H v u).IsBridge s(.inl v, .inr u) :=
  (isBridgeCut_edgeJoint G H v u).isBridge

/-- When `G` is preconnected, the bridge reachability set of `Sum.inl v` away from `Sum.inr u` in
`edgeJoint G H v u` equals `Set.range Sum.inl`. -/
theorem bridgeReachSet_edgeJoint_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Preconnected) (v : V) (u : W) :
    (edgeJoint G H v u).bridgeReachSet (.inl v) (.inr u) = Set.range Sum.inl := by
  refine (isBridgeCut_edgeJoint G H v u).bridgeReachSet_subset.antisymm ?_
  rintro _ ⟨x, rfl⟩
  rw [SimpleGraph.mem_bridgeReachSet]
  let f : G →g (edgeJoint G H v u).deleteEdges {s(.inl v, .inr u)} :=
    { toFun := Sum.inl
      map_rel' := fun {a b} hab ↦ SimpleGraph.deleteEdges_adj.mpr
        ⟨(edgeJoint_adj_inl_inl G H v u a b).mpr hab, by simp⟩ }
  exact (hG v x).map f

/-- When `H` is preconnected, the bridge reachability set of `Sum.inr u` away from `Sum.inl v` in
`edgeJoint G H v u` equals `Set.range Sum.inr`. -/
theorem bridgeReachSet_edgeJoint_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Preconnected) (v : V) (u : W) :
    (edgeJoint G H v u).bridgeReachSet (.inr u) (.inl v) = Set.range Sum.inr := by
  have himg := (edgeJointSymmIso H G u v).image_bridgeReachSet (.inl u) (.inr v)
  rw [bridgeReachSet_edgeJoint_inl hH u v, edgeJointSymmIso_apply_inl,
    edgeJointSymmIso_apply_inr] at himg
  rw [← himg]
  ext z
  rcases z with x | y <;> simp

/-- If `G` and `H` are preconnected, then `edgeJoint G H v u` is preconnected. -/
theorem preconnected_edgeJoint {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Preconnected) (hH : H.Preconnected) (v : V) (u : W) :
    (edgeJoint G H v u).Preconnected := by
  rw [edgeJoint_def]
  exact hG.sum_sup_edge hH

/-- If `G` and `H` are connected, then `edgeJoint G H v u` is connected. -/
theorem connected_edgeJoint {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (v : V) (u : W) :
    (edgeJoint G H v u).Connected := by
  rw [edgeJoint_def]
  exact hG.sum_sup_edge hH

/-- In `edgeJoint G H v u`, the linking vertex `Sum.inl v` has degree `G.degree v + 1`. -/
theorem degree_edgeJoint_inl_self [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (v : V) (u : W) :
    (edgeJoint G H v u).degree (.inl v) = G.degree v + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (edgeJoint G H v u).neighborFinset (.inl v) =
      insert (.inr u) ((G.neighborFinset v).map Function.Embedding.inl) := by
    ext (x | y) <;> simp [SimpleGraph.mem_neighborFinset, eq_comm]
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_map]

/-- In `edgeJoint G H v u`, every non-linking left vertex `Sum.inl x` (`x ≠ v`) retains degree
`G.degree x`. -/
theorem degree_edgeJoint_inl_of_ne [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (v : V) (u : W) {x : V} (hx : x ≠ v) :
    (edgeJoint G H v u).degree (.inl x) = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (edgeJoint G H v u).neighborFinset (.inl x) =
      (G.neighborFinset x).map Function.Embedding.inl := by
    ext (x' | y') <;> simp [SimpleGraph.mem_neighborFinset, hx]
  rw [hset, Finset.card_map]

/-- In `edgeJoint G H v u`, the linking vertex `Sum.inr u` has degree `H.degree u + 1`. -/
theorem degree_edgeJoint_inr_self [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (v : V) (u : W) :
    (edgeJoint G H v u).degree (.inr u) = H.degree u + 1 := by
  rw [← (edgeJointSymmIso G H v u).degree_eq (.inr u)]
  exact degree_edgeJoint_inl_self H G u v

/-- In `edgeJoint G H v u`, every non-linking right vertex `Sum.inr y` (`y ≠ u`) retains degree
`H.degree y`. -/
theorem degree_edgeJoint_inr_of_ne [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (v : V) (u : W) {y : W} (hy : y ≠ u) :
    (edgeJoint G H v u).degree (.inr y) = H.degree y := by
  rw [← (edgeJointSymmIso G H v u).degree_eq (.inr y)]
  exact degree_edgeJoint_inl_of_ne H G u v hy

/-- When `G` is connected, `Sum.inl` is an isometric embedding of `G` into `edgeJoint G H v u`. -/
theorem dist_edgeJoint_inl_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (v : V) (u : W) (x₁ x₂ : V) :
    (edgeJoint G H v u).dist (.inl x₁) (.inl x₂) = G.dist x₁ x₂ := by
  have hbr := isBridge_edgeJoint G H v u
  have hS := bridgeReachSet_edgeJoint_inl (H := H) hG.preconnected v u
  let φ : G ≃g (edgeJoint G H v u).induce ((edgeJoint G H v u).bridgeReachSet (.inl v) (.inr u)) :=
    { toFun := fun x ↦ ⟨.inl x, hS ▸ ⟨x, rfl⟩⟩
      invFun := fun z ↦ match z with
        | ⟨.inl x, _⟩ => x
        | ⟨.inr _, hz⟩ => False.elim (by rw [hS] at hz; obtain ⟨_, hx⟩ := hz; cases hx)
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ match z with
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr _, hz⟩ => False.elim (by rw [hS] at hz; obtain ⟨_, hx⟩ := hz; cases hx)
      map_rel_iff' := fun {a b} ↦ by simp }
  exact (hbr.dist_induce_bridgeReachSet (φ x₁) (φ x₂)).symm.trans (φ.dist_eq x₁ x₂)

/-- When `H` is connected, `Sum.inr` is an isometric embedding of `H` into `edgeJoint G H v u`. -/
theorem dist_edgeJoint_inr_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Connected) (v : V) (u : W) (y₁ y₂ : W) :
    (edgeJoint G H v u).dist (.inr y₁) (.inr y₂) = H.dist y₁ y₂ := by
  rw [← (edgeJointSymmIso G H v u).dist_eq (.inr y₁) (.inr y₂)]
  exact dist_edgeJoint_inl_inl hH u v y₁ y₂

/-- When `G` and `H` are connected, the distance in `edgeJoint G H v u` between `Sum.inl x` and
`Sum.inr y` decomposes across the bridge as `G.dist x v + 1 + H.dist u y`. -/
theorem dist_edgeJoint_inl_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (v : V) (u : W) (x : V) (y : W) :
    (edgeJoint G H v u).dist (.inl x) (.inr y) = G.dist x v + 1 + H.dist u y := by
  have hx : .inl x ∈ (edgeJoint G H v u).bridgeReachSet (.inl v) (.inr u) := by
    rw [bridgeReachSet_edgeJoint_inl hG.preconnected]
    exact ⟨x, rfl⟩
  have hy : .inr y ∈ (edgeJoint G H v u).bridgeReachSet (.inr u) (.inl v) := by
    rw [bridgeReachSet_edgeJoint_inr hH.preconnected]
    exact ⟨y, rfl⟩
  rw [(connected_edgeJoint hG hH v u).dist_eq_add_one_add_of_isBridge
    (isBridge_edgeJoint G H v u) hx hy,
    dist_edgeJoint_inl_inl hG, dist_edgeJoint_inr_inr hH]

/-- Symmetric cross-component distance formula in `edgeJoint G H v u` from `Sum.inr y` to
`Sum.inl x`. -/
theorem dist_edgeJoint_inr_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (v : V) (u : W) (y : W) (x : V) :
    (edgeJoint G H v u).dist (.inr y) (.inl x) = H.dist y u + 1 + G.dist v x := by
  rw [SimpleGraph.dist_comm, dist_edgeJoint_inl_inr hG hH v u x y, G.dist_comm (u := x),
    H.dist_comm (u := u)]
  omega

end EdgeJointStructure

/-! ### 2. General Gutman Index Formula for an Edge-Joint -/

section GeneralEdgeJointGutman

variable {V W : Type*}

private lemma sum_inl_inl_edgeJoint [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (v : V) (u : W) :
    (∑ x₁ : V, ∑ x₂ : V,
        (edgeJoint G H v u).degree (.inl x₁) * (edgeJoint G H v u).degree (.inl x₂) *
          (edgeJoint G H v u).dist (.inl x₁) (.inl x₂)) =
      2 * gutmanIndex G + 2 * ∑ x ∈ Finset.univ.erase v, G.degree x * G.dist v x := by
  let J := edgeJoint G H v u
  have h2G := two_mul_gutmanIndex_eq_sum_univ G
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h2G ⊢
  have hvv_J : ∑ x₂ : V, J.degree (.inl v) * J.degree (.inl x₂) * J.dist (.inl v) (.inl x₂) =
      (G.degree v + 1) * ∑ x₂ ∈ Finset.univ.erase v, G.degree x₂ * G.dist v x₂ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.dist_self, mul_zero, zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ hx₂ ↦ ?_
    have hne : x₂ ≠ v := Finset.ne_of_mem_erase hx₂
    rw [degree_edgeJoint_inl_self, degree_edgeJoint_inl_of_ne G H v u hne,
      dist_edgeJoint_inl_inl hG, mul_assoc]
  have hvv_G : ∑ x₂ : V, G.degree v * G.degree x₂ * G.dist v x₂ =
      G.degree v * ∑ x₂ ∈ Finset.univ.erase v, G.degree x₂ * G.dist v x₂ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.dist_self, mul_zero, zero_add,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hrest_J : (∑ x₁ ∈ Finset.univ.erase v, ∑ x₂ : V,
        J.degree (.inl x₁) * J.degree (.inl x₂) * J.dist (.inl x₁) (.inl x₂)) =
      (∑ x₁ ∈ Finset.univ.erase v,
        (G.degree x₁ * G.degree v * G.dist x₁ v + G.degree x₁ * G.dist v x₁)) +
        ∑ x₁ ∈ Finset.univ.erase v, ∑ x₂ ∈ Finset.univ.erase v,
          G.degree x₁ * G.degree x₂ * G.dist x₁ x₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
    have hne₁ : x₁ ≠ v := Finset.ne_of_mem_erase hx₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    congr 1
    · rw [degree_edgeJoint_inl_of_ne G H v u hne₁, degree_edgeJoint_inl_self,
        dist_edgeJoint_inl_inl hG, G.dist_comm (u := v) (v := x₁)]
      ring
    · refine Finset.sum_congr rfl fun x₂ hx₂ ↦ ?_
      rw [degree_edgeJoint_inl_of_ne G H v u hne₁,
        degree_edgeJoint_inl_of_ne G H v u (Finset.ne_of_mem_erase hx₂),
        dist_edgeJoint_inl_inl hG]
  have hrest_G : (∑ x₁ ∈ Finset.univ.erase v, ∑ x₂ : V,
        G.degree x₁ * G.degree x₂ * G.dist x₁ x₂) =
      (∑ x₁ ∈ Finset.univ.erase v, G.degree x₁ * G.degree v * G.dist x₁ v) +
        ∑ x₁ ∈ Finset.univ.erase v, ∑ x₂ ∈ Finset.univ.erase v,
          G.degree x₁ * G.degree x₂ * G.dist x₁ x₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x₁ _ ↦
      (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
  rw [hvv_J, hrest_J, Finset.sum_add_distrib]
  rw [hvv_G, hrest_G] at h2G
  have hexpand : (G.degree v + 1) * ∑ x₂ ∈ Finset.univ.erase v, G.degree x₂ * G.dist v x₂ =
      G.degree v * (∑ x₂ ∈ Finset.univ.erase v, G.degree x₂ * G.dist v x₂) +
        ∑ x₂ ∈ Finset.univ.erase v, G.degree x₂ * G.dist v x₂ := add_one_mul _ _
  rw [hexpand]
  omega

/-- Exact Gutman index formula for the edge-joint `edgeJoint G H v u` of any two finite connected
simple graphs `G` and `H` linked between `v : V` and `u : W`. -/
theorem gutmanIndex_edgeJoint [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (hH : H.Connected) (v : V) (u : W) :
    gutmanIndex (edgeJoint G H v u) =
      gutmanIndex G + gutmanIndex H +
        ∑ x ∈ Finset.univ.erase v, G.degree x * G.dist v x +
        ∑ y ∈ Finset.univ.erase u, H.degree y * H.dist u y +
        (G.degree v + 1) * (H.degree u + 1) +
        (G.degree v + 1) * ∑ y ∈ Finset.univ.erase u, H.degree y * (H.dist u y + 1) +
        (H.degree u + 1) * ∑ x ∈ Finset.univ.erase v, G.degree x * (G.dist v x + 1) +
        ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase u,
          G.degree x * H.degree y * (G.dist v x + H.dist u y + 1) := by
  let J := edgeJoint G H v u
  have h2J := two_mul_gutmanIndex_eq_sum_univ J
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib] at h2J
  have hinl : (∑ x₁ : V, ∑ x₂ : V,
        J.degree (.inl x₁) * J.degree (.inl x₂) * J.dist (.inl x₁) (.inl x₂)) =
      2 * gutmanIndex G + 2 * ∑ x ∈ Finset.univ.erase v, G.degree x * G.dist v x :=
    sum_inl_inl_edgeJoint hG v u
  have hinr : (∑ y₁ : W, ∑ y₂ : W,
        J.degree (.inr y₁) * J.degree (.inr y₂) * J.dist (.inr y₁) (.inr y₂)) =
      2 * gutmanIndex H + 2 * ∑ y ∈ Finset.univ.erase u, H.degree y * H.dist u y := by
    have hsymm : (∑ y₁ : W, ∑ y₂ : W,
          J.degree (.inr y₁) * J.degree (.inr y₂) * J.dist (.inr y₁) (.inr y₂)) =
        ∑ y₁ : W, ∑ y₂ : W,
          (edgeJoint H G u v).degree (.inl y₁) * (edgeJoint H G u v).degree (.inl y₂) *
            (edgeJoint H G u v).dist (.inl y₁) (.inl y₂) := by
      refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
      rw [← (edgeJointSymmIso G H v u).degree_eq (.inr y₁),
        ← (edgeJointSymmIso G H v u).degree_eq (.inr y₂),
        ← (edgeJointSymmIso G H v u).dist_eq (.inr y₁) (.inr y₂)]
      rfl
    rw [hsymm, sum_inl_inl_edgeJoint hH u v]
  have hcross_symm : (∑ y : W, ∑ x : V,
        J.degree (.inr y) * J.degree (.inl x) * J.dist (.inr y) (.inl x)) =
      ∑ x : V, ∑ y : W,
        J.degree (.inl x) * J.degree (.inr y) * J.dist (.inl x) (.inr y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_comm (J.degree (.inr y)), J.dist_comm]
  have hcross : (∑ x : V, ∑ y : W,
        J.degree (.inl x) * J.degree (.inr y) * J.dist (.inl x) (.inr y)) =
      (G.degree v + 1) * (H.degree u + 1) +
        (G.degree v + 1) * (∑ y ∈ Finset.univ.erase u, H.degree y * (H.dist u y + 1)) +
        (H.degree u + 1) * (∑ x ∈ Finset.univ.erase v, G.degree x * (G.dist v x + 1)) +
        ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase u,
          G.degree x * H.degree y * (G.dist v x + H.dist u y + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have htop : (∑ y : W, J.degree (.inl v) * J.degree (.inr y) * J.dist (.inl v) (.inr y)) =
        (G.degree v + 1) * (H.degree u + 1) +
          (G.degree v + 1) * ∑ y ∈ Finset.univ.erase u, H.degree y * (H.dist u y + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      congr 1
      · rw [degree_edgeJoint_inl_self, degree_edgeJoint_inr_self,
          dist_edgeJoint_inl_inr hG hH, SimpleGraph.dist_self, SimpleGraph.dist_self]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [degree_edgeJoint_inl_self,
          degree_edgeJoint_inr_of_ne G H v u (Finset.ne_of_mem_erase hy),
          dist_edgeJoint_inl_inr hG hH, SimpleGraph.dist_self]
        ring
    have hbot : (∑ x ∈ Finset.univ.erase v, ∑ y : W,
          J.degree (.inl x) * J.degree (.inr y) * J.dist (.inl x) (.inr y)) =
        (H.degree u + 1) * (∑ x ∈ Finset.univ.erase v, G.degree x * (G.dist v x + 1)) +
          ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase u,
            G.degree x * H.degree y * (G.dist v x + H.dist u y + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne_x : x ≠ v := Finset.ne_of_mem_erase hx
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      congr 1
      · rw [degree_edgeJoint_inl_of_ne G H v u hne_x, degree_edgeJoint_inr_self,
          dist_edgeJoint_inl_inr hG hH, SimpleGraph.dist_self, G.dist_comm (u := x) (v := v)]
        ring
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [degree_edgeJoint_inl_of_ne G H v u hne_x,
          degree_edgeJoint_inr_of_ne G H v u (Finset.ne_of_mem_erase hy),
          dist_edgeJoint_inl_inr hG hH, G.dist_comm (u := x) (v := v)]
        ring
    rw [htop, hbot]
    omega
  rw [hinl, hinr, hcross_symm, hcross] at h2J
  dsimp only [J] at h2J
  omega

end GeneralEdgeJointGutman

/-! ### 3. Trivial Edge-Joint of Jaco Graphs: Printed vs Repaired Formula and Counterexamples -/

section JacoEdgeJoint

/-- The literal right-hand side expression printed in the source paper for the Gutman index of the
trivial edge-joint $J^*_n(x) \rightsquigarrow_{v_1 u_1} J^*_m(x)$ (`2 ≤ n`, `2 ≤ m`), which omits
the cross-sum over pairs `(v_k, u_1)` for `k > 0`. -/
noncomputable def printedEdgeJointRHS (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) : ℕ :=
  let v₀ : Fin n := ⟨0, by omega⟩
  let u₀ : Fin m := ⟨0, by omega⟩
  gutmanIndex (jacoGraph n) + gutmanIndex (jacoGraph m) +
    ∑ ℓ ∈ Finset.Ioi v₀, (jacoGraph n).degree ℓ * (jacoGraph n).dist v₀ ℓ +
    ∑ s ∈ Finset.Ioi u₀, (jacoGraph m).degree s * (jacoGraph m).dist u₀ s +
    ∑ t ∈ Finset.Ioi u₀,
      ((jacoGraph n).degree v₀ + 1) * (jacoGraph m).degree t * ((jacoGraph m).dist u₀ t + 1) +
    ∑ k ∈ Finset.Ioi v₀, ∑ t ∈ Finset.Ioi u₀,
      (jacoGraph n).degree k * (jacoGraph m).degree t *
        ((jacoGraph n).dist v₀ k + (jacoGraph m).dist u₀ t + 1) + 4

lemma printedEdgeJointRHS_def (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    printedEdgeJointRHS n m hn hm =
      gutmanIndex (jacoGraph n) + gutmanIndex (jacoGraph m) +
        ∑ ℓ ∈ Finset.Ioi (⟨0, by omega⟩ : Fin n),
          (jacoGraph n).degree ℓ * (jacoGraph n).dist ⟨0, by omega⟩ ℓ +
        ∑ s ∈ Finset.Ioi (⟨0, by omega⟩ : Fin m),
          (jacoGraph m).degree s * (jacoGraph m).dist ⟨0, by omega⟩ s +
        ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin m),
          ((jacoGraph n).degree ⟨0, by omega⟩ + 1) * (jacoGraph m).degree t *
            ((jacoGraph m).dist ⟨0, by omega⟩ t + 1) +
        ∑ k ∈ Finset.Ioi (⟨0, by omega⟩ : Fin n), ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin m),
          (jacoGraph n).degree k * (jacoGraph m).degree t *
            ((jacoGraph n).dist ⟨0, by omega⟩ k + (jacoGraph m).dist ⟨0, by omega⟩ t + 1) + 4 :=
  rfl

/-- The repaired right-hand side expression for the Gutman index of the trivial edge-joint
$J^*_n(x) \rightsquigarrow_{v_1 u_1} J^*_m(x)$ (`2 ≤ n`, `2 ≤ m`), restoring the omitted cross-sum
$\sum_{k=2}^n 2 \, d_{J^*_n(x)}(v_k) (d_{J^*_n(x)}(v_1, v_k) + 1)$ over pairs `(v_k, u_1)`. -/
noncomputable def repairedEdgeJointRHS (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) : ℕ :=
  printedEdgeJointRHS n m hn hm +
    ∑ k ∈ Finset.Ioi (⟨0, by omega⟩ : Fin n),
      2 * (jacoGraph n).degree k * ((jacoGraph n).dist ⟨0, by omega⟩ k + 1)

lemma repairedEdgeJointRHS_def (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    repairedEdgeJointRHS n m hn hm =
      printedEdgeJointRHS n m hn hm +
        ∑ k ∈ Finset.Ioi (⟨0, by omega⟩ : Fin n),
          2 * (jacoGraph n).degree k * ((jacoGraph n).dist ⟨0, by omega⟩ k + 1) :=
  rfl

/-- Symmetric form of `repairedEdgeJointRHS` expressing the factor `2` in the restored cross-sum as
`(jacoGraph m).degree ⟨0, _⟩ + 1`. -/
theorem repairedEdgeJointRHS_eq_add_degree_one_sum (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    repairedEdgeJointRHS n m hn hm =
      printedEdgeJointRHS n m hn hm +
        ∑ k ∈ Finset.Ioi (⟨0, by omega⟩ : Fin n),
          ((jacoGraph m).degree ⟨0, by omega⟩ + 1) * (jacoGraph n).degree k *
            ((jacoGraph n).dist ⟨0, by omega⟩ k + 1) := by
  rw [repairedEdgeJointRHS_def, degree_jacoGraph_zero hm]

private lemma univ_erase_fin_zero {k : ℕ} (hk : 0 < k) :
    (Finset.univ : Finset (Fin k)).erase ⟨0, hk⟩ = Finset.Ioi ⟨0, hk⟩ := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi, ne_eq, Fin.mk.injEq,
    Fin.mk_lt_mk]
  omega

/-- Exact Gutman index of the trivial edge-joint $J^*_n(x) \rightsquigarrow_{v_1 u_1} J^*_m(x)$ for
all `2 ≤ n` and `2 ≤ m`. -/
theorem gutmanIndex_edgeJoint_jacoGraph (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    gutmanIndex (edgeJoint (jacoGraph n) (jacoGraph m) ⟨0, by omega⟩ ⟨0, by omega⟩) =
      repairedEdgeJointRHS n m hn hm := by
  rw [gutmanIndex_edgeJoint (connected_jacoGraph (by omega)) (connected_jacoGraph (by omega)),
    repairedEdgeJointRHS_def, printedEdgeJointRHS_def,
    univ_erase_fin_zero (k := n) (by omega), univ_erase_fin_zero (k := m) (by omega)]
  have hdeg_m : (jacoGraph m).degree ⟨0, by omega⟩ = 1 := degree_jacoGraph_zero hm
  have hfour : ((jacoGraph n).degree ⟨0, by omega⟩ + 1) *
      ((jacoGraph m).degree ⟨0, by omega⟩ + 1) = 4 := by
    rw [degree_jacoGraph_zero hn, hdeg_m]
  have hsum_t : ((jacoGraph n).degree ⟨0, by omega⟩ + 1) *
      (∑ y ∈ Finset.Ioi (⟨0, by omega⟩ : Fin m),
        (jacoGraph m).degree y * ((jacoGraph m).dist ⟨0, by omega⟩ y + 1)) =
      ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin m),
        ((jacoGraph n).degree ⟨0, by omega⟩ + 1) * (jacoGraph m).degree t *
          ((jacoGraph m).dist ⟨0, by omega⟩ t + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  have hsum_k : ((jacoGraph m).degree ⟨0, by omega⟩ + 1) *
      (∑ x ∈ Finset.Ioi (⟨0, by omega⟩ : Fin n),
        (jacoGraph n).degree x * ((jacoGraph n).dist ⟨0, by omega⟩ x + 1)) =
      ∑ k ∈ Finset.Ioi (⟨0, by omega⟩ : Fin n),
        2 * (jacoGraph n).degree k * ((jacoGraph n).dist ⟨0, by omega⟩ k + 1) := by
    rw [hdeg_m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [hfour, hsum_t, hsum_k]
  omega

/-- Specialization of `gutmanIndex_edgeJoint_jacoGraph` under the ordering hypothesis `2 ≤ m ≤ n`
stated in the source paper. -/
theorem gutmanIndex_edgeJoint_jacoGraph_of_le (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    gutmanIndex (edgeJoint (jacoGraph n) (jacoGraph m) ⟨0, by omega⟩ ⟨0, by omega⟩) =
      repairedEdgeJointRHS n m (hm.trans hmn) hm :=
  gutmanIndex_edgeJoint_jacoGraph n m (hm.trans hmn) hm

/-- Minimal counterexample at `n = m = 2`
($J^*_2(x) \rightsquigarrow_{v_1 u_1} J^*_2(x) \cong P_4$): the true Gutman index equals `19`,
whereas `printedEdgeJointRHS 2 2` evaluates to `15`. -/
theorem gutmanIndex_edgeJoint_jacoGraph_two_two :
    gutmanIndex (edgeJoint (jacoGraph 2) (jacoGraph 2) 0 0) = 19 ∧
      printedEdgeJointRHS 2 2 le_rfl le_rfl = 15 ∧
      gutmanIndex (edgeJoint (jacoGraph 2) (jacoGraph 2) 0 0) ≠
        printedEdgeJointRHS 2 2 le_rfl le_rfl := by
  have hdeg0 : (jacoGraph 2).degree 0 = 1 := degree_jacoGraph_zero le_rfl
  have hadj01 : (jacoGraph 2).Adj 0 1 := jacoGraph_adj_zero_one le_rfl
  have hdist01 : (jacoGraph 2).dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj01
  have hdeg1 : (jacoGraph 2).degree 1 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (jacoGraph 2).neighborFinset 1 = {0} := by
      ext x
      fin_cases x
      · simp [SimpleGraph.mem_neighborFinset, hadj01.symm]
      · simp [SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.card_singleton]
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by
    ext x; fin_cases x <;> decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by
    ext x; fin_cases x <;> decide
  have hgut2 : gutmanIndex (jacoGraph 2) = 1 := by
    rw [gutmanIndex_fin_eq_sum_lt, Fin.sum_univ_two, hIoi0, hIoi1, Finset.sum_singleton,
      Finset.sum_empty, hdeg0, hdeg1, hdist01]
    rfl
  have hprint : printedEdgeJointRHS 2 2 le_rfl le_rfl = 15 := by
    rw [printedEdgeJointRHS_def]
    change gutmanIndex (jacoGraph 2) + gutmanIndex (jacoGraph 2) +
      (∑ ℓ ∈ Finset.Ioi (0 : Fin 2), (jacoGraph 2).degree ℓ * (jacoGraph 2).dist 0 ℓ) +
      (∑ s ∈ Finset.Ioi (0 : Fin 2), (jacoGraph 2).degree s * (jacoGraph 2).dist 0 s) +
      (∑ t ∈ Finset.Ioi (0 : Fin 2),
        ((jacoGraph 2).degree 0 + 1) * (jacoGraph 2).degree t * ((jacoGraph 2).dist 0 t + 1)) +
      (∑ k ∈ Finset.Ioi (0 : Fin 2), ∑ t ∈ Finset.Ioi (0 : Fin 2),
        (jacoGraph 2).degree k * (jacoGraph 2).degree t *
          ((jacoGraph 2).dist 0 k + (jacoGraph 2).dist 0 t + 1)) + 4 = 15
    rw [hIoi0]
    simp_rw [Finset.sum_singleton]
    rw [hgut2, hdeg0, hdeg1, hdist01]
  have hgut_ej : gutmanIndex (edgeJoint (jacoGraph 2) (jacoGraph 2) 0 0) = 19 := by
    change gutmanIndex (edgeJoint (jacoGraph 2) (jacoGraph 2) ⟨0, _⟩ ⟨0, _⟩) = 19
    rw [gutmanIndex_edgeJoint_jacoGraph 2 2 le_rfl le_rfl, repairedEdgeJointRHS_def, hprint]
    change 15 + (∑ k ∈ Finset.Ioi (0 : Fin 2),
      2 * (jacoGraph 2).degree k * ((jacoGraph 2).dist 0 k + 1)) = 19
    rw [hIoi0, Finset.sum_singleton, hdeg1, hdist01]
  exact ⟨hgut_ej, hprint, by omega⟩

/-- Sharp lower bound on the omitted cross-sum: for all `2 ≤ n` and `2 ≤ m`, the true Gutman index
exceeds `printedEdgeJointRHS n m hn hm` by at least `4` (attained at `n = m = 2`). -/
theorem printedEdgeJointRHS_add_four_le_gutmanIndex_edgeJoint {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    printedEdgeJointRHS n m hn hm + 4 ≤
      gutmanIndex (edgeJoint (jacoGraph n) (jacoGraph m) ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  rw [gutmanIndex_edgeJoint_jacoGraph n m hn hm, repairedEdgeJointRHS_def]
  have hadj01 : (jacoGraph n).Adj ⟨0, by omega⟩ ⟨1, hn⟩ := jacoGraph_adj_zero_one hn
  have hdist01 : (jacoGraph n).dist ⟨0, by omega⟩ ⟨1, hn⟩ = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj01
  have hdeg1_pos : 1 ≤ (jacoGraph n).degree ⟨1, hn⟩ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr
      ⟨⟨0, by omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj01.symm⟩
  have hmem1 : (⟨1, hn⟩ : Fin n) ∈ Finset.Ioi ⟨0, by omega⟩ :=
    Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr zero_lt_one)
  have hle_sum :
      2 * (jacoGraph n).degree ⟨1, hn⟩ * ((jacoGraph n).dist ⟨0, by omega⟩ ⟨1, hn⟩ + 1) ≤
        ∑ k ∈ Finset.Ioi (⟨0, by omega⟩ : Fin n),
          2 * (jacoGraph n).degree k * ((jacoGraph n).dist ⟨0, by omega⟩ k + 1) :=
    Finset.single_le_sum
      (f := fun k : Fin n ↦ 2 * (jacoGraph n).degree k * ((jacoGraph n).dist ⟨0, by omega⟩ k + 1))
      (fun _ _ ↦ Nat.zero_le _) hmem1
  rw [hdist01] at hle_sum
  omega

/-- Universal strict discrepancy: for every `2 ≤ n` and `2 ≤ m`, the literal printed formula
`printedEdgeJointRHS n m hn hm` is strictly smaller than the Gutman index of
`edgeJoint (jacoGraph n) (jacoGraph m) ⟨0, _⟩ ⟨0, _⟩`. -/
theorem printedEdgeJointRHS_lt_gutmanIndex_edgeJoint {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    printedEdgeJointRHS n m hn hm <
      gutmanIndex (edgeJoint (jacoGraph n) (jacoGraph m) ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  have := printedEdgeJointRHS_add_four_le_gutmanIndex_edgeJoint hn hm
  omega

end JacoEdgeJoint

end Papers.arxiv_1502_07093
