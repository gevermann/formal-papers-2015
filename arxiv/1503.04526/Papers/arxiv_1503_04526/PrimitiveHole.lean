module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, N. K. Sudev, "The Primitive Hole
   Number of Certain Graphs", arXiv:1503.04526v1, https://arxiv.org/abs/1503.04526v1. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.EdgeColoring.TotalColoring
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Primitive Holes and the Primitive Hole Number of Simple Graphs

This module formalizes Sections 1 and 2 of Johan Kok and N. K. Sudev, *A study on the Primitive
Holes of Certain Graphs* (`arXiv:1503.04526v1`), under standard Lean axioms.

A *primitive hole* of a simple graph `G` is a triangle ($3$-clique) in `G`, and the *primitive hole
number* $h(G)$ is the number of primitive holes in `G`. We establish the basic algebra of
`primitiveHoleNum` across graph isomorphisms, binary and finite indexed disjoint unions, complete
graphs, subgraphs, and containment; its vanishing and positivity criteria in terms of acyclicity
and girth; a counterexample on $K_6$ together with sharp repaired degree, order, common-neighbor,
and edge-disjointness bounds for the size comparison in Section 2; monotonicity along the line
graph $L(G)$ and total graph $T(G)$; the general edge-count lower bound $|E(G)| \le h(T(G))$; and
the exact characterization of equality $h(T(G)) = |E(G)|$ (respectively strict inequality
$|E(G)| < h(T(G))$) by the absence (respectively presence) of internal vertices of degree at least
$2$.

## Main declarations

- **Core definitions and invariance**: `IsPrimitiveHole`, `isPrimitiveHole_def`,
  `isPrimitiveHole_iff`, `isPrimitiveHole_triple_iff`,
  `exists_isPrimitiveHole_iff_exists_cycle_length_three`, `primitiveHoleNum`,
  `primitiveHoleNum_def`, `primitiveHoleNum_eq_card_cliqueFinset`, `primitiveHoleNum_bot`,
  `primitiveHoleNum_eq_zero_iff_cliqueFree`, `primitiveHoleNum_congr`, `primitiveHoleNum_sum`,
  `primitiveHoleNum_sigmaGraph`, `IsInternalVertex`, `isInternalVertex_def`,
  `isInternalVertex_iff_two_le_degree`, `isInternalVertex_iff_exists_ne_adj`.
- **Complete graphs, subgraphs, and general bounds**: `primitiveHoleNum_top`,
  `primitiveHoleNum_completeGraph`, `primitiveHoleNum_mono`, `primitiveHoleNum_subgraph_le`,
  `primitiveHoleNum_le_of_embedding`, `primitiveHoleNum_le_of_isContained`,
  `primitiveHoleNum_le_choose_three`, `primitiveHoleNum_bounds`.
- **Girth and acyclicity**: `primitiveHoleNum_eq_zero_of_isAcyclic`,
  `primitiveHoleNum_eq_zero_of_four_le_girth`, `primitiveHoleNum_pos_of_girth_eq_three`.
- **Counterexample on $K_6$ and sharp edge-count bounds**: `primitiveHoleNum_completeGraph_six`,
  `card_edgeFinset_completeGraph_six`,
  `completeGraph_six_connected_and_not_primitiveHoleNum_le_edges`,
  `primitiveHoleNum_le_card_edgeFinset_of_commonNeighbors_le_three`,
  `primitiveHoleNum_le_card_edgeSet_of_commonNeighbors_le_three`,
  `primitiveHoleNum_le_card_edgeFinset_of_maxDegree_le_four`,
  `primitiveHoleNum_le_card_edgeFinset_of_card_le_five`,
  `three_mul_primitiveHoleNum_le_card_edgeFinset_of_edgeDisjointTriangles`.
- **Line graphs and total graphs**: `primitiveHoleNum_le_lineGraph`,
  `primitiveHoleNum_le_lineGraph_le_totalGraph`, `card_edgeSet_le_primitiveHoleNum_totalGraph`,
  `card_edgeFinset_le_primitiveHoleNum_totalGraph`, `card_edgeSet_lt_primitiveHoleNum_totalGraph`,
  `card_edgeFinset_lt_primitiveHoleNum_totalGraph`,
  `primitiveHoleNum_totalGraph_eq_card_edgeSet_iff`,
  `primitiveHoleNum_totalGraph_eq_card_edgeFinset_iff`,
  `card_edgeSet_lt_primitiveHoleNum_totalGraph_iff`,
  `card_edgeFinset_lt_primitiveHoleNum_totalGraph_iff`.

## Source correspondence

- Definition 2.1 & remarks (`main.tex`, lines 61–66): `IsPrimitiveHole`, `primitiveHoleNum`,
  `exists_isPrimitiveHole_iff_exists_cycle_length_three`,
  `primitiveHoleNum_eq_zero_iff_cliqueFree`, `primitiveHoleNum_sum`, `primitiveHoleNum_sigmaGraph`.
- Proposition 2.2 (`main.tex`, lines 70–75): `primitiveHoleNum_top`,
  `primitiveHoleNum_completeGraph`.
- Proposition 2.3 (`main.tex`, lines 81–94): `primitiveHoleNum_mono`,
  `primitiveHoleNum_subgraph_le`, `primitiveHoleNum_le_of_embedding`,
  `primitiveHoleNum_le_of_isContained`.
- Theorem 2.4 (`main.tex`, lines 98–103): `primitiveHoleNum_bounds`,
  `primitiveHoleNum_le_choose_three`.
- Girth and acyclicity remarks (`main.tex`, line 105): `primitiveHoleNum_eq_zero_of_isAcyclic`,
  `primitiveHoleNum_eq_zero_of_four_le_girth`, `primitiveHoleNum_pos_of_girth_eq_three`.
- Lemma 2.5 (`main.tex`, lines 107–112):
  `completeGraph_six_connected_and_not_primitiveHoleNum_le_edges` and repaired bounds
  `primitiveHoleNum_le_card_edgeSet_of_commonNeighbors_le_three`,
  `primitiveHoleNum_le_card_edgeFinset_of_maxDegree_le_four`,
  `primitiveHoleNum_le_card_edgeFinset_of_card_le_five`,
  `three_mul_primitiveHoleNum_le_card_edgeFinset_of_edgeDisjointTriangles`.
- Theorem 2.6 (`main.tex`, lines 116–132): `primitiveHoleNum_le_lineGraph` (proved directly
  for all finite simple graphs without restricting to trees or $\Delta(G) \le 2$).
- Lemma 2.7 (`main.tex`, lines 138–143): `primitiveHoleNum_le_lineGraph_le_totalGraph`.
- Theorem 2.8 (`main.tex`, lines 147–162): `card_edgeSet_le_primitiveHoleNum_totalGraph`,
  `card_edgeFinset_le_primitiveHoleNum_totalGraph`.
- Corollary 2.9 (`main.tex`, lines 166–168, under the standing connectedness convention of
  line 53): `card_edgeSet_lt_primitiveHoleNum_totalGraph`,
  `card_edgeFinset_lt_primitiveHoleNum_totalGraph`.
- Theorem 2.10 (`main.tex`, lines 172–179) & Corollary 2.11 (`main.tex`, lines 183–188):
  `primitiveHoleNum_totalGraph_eq_card_edgeSet_iff`,
  `primitiveHoleNum_totalGraph_eq_card_edgeFinset_iff`,
  `card_edgeSet_lt_primitiveHoleNum_totalGraph_iff`,
  `card_edgeFinset_lt_primitiveHoleNum_totalGraph_iff`.

## Formalization notes

- **Lemma 2.5 (`arXiv:1503.04526v1`, `main.tex`, lines 107–112)**: The statement claims that
  $h(G) \le |E(G)|$ for every simple connected finite graph $G$, arguing that since two distinct
  triangles share at most one edge, $t$ triangles require at least $2t + 1$ edges. That edge lower
  bound does not hold when triangles share edges cyclically: on the simple connected finite graph
  $K_6$ (`completeGraph (Fin 6)`), $h(K_6) = \binom{6}{3} = 20$ while $|E(K_6)| = \binom{6}{2} = 15$
  (`completeGraph_six_connected_and_not_primitiveHoleNum_le_edges`). Double counting triangle-edge
  incidences yields $h(G) \le |E(G)|$ whenever every adjacent pair has at most $3$ common neighbors
  (`primitiveHoleNum_le_card_edgeSet_of_commonNeighbors_le_three`), in particular when
  $\Delta(G) \le 4$ (`primitiveHoleNum_le_card_edgeFinset_of_maxDegree_le_four`) or $|V(G)| \le 5$
  (`primitiveHoleNum_le_card_edgeFinset_of_card_le_five`), and $3 h(G) \le |E(G)|$ when triangles
  are pairwise edge-disjoint
  (`three_mul_primitiveHoleNum_le_card_edgeFinset_of_edgeDisjointTriangles`).
-/

@[expose] public section

namespace Papers.arxiv_1503_04526

open SimpleGraph Finset

/-! ### 1. Primitive Holes, the Primitive Hole Number, and Internal Vertices -/

/-- A *primitive hole* of a simple graph `G` is a triangle ($3$-clique) in `G`. -/
def IsPrimitiveHole {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  G.IsNClique 3 s

/-- Definitional expansion of `IsPrimitiveHole`. -/
theorem isPrimitiveHole_def {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    IsPrimitiveHole G s = G.IsNClique 3 s := rfl

/-- A vertex subset `s` is a primitive hole of `G` if and only if it is a $3$-clique of `G`. -/
@[simp, grind =]
theorem isPrimitiveHole_iff {V : Type*} {G : SimpleGraph V} {s : Finset V} :
    IsPrimitiveHole G s ↔ G.IsNClique 3 s := Iff.rfl

/-- Three vertices form a primitive hole if and only if they are pairwise adjacent in `G`. -/
theorem isPrimitiveHole_triple_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c : V} :
    IsPrimitiveHole G {a, b, c} ↔ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c :=
  is3Clique_triple_iff

/-- A simple graph `G` contains a primitive hole if and only if it contains a cycle of length
$3$. -/
theorem exists_isPrimitiveHole_iff_exists_cycle_length_three {V : Type*} (G : SimpleGraph V) :
    (∃ s, IsPrimitiveHole G s) ↔ ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = 3 :=
  is3Clique_iff_exists_cycle_length_three

/-- The *primitive hole number* $h(G)$ of a simple graph `G`, defined as the cardinality of its
set of $3$-cliques. -/
noncomputable def primitiveHoleNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card (G.cliqueSet 3)

/-- Definitional expansion of `primitiveHoleNum`. -/
theorem primitiveHoleNum_def {V : Type*} (G : SimpleGraph V) :
    primitiveHoleNum G = Nat.card (G.cliqueSet 3) := rfl

/-- On a finite decidable graph, `primitiveHoleNum G` equals `#(G.cliqueFinset 3)`. -/
@[simp]
theorem primitiveHoleNum_eq_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    primitiveHoleNum G = #(G.cliqueFinset 3) := by
  let _ : Fintype (G.cliqueSet 3) :=
    Fintype.ofFinset (G.cliqueFinset 3) fun _ ↦ mem_cliqueFinset_iff
  rw [primitiveHoleNum_def, Nat.card_eq_fintype_card]
  exact Fintype.card_ofFinset (G.cliqueFinset 3) fun _ ↦ mem_cliqueFinset_iff

/-- Finiteness of `G.cliqueSet k` on any finite vertex type. -/
private theorem finite_cliqueSet {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    Finite (G.cliqueSet k) := by
  classical
  cases nonempty_fintype V
  rw [← coe_cliqueFinset]
  infer_instance

/-- The edgeless graph on any vertex type has primitive hole number $0$. -/
@[simp high]
theorem primitiveHoleNum_bot {V : Type*} : primitiveHoleNum (⊥ : SimpleGraph V) = 0 := by
  rw [primitiveHoleNum_def, cliqueSet_bot (by decide : 1 < 3)]
  simp

/-- Any graph on an empty vertex type has primitive hole number $0$. -/
@[simp]
theorem primitiveHoleNum_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    primitiveHoleNum G = 0 := by
  have hfree : G.CliqueFree 3 := CliqueFree.mono (by decide : 1 ≤ 3) (cliqueFree_one.mpr ‹_›)
  rw [primitiveHoleNum_def, hfree.cliqueSet]
  simp

/-- A finite simple graph has primitive hole number $0$ if and only if it is triangle-free. -/
theorem primitiveHoleNum_eq_zero_iff_cliqueFree {V : Type*} [Finite V] (G : SimpleGraph V) :
    primitiveHoleNum G = 0 ↔ G.CliqueFree 3 := by
  classical
  cases nonempty_fintype V
  rw [primitiveHoleNum_eq_card_cliqueFinset, card_eq_zero, cliqueFinset_eq_empty_iff]

/-- Map a $k$-clique along an injective graph homomorphism `Copy H G`. -/
private theorem isNClique_map_copy {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : Copy H G) {k : ℕ} {s : Finset V} (hs : H.IsNClique k s) :
    G.IsNClique k (s.map f.toEmbedding) := by
  refine ⟨?_, (card_map _).trans hs.card_eq⟩
  intro x hx y hy hxy
  rw [mem_coe, mem_map] at hx hy
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h ↦ hxy (congrArg f.toEmbedding h)
  exact f.toHom.map_adj (hs.isClique ha hb hab)

/-- Bijection between `k`-cliques induced by a graph isomorphism. -/
private def isoCliqueSetEquiv {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (k : ℕ) : G.cliqueSet k ≃ G'.cliqueSet k where
  toFun s := ⟨s.1.map e.toEmbedding.toCopy.toEmbedding, isNClique_map_copy e.toCopy s.2⟩
  invFun t := ⟨t.1.map e.symm.toEmbedding.toCopy.toEmbedding, isNClique_map_copy e.symm.toCopy t.2⟩
  left_inv s := Subtype.ext <| by
    ext x
    simp [Copy.toEmbedding]
  right_inv t := Subtype.ext <| by
    ext y
    simp [Copy.toEmbedding]

/-- Graph-isomorphic simple graphs have equal primitive hole numbers. -/
theorem primitiveHoleNum_congr {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : primitiveHoleNum G = primitiveHoleNum G' :=
  Nat.card_congr (isoCliqueSetEquiv e 3)

/-- Equivalence between $3$-cliques of a disjoint sum `G.sum H` and the sum of $3$-cliques of `G`
and `H`. -/
private noncomputable def sumCliqueSetEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.cliqueSet 3 ⊕ H.cliqueSet 3 ≃ (G.sum H).cliqueSet 3 := by
  refine Equiv.ofBijective
    (Sum.elim
      (fun s ↦ ⟨s.1.map ⟨Sum.inl, Sum.inl_injective⟩,
        isNClique_map_copy Embedding.sumInl.toCopy s.2⟩)
      (fun t ↦ ⟨t.1.map ⟨Sum.inr, Sum.inr_injective⟩,
        isNClique_map_copy Embedding.sumInr.toCopy t.2⟩))
    ⟨?_, ?_⟩
  · rintro (s₁ | t₁) (s₂ | t₂) h
    · exact congrArg Sum.inl <| Subtype.ext <|
        Finset.map_injective ⟨Sum.inl, Sum.inl_injective⟩ (Subtype.mk.inj h)
    · exfalso
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [s₁.2.card_eq]; decide)
      have hmem : (Sum.inl x : V ⊕ W) ∈
          s₁.1.map ⟨(Sum.inl : V → V ⊕ W), Sum.inl_injective⟩ :=
        mem_map.mpr ⟨x, hx, rfl⟩
      rw [Subtype.mk.inj h, mem_map] at hmem
      rcases hmem with ⟨y, _, hxy⟩
      exact Sum.inr_ne_inl hxy
    · exfalso
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [t₁.2.card_eq]; decide)
      have hmem : (Sum.inr y : V ⊕ W) ∈
          t₁.1.map ⟨(Sum.inr : W → V ⊕ W), Sum.inr_injective⟩ :=
        mem_map.mpr ⟨y, hy, rfl⟩
      rw [Subtype.mk.inj h, mem_map] at hmem
      rcases hmem with ⟨x, _, hyx⟩
      exact Sum.inl_ne_inr hyx
    · exact congrArg Sum.inr <| Subtype.ext <|
        Finset.map_injective ⟨Sum.inr, Sum.inr_injective⟩ (Subtype.mk.inj h)
  · rintro ⟨u, hu⟩
    classical
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hu.card_eq]; decide)
    cases z with
    | inl x₀ =>
      have hall : ∀ w ∈ u, ∃ x : V, Sum.inl x = w := by
        intro w hw
        cases w with
        | inl x => exact ⟨x, rfl⟩
        | inr y =>
          exfalso
          have hne : (Sum.inl x₀ : V ⊕ W) ≠ Sum.inr y := Sum.inl_ne_inr
          exact not_adj_sum_inl_inr x₀ y (hu.isClique hz hw hne)
      let s : Finset V := u.preimage Sum.inl Sum.inl_injective.injOn
      have hmap : s.map ⟨Sum.inl, Sum.inl_injective⟩ = u := by
        ext w
        simp only [s, mem_map, mem_preimage, Function.Embedding.coeFn_mk]
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hw ↦
          let ⟨x, hx⟩ := hall w hw; ⟨x, hx ▸ hw, hx⟩⟩
      have hs : G.IsNClique 3 s := by
        refine ⟨?_, by rw [← card_map ⟨Sum.inl, Sum.inl_injective⟩, hmap, hu.card_eq]⟩
        intro a ha b hb hab
        have ha' : Sum.inl a ∈ u := by rw [← hmap]; exact mem_map_of_mem _ ha
        have hb' : Sum.inl b ∈ u := by rw [← hmap]; exact mem_map_of_mem _ hb
        exact sum_adj_inl.mp (hu.isClique ha' hb' (Sum.inl_injective.ne hab))
      exact ⟨Sum.inl ⟨s, hs⟩, Subtype.ext hmap⟩
    | inr y₀ =>
      have hall : ∀ w ∈ u, ∃ y : W, Sum.inr y = w := by
        intro w hw
        cases w with
        | inl x =>
          exfalso
          have hne : (Sum.inr y₀ : V ⊕ W) ≠ Sum.inl x := Sum.inr_ne_inl
          exact not_adj_sum_inl_inr x y₀ (hu.isClique hz hw hne).symm
        | inr y => exact ⟨y, rfl⟩
      let t : Finset W := u.preimage Sum.inr Sum.inr_injective.injOn
      have hmap : t.map ⟨Sum.inr, Sum.inr_injective⟩ = u := by
        ext w
        simp only [t, mem_map, mem_preimage, Function.Embedding.coeFn_mk]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hw ↦
          let ⟨y, hy⟩ := hall w hw; ⟨y, hy ▸ hw, hy⟩⟩
      have ht : H.IsNClique 3 t := by
        refine ⟨?_, by rw [← card_map ⟨Sum.inr, Sum.inr_injective⟩, hmap, hu.card_eq]⟩
        intro a ha b hb hab
        have ha' : Sum.inr a ∈ u := by rw [← hmap]; exact mem_map_of_mem _ ha
        have hb' : Sum.inr b ∈ u := by rw [← hmap]; exact mem_map_of_mem _ hb
        exact sum_adj_inr.mp (hu.isClique ha' hb' (Sum.inr_injective.ne hab))
      exact ⟨Sum.inr ⟨t, ht⟩, Subtype.ext hmap⟩

/-- The primitive hole number is additive across binary disjoint unions of finite simple graphs. -/
theorem primitiveHoleNum_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    primitiveHoleNum (G.sum H) = primitiveHoleNum G + primitiveHoleNum H := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  let e := sumCliqueSetEquiv G H
  have hfinG : Fintype (G.cliqueSet 3) := Fintype.ofFinite _
  have hfinH : Fintype (H.cliqueSet 3) := Fintype.ofFinite _
  rw [primitiveHoleNum_def, primitiveHoleNum_def, primitiveHoleNum_def,
    ← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sum]

/-- The primitive hole number is additive across finite indexed disjoint unions
`SimpleGraph.sigmaGraph G` ($h(\bigsqcup_{i} G_i) = \sum_i h(G_i)$). -/
theorem primitiveHoleNum_sigmaGraph {ι : Type*} {V : ι → Type*} [Fintype ι] [∀ i, Finite (V i)]
    (G : ∀ i, SimpleGraph (V i)) :
    primitiveHoleNum (sigmaGraph G) = ∑ i, primitiveHoleNum (G i) := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (U : α → Type _) [∀ i, Finite (U i)] (H : ∀ i, SimpleGraph (U i)),
        primitiveHoleNum (sigmaGraph H) = ∑ i : α, primitiveHoleNum (H i))
    ?_ ?_ ?_ ι V G
  · intro α β _ e ih U _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := primitiveHoleNum_congr
      (sigmaGraphCongrIso e fun i ↦ (Iso.refl : H (e i) ≃g H (e i)))
    rw [← heq, ih (fun i ↦ U (e i)) (fun i ↦ H (e i))]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · intro U _ H
    simp
  · intro α _ ih U _ H
    rw [primitiveHoleNum_congr (sigmaGraphOptionIso H), primitiveHoleNum_sum,
      ih (fun i ↦ U (some i)) (fun i ↦ H (some i)), Fintype.sum_option]

/-- A vertex `v` of a simple graph `G` is an *internal vertex* if it has at least two neighbors in
`G`. -/
def IsInternalVertex {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  2 ≤ (G.neighborSet v).ncard

/-- Definitional expansion of `IsInternalVertex`. -/
theorem isInternalVertex_def {V : Type*} (G : SimpleGraph V) (v : V) :
    IsInternalVertex G v = (2 ≤ (G.neighborSet v).ncard) := rfl

/-- At a locally finite vertex `v`, `IsInternalVertex G v` holds iff `2 ≤ G.degree v`. -/
@[simp, grind =]
theorem isInternalVertex_iff_two_le_degree {V : Type*} {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] :
    IsInternalVertex G v ↔ 2 ≤ G.degree v := by
  rw [isInternalVertex_def, G.ncard_neighborSet v]

/-- In a finite simple graph, `v` is an internal vertex if and only if it is adjacent to two
distinct vertices. -/
theorem isInternalVertex_iff_exists_ne_adj {V : Type*} [Finite V] {G : SimpleGraph V} {v : V} :
    IsInternalVertex G v ↔ ∃ u w, u ≠ w ∧ G.Adj v u ∧ G.Adj v w := by
  rw [isInternalVertex_def]
  change 1 < (G.neighborSet v).ncard ↔ _
  rw [Set.one_lt_ncard_iff (Set.toFinite _)]
  refine ⟨fun ⟨u, w, hu, hw, hne⟩ ↦ ⟨u, w, hne, hu, hw⟩,
    fun ⟨u, w, hne, hu, hw⟩ ↦ ⟨u, w, hu, hw, hne⟩⟩

/-! ### 2. Complete Graphs, Subgraphs, and General Upper Bounds -/

/-- The `k`-clique finset of `⊤` is the `k`-element powerset of `univ`. -/
private theorem cliqueFinset_top_eq_powersetCard {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    (⊤ : SimpleGraph V).cliqueFinset k = (Finset.univ : Finset V).powersetCard k := by
  ext s
  simp [isNClique_iff]

/-- The complete graph on any finite type `V` has `(|V|).choose 3` primitive holes. -/
theorem primitiveHoleNum_top {V : Type*} [Finite V] :
    primitiveHoleNum (⊤ : SimpleGraph V) = (Nat.card V).choose 3 := by
  classical
  cases nonempty_fintype V
  rw [primitiveHoleNum_eq_card_cliqueFinset, cliqueFinset_top_eq_powersetCard,
    card_powersetCard, card_univ, Nat.card_eq_fintype_card]

/-- The complete graph $K_n$ on `Fin n` has $\binom{n}{3}$ primitive holes. -/
theorem primitiveHoleNum_completeGraph (n : ℕ) :
    primitiveHoleNum (completeGraph (Fin n)) = n.choose 3 := by
  rw [completeGraph_eq_top, primitiveHoleNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Any injective graph homomorphism `Copy H G` into a finite graph `G` induces an inequality on
primitive hole numbers. -/
private theorem primitiveHoleNum_le_of_copy {V W : Type*} [Finite W]
    {H : SimpleGraph V} {G : SimpleGraph W} (f : Copy H G) :
    primitiveHoleNum H ≤ primitiveHoleNum G := by
  have : Finite (G.cliqueSet 3) := finite_cliqueSet G 3
  let φ : H.cliqueSet 3 → G.cliqueSet 3 := fun s ↦
    ⟨s.1.map f.toEmbedding, isNClique_map_copy f s.2⟩
  have hφ : Function.Injective φ := fun s₁ s₂ h ↦
    Subtype.ext <| Finset.map_injective f.toEmbedding (Subtype.mk.inj h)
  exact Nat.card_le_card_of_injective φ hφ

/-- If `H` is contained as a copy in a finite graph `G` (`H ⊑ G`), then
`primitiveHoleNum H ≤ primitiveHoleNum G`. -/
theorem primitiveHoleNum_le_of_isContained {V W : Type*} [Finite W]
    {H : SimpleGraph V} {G : SimpleGraph W} (h : H ⊑ G) :
    primitiveHoleNum H ≤ primitiveHoleNum G :=
  let ⟨f⟩ := h
  primitiveHoleNum_le_of_copy f

/-- An induced graph embedding into a finite graph preserves or increases the primitive hole
number. -/
theorem primitiveHoleNum_le_of_embedding {V W : Type*} [Finite W]
    {H : SimpleGraph V} {G : SimpleGraph W} (f : H ↪g G) :
    primitiveHoleNum H ≤ primitiveHoleNum G :=
  primitiveHoleNum_le_of_copy f.toCopy

/-- Monotonicity of `primitiveHoleNum` with respect to spanning subgraphs `H ≤ G`. -/
theorem primitiveHoleNum_mono {V : Type*} [Finite V] {H G : SimpleGraph V} (h : H ≤ G) :
    primitiveHoleNum H ≤ primitiveHoleNum G :=
  primitiveHoleNum_le_of_copy (Copy.ofLE H G h)

/-- Every subgraph `H` of a finite simple graph `G` satisfies
`primitiveHoleNum H.coe ≤ primitiveHoleNum G`. -/
theorem primitiveHoleNum_subgraph_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : G.Subgraph) : primitiveHoleNum H.coe ≤ primitiveHoleNum G :=
  primitiveHoleNum_le_of_copy (H.hom.toCopy H.hom_injective)

/-- Any finite simple graph `G` on `V` has at most `(Nat.card V).choose 3` primitive holes. -/
theorem primitiveHoleNum_le_choose_three {V : Type*} [Finite V] (G : SimpleGraph V) :
    primitiveHoleNum G ≤ (Nat.card V).choose 3 :=
  (primitiveHoleNum_mono (le_top : G ≤ ⊤)).trans_eq primitiveHoleNum_top

/-- For any simple graph `G` on a `Fintype` `V` of order $n$, $0 \le h(G) \le \binom{n}{3}$. -/
theorem primitiveHoleNum_bounds {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ primitiveHoleNum G ∧ primitiveHoleNum G ≤ (Fintype.card V).choose 3 :=
  ⟨Nat.zero_le _, by simpa [Nat.card_eq_fintype_card] using primitiveHoleNum_le_choose_three G⟩

/-! ### 3. Girth and Acyclicity Criteria -/

/-- Every acyclic simple graph has primitive hole number $0$. -/
theorem primitiveHoleNum_eq_zero_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) : primitiveHoleNum G = 0 := by
  have hfree : G.CliqueFree 3 := by
    intro s hs
    obtain ⟨u, w, hw, _⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
    exact hG w hw
  rw [primitiveHoleNum_def, hfree.cliqueSet]
  simp

/-- Every simple graph of girth at least $4$ has primitive hole number $0$. -/
theorem primitiveHoleNum_eq_zero_of_four_le_girth {V : Type*} {G : SimpleGraph V}
    (hg : 4 ≤ G.girth) : primitiveHoleNum G = 0 := by
  have hfree : G.CliqueFree 3 := by
    intro s hs
    obtain ⟨u, w, hw, hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
    have hle : G.girth ≤ 3 := hlen ▸ hw.girth_le_length
    lia
  rw [primitiveHoleNum_def, hfree.cliqueSet]
  simp

/-- Every finite simple graph of girth $3$ contains at least one primitive hole. -/
theorem primitiveHoleNum_pos_of_girth_eq_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hg : G.girth = 3) : 0 < primitiveHoleNum G := by
  have hnotAcyc : ¬ G.IsAcyclic := fun hA ↦ by
    rw [hA.girth_eq_zero] at hg
    exact absurd hg (by decide)
  obtain ⟨u, w, hw, hlen⟩ := exists_girth_eq_length.mpr hnotAcyc
  have h3 : w.length = 3 := hlen.symm.trans hg
  obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.mpr ⟨u, w, hw, h3⟩
  refine Nat.pos_of_ne_zero fun hzero ↦ ?_
  exact (primitiveHoleNum_eq_zero_iff_cliqueFree G).mp hzero s hs

/-! ### 4. Counterexample on $K_6$ and Sharp Repaired Edge-Count Bounds -/

/-- The complete graph $K_6$ has $20$ primitive holes. -/
theorem primitiveHoleNum_completeGraph_six :
    primitiveHoleNum (completeGraph (Fin 6)) = 20 := by
  rw [primitiveHoleNum_completeGraph]
  decide

/-- The complete graph $K_6$ has $15$ edges. -/
theorem card_edgeFinset_completeGraph_six :
    #((completeGraph (Fin 6)).edgeFinset) = 15 := by
  change #(⊤ : SimpleGraph (Fin 6)).edgeFinset = 15
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- $K_6$ is a finite simple connected graph satisfying $h(K_6) = 20 > 15 = |E(K_6)|$, refuting
the unrestricted inequality $h(G) \le |E(G)|$. -/
theorem completeGraph_six_connected_and_not_primitiveHoleNum_le_edges :
    (completeGraph (Fin 6)).Connected ∧
      ¬ (primitiveHoleNum (completeGraph (Fin 6)) ≤ #((completeGraph (Fin 6)).edgeFinset)) := by
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · by_cases huv : u = v
    · exact huv ▸ Reachable.refl u
    · exact Adj.reachable huv
  · rw [primitiveHoleNum_completeGraph_six, card_edgeFinset_completeGraph_six]
    decide

/-- Double-counting bound: if every adjacent pair of vertices in a finite simple graph `G` has at
most $3$ common neighbors, then $h(G) \le |E(G)|$. -/
theorem primitiveHoleNum_le_card_edgeFinset_of_commonNeighbors_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ u v, G.Adj u v → (G.commonNeighbors u v).ncard ≤ 3) :
    primitiveHoleNum G ≤ #G.edgeFinset := by
  let _ : DecidableEq V := Classical.decEq V
  rw [primitiveHoleNum_eq_card_cliqueFinset]
  suffices hmul : #(G.cliqueFinset 3) * 3 ≤ #G.edgeFinset * 3 from
    Nat.le_of_mul_le_mul_right hmul (by decide : 0 < 3)
  refine card_mul_le_card_mul (fun (c : Finset V) (e : Sym2 V) ↦ e ∈ c.sym2)
    (fun c hc ↦ ?_) (fun e he ↦ ?_)
  · obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hc)
    have h3 : #({s(a, b), s(a, d), s(b, d)} : Finset (Sym2 V)) = 3 := by
      refine card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> simp [hab.ne, had.ne, hbd.ne]
    rw [← h3]
    refine card_mono ?_
    simp [insert_subset_iff, mem_bipartiteAbove, hab, had, hbd]
  · induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := mem_edgeFinset.mp he
      have hsub : (G.cliqueFinset 3).bipartiteBelow (fun c e ↦ e ∈ c.sym2) s(u, v) ⊆
          (G.commonNeighbors u v).toFinset.image (fun w ↦ insert w ({u, v} : Finset V)) := by
        intro c hc
        rw [mem_bipartiteBelow] at hc
        rcases hc with ⟨hc3, hmem⟩
        rw [mem_cliqueFinset_iff] at hc3
        rw [mk_mem_sym2_iff] at hmem
        have hpair_sub : ({u, v} : Finset V) ⊆ c := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hmem.1
          · exact hmem.2
        have hsdiff_card : #(c \ {u, v}) = 1 := by
          rw [card_sdiff_of_subset hpair_sub, hc3.card_eq, card_pair huv.ne]
        obtain ⟨w, hw⟩ := card_eq_one.mp hsdiff_card
        have hw_mem : w ∈ c \ {u, v} := hw ▸ mem_singleton_self w
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hw_mem
        have hc_eq : insert w ({u, v} : Finset V) = c := by
          ext x
          have hmem_sdiff : x ∈ c \ {u, v} ↔ x = w := by rw [hw, mem_singleton]
          rw [mem_sdiff, mem_insert, mem_singleton] at hmem_sdiff
          simp only [mem_insert, mem_singleton]
          refine ⟨?_, fun hxc ↦ ?_⟩
          · rintro (rfl | rfl | rfl)
            · exact hw_mem.1
            · exact hmem.1
            · exact hmem.2
          · by_cases hxu : x = u
            · exact Or.inr (Or.inl hxu)
            · by_cases hxv : x = v
              · exact Or.inr (Or.inr hxv)
              · exact Or.inl (hmem_sdiff.mp ⟨hxc, not_or.mpr ⟨hxu, hxv⟩⟩)
        have huw : G.Adj u w := hc3.isClique hmem.1 hw_mem.1 (Ne.symm hw_mem.2.1)
        have hvw : G.Adj v w := hc3.isClique hmem.2 hw_mem.1 (Ne.symm hw_mem.2.2)
        refine mem_image.mpr ⟨w, ?_, hc_eq⟩
        rw [Set.mem_toFinset]
        exact ⟨huw, hvw⟩
      calc
        #((G.cliqueFinset 3).bipartiteBelow (fun c e ↦ e ∈ c.sym2) s(u, v))
            ≤ #((G.commonNeighbors u v).toFinset.image (fun w ↦ insert w {u, v})) :=
          card_le_card hsub
        _ ≤ #(G.commonNeighbors u v).toFinset := card_image_le
        _ = (G.commonNeighbors u v).ncard := by
          rw [Set.toFinset_card, Set.fintypeCard_eq_ncard]
        _ ≤ 3 := h u v huv

/-- `Nat.card` edge-set version of `primitiveHoleNum_le_card_edgeFinset_of_commonNeighbors_le_three`
for any finite simple graph `G`. -/
theorem primitiveHoleNum_le_card_edgeSet_of_commonNeighbors_le_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : ∀ u v, G.Adj u v → (G.commonNeighbors u v).ncard ≤ 3) :
    primitiveHoleNum G ≤ Nat.card G.edgeSet := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card, G.card_edgeSet]
  exact primitiveHoleNum_le_card_edgeFinset_of_commonNeighbors_le_three h

/-- Every finite simple graph of maximum degree $\Delta(G) \le 4$ satisfies $h(G) \le |E(G)|$. -/
theorem primitiveHoleNum_le_card_edgeFinset_of_maxDegree_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 4) :
    primitiveHoleNum G ≤ #G.edgeFinset := by
  refine primitiveHoleNum_le_card_edgeFinset_of_commonNeighbors_le_three fun u v huv ↦ ?_
  rw [← Set.fintypeCard_eq_ncard]
  have hlt : Fintype.card (G.commonNeighbors u v) < G.degree u := huv.card_commonNeighbors_lt_degree
  have hdeg : G.degree u ≤ 4 := (G.degree_le_maxDegree u).trans hΔ
  lia

/-- Every simple graph on at most $5$ vertices satisfies $h(G) \le |E(G)|$ (sharp since $K_6$
has $20 > 15$). -/
theorem primitiveHoleNum_le_card_edgeFinset_of_card_le_five {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V ≤ 5) :
    primitiveHoleNum G ≤ #G.edgeFinset := by
  refine primitiveHoleNum_le_card_edgeFinset_of_maxDegree_le_four ?_
  rcases isEmpty_or_nonempty V with hE | hN
  · simp
  · have hlt : G.maxDegree < Fintype.card V := G.maxDegree_lt_card_verts
    lia

/-- If the triangles of a finite simple graph `G` are pairwise edge-disjoint, then
$3 h(G) \le |E(G)|$. -/
theorem three_mul_primitiveHoleNum_le_card_edgeFinset_of_edgeDisjointTriangles {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.EdgeDisjointTriangles) :
    3 * primitiveHoleNum G ≤ #G.edgeFinset := by
  let _ : DecidableEq V := Classical.decEq V
  rw [primitiveHoleNum_eq_card_cliqueFinset]
  exact hG.card_edgeFinset_le

/-! ### 5. Line Graphs and Total Graphs -/

/-- Canonical map sending a $3$-clique `s` of `G` to the finset of edges of `G` whose endpoints
both lie in `s`. -/
private noncomputable def cliqueToLineGraphFinset {V : Type*} [Finite V] (G : SimpleGraph V)
    (s : Finset V) : Finset G.edgeSet := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ s.sym2

private theorem mem_cliqueToLineGraphFinset {V : Type*} [Finite V] {G : SimpleGraph V}
    {s : Finset V} {e : G.edgeSet} :
    e ∈ cliqueToLineGraphFinset G s ↔ (e : Sym2 V) ∈ s.sym2 := by
  classical
  simp [cliqueToLineGraphFinset]

private theorem cliqueToLineGraphFinset_is3Clique {V : Type*} [Finite V] {G : SimpleGraph V}
    {s : Finset V} (hs : G.IsNClique 3 s) :
    G.lineGraph.IsNClique 3 (cliqueToLineGraphFinset G s) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hs
  let e_ab : G.edgeSet := ⟨s(a, b), hab⟩
  let e_ac : G.edgeSet := ⟨s(a, c), hac⟩
  let e_bc : G.edgeSet := ⟨s(b, c), hbc⟩
  have heq : cliqueToLineGraphFinset G {a, b, c} = {e_ab, e_ac, e_bc} := by
    ext e
    rw [mem_cliqueToLineGraphFinset, mem_insert, mem_insert, mem_singleton]
    rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := G.ne_of_adj he
      rw [mk_mem_sym2_iff]
      simp only [mem_insert, mem_singleton, Subtype.ext_iff, e_ab, e_ac, e_bc, Sym2.eq_iff]
      grind
  rw [heq, is3Clique_triple_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [lineGraph_adj_iff_exists]
    refine ⟨?_, a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    intro h
    have h' : s(a, b) = s(a, c) := Subtype.mk.inj h
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hbc.ne h2
    · exact hac.ne h1
  · rw [lineGraph_adj_iff_exists]
    refine ⟨?_, b, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    intro h
    have h' : s(a, b) = s(b, c) := Subtype.mk.inj h
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab.ne h1
    · exact hac.ne h1
  · rw [lineGraph_adj_iff_exists]
    refine ⟨?_, c, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
    intro h
    have h' : s(a, c) = s(b, c) := Subtype.mk.inj h
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab.ne h1
    · exact hac.ne h1

/-- For every finite simple graph `G`, $h(G) \le h(L(G))$. -/
theorem primitiveHoleNum_le_lineGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    primitiveHoleNum G ≤ primitiveHoleNum G.lineGraph := by
  have : Finite G.edgeSet := by
    classical
    cases nonempty_fintype V
    infer_instance
  have : Finite (G.lineGraph.cliqueSet 3) := finite_cliqueSet G.lineGraph 3
  let φ : G.cliqueSet 3 → G.lineGraph.cliqueSet 3 := fun s ↦
    ⟨cliqueToLineGraphFinset G s.1, cliqueToLineGraphFinset_is3Clique s.2⟩
  have hmem_iff : ∀ (s : G.cliqueSet 3) (v : V),
      v ∈ s.1 ↔ ∃ e ∈ (φ s).1, v ∈ (e : Sym2 V) := by
    intro s v
    refine ⟨fun hv ↦ ?_, fun ⟨e, he, hve⟩ ↦ ?_⟩
    · have h1 : 1 < #s.1 := by rw [s.2.card_eq]; decide
      obtain ⟨w, hw, hwv⟩ := exists_mem_ne h1 v
      have hvw : G.Adj v w := s.2.isClique hv hw hwv.symm
      refine ⟨⟨s(v, w), hvw⟩, ?_, Sym2.mem_mk_left _ _⟩
      exact mem_cliqueToLineGraphFinset.mpr (mk_mem_sym2_iff.mpr ⟨hv, hw⟩)
    · exact mem_sym2_iff.mp (mem_cliqueToLineGraphFinset.mp he) v hve
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ h
    apply Subtype.ext
    ext v
    rw [hmem_iff s₁ v, hmem_iff s₂ v, h]
  exact Nat.card_le_card_of_injective φ hφ_inj

/-- For every finite simple graph `G`, $h(G) \le h(L(G)) \le h(T(G))$. -/
theorem primitiveHoleNum_le_lineGraph_le_totalGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    primitiveHoleNum G ≤ primitiveHoleNum G.lineGraph ∧
      primitiveHoleNum G.lineGraph ≤ primitiveHoleNum G.totalGraph := by
  have : Finite G.edgeSet := by
    classical
    cases nonempty_fintype V
    infer_instance
  exact ⟨primitiveHoleNum_le_lineGraph G, primitiveHoleNum_le_of_embedding G.totalGraphInrEmb⟩

/-- Canonical $3$-clique `{Sum.inl u, Sum.inl v, Sum.inr e}` in `G.totalGraph` associated to an
edge `e = s(u, v)` of `G`. -/
private noncomputable def edgeTotalTriangle {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    Finset (V ⊕ G.edgeSet) :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq (V ⊕ G.edgeSet) := Classical.decEq _
  insert (Sum.inr e) ((e : Sym2 V).toFinset.map ⟨Sum.inl, Sum.inl_injective⟩)

private theorem mem_edgeTotalTriangle_inl {V : Type*} {G : SimpleGraph V} {v : V}
    {e : G.edgeSet} :
    Sum.inl v ∈ edgeTotalTriangle e ↔ v ∈ (e : Sym2 V) := by
  simp [edgeTotalTriangle]

private theorem mem_edgeTotalTriangle_inr {V : Type*} {G : SimpleGraph V}
    {e' e : G.edgeSet} :
    Sum.inr e' ∈ edgeTotalTriangle e ↔ e' = e := by
  simp [edgeTotalTriangle]

private theorem edgeTotalTriangle_is3Clique {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    G.totalGraph.IsNClique 3 (edgeTotalTriangle e) := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have heq : edgeTotalTriangle (G := G) ⟨s(u, v), he⟩ =
        {Sum.inl u, Sum.inl v, Sum.inr ⟨s(u, v), he⟩} := by
      ext (x | e')
      · simp [mem_edgeTotalTriangle_inl]
      · simp [mem_edgeTotalTriangle_inr]
    rw [heq, is3Clique_triple_iff]
    exact ⟨he, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩

private noncomputable def edgeTotalCliqueMap {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) : G.totalGraph.cliqueSet 3 :=
  ⟨edgeTotalTriangle e, edgeTotalTriangle_is3Clique e⟩

private theorem edgeTotalCliqueMap_injective {V : Type*} (G : SimpleGraph V) :
    Function.Injective (edgeTotalCliqueMap G) := by
  intro e₁ e₂ h
  have hmem : Sum.inr e₁ ∈ edgeTotalTriangle e₁ := mem_edgeTotalTriangle_inr.mpr rfl
  rw [Subtype.mk.inj h] at hmem
  exact mem_edgeTotalTriangle_inr.mp hmem

/-- Every edge of a finite simple graph `G` yields a distinct primitive hole in `G.totalGraph`, so
$|E(G)| \le h(T(G))$. -/
theorem card_edgeSet_le_primitiveHoleNum_totalGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card G.edgeSet ≤ primitiveHoleNum G.totalGraph := by
  have : Finite G.edgeSet := by
    classical
    cases nonempty_fintype V
    infer_instance
  have : Finite (G.totalGraph.cliqueSet 3) := finite_cliqueSet G.totalGraph 3
  exact Nat.card_le_card_of_injective (edgeTotalCliqueMap G) (edgeTotalCliqueMap_injective G)

/-- `Finset` edge-count form of `card_edgeSet_le_primitiveHoleNum_totalGraph`:
`#G.edgeFinset ≤ primitiveHoleNum G.totalGraph`. -/
theorem card_edgeFinset_le_primitiveHoleNum_totalGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset ≤ primitiveHoleNum G.totalGraph := by
  rw [← G.card_edgeSet, ← Nat.card_eq_fintype_card]
  exact card_edgeSet_le_primitiveHoleNum_totalGraph G

/-- When `G` has no internal vertices, no two edge vertices are adjacent in `G.totalGraph`. -/
private theorem not_totalGraph_adj_inr_inr_of_no_internal {V : Type*} [Finite V]
    {G : SimpleGraph V} (hno : ¬ ∃ v : V, IsInternalVertex G v) (e₁ e₂ : G.edgeSet) :
    ¬ G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂) := by
  rintro ⟨hne, v, hv₁, hv₂⟩
  let u := Sym2.Mem.other hv₁
  let w := Sym2.Mem.other hv₂
  have h1 : (e₁ : Sym2 V) = s(v, u) := (Sym2.other_spec hv₁).symm
  have h2 : (e₂ : Sym2 V) = s(v, w) := (Sym2.other_spec hv₂).symm
  have hvu : G.Adj v u := by
    have := e₁.2
    rwa [h1, mem_edgeSet] at this
  have hvw : G.Adj v w := by
    have := e₂.2
    rwa [h2, mem_edgeSet] at this
  have huw : u = w := by
    by_contra hne_uw
    exact hno ⟨v, isInternalVertex_iff_exists_ne_adj.mpr ⟨u, w, hne_uw, hvu, hvw⟩⟩
  apply hne
  apply Subtype.ext
  rw [h1, h2, huw]

/-- Helper: two vertices and one edge that are pairwise adjacent in `G.totalGraph` form
`edgeTotalTriangle e`. -/
private theorem triple_inl_inl_inr_eq_edgeTotalTriangle {V : Type*} {G : SimpleGraph V}
    [DecidableEq (V ⊕ G.edgeSet)] {a b : V} {e : G.edgeSet} (hab : G.Adj a b)
    (ha : a ∈ (e : Sym2 V)) (hb : b ∈ (e : Sym2 V)) :
    ({Sum.inl a, Sum.inl b, Sum.inr e} : Finset (V ⊕ G.edgeSet)) = edgeTotalTriangle e := by
  have he : (e : Sym2 V) = s(a, b) := (Sym2.mem_and_mem_iff hab.ne).mp ⟨ha, hb⟩
  ext (x | e')
  · simp [mem_edgeTotalTriangle_inl, he]
  · simp [mem_edgeTotalTriangle_inr, eq_comm]

/-- If `G` has an internal vertex, then `Nat.card G.edgeSet < primitiveHoleNum G.totalGraph`. -/
private theorem card_edgeSet_lt_of_exists_isInternalVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : ∃ v : V, IsInternalVertex G v) :
    Nat.card G.edgeSet < primitiveHoleNum G.totalGraph := by
  classical
  cases nonempty_fintype V
  rcases h with ⟨v, hv⟩
  obtain ⟨u, w, huw, hvu, hvw⟩ := isInternalVertex_iff_exists_ne_adj.mp hv
  let e₁ : G.edgeSet := ⟨s(v, u), hvu⟩
  let e₂ : G.edgeSet := ⟨s(v, w), hvw⟩
  have he₁₂ : e₁ ≠ e₂ := by
    intro heq
    have hsym : s(v, u) = s(v, w) := Subtype.mk.inj heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact huw h2
    · exact hvw.ne h1
  let t : Finset (V ⊕ G.edgeSet) := {Sum.inl v, Sum.inr e₁, Sum.inr e₂}
  have ht : t ∈ G.totalGraph.cliqueSet 3 := by
    rw [mem_cliqueSet_iff, is3Clique_triple_iff]
    exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _,
      ⟨he₁₂, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩⟩
  have hnot_range : (⟨t, ht⟩ : G.totalGraph.cliqueSet 3) ∉ Set.range (edgeTotalCliqueMap G) := by
    rintro ⟨e, he⟩
    have hval : edgeTotalTriangle e = t := Subtype.mk.inj he
    have h₁ : e₁ = e := mem_edgeTotalTriangle_inr.mp (by rw [hval]; simp [t])
    have h₂ : e₂ = e := mem_edgeTotalTriangle_inr.mp (by rw [hval]; simp [t])
    exact he₁₂ (h₁.trans h₂.symm)
  have : Finite (G.totalGraph.cliqueSet 3) := finite_cliqueSet G.totalGraph 3
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : Fintype (G.totalGraph.cliqueSet 3) := Fintype.ofFinite _
  rw [primitiveHoleNum_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have himg_card : #(Finset.univ.image (edgeTotalCliqueMap G)) = Fintype.card G.edgeSet :=
    (card_image_of_injective _ (edgeTotalCliqueMap_injective G)).trans card_univ
  rw [← himg_card, ← card_univ]
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hall ↦ hnot_range ?_⟩)
  have hmem : (⟨t, ht⟩ : G.totalGraph.cliqueSet 3) ∈ Finset.univ.image (edgeTotalCliqueMap G) := by
    rw [hall]
    exact mem_univ _
  rcases mem_image.mp hmem with ⟨e, _, he⟩
  exact ⟨e, he⟩

/-- If `G` has no internal vertices, then `primitiveHoleNum G.totalGraph = Nat.card G.edgeSet`. -/
private theorem primitiveHoleNum_totalGraph_eq_of_no_internal {V : Type*} [Finite V]
    {G : SimpleGraph V} (hno : ¬ ∃ v : V, IsInternalVertex G v) :
    primitiveHoleNum G.totalGraph = Nat.card G.edgeSet := by
  classical
  have hsurj : Function.Surjective (edgeTotalCliqueMap G) := by
    rintro ⟨t, ht⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
    rcases x with a | e₁ <;> rcases y with b | e₂ <;> rcases z with c | e₃
    · exfalso
      have hab : G.Adj a b := hxy
      have hac : G.Adj a c := hxz
      have hbc_adj : G.Adj b c := hyz
      exact hno ⟨a, isInternalVertex_iff_exists_ne_adj.mpr ⟨b, c, hbc_adj.ne, hab, hac⟩⟩
    · exact ⟨e₃, Subtype.ext (triple_inl_inl_inr_eq_edgeTotalTriangle (G := G) hxy hxz hyz).symm⟩
    · refine ⟨e₂, Subtype.ext ?_⟩
      change edgeTotalTriangle e₂ = {Sum.inl a, Sum.inr e₂, Sum.inl c}
      have hcomm : ({Sum.inl a, Sum.inr e₂, Sum.inl c} : Finset (V ⊕ G.edgeSet)) =
          {Sum.inl a, Sum.inl c, Sum.inr e₂} := by
        ext w; simp only [mem_insert, mem_singleton]; tauto
      rw [hcomm]
      exact (triple_inl_inl_inr_eq_edgeTotalTriangle (G := G) hxz hxy hyz).symm
    · exact (not_totalGraph_adj_inr_inr_of_no_internal hno e₂ e₃ hyz).elim
    · refine ⟨e₁, Subtype.ext ?_⟩
      change edgeTotalTriangle e₁ = {Sum.inr e₁, Sum.inl b, Sum.inl c}
      have hcomm : ({Sum.inr e₁, Sum.inl b, Sum.inl c} : Finset (V ⊕ G.edgeSet)) =
          {Sum.inl b, Sum.inl c, Sum.inr e₁} := by
        ext w; simp only [mem_insert, mem_singleton]; tauto
      rw [hcomm]
      exact (triple_inl_inl_inr_eq_edgeTotalTriangle (G := G) hyz hxy hxz).symm
    · exact (not_totalGraph_adj_inr_inr_of_no_internal hno e₁ e₃ hxz).elim
    · exact (not_totalGraph_adj_inr_inr_of_no_internal hno e₁ e₂ hxy).elim
    · exact (not_totalGraph_adj_inr_inr_of_no_internal hno e₁ e₂ hxy).elim
  exact (Nat.card_congr (Equiv.ofBijective (edgeTotalCliqueMap G)
    ⟨edgeTotalCliqueMap_injective G, hsurj⟩)).symm

/-- For any finite simple graph `G`, $h(T(G)) = |E(G)|$ if and only if `G` has no internal
vertices. -/
theorem primitiveHoleNum_totalGraph_eq_card_edgeSet_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    primitiveHoleNum G.totalGraph = Nat.card G.edgeSet ↔ ¬ ∃ v : V, IsInternalVertex G v := by
  refine ⟨fun heq h ↦ ?_, primitiveHoleNum_totalGraph_eq_of_no_internal⟩
  exact (card_edgeSet_lt_of_exists_isInternalVertex h).ne' heq

/-- `Finset` edge-count form of `primitiveHoleNum_totalGraph_eq_card_edgeSet_iff`. -/
theorem primitiveHoleNum_totalGraph_eq_card_edgeFinset_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    primitiveHoleNum G.totalGraph = #G.edgeFinset ↔ ¬ ∃ v : V, IsInternalVertex G v := by
  rw [← G.card_edgeSet, ← Nat.card_eq_fintype_card]
  exact primitiveHoleNum_totalGraph_eq_card_edgeSet_iff G

/-- For any finite simple graph `G`, $|E(G)| < h(T(G))$ if and only if `G` has at least one
internal vertex. -/
theorem card_edgeSet_lt_primitiveHoleNum_totalGraph_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Nat.card G.edgeSet < primitiveHoleNum G.totalGraph ↔ ∃ v : V, IsInternalVertex G v := by
  refine ⟨fun hlt ↦ ?_, card_edgeSet_lt_of_exists_isInternalVertex⟩
  by_contra hno
  exact hlt.ne' (primitiveHoleNum_totalGraph_eq_of_no_internal hno)

/-- `Finset` edge-count form of `card_edgeSet_lt_primitiveHoleNum_totalGraph_iff`. -/
theorem card_edgeFinset_lt_primitiveHoleNum_totalGraph_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset < primitiveHoleNum G.totalGraph ↔ ∃ v : V, IsInternalVertex G v := by
  rw [← G.card_edgeSet, ← Nat.card_eq_fintype_card]
  exact card_edgeSet_lt_primitiveHoleNum_totalGraph_iff G

/-- Any path between distinct vertices in `G` either has length $1$ (giving an edge between its
endpoints) or contains an internal vertex of `G`. -/
private theorem adj_or_exists_isInternalVertex_of_isPath {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v) {p : G.Walk u v} (hp : p.IsPath) :
    G.Adj u v ∨ ∃ x : V, IsInternalVertex G x := by
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj₁ q =>
    cases q with
    | nil => exact Or.inl hadj₁
    | @cons _ z _ hadj₂ r =>
      right
      have hnodup := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
      have huz : u ≠ z := fun heq ↦ hnodup.1.2 (heq ▸ r.start_mem_support)
      exact ⟨w, isInternalVertex_iff_exists_ne_adj.mpr ⟨u, z, huz, hadj₁.symm, hadj₂⟩⟩

/-- Every connected finite simple graph on at least $3$ vertices has an internal vertex. -/
private theorem exists_isInternalVertex_of_connected_of_three_le_card {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) :
    ∃ v : V, IsInternalVertex G v := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card, ← card_univ] at hcard
  obtain ⟨s, _, hs3⟩ := exists_subset_card_eq hcard
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := card_eq_three.mp hs3
  obtain ⟨p, hp⟩ := (hconn.preconnected a b).exists_isPath
  rcases adj_or_exists_isInternalVertex_of_isPath hab hp with hadj_ab | hint
  · obtain ⟨q, hq⟩ := (hconn.preconnected a c).exists_isPath
    rcases adj_or_exists_isInternalVertex_of_isPath hac hq with hadj_ac | hint
    · exact ⟨a, isInternalVertex_iff_exists_ne_adj.mpr ⟨b, c, hbc, hadj_ab, hadj_ac⟩⟩
    · exact hint
  · exact hint

/-- For every connected finite simple graph `G` on $3$ or more vertices, $|E(G)| < h(T(G))$. -/
theorem card_edgeSet_lt_primitiveHoleNum_totalGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) :
    Nat.card G.edgeSet < primitiveHoleNum G.totalGraph :=
  (card_edgeSet_lt_primitiveHoleNum_totalGraph_iff G).mpr
    (exists_isInternalVertex_of_connected_of_three_le_card hconn hcard)

/-- `Finset` edge-count form of `card_edgeSet_lt_primitiveHoleNum_totalGraph`: for every connected
simple graph `G` on a `Fintype` `V` with $3 \le |V|$,
`#G.edgeFinset < primitiveHoleNum G.totalGraph`. -/
theorem card_edgeFinset_lt_primitiveHoleNum_totalGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    #G.edgeFinset < primitiveHoleNum G.totalGraph := by
  rw [← G.card_edgeSet, ← Nat.card_eq_fintype_card]
  exact card_edgeSet_lt_primitiveHoleNum_totalGraph hconn (by rwa [Nat.card_eq_fintype_card])

end Papers.arxiv_1503_04526
