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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.NatCard
public import Papers.arxiv_1503_04526.PrimitiveHole

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Primitive Degree of Vertices in Simple Graphs

This module formalizes the general-graph results of Section 4 of Johan Kok and N. K. Sudev,
*A study on the Primitive Holes of Certain Graphs* (`arXiv:1503.04526v1`), in Lean with standard
axioms. (The Jaco-graph-specific theorems in Section 4 are formalized in
`Papers/arxiv_1503_04526/JacoGraph.lean`.)

The *primitive degree* $d^p_G(v)$ of a vertex `v` in a simple graph `G` is the number of primitive
holes ($3$-cliques) of `G` containing `v`. We establish the basic invariance, monotonicity,
neighborhood-clique, and vanishing properties of `primitiveDegree`; evaluate it on $K_3$, paths
$P_n$, cycles $C_n$ ($n = 3$ and $n \ge 4$), and complete graphs $K_n$; formalize the exact
formula for the primitive degree of any vertex in the line graph $L(G)$ via a three-way partition
into triangles containing the edge and star $2$-subsets at each endpoint; establish the recurrence
for complete graphs and the summation identity expressing $h(K_n)$ as a sum of primitive degrees
over $K_3, \dots, K_n$; and prove the handshaking-type double-counting identity
$3 h(G) = \sum_{v \in V(G)} d^p_G(v)$, equivalently $h(G) = \frac{1}{3} \sum_{v \in V(G)} d^p_G(v)$.

## Main declarations

- **Core definition, invariance, and bounds**: `primitiveDegree`, `primitiveDegree_def`,
  `primitiveDegree_eq_card_isPrimitiveHole`, `primitiveDegree_eq_card_filter`,
  `primitiveDegree_eq_card_neighborCliqueFinset`, `primitiveDegree_bot`, `primitiveDegree_congr`,
  `primitiveDegree_le_of_embedding`, `primitiveDegree_mono`, `primitiveDegree_subgraph_le`,
  `primitiveDegree_le_primitiveHoleNum`, `primitiveDegree_le_choose_two_degree`,
  `primitiveDegree_eq_zero_of_cliqueFree`, `primitiveDegree_eq_zero_of_degree_lt_two`,
  `primitiveDegree_eq_zero_of_isAcyclic`, `primitiveDegree_eq_zero_of_four_le_girth`.
- **Standard graph evaluations and $C_3$ boundary case**: `primitiveDegree_top`,
  `primitiveDegree_completeGraph_eq_choose`, `primitiveDegree_completeGraph_three`,
  `primitiveDegree_pathGraph`, `primitiveHoleNum_pathGraph`, `primitiveDegree_cycleGraph_three`,
  `cycleGraph_three_connected_and_primitiveDegree_eq_one`,
  `primitiveDegree_cycleGraph_of_four_le`, `primitiveHoleNum_cycleGraph_of_four_le`.
- **Complete graphs and recurrences**: `sub_one_choose_two_eq_sum_Icc`,
  `primitiveDegree_completeGraph`, `primitiveDegree_completeGraph_eq_sum_Icc`,
  `primitiveDegree_completeGraph_recurrence`, `primitiveDegree_completeGraph_succ`,
  `primitiveHoleNum_completeGraph_eq_sum_primitiveDegree`.
- **Line graphs**: `edgeTriangleCount`, `edgeTriangleCount_def`, `edgeTriangleCount_eq_card_filter`,
  `edgeTriangleCount_bot`, `edgeTriangleCount_eq_zero_of_cliqueFree`,
  `edgeTriangleCount_mk_eq_ncard_commonNeighbors`, `edgeTriangleCount_completeGraph`,
  `primitiveDegree_lineGraph_ncard`, `primitiveDegree_lineGraph`,
  `primitiveDegree_lineGraph_of_cliqueFree`, `primitiveDegree_lineGraph_completeGraph`.
- **Global primitive hole sum**: `three_mul_primitiveHoleNum_eq_sum_primitiveDegree`,
  `primitiveHoleNum_eq_one_third_sum_primitiveDegree`,
  `primitiveHoleNum_eq_zero_iff_forall_primitiveDegree_eq_zero`.

## Source correspondence

- Definition 4.1 (`main.tex`, lines 246–248): `primitiveDegree`, `primitiveDegree_def`,
  `primitiveDegree_eq_card_isPrimitiveHole`, `primitiveDegree_eq_card_filter`.
- Standard graph remarks (`main.tex`, line 250): `primitiveDegree_completeGraph_three`,
  `primitiveDegree_pathGraph`, `cycleGraph_three_connected_and_primitiveDegree_eq_one`,
  `primitiveDegree_cycleGraph_of_four_le`.
- Theorem 4.2 (`main.tex`, lines 252–276): `primitiveDegree_top`,
  `primitiveDegree_completeGraph_eq_choose`, `sub_one_choose_two_eq_sum_Icc`,
  `primitiveDegree_completeGraph`, `primitiveDegree_completeGraph_eq_sum_Icc`.
- Theorem 4.3 (`main.tex`, lines 280–285): `edgeTriangleCount`,
  `edgeTriangleCount_mk_eq_ncard_commonNeighbors`, `primitiveDegree_lineGraph_ncard`,
  `primitiveDegree_lineGraph`.
- Proposition 4.4 (`main.tex`, lines 289–295): `primitiveDegree_completeGraph_recurrence`,
  `primitiveDegree_completeGraph_succ`.
- Proposition 4.6 (`main.tex`, lines 312–317):
  `primitiveHoleNum_completeGraph_eq_sum_primitiveDegree`.
- Theorem 4.7 (`main.tex`, lines 321–326): `three_mul_primitiveHoleNum_eq_sum_primitiveDegree`,
  `primitiveHoleNum_eq_one_third_sum_primitiveDegree`.

## Formalization notes

- **Section 4 cycle remark (`arXiv:1503.04526v1`, `main.tex`, line 250)**: The sentence states that
  "the primitive degree of any vertex of a path $P_n$ and primitive degree of any vertex of a cycle
  $C_n;~n\ge 3$ is $0$." For $n = 3$, the cycle $C_3$ (`cycleGraph 3`) is a finite simple connected
  graph isomorphic to $K_3$, so every vertex has primitive degree $1 \ne 0$
  (`cycleGraph_three_connected_and_primitiveDegree_eq_one`), consistent with the immediately
  preceding clause on line 250 ("the primitive degree of each vertex of the complete graph $K_3$ is
  $1$") and with line 124 ("If $n = 3$, then both $G$ and $L(G)$ themselves are primitive holes
  and for $n \ge 4$, $G$ and $L(G)$ do not contain primitive holes"). The vanishing statement holds
  for all $n \ge 4$ (`primitiveDegree_cycleGraph_of_four_le`).
-/

@[expose] public section

namespace Papers.arxiv_1503_04526

open SimpleGraph Finset

/-! ### 1. Definition of Primitive Degree and General Properties -/

/-- The *primitive degree* $d^p_G(v)$ of a vertex `v` in a simple graph `G`, defined as the number
of primitive holes ($3$-cliques) of `G` to which `v` belongs. -/
noncomputable def primitiveDegree {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {s : Finset V | s ∈ G.cliqueSet 3 ∧ v ∈ s}

/-- Definitional expansion of `primitiveDegree`. -/
theorem primitiveDegree_def {V : Type*} (G : SimpleGraph V) (v : V) :
    primitiveDegree G v = Nat.card {s : Finset V | s ∈ G.cliqueSet 3 ∧ v ∈ s} := rfl

/-- Characterization of `primitiveDegree` in terms of `IsPrimitiveHole`. -/
theorem primitiveDegree_eq_card_isPrimitiveHole {V : Type*} (G : SimpleGraph V) (v : V) :
    primitiveDegree G v = Nat.card {s : Finset V | IsPrimitiveHole G s ∧ v ∈ s} := by
  simp only [primitiveDegree_def, isPrimitiveHole_iff, mem_cliqueSet_iff]

/-- On a finite decidable graph, `primitiveDegree G v` equals the number of $3$-cliques in
`G.cliqueFinset 3` containing `v`. -/
@[simp]
theorem primitiveDegree_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    primitiveDegree G v = #((G.cliqueFinset 3).filter (v ∈ ·)) := by
  let f := (G.cliqueFinset 3).filter (v ∈ ·)
  have hmem : ∀ s : Finset V, s ∈ f ↔ s ∈ {s : Finset V | s ∈ G.cliqueSet 3 ∧ v ∈ s} := by
    intro s
    simp [f, mem_cliqueFinset_iff]
  let _ : Fintype {s : Finset V | s ∈ G.cliqueSet 3 ∧ v ∈ s} := Fintype.ofFinset f hmem
  rw [primitiveDegree_def, Nat.card_eq_fintype_card]
  exact Fintype.card_ofFinset f hmem

/-- Finiteness of the set of $3$-cliques containing `v` on any finite vertex type. -/
private theorem finite_vertexCliqueSet {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    Finite {s : Finset V | s ∈ G.cliqueSet 3 ∧ v ∈ s} := by
  classical
  cases nonempty_fintype V
  let f := (G.cliqueFinset 3).filter (v ∈ ·)
  let _ : Fintype {s : Finset V | s ∈ G.cliqueSet 3 ∧ v ∈ s} :=
    Fintype.ofFinset f fun s ↦ by simp [f, mem_cliqueFinset_iff]
  exact Finite.of_fintype _

/-- In the edgeless graph on any vertex type, every vertex has primitive degree $0$. -/
@[simp high]
theorem primitiveDegree_bot {V : Type*} (v : V) :
    primitiveDegree (⊥ : SimpleGraph V) v = 0 := by
  rw [primitiveDegree_def, cliqueSet_bot (by decide : 1 < 3)]
  simp

/-- Map a $3$-clique containing `v` along an injective graph homomorphism `Copy H G`. -/
private theorem is3Clique_map_copy_mem {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : Copy H G) {s : Finset V} (hs : H.IsNClique 3 s) {v : V} (hv : v ∈ s) :
    s.map f.toEmbedding ∈ G.cliqueSet 3 ∧ f v ∈ s.map f.toEmbedding := by
  refine ⟨⟨?_, (card_map _).trans hs.card_eq⟩, mem_map.mpr ⟨v, hv, rfl⟩⟩
  intro x hx y hy hxy
  rw [mem_coe, mem_map] at hx hy
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  exact f.toHom.map_adj (hs.isClique ha hb fun h ↦ hxy (congrArg f.toEmbedding h))

/-- Bijection between $3$-cliques containing `v` and $3$-cliques containing `e v` under a graph
isomorphism `e : G ≃g G'`. -/
private def isoVertexCliqueEquiv {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (v : V) :
    {s : Finset V | s ∈ G.cliqueSet 3 ∧ v ∈ s} ≃
      {t : Finset W | t ∈ G'.cliqueSet 3 ∧ e v ∈ t} where
  toFun s := ⟨s.1.map e.toCopy.toEmbedding, is3Clique_map_copy_mem e.toCopy s.2.1 s.2.2⟩
  invFun t :=
    ⟨t.1.map e.symm.toCopy.toEmbedding, by
      have h := is3Clique_map_copy_mem e.symm.toCopy t.2.1 t.2.2
      simpa using h⟩
  left_inv s := Subtype.ext <| by
    ext x
    simp [Copy.toEmbedding]
  right_inv t := Subtype.ext <| by
    ext y
    simp [Copy.toEmbedding]

/-- Graph isomorphisms preserve the primitive degree of corresponding vertices. -/
theorem primitiveDegree_congr {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (v : V) :
    primitiveDegree G v = primitiveDegree G' (e v) :=
  Nat.card_congr (isoVertexCliqueEquiv e v)

/-- Any injective graph homomorphism `Copy H G` into a finite graph `G` preserves or increases the
primitive degree of each vertex. -/
private theorem primitiveDegree_le_of_copy {V W : Type*} [Finite W]
    {H : SimpleGraph V} {G : SimpleGraph W} (f : Copy H G) (v : V) :
    primitiveDegree H v ≤ primitiveDegree G (f v) := by
  have : Finite {t : Finset W | t ∈ G.cliqueSet 3 ∧ f v ∈ t} := finite_vertexCliqueSet G (f v)
  let φ : {s : Finset V | s ∈ H.cliqueSet 3 ∧ v ∈ s} →
      {t : Finset W | t ∈ G.cliqueSet 3 ∧ f v ∈ t} :=
    fun s ↦ ⟨s.1.map f.toEmbedding, is3Clique_map_copy_mem f s.2.1 s.2.2⟩
  have hφ : Function.Injective φ := fun s₁ s₂ h ↦
    Subtype.ext <| Finset.map_injective f.toEmbedding (Subtype.mk.inj h)
  exact Nat.card_le_card_of_injective φ hφ

/-- Induced graph embeddings into a finite graph preserve or increase primitive degree. -/
theorem primitiveDegree_le_of_embedding {V W : Type*} [Finite W]
    {H : SimpleGraph V} {G : SimpleGraph W} (f : H ↪g G) (v : V) :
    primitiveDegree H v ≤ primitiveDegree G (f v) :=
  primitiveDegree_le_of_copy f.toCopy v

/-- Monotonicity of `primitiveDegree` with respect to spanning subgraphs `H ≤ G` on a finite vertex
type. -/
theorem primitiveDegree_mono {V : Type*} [Finite V] {H G : SimpleGraph V} (h : H ≤ G) (v : V) :
    primitiveDegree H v ≤ primitiveDegree G v :=
  primitiveDegree_le_of_copy (Copy.ofLE H G h) v

/-- Every subgraph `H` of a finite simple graph `G` satisfies
`primitiveDegree H.coe v ≤ primitiveDegree G v.1` at every vertex `v` of `H`. -/
theorem primitiveDegree_subgraph_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : G.Subgraph) (v : H.verts) :
    primitiveDegree H.coe v ≤ primitiveDegree G v.1 :=
  primitiveDegree_le_of_copy (H.hom.toCopy H.hom_injective) v

/-- At every vertex `v` of a finite simple graph `G`, `primitiveDegree G v ≤ primitiveHoleNum G`. -/
theorem primitiveDegree_le_primitiveHoleNum {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    primitiveDegree G v ≤ primitiveHoleNum G := by
  classical
  cases nonempty_fintype V
  rw [primitiveDegree_eq_card_filter, primitiveHoleNum_eq_card_cliqueFinset]
  exact card_filter_le _ _

/-- In any triangle-free graph, every vertex has primitive degree $0$. -/
theorem primitiveDegree_eq_zero_of_cliqueFree {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) (v : V) :
    primitiveDegree G v = 0 := by
  rw [primitiveDegree_def, hG.cliqueSet]
  simp

/-- In any acyclic graph, every vertex has primitive degree $0$. -/
theorem primitiveDegree_eq_zero_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (v : V) :
    primitiveDegree G v = 0 := by
  refine primitiveDegree_eq_zero_of_cliqueFree (fun s hs ↦ ?_) v
  obtain ⟨u, w, hw, _⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
  exact hG w hw

/-- In any simple graph of girth at least $4$, every vertex has primitive degree $0$. -/
theorem primitiveDegree_eq_zero_of_four_le_girth {V : Type*} {G : SimpleGraph V}
    (hg : 4 ≤ G.girth) (v : V) :
    primitiveDegree G v = 0 := by
  refine primitiveDegree_eq_zero_of_cliqueFree (fun s hs ↦ ?_) v
  obtain ⟨u, w, hw, hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
  have hle : G.girth ≤ 3 := hlen ▸ hw.girth_le_length
  lia

/-- On a finite decidable graph, `primitiveDegree G v` equals the number of $2$-element subsets of
`G.neighborFinset v` that form $2$-cliques in `G` (equivalently, edges in the open neighborhood of
`v`). -/
theorem primitiveDegree_eq_card_neighborCliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    primitiveDegree G v =
      #(((G.neighborFinset v).powersetCard 2).filter fun t : Finset V ↦ G.IsNClique 2 t) := by
  rw [primitiveDegree_eq_card_filter]
  symm
  refine card_bij (fun t _ ↦ insert v t) ?_ ?_ ?_
  · intro t ht
    rw [mem_filter, mem_powersetCard] at ht
    rcases ht with ⟨⟨ht_sub, ht_card⟩, ht_clique⟩
    have hv_not_mem : v ∉ t :=
      fun hv ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (ht_sub hv))
    rw [mem_filter, mem_cliqueFinset_iff]
    refine ⟨⟨?_, ?_⟩, mem_insert_self v t⟩
    · intro x hx y hy hxy
      rw [mem_coe, mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact (G.mem_neighborFinset x y).mp (ht_sub hy)
      · exact ((G.mem_neighborFinset y x).mp (ht_sub hx)).symm
      · exact ht_clique.isClique hx hy hxy
    · rw [card_insert_of_notMem hv_not_mem, ht_card]
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [mem_filter, mem_powersetCard] at ht₁ ht₂
    have hv₁ : v ∉ t₁ :=
      fun hv ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (ht₁.1.1 hv))
    have hv₂ : v ∉ t₂ :=
      fun hv ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (ht₂.1.1 hv))
    have herase := congrArg (fun s : Finset V ↦ s.erase v) heq
    simpa [erase_insert hv₁, erase_insert hv₂] using herase
  · intro s hs
    rw [mem_filter, mem_cliqueFinset_iff] at hs
    rcases hs with ⟨hs3, hvs⟩
    refine ⟨s.erase v, ?_, insert_erase hvs⟩
    rw [mem_filter, mem_powersetCard]
    have hcard_erase : #(s.erase v) = 2 := by rw [card_erase_of_mem hvs, hs3.card_eq]
    refine ⟨⟨?_, hcard_erase⟩, ⟨hs3.isClique.subset (coe_subset.mpr (erase_subset v s)),
      hcard_erase⟩⟩
    intro x hx
    rw [mem_erase] at hx
    exact (G.mem_neighborFinset v x).mpr (hs3.isClique hvs hx.2 hx.1.symm)

/-- For every vertex `v` of a finite decidable graph `G`,
$d^p_G(v) \le \binom{d_G(v)}{2}$. -/
theorem primitiveDegree_le_choose_two_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    primitiveDegree G v ≤ (G.degree v).choose 2 := by
  let _ : DecidableEq V := Classical.decEq V
  rw [primitiveDegree_eq_card_neighborCliqueFinset]
  exact (card_filter_le _ _).trans (by rw [card_powersetCard, card_neighborFinset_eq_degree])

/-- Any vertex of degree strictly less than $2$ (an isolated or pendant vertex) has primitive
degree $0$. -/
theorem primitiveDegree_eq_zero_of_degree_lt_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hd : G.degree v < 2) :
    primitiveDegree G v = 0 := by
  have hle := primitiveDegree_le_choose_two_degree G v
  rw [Nat.choose_eq_zero_of_lt hd] at hle
  exact Nat.eq_zero_of_le_zero hle

/-! ### 2. Complete Graphs, Paths, and Cycles -/

/-- In the complete graph `⊤` on any finite vertex type `V`, every vertex has primitive degree
`(|V| - 1).choose 2`. -/
theorem primitiveDegree_top {V : Type*} [Finite V] (v : V) :
    primitiveDegree (⊤ : SimpleGraph V) v = (Nat.card V - 1).choose 2 := by
  classical
  cases nonempty_fintype V
  rw [primitiveDegree_eq_card_neighborCliqueFinset]
  have hall : (((⊤ : SimpleGraph V).neighborFinset v).powersetCard 2).filter
      (fun t : Finset V ↦ (⊤ : SimpleGraph V).IsNClique 2 t) =
      ((⊤ : SimpleGraph V).neighborFinset v).powersetCard 2 := by
    refine filter_true_of_mem fun t ht ↦ ⟨?_, (mem_powersetCard.mp ht).2⟩
    intro x _ y _ hxy
    exact hxy
  rw [hall, card_powersetCard, neighborFinset_top, card_compl, card_singleton,
    Nat.card_eq_fintype_card]

/-- Every vertex of the complete graph $K_n$ (`completeGraph (Fin n)`) has primitive degree
$\binom{n - 1}{2}$. -/
theorem primitiveDegree_completeGraph_eq_choose (n : ℕ) (v : Fin n) :
    primitiveDegree (completeGraph (Fin n)) v = (n - 1).choose 2 := by
  rw [completeGraph_eq_top, primitiveDegree_top, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Each vertex of the complete graph $K_3$ has primitive degree $1$. -/
@[simp high]
theorem primitiveDegree_completeGraph_three (v : Fin 3) :
    primitiveDegree (completeGraph (Fin 3)) v = 1 := by
  rw [primitiveDegree_completeGraph_eq_choose]
  decide

/-- Every vertex of the path graph $P_n$ (`pathGraph n`) has primitive degree $0$. -/
@[simp high]
theorem primitiveDegree_pathGraph (n : ℕ) (v : Fin n) :
    primitiveDegree (pathGraph n) v = 0 :=
  primitiveDegree_eq_zero_of_cliqueFree cliqueFree_hasse_three v

/-- Every path graph $P_n$ (`pathGraph n`) has primitive hole number $0$. -/
@[simp high]
theorem primitiveHoleNum_pathGraph (n : ℕ) :
    primitiveHoleNum (pathGraph n) = 0 :=
  (primitiveHoleNum_eq_zero_iff_cliqueFree (pathGraph n)).mpr cliqueFree_hasse_three

/-- Each vertex of the $3$-cycle $C_3$ (`cycleGraph 3`) has primitive degree $1$. -/
@[simp high]
theorem primitiveDegree_cycleGraph_three (v : Fin 3) :
    primitiveDegree (cycleGraph 3) v = 1 := by
  have heq : cycleGraph 3 = completeGraph (Fin 3) :=
    cycleGraph_three_eq_top.trans (completeGraph_eq_top (Fin 3)).symm
  rw [heq, primitiveDegree_completeGraph_three]

/-- The $3$-cycle $C_3$ (`cycleGraph 3`) is a finite simple connected graph in which every vertex
has primitive degree $1 \ne 0$. -/
theorem cycleGraph_three_connected_and_primitiveDegree_eq_one :
    (cycleGraph 3).Connected ∧
      ∀ v : Fin 3, primitiveDegree (cycleGraph 3) v = 1 ∧ primitiveDegree (cycleGraph 3) v ≠ 0 := by
  refine ⟨connected_cycleGraph_add_one (n := 2), fun v ↦ ?_⟩
  rw [primitiveDegree_cycleGraph_three]
  exact ⟨rfl, one_ne_zero⟩

/-- Value-level adjacency unpacker in `cycleGraph n` for `2 ≤ n`. -/
private theorem cycleGraph_adj_val {n : ℕ} (hn : 2 ≤ n) {u v : Fin n}
    (h : (cycleGraph n).Adj u v) :
    u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val = n - 1) ∨
      v.val = u.val + 1 ∨ (v.val = 0 ∧ u.val = n - 1) := by
  have hu := u.isLt
  have hv := v.isLt
  rcases cycleGraph_adj'.mp h with h1 | h2
  · rcases le_or_gt v u with hle | hlt
    · rw [Fin.sub_val_of_le hle] at h1
      exact Or.inl (by lia)
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at h1
      exact Or.inr (Or.inl (by lia))
  · rcases le_or_gt u v with hle | hlt
    · rw [Fin.sub_val_of_le hle] at h2
      exact Or.inr (Or.inr (Or.inl (by lia)))
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at h2
      exact Or.inr (Or.inr (Or.inr (by lia)))

/-- For `4 ≤ n`, the cycle graph $C_n$ (`cycleGraph n`) is triangle-free. -/
private theorem cliqueFree_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  have h1 := cycleGraph_adj_val (by lia) hab
  have h2 := cycleGraph_adj_val (by lia) hac
  have h3 := cycleGraph_adj_val (by lia) hbc
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  lia

/-- For every $n \ge 4$, every vertex of the cycle graph $C_n$ (`cycleGraph n`) has primitive
degree $0$. -/
theorem primitiveDegree_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    primitiveDegree (cycleGraph n) v = 0 :=
  primitiveDegree_eq_zero_of_cliqueFree (cliqueFree_cycleGraph_of_four_le hn) v

/-- For every $n \ge 4$, the cycle graph $C_n$ (`cycleGraph n`) has primitive hole number $0$. -/
theorem primitiveHoleNum_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    primitiveHoleNum (cycleGraph n) = 0 :=
  (primitiveHoleNum_eq_zero_iff_cliqueFree (cycleGraph n)).mpr
    (cliqueFree_cycleGraph_of_four_le hn)

/-! ### 3. Summation and Recurrence Identities for Complete Graphs -/

/-- Helper identity $\binom{m + 1}{2} = \sum_{i = 1}^m i$ for all $m \in \mathbb{N}$. -/
private theorem add_one_choose_two_eq_sum_Icc (m : ℕ) :
    (m + 1).choose 2 = ∑ i ∈ Finset.Icc 1 m, i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, ih,
      Finset.sum_Icc_succ_top (by lia : 1 ≤ k + 1), add_comm]

/-- For every natural number `n`, $\binom{n - 1}{2} = \sum_{i = 1}^{n - 2} i$. -/
theorem sub_one_choose_two_eq_sum_Icc (n : ℕ) :
    (n - 1).choose 2 = ∑ i ∈ Finset.Icc 1 (n - 2), i := by
  match n with
  | 0 | 1 => simp
  | m + 2 => simpa using add_one_choose_two_eq_sum_Icc m

/-- Unconditional summation formula for the primitive degree of any vertex in $K_n$: for every
`n : ℕ` and `v : Fin n`, $d^p_{K_n}(v) = \sum_{i = 1}^{n - 2} i$. -/
theorem primitiveDegree_completeGraph_eq_sum_Icc (n : ℕ) (v : Fin n) :
    primitiveDegree (completeGraph (Fin n)) v = ∑ i ∈ Finset.Icc 1 (n - 2), i := by
  rw [primitiveDegree_completeGraph_eq_choose, sub_one_choose_two_eq_sum_Icc]

/-- Recurrence relation for the primitive degree of complete graphs: for $n \ge 2$, any vertex
`v` of $K_n$ and any vertex `u` of $K_{n - 1}$ satisfy
$d^p_{K_n}(v) = d^p_{K_{n - 1}}(u) + (n - 2)$. -/
theorem primitiveDegree_completeGraph_recurrence {n : ℕ} (hn : 2 ≤ n) (v : Fin n)
    (u : Fin (n - 1)) :
    primitiveDegree (completeGraph (Fin n)) v =
      primitiveDegree (completeGraph (Fin (n - 1))) u + (n - 2) := by
  rw [primitiveDegree_completeGraph_eq_choose, primitiveDegree_completeGraph_eq_choose]
  have hsub1 : n - 1 = (n - 2) + 1 := by lia
  rw [hsub1, add_tsub_cancel_right, Nat.choose_succ_succ (n - 2) 1, Nat.choose_one_right, add_comm]

/-- Subtraction-free form of `primitiveDegree_completeGraph_recurrence` relating $K_{n + 2}$ and
$K_{n + 1}$. -/
theorem primitiveDegree_completeGraph_succ (n : ℕ) (v : Fin (n + 2)) (u : Fin (n + 1)) :
    primitiveDegree (completeGraph (Fin (n + 2))) v =
      primitiveDegree (completeGraph (Fin (n + 1))) u + n :=
  primitiveDegree_completeGraph_recurrence (by lia : 2 ≤ n + 2) v u

/-- For every $n \ge 3$ and every vertex `v` of $K_n$, the primitive degree of `v` is
$\sum_{i = 1}^{n - 2} i$. -/
theorem primitiveDegree_completeGraph {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    primitiveDegree (completeGraph (Fin n)) v = ∑ i ∈ Finset.Icc 1 (n - 2), i := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [primitiveDegree_completeGraph_three]
    decide
  | succ t ht ih =>
    let u₀ : Fin t := ⟨0, by lia⟩
    have hrec : primitiveDegree (completeGraph (Fin (t + 1))) v =
        primitiveDegree (completeGraph (Fin t)) u₀ + (t + 1 - 2) :=
      primitiveDegree_completeGraph_recurrence (by lia : 2 ≤ t + 1) v u₀
    have htop : t + 1 - 2 = (t - 2) + 1 := by lia
    have h1 : 1 ≤ (t - 2) + 1 := by lia
    rw [hrec, ih u₀, htop, Finset.sum_Icc_succ_top h1]

/-! ### 4. Primitive Degree of Vertices in Line Graphs -/

/-- The number $\Lambda$ of primitive holes ($3$-cliques) of `G` containing every endpoint of
`e : Sym2 V`. When `e = s(u, w)` is an edge of `G`, this counts the triangles of `G` containing
`e`. -/
noncomputable def edgeTriangleCount {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Nat.card {s : Finset V | s ∈ G.cliqueSet 3 ∧ ∀ x ∈ e, x ∈ s}

/-- Definitional expansion of `edgeTriangleCount`. -/
theorem edgeTriangleCount_def {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    edgeTriangleCount G e = Nat.card {s : Finset V | s ∈ G.cliqueSet 3 ∧ ∀ x ∈ e, x ∈ s} := rfl

/-- On a finite decidable graph, `edgeTriangleCount G e` equals the cardinality of the finset of
$3$-cliques `s` of `G` with `e ∈ s.sym2`. -/
@[simp]
theorem edgeTriangleCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    edgeTriangleCount G e = #((G.cliqueFinset 3).filter fun s ↦ e ∈ s.sym2) := by
  let f := (G.cliqueFinset 3).filter fun s ↦ e ∈ s.sym2
  have hmem : ∀ s : Finset V, s ∈ f ↔ s ∈ {s : Finset V | s ∈ G.cliqueSet 3 ∧ ∀ x ∈ e, x ∈ s} := by
    intro s
    simp [f, mem_cliqueFinset_iff, mem_sym2_iff]
  let _ : Fintype {s : Finset V | s ∈ G.cliqueSet 3 ∧ ∀ x ∈ e, x ∈ s} := Fintype.ofFinset f hmem
  rw [edgeTriangleCount_def, Nat.card_eq_fintype_card]
  exact Fintype.card_ofFinset f hmem

/-- In the edgeless graph, `edgeTriangleCount` vanishes on every pair. -/
@[simp high]
theorem edgeTriangleCount_bot {V : Type*} (e : Sym2 V) :
    edgeTriangleCount (⊥ : SimpleGraph V) e = 0 := by
  rw [edgeTriangleCount_def, cliqueSet_bot (by decide : 1 < 3)]
  simp

/-- In any triangle-free graph, `edgeTriangleCount` vanishes on every pair. -/
theorem edgeTriangleCount_eq_zero_of_cliqueFree {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) (e : Sym2 V) :
    edgeTriangleCount G e = 0 := by
  rw [edgeTriangleCount_def, hG.cliqueSet]
  simp

/-- For an edge `s(u, w)` of a finite simple graph `G`, `edgeTriangleCount G s(u, w)` equals the
number of common neighbors `(G.commonNeighbors u w).ncard` of `u` and `w`. -/
@[simp high]
theorem edgeTriangleCount_mk_eq_ncard_commonNeighbors {V : Type*} [Finite V]
    {G : SimpleGraph V} {u w : V} (hadj : G.Adj u w) :
    edgeTriangleCount G s(u, w) = (G.commonNeighbors u w).ncard := by
  classical
  cases nonempty_fintype V
  rw [edgeTriangleCount_eq_card_filter, ← Set.fintypeCard_eq_ncard, ← Set.toFinset_card]
  symm
  refine card_bij (fun x _ ↦ ({u, w, x} : Finset V)) ?_ ?_ ?_
  · intro x hx
    rw [Set.mem_toFinset, mem_commonNeighbors] at hx
    rw [mem_filter, mem_cliqueFinset_iff, is3Clique_triple_iff, mk_mem_sym2_iff]
    exact ⟨⟨hadj, hx.1, hx.2⟩, by simp, by simp⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Set.mem_toFinset, mem_commonNeighbors] at hx₁
    have hmem : x₁ ∈ ({u, w, x₂} : Finset V) := by
      rw [← heq]
      simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | h12
    · exact (hx₁.1.ne rfl).elim
    · exact (hx₁.2.ne rfl).elim
    · exact h12
  · intro s hs
    rw [mem_filter, mem_cliqueFinset_iff, mk_mem_sym2_iff] at hs
    rcases hs with ⟨hs3, hus, hws⟩
    have hpair_sub : ({u, w} : Finset V) ⊆ s := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hus
      · exact hws
    have hsdiff_card : #(s \ {u, w}) = 1 := by
      rw [card_sdiff_of_subset hpair_sub, hs3.card_eq, card_pair hadj.ne]
    obtain ⟨x, hx⟩ := card_eq_one.mp hsdiff_card
    have hx_mem : x ∈ s \ {u, w} := hx ▸ mem_singleton_self x
    rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hx_mem
    have hux : G.Adj u x := hs3.isClique hus hx_mem.1 (Ne.symm hx_mem.2.1)
    have hwx : G.Adj w x := hs3.isClique hws hx_mem.1 (Ne.symm hx_mem.2.2)
    refine ⟨x, Set.mem_toFinset.mpr ⟨hux, hwx⟩, ?_⟩
    ext z
    have hz_sdiff : z ∈ s \ {u, w} ↔ z = x := by rw [hx, mem_singleton]
    rw [mem_sdiff, mem_insert, mem_singleton] at hz_sdiff
    simp only [mem_insert, mem_singleton]
    refine ⟨?_, fun hzs ↦ ?_⟩
    · rintro (rfl | rfl | rfl)
      · exact hus
      · exact hws
      · exact hx_mem.1
    · by_cases hzu : z = u
      · exact Or.inl hzu
      · by_cases hzw : z = w
        · exact Or.inr (Or.inl hzw)
        · exact Or.inr (Or.inr (hz_sdiff.mp ⟨hzs, not_or.mpr ⟨hzu, hzw⟩⟩))

/-- In the complete graph $K_n$, every edge `s(u, w)` (`u ≠ w`) lies in exactly `n - 2`
triangles. -/
theorem edgeTriangleCount_completeGraph {n : ℕ} {u w : Fin n} (h : u ≠ w) :
    edgeTriangleCount (completeGraph (Fin n)) s(u, w) = n - 2 := by
  have hadj : (completeGraph (Fin n)).Adj u w := h
  rw [edgeTriangleCount_mk_eq_ncard_commonNeighbors hadj, ← Set.fintypeCard_eq_ncard,
    ← Set.toFinset_card]
  have heq : ((completeGraph (Fin n)).commonNeighbors u w).toFinset =
      (Finset.univ : Finset (Fin n)) \ {u, w} := by
    ext x
    simp [mem_commonNeighbors, eq_comm]
  rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair h]

/-- Helper: in `G.lineGraph`, the neighbors of `e₀ = ⟨s(u, w), hadj⟩` that are incident to `u`
have cardinality `G.degree u - 1`. -/
private theorem card_lineGraph_neighbor_filter_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] {u w : V}
    (hadj : G.Adj u w) :
    #((G.lineGraph.neighborFinset ⟨s(u, w), hadj⟩).filter
      fun e : G.edgeSet ↦ u ∈ (e : Sym2 V)) = G.degree u - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_erase_of_mem ((G.mem_neighborFinset u w).mpr hadj)]
  symm
  refine card_bij
    (fun x hx ↦ ⟨s(u, x), (G.mem_neighborFinset u x).mp (mem_of_mem_erase hx)⟩) ?_ ?_ ?_
  · intro x hx
    rw [mem_erase, G.mem_neighborFinset] at hx
    rcases hx with ⟨hxw, hux⟩
    rw [mem_filter, G.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists]
    refine ⟨⟨?_, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, Sym2.mem_mk_left _ _⟩
    intro heq
    have hsym : s(u, w) = s(u, x) := Subtype.mk.inj heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hxw h2.symm
    · exact hux.ne h1
  · intro x₁ hx₁ x₂ _ heq
    rw [mem_erase, G.mem_neighborFinset] at hx₁
    have hsym : s(u, x₁) = s(u, x₂) := Subtype.mk.inj heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · exact (hx₁.2.ne h2.symm).elim
  · intro e he
    rw [mem_filter, G.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists] at he
    rcases he with ⟨⟨hne, _⟩, hue⟩
    let x := Sym2.Mem.other hue
    have hspec : s(u, x) = (e : Sym2 V) := Sym2.other_spec hue
    have hux : G.Adj u x := by
      have he2 : (e : Sym2 V) ∈ G.edgeSet := e.2
      rwa [← hspec, mem_edgeSet] at he2
    have hxw : x ≠ w := fun h ↦ hne <| Subtype.ext <| by rw [← hspec, h]
    exact ⟨x, mem_erase.mpr ⟨hxw, (G.mem_neighborFinset u x).mpr hux⟩, Subtype.ext hspec⟩

/-- The primitive degree of any vertex `⟨s(u, w), hadj⟩` in the line graph `G.lineGraph` of a
finite simple graph `G` equals
$\Lambda + \binom{d_G(u) - 1}{2} + \binom{d_G(w) - 1}{2}$, expressed via `Set.ncard` without any
decidability assumptions. -/
theorem primitiveDegree_lineGraph_ncard {V : Type*} [Finite V] {G : SimpleGraph V} {u w : V}
    (hadj : G.Adj u w) :
    primitiveDegree G.lineGraph ⟨s(u, w), hadj⟩ =
      edgeTriangleCount G s(u, w) +
        ((G.neighborSet u).ncard - 1).choose 2 +
        ((G.neighborSet w).ncard - 1).choose 2 := by
  classical
  cases nonempty_fintype V
  rw [G.ncard_neighborSet u, G.ncard_neighborSet w]
  let e₀ : G.edgeSet := ⟨s(u, w), hadj⟩
  let N : Finset G.edgeSet := G.lineGraph.neighborFinset e₀
  let Nu : Finset G.edgeSet := N.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V)
  let Nw : Finset G.edgeSet := N.filter fun e : G.edgeSet ↦ w ∈ (e : Sym2 V)
  have hdisj_N : Disjoint Nu Nw := by
    rw [Finset.disjoint_left]
    intro e heu hew
    rw [mem_filter, G.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists] at heu
    rw [mem_filter] at hew
    exact heu.1.1 <| Subtype.ext ((Sym2.mem_and_mem_iff hadj.ne).mp ⟨heu.2, hew.2⟩).symm
  have hunion_N : Nu ∪ Nw = N := by
    ext e
    simp only [Nu, Nw, mem_union, mem_filter]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun he ↦ ?_⟩
    obtain ⟨_, z, hz₀, hze⟩ :=
      lineGraph_adj_iff_exists.mp ((G.lineGraph.mem_neighborFinset e₀ e).mp he)
    have hz_uw : z ∈ s(u, w) := hz₀
    rcases Sym2.mem_iff.mp hz_uw with rfl | rfl
    · exact Or.inl ⟨he, hze⟩
    · exact Or.inr ⟨he, hze⟩
  have hcard_Nu : #Nu = G.degree u - 1 := card_lineGraph_neighbor_filter_left hadj
  have hcard_Nw : #Nw = G.degree w - 1 := by
    have he₀ : (⟨s(w, u), hadj.symm⟩ : G.edgeSet) = e₀ := Subtype.ext Sym2.eq_swap
    have h := card_lineGraph_neighbor_filter_left hadj.symm
    rwa [he₀] at h
  let S : Finset (Finset G.edgeSet) :=
    (N.powersetCard 2).filter fun t : Finset G.edgeSet ↦ G.lineGraph.IsNClique 2 t
  let Su : Finset (Finset G.edgeSet) := Nu.powersetCard 2
  let Sw : Finset (Finset G.edgeSet) := Nw.powersetCard 2
  let Sm : Finset (Finset G.edgeSet) :=
    S.filter fun t : Finset G.edgeSet ↦ (t ∩ Nu).Nonempty ∧ (t ∩ Nw).Nonempty
  have hSu_sub : Su ⊆ S := by
    intro t ht
    rw [mem_powersetCard] at ht
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨ht.1.trans (filter_subset _ _), ht.2⟩, ⟨fun e₁ he₁ e₂ he₂ hne ↦ ?_, ht.2⟩⟩
    have hu₁ : u ∈ (e₁ : Sym2 V) := (mem_filter.mp (ht.1 he₁)).2
    have hu₂ : u ∈ (e₂ : Sym2 V) := (mem_filter.mp (ht.1 he₂)).2
    exact lineGraph_adj_iff_exists.mpr ⟨hne, u, hu₁, hu₂⟩
  have hSw_sub : Sw ⊆ S := by
    intro t ht
    rw [mem_powersetCard] at ht
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨ht.1.trans (filter_subset _ _), ht.2⟩, ⟨fun e₁ he₁ e₂ he₂ hne ↦ ?_, ht.2⟩⟩
    have hw₁ : w ∈ (e₁ : Sym2 V) := (mem_filter.mp (ht.1 he₁)).2
    have hw₂ : w ∈ (e₂ : Sym2 V) := (mem_filter.mp (ht.1 he₂)).2
    exact lineGraph_adj_iff_exists.mpr ⟨hne, w, hw₁, hw₂⟩
  have hdisj_Su_Sw : Disjoint Su Sw := by
    rw [Finset.disjoint_left]
    intro t htu htw
    obtain ⟨e, he⟩ := card_pos.mp (by rw [(mem_powersetCard.mp htu).2]; decide)
    exact Finset.disjoint_left.mp hdisj_N (mem_powersetCard.mp htu |>.1 he)
      (mem_powersetCard.mp htw |>.1 he)
  have hdisj_Sm_Su : Disjoint Sm Su := by
    rw [Finset.disjoint_left]
    intro t htm htu
    obtain ⟨e, he⟩ := (mem_filter.mp htm).2.2
    rw [mem_inter] at he
    exact Finset.disjoint_left.mp hdisj_N (mem_powersetCard.mp htu |>.1 he.1) he.2
  have hdisj_Sm_Sw : Disjoint Sm Sw := by
    rw [Finset.disjoint_left]
    intro t htm htw
    obtain ⟨e, he⟩ := (mem_filter.mp htm).2.1
    rw [mem_inter] at he
    exact Finset.disjoint_right.mp hdisj_N (mem_powersetCard.mp htw |>.1 he.1) he.2
  have hunion_S : Sm ∪ Su ∪ Sw = S := by
    refine Subset.antisymm
      (union_subset (union_subset (filter_subset _ _) hSu_sub) hSw_sub) (fun t ht ↦ ?_)
    obtain ⟨⟨ht_sub, ht_card⟩, _⟩ := mem_filter.mp ht |>.imp_left mem_powersetCard.mp
    obtain ⟨e₁, e₂, he₁₂, rfl⟩ := card_eq_two.mp ht_card
    have h₁ : e₁ ∈ Nu ∪ Nw := hunion_N ▸ ht_sub (by simp)
    have h₂ : e₂ ∈ Nu ∪ Nw := hunion_N ▸ ht_sub (by simp)
    rw [mem_union] at h₁ h₂
    rcases h₁ with h₁u | h₁w <;> rcases h₂ with h₂u | h₂w
    · refine mem_union.mpr (Or.inl <| mem_union.mpr <| Or.inr ?_)
      rw [mem_powersetCard, card_pair he₁₂]
      exact ⟨insert_subset_iff.mpr ⟨h₁u, singleton_subset_iff.mpr h₂u⟩, rfl⟩
    · refine mem_union.mpr (Or.inl <| mem_union.mpr <| Or.inl ?_)
      exact mem_filter.mpr ⟨ht, ⟨e₁, mem_inter.mpr ⟨by simp, h₁u⟩⟩,
        ⟨e₂, mem_inter.mpr ⟨by simp, h₂w⟩⟩⟩
    · refine mem_union.mpr (Or.inl <| mem_union.mpr <| Or.inl ?_)
      exact mem_filter.mpr ⟨ht, ⟨e₂, mem_inter.mpr ⟨by simp, h₂u⟩⟩,
        ⟨e₁, mem_inter.mpr ⟨by simp, h₁w⟩⟩⟩
    · refine mem_union.mpr (Or.inr ?_)
      rw [mem_powersetCard, card_pair he₁₂]
      exact ⟨insert_subset_iff.mpr ⟨h₁w, singleton_subset_iff.mpr h₂w⟩, rfl⟩
  have hcard_Sm : #Sm = edgeTriangleCount G s(u, w) := by
    rw [edgeTriangleCount_mk_eq_ncard_commonNeighbors hadj, ← Set.fintypeCard_eq_ncard,
      ← Set.toFinset_card]
    symm
    refine card_bij
      (fun x hx ↦
        let hc : G.Adj u x ∧ G.Adj w x := G.mem_commonNeighbors.mp (Set.mem_toFinset.mp hx)
        ({(⟨s(u, x), hc.1⟩ : G.edgeSet), ⟨s(w, x), hc.2⟩} : Finset G.edgeSet))
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨hux, hwx⟩ := G.mem_commonNeighbors.mp (Set.mem_toFinset.mp hx)
      let eu : G.edgeSet := ⟨s(u, x), hux⟩
      let ew : G.edgeSet := ⟨s(w, x), hwx⟩
      have heu_Nu : eu ∈ Nu := by
        rw [mem_filter, G.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists]
        refine ⟨⟨?_, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, Sym2.mem_mk_left _ _⟩
        intro heq
        have hsym : s(u, w) = s(u, x) := Subtype.mk.inj heq
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwx.ne h2
        · exact hux.ne h1
      have hew_Nw : ew ∈ Nw := by
        rw [mem_filter, G.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists]
        refine ⟨⟨?_, w, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩, Sym2.mem_mk_left _ _⟩
        intro heq
        have hsym : s(u, w) = s(w, x) := Subtype.mk.inj heq
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hadj.ne h1
        · exact hux.ne h1
      have heu_ne_ew : eu ≠ ew := fun h ↦ Finset.disjoint_left.mp hdisj_N heu_Nu (h ▸ hew_Nw)
      have hadj_ew : G.lineGraph.Adj eu ew :=
        lineGraph_adj_iff_exists.mpr ⟨heu_ne_ew, x, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
      have hmem_S : ({eu, ew} : Finset G.edgeSet) ∈ S := by
        rw [mem_filter, mem_powersetCard, card_pair heu_ne_ew]
        refine ⟨⟨insert_subset_iff.mpr ⟨(filter_subset _ _) heu_Nu,
          singleton_subset_iff.mpr ((filter_subset _ _) hew_Nw)⟩, rfl⟩, ⟨?_, card_pair heu_ne_ew⟩⟩
        intro a ha b hb hab
        rw [mem_coe, mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadj_ew
        · exact hadj_ew.symm
        · exact (hab rfl).elim
      exact mem_filter.mpr ⟨hmem_S, ⟨eu, mem_inter.mpr ⟨by simp [eu], heu_Nu⟩⟩,
        ⟨ew, mem_inter.mpr ⟨by simp [ew], hew_Nw⟩⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hux₁, hwx₁⟩ := G.mem_commonNeighbors.mp (Set.mem_toFinset.mp hx₁)
      obtain ⟨hux₂, hwx₂⟩ := G.mem_commonNeighbors.mp (Set.mem_toFinset.mp hx₂)
      let eu₁ : G.edgeSet := ⟨s(u, x₁), hux₁⟩
      let eu₂ : G.edgeSet := ⟨s(u, x₂), hux₂⟩
      let ew₂ : G.edgeSet := ⟨s(w, x₂), hwx₂⟩
      have heu₁_Nu : eu₁ ∈ Nu := by
        rw [mem_filter, G.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists]
        refine ⟨⟨?_, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, Sym2.mem_mk_left _ _⟩
        intro h
        have hsym : s(u, w) = s(u, x₁) := Subtype.mk.inj h
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwx₁.ne h2
        · exact hux₁.ne h1
      have hew₂_Nw : ew₂ ∈ Nw := by
        rw [mem_filter, G.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists]
        refine ⟨⟨?_, w, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩, Sym2.mem_mk_left _ _⟩
        intro h
        have hsym : s(u, w) = s(w, x₂) := Subtype.mk.inj h
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hadj.ne h1
        · exact hux₂.ne h1
      have hmem : eu₁ ∈ ({eu₂, ew₂} : Finset G.edgeSet) := by
        rw [← heq]
        simp [eu₁]
      rw [mem_insert, mem_singleton] at hmem
      rcases hmem with h12 | hbad
      · have hsym : s(u, x₁) = s(u, x₂) := Subtype.mk.inj h12
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact (hux₁.ne h2.symm).elim
      · exact (Finset.disjoint_left.mp hdisj_N heu₁_Nu (hbad ▸ hew₂_Nw)).elim
    · intro t ht
      obtain ⟨htS, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := mem_filter.mp ht
      obtain ⟨⟨_, ht_card⟩, ht_clique⟩ := mem_filter.mp htS |>.imp_left mem_powersetCard.mp
      rw [mem_inter] at he₁ he₂
      have he₁₂ : e₁ ≠ e₂ := fun h ↦ Finset.disjoint_left.mp hdisj_N he₁.2 (h ▸ he₂.2)
      have ht_eq : ({e₁, e₂} : Finset G.edgeSet) = t :=
        eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨he₁.1, singleton_subset_iff.mpr he₂.1⟩)
          (by rw [ht_card, card_pair he₁₂])
      have hu₁ : u ∈ (e₁ : Sym2 V) := (mem_filter.mp he₁.2).2
      have hw₂ : w ∈ (e₂ : Sym2 V) := (mem_filter.mp he₂.2).2
      let x := Sym2.Mem.other hu₁
      let y := Sym2.Mem.other hw₂
      have he₁_val : (e₁ : Sym2 V) = s(u, x) := (Sym2.other_spec hu₁).symm
      have he₂_val : (e₂ : Sym2 V) = s(w, y) := (Sym2.other_spec hw₂).symm
      have hux : G.Adj u x := by
        have h := e₁.2
        rwa [he₁_val, mem_edgeSet] at h
      have hwy : G.Adj w y := by
        have h := e₂.2
        rwa [he₂_val, mem_edgeSet] at h
      have hxw : x ≠ w := by
        intro h
        have he₁_N := (mem_filter.mp he₁.2).1
        exact (lineGraph_adj_iff_exists.mp
          ((G.lineGraph.mem_neighborFinset e₀ e₁).mp he₁_N)).1.symm <|
          Subtype.ext <| by rw [he₁_val, h]
      have hyu : y ≠ u := by
        intro h
        have he₂_N := (mem_filter.mp he₂.2).1
        exact (lineGraph_adj_iff_exists.mp
          ((G.lineGraph.mem_neighborFinset e₀ e₂).mp he₂_N)).1.symm <|
          Subtype.ext <| by rw [he₂_val, h, Sym2.eq_swap]
      obtain ⟨_, z, hz₁, hz₂⟩ :=
        lineGraph_adj_iff_exists.mp (ht_clique.isClique he₁.1 he₂.1 he₁₂)
      rw [he₁_val, Sym2.mem_iff] at hz₁
      rw [he₂_val, Sym2.mem_iff] at hz₂
      have hxy : x = y := by
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with hzw | hzy
        · exact (hadj.ne hzw).elim
        · exact (hyu hzy.symm).elim
        · exact (hxw hzw).elim
        · exact hzy
      have hwx : G.Adj w x := hxy ▸ hwy
      refine ⟨x, Set.mem_toFinset.mpr ⟨hux, hwx⟩, ?_⟩
      rw [← ht_eq]
      have he₁_eq : (⟨s(u, x), hux⟩ : G.edgeSet) = e₁ := Subtype.ext he₁_val.symm
      have he₂_eq : (⟨s(w, x), hwx⟩ : G.edgeSet) = e₂ := by
        apply Subtype.ext
        change s(w, x) = (e₂ : Sym2 V)
        rw [he₂_val, hxy]
      simp [he₁_eq, he₂_eq]
  rw [primitiveDegree_eq_card_neighborCliqueFinset]
  change #S = _
  have hdisj_union : Disjoint (Sm ∪ Su) Sw :=
    Finset.disjoint_union_left.mpr ⟨hdisj_Sm_Sw, hdisj_Su_Sw⟩
  rw [← hunion_S, card_union_of_disjoint hdisj_union, card_union_of_disjoint hdisj_Sm_Su, hcard_Sm]
  simp only [Su, Sw, card_powersetCard, hcard_Nu, hcard_Nw]

/-- `Fintype` degree form of `primitiveDegree_lineGraph_ncard`: for any edge `s(u, w)` of a finite
simple graph `G`,
$d^p_{L(G)}(uw) = \Lambda + \binom{d_G(u) - 1}{2} + \binom{d_G(w) - 1}{2}$. -/
theorem primitiveDegree_lineGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w) :
    primitiveDegree G.lineGraph ⟨s(u, w), hadj⟩ =
      edgeTriangleCount G s(u, w) + (G.degree u - 1).choose 2 + (G.degree w - 1).choose 2 := by
  rw [primitiveDegree_lineGraph_ncard hadj, G.ncard_neighborSet u, G.ncard_neighborSet w]

/-- In any triangle-free finite graph `G` (for instance a tree or bipartite graph), the primitive
degree of `⟨s(u, w), hadj⟩` in `G.lineGraph` is $\binom{d_G(u) - 1}{2} + \binom{d_G(w) - 1}{2}$. -/
theorem primitiveDegree_lineGraph_of_cliqueFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) {u w : V} (hadj : G.Adj u w) :
    primitiveDegree G.lineGraph ⟨s(u, w), hadj⟩ =
      (G.degree u - 1).choose 2 + (G.degree w - 1).choose 2 := by
  rw [primitiveDegree_lineGraph hadj, edgeTriangleCount_eq_zero_of_cliqueFree hG, zero_add]

/-- In the line graph of $K_n$, every edge vertex `⟨s(u, w), h⟩` has primitive degree
$(n - 2) + 2 \binom{n - 2}{2}$. -/
theorem primitiveDegree_lineGraph_completeGraph {n : ℕ} {u w : Fin n} (h : u ≠ w) :
    primitiveDegree (completeGraph (Fin n)).lineGraph ⟨s(u, w), h⟩ =
      (n - 2) + 2 * (n - 2).choose 2 := by
  have hadj : (completeGraph (Fin n)).Adj u w := h
  have hdeg : ∀ v : Fin n, (completeGraph (Fin n)).degree v = n - 1 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hnf : (completeGraph (Fin n)).neighborFinset v = {v}ᶜ := by
      ext x
      simp [eq_comm]
    rw [hnf, card_compl, card_singleton, Fintype.card_fin]
  rw [primitiveDegree_lineGraph hadj, edgeTriangleCount_completeGraph h, hdeg u, hdeg w]
  have hsub : n - 1 - 1 = n - 2 := by lia
  rw [hsub]
  lia

/-! ### 5. Summation of Complete-Graph Primitive Degrees and Global Double Counting -/

/-- Hockey-stick summation identity $\binom{n}{3} = \sum_{i = 3}^n \binom{i - 1}{2}$ for all
$n \in \mathbb{N}$. -/
private theorem choose_three_eq_sum_Icc_sub_one_choose_two (n : ℕ) :
    n.choose 3 = ∑ i ∈ Finset.Icc 3 n, (i - 1).choose 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge k 2 with hk | hk
    · have hempty : Finset.Icc 3 (k + 1) = ∅ := Finset.Icc_eq_empty (by lia)
      rw [hempty, sum_empty, Nat.choose_eq_zero_of_lt (by lia)]
    · rw [Finset.sum_Icc_succ_top (by lia : 3 ≤ k + 1), ← ih, add_tsub_cancel_right,
        Nat.choose_succ_succ k 2, add_comm]

/-- For every natural number `n` and any choice of vertices `v i` in $K_i$ for $3 \le i \le n$,
$h(K_n) = \sum_{i = 3}^n d^p_{K_i}(v_i)$. -/
theorem primitiveHoleNum_completeGraph_eq_sum_primitiveDegree {n : ℕ}
    (v : ∀ i, 3 ≤ i → Fin i) :
    primitiveHoleNum (completeGraph (Fin n)) =
      ∑ i ∈ (Finset.Icc 3 n).attach,
        primitiveDegree (completeGraph (Fin i.1)) (v i.1 (Finset.mem_Icc.mp i.2).1) := by
  rw [primitiveHoleNum_completeGraph, choose_three_eq_sum_Icc_sub_one_choose_two]
  conv_lhs => rw [← sum_attach (Finset.Icc 3 n) (fun i ↦ (i - 1).choose 2)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [primitiveDegree_completeGraph_eq_choose]

/-- Three times the primitive hole number of any finite simple graph equals the sum of the
primitive degrees of all its vertices: $3 h(G) = \sum_{v \in V(G)} d^p_G(v)$. -/
theorem three_mul_primitiveHoleNum_eq_sum_primitiveDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    3 * primitiveHoleNum G = ∑ v : V, primitiveDegree G v := by
  classical
  rw [primitiveHoleNum_eq_card_cliqueFinset]
  simp_rw [primitiveDegree_eq_card_filter]
  symm
  calc
    ∑ v : V, #((G.cliqueFinset 3).filter (v ∈ ·))
        = ∑ v : V, ∑ s ∈ G.cliqueFinset 3, if v ∈ s then 1 else 0 := by
          simp_rw [card_filter]
    _ = ∑ s ∈ G.cliqueFinset 3, ∑ v : V, if v ∈ s then 1 else 0 := sum_comm
    _ = ∑ s ∈ G.cliqueFinset 3, 3 := by
          refine sum_congr rfl fun s hs ↦ ?_
          have hfilter : (Finset.univ : Finset V).filter (· ∈ s) = s := by
            ext v
            simp
          rw [← card_filter, hfilter, (mem_cliqueFinset_iff.mp hs).card_eq]
    _ = 3 * #(G.cliqueFinset 3) := by
          rw [sum_const, smul_eq_mul, mul_comm]

/-- For every finite simple graph `G`,
$h(G) = \frac{1}{3} \sum_{v \in V(G)} d^p_G(v)$ over $\mathbb{R}$. -/
theorem primitiveHoleNum_eq_one_third_sum_primitiveDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (primitiveHoleNum G : ℝ) = (1 / 3 : ℝ) * ∑ v : V, (primitiveDegree G v : ℝ) := by
  have h : (3 * primitiveHoleNum G : ℕ) = ∑ v : V, primitiveDegree G v :=
    three_mul_primitiveHoleNum_eq_sum_primitiveDegree G
  have hR : (3 : ℝ) * (primitiveHoleNum G : ℝ) = ∑ v : V, (primitiveDegree G v : ℝ) := by
    exact_mod_cast h
  rw [← hR]
  ring

/-- A finite simple graph `G` has primitive hole number $0$ if and only if every vertex of `G` has
primitive degree $0$. -/
theorem primitiveHoleNum_eq_zero_iff_forall_primitiveDegree_eq_zero {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    primitiveHoleNum G = 0 ↔ ∀ v : V, primitiveDegree G v = 0 := by
  classical
  cases nonempty_fintype V
  have h3 := three_mul_primitiveHoleNum_eq_sum_primitiveDegree G
  refine ⟨fun h0 v ↦ ?_, fun hall ↦ ?_⟩
  · exact Nat.eq_zero_of_le_zero ((primitiveDegree_le_primitiveHoleNum G v).trans_eq h0)
  · simp only [hall, sum_const_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h3
    exact h3

end Papers.arxiv_1503_04526
