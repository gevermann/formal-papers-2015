module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, N. K. Sudev, K. P. Chithra, "A
   Study on Edge-Set Graphs of Certain Graphs", arXiv:1507.02546 (v1),
   https://arxiv.org/abs/1507.02546v1, DOI: https://doi.org/10.5120/ijca2015906385. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.EdgeDomination
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Powerset

/-!
# Core Definitions for Edge-Set Graphs of Certain Graphs

Core definitions and foundational APIs for Johan Kok, N. K. Sudev, and K. P. Chithra,
*A Study on Edge-Set Graphs of Certain Graphs* (`arXiv:1507.02546v1`), formalized under standard
Lean axioms inside `namespace Papers.arxiv_1507_02546`.

## Main declarations

- `NonemptySubset`: nonempty finite subsets `{S : Finset α // S.Nonempty}`.
- `setGraph`: the set-graph $G_{A^{(n)}}$ on `NonemptySubset α` (`D-SG`), with connectivity and
  exact degree formula `setGraph_degree_eq`.
- `edgeSetGraph`: the edge-set graph $\mathscr{G}_G$ on `NonemptySubset G.edgeSet` (`D-ESG`),
  with vertex cardinality, connectivity, and exact degree formula `edgeSetGraph_degree_eq`.
- `edgeDegreeAt`, `edgeDegree`, `vertexEdgeDegree`, `totalEdgeDegree`: edge-degrees and total
  edge-degree (`Def-2.2`, `Def-2.3`, `Def-2.4`), together with closed-form identities.
- `edgeInducedGraph`, `IsConnectedEdgeDominatingSet`, `cedNumber`, `cedIndex`, `maxDegCount`:
  connected edge dominating sets, connected edge domination number and index, and maximum-degree
  vertex count in `edgeSetGraph G`.

## Source correspondence

- `D-SG` (`Edge_Set_Graphs_Sudev.tex:84-86`): `NonemptySubset`, `setGraph`, `setGraph_adj`.
- `D-ESG` (`Edge_Set_Graphs_Sudev.tex:118-125`): `edgeSetGraph`, `edgeSetGraph_adj`,
  `edgeSetGraph_card_verts`, `odd_card_edgeSetGraph`, `edgeSetGraph_bot_isEmpty`.
- `Def-2.2` (`Edge_Set_Graphs_Sudev.tex:142-144`): `edgeDegreeAt`, `edgeDegree`,
  `edgeDegree_mk`, `edgeDegree_mk_eq_add_sub_two`.
- `Def-2.3` (`Edge_Set_Graphs_Sudev.tex:148-150`): `vertexEdgeDegree`,
  `vertexEdgeDegree_eq`.
- `Def-2.4` (`Edge_Set_Graphs_Sudev.tex:154-156`): `totalEdgeDegree`,
  `totalEdgeDegree_eq_sum_degree`, `totalEdgeDegree_eq_sum_edgeDegree`.
- Connected edge dominating set (`Edge_Set_Graphs_Sudev.tex:227-229`):
  `edgeInducedGraph`, `IsConnectedEdgeDominatingSet`, `cedNumber`.
- CED-index (`Edge_Set_Graphs_Sudev.tex:262-264`) and max-degree count
  (`Edge_Set_Graphs_Sudev.tex:289`): `cedIndex`, `maxDegCount`.
-/

namespace Papers.arxiv_1507_02546

open SimpleGraph Finset

section NonemptySubset

public section

/-- The type of nonempty finite subsets of a type `α`. -/
abbrev NonemptySubset (α : Type*) := {S : Finset α // S.Nonempty}

/-- Two `NonemptySubset` values are equal if and only if their underlying finsets are equal. -/
lemma nonemptySubset_ext {α : Type*} {S T : NonemptySubset α} (h : S.1 = T.1) : S = T :=
  Subtype.ext h

/-- The cardinality of `NonemptySubset α` over a finite type `α` is $2^{|\alpha|} - 1$. -/
theorem card_nonemptySubset (α : Type*) [Fintype α] :
    Fintype.card (NonemptySubset α) = 2 ^ Fintype.card α - 1 := by
  classical
  let e : NonemptySubset α ≃ {S : Finset α // S ≠ ∅} :=
    { toFun := fun S ↦ ⟨S.1, S.2.ne_empty⟩
      invFun := fun S ↦ ⟨S.1, Finset.nonempty_iff_ne_empty.mpr S.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e]
  have hsum : Fintype.card {S : Finset α // S = ∅} + Fintype.card {S : Finset α // S ≠ ∅} =
      Fintype.card (Finset α) := by
    simp only [Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset α)))
      (p := fun S : Finset α ↦ S = ∅)
  have huniq : Fintype.card {S : Finset α // S = ∅} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨∅, rfl⟩, fun S ↦ Subtype.ext S.2⟩
  have hfin : Fintype.card (Finset α) = 2 ^ Fintype.card α := Fintype.card_finset
  omega

/-- Every nonempty finite type yields an odd number of nonempty subsets. -/
theorem odd_card_nonemptySubset (α : Type*) [Fintype α] [Nonempty α] :
    Odd (Fintype.card (NonemptySubset α)) := by
  rw [card_nonemptySubset]
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have heven : Even (2 ^ Fintype.card α) :=
    even_two.pow_of_ne_zero (Nat.ne_of_gt hpos)
  have hpow : 1 ≤ 2 ^ Fintype.card α := Nat.one_le_two_pow
  obtain ⟨k, hk⟩ := heven
  refine ⟨k - 1, ?_⟩
  omega

end

end NonemptySubset

section SetGraph

public section

/-- The **set-graph** $G_{A}$ associated with a type `α`: vertices are nonempty finite subsets
of `α`, and two distinct vertices are adjacent if and only if their subsets intersect. -/
def setGraph (α : Type*) : SimpleGraph (NonemptySubset α) where
  Adj S T := S ≠ T ∧ ¬ Disjoint S.1 T.1
  symm.symm _ _ h := ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `setGraph`. -/
theorem setGraph_def (α : Type*) :
    (setGraph α).Adj = fun S T : NonemptySubset α ↦ S ≠ T ∧ ¬ Disjoint S.1 T.1 := by
  unfold setGraph; rfl

/-- Characterization of adjacency in `setGraph α`. -/
@[simp, grind =]
theorem setGraph_adj (α : Type*) (S T : NonemptySubset α) :
    (setGraph α).Adj S T ↔ S ≠ T ∧ ¬ Disjoint S.1 T.1 := Iff.rfl

/-- Intersection characterization of adjacency in `setGraph α`. -/
theorem setGraph_adj_iff_inter_nonempty {α : Type*} [DecidableEq α] (S T : NonemptySubset α) :
    (setGraph α).Adj S T ↔ S ≠ T ∧ (S.1 ∩ T.1).Nonempty := by
  rw [setGraph_adj, Finset.not_disjoint_iff_nonempty_inter]

/-- Decidable adjacency instance for `setGraph α`. -/
scoped instance instDecidableRelSetGraphAdj (α : Type*) [DecidableEq α] :
    DecidableRel (setGraph α).Adj :=
  fun S T ↦ decidable_of_iff (S ≠ T ∧ ¬ Disjoint S.1 T.1) (setGraph_adj α S T).symm

/-- For every nonempty type `α`, the set-graph `setGraph α` is connected. -/
theorem setGraph_connected (α : Type*) [Nonempty α] : (setGraph α).Connected := by
  classical
  have : Nonempty (NonemptySubset α) :=
    ⟨⟨{Classical.arbitrary α}, Finset.singleton_nonempty _⟩⟩
  refine Connected.mk (fun S T ↦ ?_)
  by_cases hST : S = T
  · rw [hST]
  · let U : NonemptySubset α := ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩
    have hSU : (setGraph α).Reachable S U := by
      by_cases heq : S = U
      · rw [heq]
      · refine Adj.reachable ?_
        rw [setGraph_adj]
        refine ⟨heq, Finset.not_disjoint_iff.mpr ?_⟩
        obtain ⟨a, ha⟩ := S.2
        exact ⟨a, ha, Finset.mem_union_left T.1 ha⟩
    have hUT : (setGraph α).Reachable U T := by
      by_cases heq : U = T
      · rw [heq]
      · refine Adj.reachable ?_
        rw [setGraph_adj]
        refine ⟨heq, Finset.not_disjoint_iff.mpr ?_⟩
        obtain ⟨b, hb⟩ := T.2
        exact ⟨b, Finset.mem_union_right S.1 hb, hb⟩
    exact hSU.trans hUT

private lemma card_finset_disjoint_eq {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    (Finset.univ.filter fun T : Finset α ↦ Disjoint S T).card =
      2 ^ (Fintype.card α - S.card) := by
  let e : {T : Finset α // Disjoint S T} ≃ Finset {a : α // a ∉ S} :=
    { toFun := fun T ↦ T.1.subtype (fun a ↦ a ∉ S)
      invFun := fun U ↦ ⟨U.map (Function.Embedding.subtype _), Finset.disjoint_left.mpr
        fun a haS haU ↦ by
          obtain ⟨x, _, hxa⟩ := Finset.mem_map.mp haU
          simp only [Function.Embedding.coe_subtype] at hxa
          exact x.2 (hxa ▸ haS)⟩
      left_inv := fun T ↦ by
        ext a
        simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨Finset.disjoint_right.mp T.2 ha, ha⟩⟩
      right_inv := fun U ↦ by
        ext ⟨a, ha⟩
        simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨ha, hm⟩⟩ }
  have hcard1 : (Finset.univ.filter fun T : Finset α ↦ Disjoint S T).card =
      Fintype.card {T : Finset α // Disjoint S T} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e, Fintype.card_finset, Fintype.card_subtype_compl,
    Fintype.card_coe]

/-- Additive degree identity for any vertex `S` of `setGraph α` over a finite type `α`. -/
theorem setGraph_degree_add_eq {α : Type*} [Fintype α] [DecidableEq α] (S : NonemptySubset α) :
    (setGraph α).degree S + 2 ^ (Fintype.card α - S.1.card) + 1 = 2 ^ Fintype.card α := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let nbrs : Finset (Finset α) :=
    ((setGraph α).neighborFinset S).map ⟨Subtype.val, Subtype.val_injective⟩
  have hnbrs_eq : nbrs = Finset.univ.filter fun T : Finset α ↦
      T.Nonempty ∧ T ≠ S.1 ∧ ¬ Disjoint S.1 T := by
    ext T
    simp only [nbrs, Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset,
      setGraph_adj, Subtype.exists, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨T₀, hT₀ne, ⟨hne, hdisj⟩, rfl⟩
      exact ⟨hT₀ne, fun heq ↦ hne (Subtype.ext heq.symm), hdisj⟩
    · rintro ⟨hTne, hne, hdisj⟩
      exact ⟨T, hTne, ⟨fun heq ↦ hne (congrArg Subtype.val heq).symm, hdisj⟩, rfl⟩
  have hpart : (Finset.univ.filter fun T : Finset α ↦ Disjoint S.1 T) ∪ (nbrs ∪ {S.1}) =
      Finset.univ := by
    ext T
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hnbrs_eq,
      Finset.mem_singleton]
    by_cases hT0 : T = ∅
    · subst hT0; simp
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT0
      tauto
  have hdisj1 : Disjoint (Finset.univ.filter fun T : Finset α ↦ Disjoint S.1 T)
      (nbrs ∪ {S.1}) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rw [Finset.mem_filter] at hT1
    rw [Finset.mem_union, hnbrs_eq, Finset.mem_singleton] at hT2
    rcases hT2 with hT2 | rfl
    · rw [Finset.mem_filter] at hT2
      exact hT2.2.2.2 hT1.2
    · obtain ⟨a, ha⟩ := S.2
      exact Finset.disjoint_left.mp hT1.2 ha ha
  have hdisj2 : Disjoint nbrs {S.1} := by
    rw [Finset.disjoint_singleton_right, hnbrs_eq, Finset.mem_filter]
    exact fun h ↦ h.2.2.1 rfl
  have hsum := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    Finset.card_singleton, card_finset_disjoint_eq, Finset.card_univ, Fintype.card_finset] at hsum
  have hcard_nbrs : nbrs.card = ((setGraph α).neighborFinset S).card := Finset.card_map _
  omega

/-- Exact degree formula for any vertex `S` of `setGraph α`:
$\deg_{G_\alpha}(S) = 2^{|\alpha|} - 2^{|\alpha| - |S|} - 1$. -/
theorem setGraph_degree_eq {α : Type*} [Fintype α] [DecidableEq α] (S : NonemptySubset α) :
    (setGraph α).degree S = 2 ^ Fintype.card α - 2 ^ (Fintype.card α - S.1.card) - 1 := by
  have h := setGraph_degree_add_eq S
  omega

end

end SetGraph

section EdgeSetGraph

public section

/-- The **edge-set graph** $\mathscr{G}_G$ of a simple graph `G`: vertices are nonempty finite
subsets of edges of `G`, and two distinct vertices are adjacent if and only if some edge in one
subset is adjacent in `G` to some edge in the other subset. -/
def edgeSetGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (NonemptySubset G.edgeSet) where
  Adj S T := S ≠ T ∧ ∃ e ∈ S.1, ∃ f ∈ T.1, G.lineGraph.Adj e f
  symm.symm _ _ h := by
    obtain ⟨hne, e, he, f, hf, hadj⟩ := h
    exact ⟨hne.symm, f, hf, e, he, hadj.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `edgeSetGraph`. -/
theorem edgeSetGraph_def {V : Type*} (G : SimpleGraph V) :
    (edgeSetGraph G).Adj =
      fun S T : NonemptySubset G.edgeSet ↦ S ≠ T ∧ ∃ e ∈ S.1, ∃ f ∈ T.1, G.lineGraph.Adj e f := by
  unfold edgeSetGraph; rfl

/-- Characterization of adjacency in `edgeSetGraph G`. -/
@[simp, grind =]
theorem edgeSetGraph_adj {V : Type*} (G : SimpleGraph V) (S T : NonemptySubset G.edgeSet) :
    (edgeSetGraph G).Adj S T ↔ S ≠ T ∧ ∃ e ∈ S.1, ∃ f ∈ T.1, G.lineGraph.Adj e f :=
  Iff.rfl

/-- Vertex-incidence characterization of adjacency in `edgeSetGraph G`. -/
theorem edgeSetGraph_adj_iff_exists_vertex {V : Type*} (G : SimpleGraph V)
    (S T : NonemptySubset G.edgeSet) :
    (edgeSetGraph G).Adj S T ↔
      S ≠ T ∧ ∃ e ∈ S.1, ∃ f ∈ T.1, e ≠ f ∧ ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) := by
  simp [edgeSetGraph_adj, SimpleGraph.lineGraph_adj_iff_exists]

/-- Decidable adjacency instance for `edgeSetGraph G`. -/
scoped instance instDecidableRelEdgeSetGraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] : DecidableRel (edgeSetGraph G).Adj :=
  fun S T ↦
    decidable_of_iff
      (S ≠ T ∧ ∃ e ∈ S.1, ∃ f ∈ T.1, e ≠ f ∧
        Sym2.lift ⟨fun u₁ u₂ ↦ decide (u₁ ∈ (f : Sym2 V) ∨ u₂ ∈ (f : Sym2 V)),
          fun _ _ ↦ by simp [or_comm]⟩ (e : Sym2 V) = true)
      (by
        rw [edgeSetGraph_adj_iff_exists_vertex]
        refine and_congr_right fun _ ↦
          exists_congr fun e ↦ and_congr_right fun _ ↦
          exists_congr fun f ↦ and_congr_right fun _ ↦
          and_congr_right fun _ ↦ ?_
        rcases e with ⟨e_val, _⟩
        induction e_val using Sym2.ind with | _ u₁ u₂ =>
        simp [Sym2.mem_iff])

/-- Number of vertices in `edgeSetGraph G` in terms of `Fintype.card G.edgeSet`. -/
theorem edgeSetGraph_card_verts {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card (NonemptySubset G.edgeSet) = 2 ^ Fintype.card G.edgeSet - 1 :=
  card_nonemptySubset G.edgeSet

/-- Number of vertices in `edgeSetGraph G` in terms of `G.edgeFinset.card`. -/
theorem edgeSetGraph_card_verts_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card (NonemptySubset G.edgeSet) = 2 ^ G.edgeFinset.card - 1 := by
  rw [edgeSetGraph_card_verts, ← G.edgeFinset_card]

/-- Whenever `G` has at least one edge, `edgeSetGraph G` has an odd number of vertices. -/
theorem odd_card_edgeSetGraph {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (_ : Nonempty G.edgeSet) : Odd (Fintype.card (NonemptySubset G.edgeSet)) :=
  odd_card_nonemptySubset G.edgeSet

/-- The edge-set graph of the edgeless graph `⊥` has an empty vertex type. -/
theorem edgeSetGraph_bot_isEmpty (V : Type*) :
    IsEmpty (NonemptySubset (⊥ : SimpleGraph V).edgeSet) := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨e, _⟩ := S.2
  have he := e.2
  simp at he

/-- The finset of edges of `G` adjacent in `G.lineGraph` to at least one edge in `S`. -/
noncomputable def lineNeighborFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Finset G.edgeSet) : Finset G.edgeSet := by
  classical exact Finset.univ.filter fun f ↦ ∃ e ∈ S, G.lineGraph.Adj e f

/-- Definitional expansion of `lineNeighborFinset`. -/
theorem lineNeighborFinset_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Finset G.edgeSet) :
    lineNeighborFinset G S = by
      classical exact Finset.univ.filter fun f ↦ ∃ e ∈ S, G.lineGraph.Adj e f := by
  unfold lineNeighborFinset; rfl

/-- Membership characterization for `lineNeighborFinset`. -/
@[simp, grind =]
theorem mem_lineNeighborFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Finset G.edgeSet) (f : G.edgeSet) :
    f ∈ lineNeighborFinset G S ↔ ∃ e ∈ S, G.lineGraph.Adj e f := by
  classical simp [lineNeighborFinset]

/-- Monotonicity of `lineNeighborFinset`. -/
theorem lineNeighborFinset_mono {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {S T : Finset G.edgeSet} (h : S ⊆ T) :
    lineNeighborFinset G S ⊆ lineNeighborFinset G T := fun _ hf ↦
  let ⟨e, he, hadj⟩ := (mem_lineNeighborFinset G S _).mp hf
  (mem_lineNeighborFinset G T _).mpr ⟨e, h he, hadj⟩

/-- The neighborhood of a singleton `{e}` in `G.lineGraph` equals `lineNeighborFinset G {e}`. -/
theorem lineNeighborFinset_singleton {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.lineGraph.Adj] (e : G.edgeSet) :
    lineNeighborFinset G {e} = G.lineGraph.neighborFinset e := by
  ext f
  simp [SimpleGraph.mem_neighborFinset]

/-- Additive degree identity for any vertex `S` of `edgeSetGraph G`. -/
theorem edgeSetGraph_degree_add_eq {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] (S : NonemptySubset G.edgeSet) :
    (edgeSetGraph G).degree S +
        2 ^ (Fintype.card G.edgeSet - (lineNeighborFinset G S.1).card) +
        (if Disjoint S.1 (lineNeighborFinset G S.1) then 0 else 1) =
      2 ^ Fintype.card G.edgeSet := by
  classical
  let N : Finset G.edgeSet := lineNeighborFinset G S.1
  have hcard_deg : (edgeSetGraph G).degree S =
      (Finset.univ.filter fun T : Finset G.edgeSet ↦
        T.Nonempty ∧ T ≠ S.1 ∧ ¬ Disjoint N T).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun T _ ↦ T.1) (fun T hT ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun T hT ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset, edgeSetGraph_adj] at hT
      obtain ⟨hne, e, heS, f, hfT, hadj⟩ := hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2, fun h ↦ hne (Subtype.ext h.symm), ?_⟩
      exact Finset.not_disjoint_iff.mpr
        ⟨f, (mem_lineNeighborFinset G S.1 f).mpr ⟨e, heS, hadj⟩, hfT⟩
    · obtain ⟨_, hTne, hne, hnd⟩ := Finset.mem_filter.mp hT
      obtain ⟨f, hfN, hfT⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨e, heS, hadj⟩ := (mem_lineNeighborFinset G S.1 f).mp hfN
      refine ⟨⟨T, hTne⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, edgeSetGraph_adj]
      exact ⟨fun h ↦ hne (congrArg Subtype.val h).symm, e, heS, f, hfT, hadj⟩
  have hpart : (Finset.univ.filter fun T : Finset G.edgeSet ↦ Disjoint N T) ∪
      (Finset.univ.filter fun T : Finset G.edgeSet ↦ T.Nonempty ∧ T ≠ S.1 ∧ ¬ Disjoint N T) ∪
      (if Disjoint S.1 N then ∅ else {S.1}) = Finset.univ := by
    ext T
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hT0 : T = ∅
    · subst hT0; simp
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT0
      by_cases hTS : T = S.1
      · subst hTS
        by_cases hSN : Disjoint S.1 N
        · simp [hSN, hSN.symm]
        · simp [hSN]
      · by_cases hNT : Disjoint N T
        · simp [hNT]
        · simp [hTne, hTS, hNT]
  have hdisj12 : Disjoint (Finset.univ.filter fun T : Finset G.edgeSet ↦ Disjoint N T)
      (Finset.univ.filter fun T : Finset G.edgeSet ↦ T.Nonempty ∧ T ≠ S.1 ∧ ¬ Disjoint N T) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2
  have hdisj123 : Disjoint
      ((Finset.univ.filter fun T : Finset G.edgeSet ↦ Disjoint N T) ∪
        (Finset.univ.filter fun T : Finset G.edgeSet ↦ T.Nonempty ∧ T ≠ S.1 ∧ ¬ Disjoint N T))
      (if Disjoint S.1 N then ∅ else {S.1}) := by
    rw [Finset.disjoint_right]
    intro T hT
    by_cases hSN : Disjoint S.1 N
    · simp [hSN] at hT
    · simp only [hSN, ↓reduceIte, Finset.mem_singleton] at hT
      subst hT
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_and, not_not]
      exact ⟨fun hd ↦ absurd hd.symm hSN, fun _ hne _ ↦ absurd rfl hne⟩
  have hsum := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12,
    card_finset_disjoint_eq, Finset.card_univ, Fintype.card_finset] at hsum
  have hcard_ite : (if Disjoint S.1 N then (∅ : Finset (Finset G.edgeSet)) else {S.1}).card =
      if Disjoint S.1 (lineNeighborFinset G S.1) then 0 else 1 := by
    split_ifs <;> simp
  rw [hcard_ite, ← hcard_deg] at hsum
  change 2 ^ (Fintype.card G.edgeSet - N.card) + (edgeSetGraph G).degree S +
      (if Disjoint S.1 (lineNeighborFinset G S.1) then 0 else 1) =
    2 ^ Fintype.card G.edgeSet at hsum
  have hsum' : 2 ^ (Fintype.card G.edgeSet - (lineNeighborFinset G S.1).card) +
      (edgeSetGraph G).degree S +
      (if Disjoint S.1 (lineNeighborFinset G S.1) then 0 else 1) =
      2 ^ Fintype.card G.edgeSet := hsum
  omega

/-- Exact degree formula for any vertex `S` of `edgeSetGraph G`. -/
theorem edgeSetGraph_degree_eq {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] (S : NonemptySubset G.edgeSet) :
    (edgeSetGraph G).degree S =
      2 ^ Fintype.card G.edgeSet -
        2 ^ (Fintype.card G.edgeSet - (lineNeighborFinset G S.1).card) -
        (if Disjoint S.1 (lineNeighborFinset G S.1) then 0 else 1) := by
  have h := edgeSetGraph_degree_add_eq G S
  omega

/-- Every edge of a connected graph with at least two edges shares a vertex with another edge. -/
theorem exists_lineGraph_adj_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Nat.card G.edgeSet) (e : G.edgeSet) :
    ∃ f : G.edgeSet, G.lineGraph.Adj e f := by
  classical
  have hfin : Finite G.edgeSet := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hlt : 1 < Fintype.card G.edgeSet := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨f, hfe⟩ := Fintype.exists_ne_of_one_lt_card hlt e
  by_cases hadj : G.lineGraph.Adj e f
  · exact ⟨f, hadj⟩
  · rcases e with ⟨e_val, he_mem⟩
    induction e_val using Sym2.ind with | _ u v =>
    rcases f with ⟨f_val, hf_mem⟩
    induction f_val using Sym2.ind with | _ a b =>
    have hu_not : u ∉ s(a, b) :=
      fun hu ↦ hadj (lineGraph_adj_iff_exists.mpr ⟨hfe.symm, u, by simp, hu⟩)
    have hv_not : v ∉ s(a, b) :=
      fun hv ↦ hadj (lineGraph_adj_iff_exists.mpr ⟨hfe.symm, v, by simp, hv⟩)
    have hau : a ∉ ({u, v} : Set V) := by
      rintro (rfl | rfl)
      · exact hu_not (by simp)
      · exact hv_not (by simp)
    obtain ⟨w⟩ := hconn u a
    obtain ⟨d, _, hd1, hd2⟩ := w.exists_boundary_dart ({u, v} : Set V) (by simp) hau
    refine ⟨⟨d.edge, d.adj⟩, lineGraph_adj_iff_exists.mpr ⟨?_, d.fst, ?_, ?_⟩⟩
    · intro heq
      have heq_val : d.edge = s(u, v) := (congrArg Subtype.val heq).symm
      have hds : d.snd ∈ d.edge := Sym2.mem_mk_right d.fst d.snd
      have hmem : d.snd ∈ s(u, v) := heq_val ▸ hds
      exact hd2 (by simpa [Sym2.mem_iff] using hmem)
    · simpa [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_iff] using hd1
    · exact Sym2.mem_mk_left d.fst d.snd

/-- For every connected graph `G` with at least one edge, `edgeSetGraph G` is connected. -/
theorem edgeSetGraph_connected {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet]
    (hconn : G.Connected) (_ : Nonempty G.edgeSet) : (edgeSetGraph G).Connected := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  by_cases hle : Fintype.card G.edgeSet ≤ 1
  · have hcard : Fintype.card G.edgeSet = 1 := le_antisymm hle Fintype.card_pos
    have hverts : Fintype.card (NonemptySubset G.edgeSet) = 1 := by
      rw [edgeSetGraph_card_verts, hcard]; norm_num
    have hsub : Subsingleton (NonemptySubset G.edgeSet) :=
      Fintype.card_le_one_iff_subsingleton.mp hverts.le
    have : Nonempty (NonemptySubset G.edgeSet) := ⟨⟨Finset.univ, Finset.univ_nonempty⟩⟩
    exact Connected.mk fun S T ↦ by rw [hsub.elim S T]
  · have h2 : 2 ≤ Nat.card G.edgeSet := by rw [Nat.card_eq_fintype_card]; omega
    let U : NonemptySubset G.edgeSet := ⟨Finset.univ, Finset.univ_nonempty⟩
    have huniv : (edgeSetGraph G).IsUniversal U := by
      intro S hSU
      rw [edgeSetGraph_adj]
      refine ⟨hSU, ?_⟩
      obtain ⟨e, heS⟩ := S.2
      obtain ⟨f, hadj⟩ := exists_lineGraph_adj_of_connected hconn h2 e
      exact ⟨f, Finset.mem_univ f, e, heS, hadj.symm⟩
    exact Connected.of_isUniversal huniv

end

end EdgeSetGraph

section EdgeDegrees

public section

/-- The **edge-degree** $d_{G(v)}(e)$ of an edge `e` at an incident vertex `v`: the number of
edges of `G` incident with `v` other than `e`. -/
def edgeDegreeAt {V : Type*} (G : SimpleGraph V) [DecidableEq V] (v : V)
    [Fintype (G.neighborSet v)] (e : Sym2 V) : ℕ :=
  ((G.incidenceFinset v).erase e).card

/-- Definitional expansion of `edgeDegreeAt`. -/
theorem edgeDegreeAt_def {V : Type*} (G : SimpleGraph V) [DecidableEq V] (v : V)
    [Fintype (G.neighborSet v)] (e : Sym2 V) :
    edgeDegreeAt G v e = ((G.incidenceFinset v).erase e).card := by
  unfold edgeDegreeAt; rfl

/-- When `e` is an edge of `G` incident with `v`, `edgeDegreeAt G v e = G.degree v - 1`. -/
@[simp]
theorem edgeDegreeAt_eq_degree_sub_one {V : Type*} (G : SimpleGraph V) [DecidableEq V] (v : V)
    [Fintype (G.neighborSet v)] {e : Sym2 V} (he : e ∈ G.incidenceSet v) :
    edgeDegreeAt G v e = G.degree v - 1 := by
  rw [edgeDegreeAt_def, Finset.card_erase_of_mem (G.mem_incidenceFinset.mpr he),
    G.card_incidenceFinset_eq_degree]

/-- The **general edge-degree** $d_G(e)$ of an edge `e : G.edgeSet`: the number of edges of `G`
adjacent to `e`, i.e., `G.lineGraph.degree e`. -/
noncomputable def edgeDegree {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (e : G.edgeSet) : ℕ := by
  classical exact G.lineGraph.degree e

/-- Definitional expansion of `edgeDegree`. -/
theorem edgeDegree_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.lineGraph.Adj] (e : G.edgeSet) :
    edgeDegree G e = G.lineGraph.degree e := by
  classical
  simp [edgeDegree, SimpleGraph.degree, SimpleGraph.neighborFinset]

/-- For an edge `s(u, v)` of `G`, its general edge-degree equals the sum of its endpoint
edge-degrees `edgeDegreeAt G u s(u, v) + edgeDegreeAt G v s(u, v)`. -/
theorem edgeDegree_mk {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (huv : G.Adj u v) :
    edgeDegree G ⟨s(u, v), huv⟩ =
      edgeDegreeAt G u s(u, v) + edgeDegreeAt G v s(u, v) := by
  classical
  rw [edgeDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree, edgeDegreeAt_def,
    edgeDegreeAt_def]
  have hdisj : Disjoint ((G.incidenceFinset u).erase s(u, v))
      ((G.incidenceFinset v).erase s(u, v)) := by
    rw [Finset.disjoint_left]
    intro f hfu hfv
    rw [Finset.mem_erase, G.mem_incidenceFinset] at hfu hfv
    rcases hfu with ⟨hne, _, huf⟩
    rcases hfv with ⟨_, _, hvf⟩
    apply hne
    induction f using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp huf with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hvf with rfl | rfl
    · exact absurd rfl huv.ne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv.ne
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_bij (fun f _ ↦ f.1) (fun f hf ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun f hf ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists] at hf
    obtain ⟨hne, w, hwe, hwf⟩ := hf
    have hne' : f.1 ≠ s(u, v) := fun h ↦ hne (Subtype.ext h.symm)
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hne', G.mem_incidenceFinset.mpr ⟨f.2, hwf⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hne', G.mem_incidenceFinset.mpr ⟨f.2, hwf⟩⟩)
  · rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase, G.mem_incidenceFinset,
      G.mem_incidenceFinset] at hf
    rcases hf with ⟨hne, hf_mem, huf⟩ | ⟨hne, hf_mem, hvf⟩
    · refine ⟨⟨f, hf_mem⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists]
      exact ⟨fun h ↦ hne (congrArg Subtype.val h).symm, u, by simp, huf⟩
    · refine ⟨⟨f, hf_mem⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists]
      exact ⟨fun h ↦ hne (congrArg Subtype.val h).symm, v, by simp, hvf⟩

/-- For an edge `s(u, v)` of `G`, `edgeDegree G ⟨s(u, v), huv⟩ = G.degree u + G.degree v - 2`. -/
theorem edgeDegree_mk_eq_add_sub_two {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (huv : G.Adj u v) :
    edgeDegree G ⟨s(u, v), huv⟩ = G.degree u + G.degree v - 2 := by
  classical
  have h1 : 1 ≤ G.degree u := huv.degree_pos_left
  have h2 : 1 ≤ G.degree v := huv.degree_pos_right
  rw [edgeDegree_mk G huv,
    edgeDegreeAt_eq_degree_sub_one G u ⟨G.mem_edgeSet.mpr huv, by simp⟩,
    edgeDegreeAt_eq_degree_sub_one G v ⟨G.mem_edgeSet.mpr huv, by simp⟩]
  omega

/-- The **edge-degree of a vertex** $d_{G(e)}(v) = \sum_{e \to v} d_{G(v)}(e)$. -/
def vertexEdgeDegree {V : Type*} (G : SimpleGraph V) [DecidableEq V] (v : V)
    [Fintype (G.neighborSet v)] : ℕ :=
  ∑ e ∈ G.incidenceFinset v, edgeDegreeAt G v e

/-- Definitional expansion of `vertexEdgeDegree`. -/
theorem vertexEdgeDegree_def {V : Type*} (G : SimpleGraph V) [DecidableEq V] (v : V)
    [Fintype (G.neighborSet v)] :
    vertexEdgeDegree G v = ∑ e ∈ G.incidenceFinset v, edgeDegreeAt G v e := by
  unfold vertexEdgeDegree; rfl

/-- Closed form for `vertexEdgeDegree`: $d_{G(e)}(v) = d_G(v) (d_G(v) - 1)$. -/
@[simp]
theorem vertexEdgeDegree_eq {V : Type*} (G : SimpleGraph V) [DecidableEq V] (v : V)
    [Fintype (G.neighborSet v)] :
    vertexEdgeDegree G v = G.degree v * (G.degree v - 1) := by
  rw [vertexEdgeDegree_def]
  have hcongr : ∑ e ∈ G.incidenceFinset v, edgeDegreeAt G v e =
      ∑ _ ∈ G.incidenceFinset v, (G.degree v - 1) :=
    Finset.sum_congr rfl fun e he ↦
      edgeDegreeAt_eq_degree_sub_one G v (G.mem_incidenceFinset.mp he)
  rw [hcongr, Finset.sum_const, G.card_incidenceFinset_eq_degree, smul_eq_mul]

/-- The **total edge-degree** $d^t_{G(e)}(G) = \sum_{v \in V(G)} d_{G(e)}(v)$ of a finite graph
`G`. -/
def totalEdgeDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, vertexEdgeDegree G v

/-- Definitional expansion of `totalEdgeDegree`. -/
theorem totalEdgeDegree_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    totalEdgeDegree G = ∑ v : V, vertexEdgeDegree G v := by
  unfold totalEdgeDegree; rfl

/-- Closed form for `totalEdgeDegree` in terms of vertex degrees. -/
theorem totalEdgeDegree_eq_sum_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    totalEdgeDegree G = ∑ v : V, G.degree v * (G.degree v - 1) := by
  rw [totalEdgeDegree_def]
  exact Finset.sum_congr rfl fun v _ ↦ vertexEdgeDegree_eq G v

/-- Total edge-degree equals the sum of general edge-degrees over all edges of `G`. -/
theorem totalEdgeDegree_eq_sum_edgeDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalEdgeDegree G = ∑ e : G.edgeSet, edgeDegree G e := by
  classical
  rw [totalEdgeDegree_def]
  simp_rw [vertexEdgeDegree_def, G.incidenceFinset_eq_filter]
  have hswap : ∑ v : V, ∑ e ∈ G.edgeFinset.filter (fun e ↦ v ∈ e), edgeDegreeAt G v e =
      ∑ e ∈ G.edgeFinset, ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ e), edgeDegreeAt G v e := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_coe_sort G.edgeFinset]
  let eqv : G.edgeFinset ≃ G.edgeSet :=
    { toFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mp e.2⟩
      invFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mpr e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp eqv (fun e : G.edgeSet ↦ edgeDegree G e)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases e with ⟨e_val, he_mem⟩
  have he_set : e_val ∈ G.edgeSet := G.mem_edgeFinset.mp he_mem
  induction e_val using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he_set
  have hfilt : Finset.univ.filter (fun w : V ↦ w ∈ s(u, v)) = {u, v} := by
    ext w
    simp [Sym2.mem_iff]
  rw [hfilt, Finset.sum_pair huv.ne]
  exact (edgeDegree_mk G huv).symm

end

end EdgeDegrees

section ConnectedEdgeDomination

public section

/-- The **edge-induced subgraph** $\langle X \rangle$ of `G` on the vertex set of endpoints of
edges in `X : Set (Sym2 V)`. -/
def edgeInducedGraph {V : Type*} (G : SimpleGraph V) (X : Set (Sym2 V)) :
    SimpleGraph {v : V // ∃ e ∈ X, v ∈ e} where
  Adj u v := s(u.1, v.1) ∈ X ∧ G.Adj u.1 v.1
  symm.symm _ _ h := ⟨by simpa [Sym2.eq_swap] using h.1, h.2.symm⟩
  loopless.irrefl _ h := G.irrefl h.2

/-- Characterization of adjacency in `edgeInducedGraph G X`. -/
@[simp, grind =]
theorem edgeInducedGraph_adj {V : Type*} (G : SimpleGraph V) (X : Set (Sym2 V))
    (u v : {v : V // ∃ e ∈ X, v ∈ e}) :
    (edgeInducedGraph G X).Adj u v ↔ s(u.1, v.1) ∈ X ∧ G.Adj u.1 v.1 := Iff.rfl

/-- A set `X : Set (Sym2 V)` is a **connected edge dominating set** of `G` if `X` is an edge
dominating set of `G` and its edge-induced subgraph `edgeInducedGraph G X` is connected. -/
def IsConnectedEdgeDominatingSet {V : Type*} (G : SimpleGraph V) (X : Set (Sym2 V)) : Prop :=
  G.IsEdgeDominatingSet X ∧ (edgeInducedGraph G X).Connected

/-- Definitional expansion of `IsConnectedEdgeDominatingSet`. -/
theorem isConnectedEdgeDominatingSet_def {V : Type*} (G : SimpleGraph V) (X : Set (Sym2 V)) :
    IsConnectedEdgeDominatingSet G X =
      (G.IsEdgeDominatingSet X ∧ (edgeInducedGraph G X).Connected) := by
  unfold IsConnectedEdgeDominatingSet; rfl

/-- Characterization of `IsConnectedEdgeDominatingSet`. -/
theorem isConnectedEdgeDominatingSet_iff {V : Type*} (G : SimpleGraph V) (X : Set (Sym2 V)) :
    IsConnectedEdgeDominatingSet G X ↔
      G.IsEdgeDominatingSet X ∧ (edgeInducedGraph G X).Connected := Iff.rfl

/-- Every connected edge dominating set is nonempty. -/
theorem IsConnectedEdgeDominatingSet.nonempty {V : Type*} {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hX : IsConnectedEdgeDominatingSet G X) : X.Nonempty := by
  obtain ⟨_, e, he, _⟩ := hX.2.nonempty
  exact ⟨e, he⟩

private lemma edgeInducedGraph_adj_of_endpoints {V : Type*} {G : SimpleGraph V}
    {X : Set (Sym2 V)} {e : Sym2 V} (heX : e ∈ X) (heG : e ∈ G.edgeSet)
    {x y : {v : V // ∃ f ∈ X, v ∈ f}} (hne : x ≠ y)
    (hx : x.1 ∈ e) (hy : y.1 ∈ e) : (edgeInducedGraph G X).Adj x y := by
  rw [edgeInducedGraph_adj]
  have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
  have heq : s(x.1, y.1) = e := by
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hx with h1 | h1 <;>
      rcases Sym2.mem_iff.mp hy with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) hne'
  have hadj : G.Adj x.1 y.1 := by
    rw [← G.mem_edgeSet, heq]
    exact heG
  exact ⟨heq ▸ heX, hadj⟩

private lemma lineGraph_induce_reachable_of_edgeInducedWalk {V : Type*} {G : SimpleGraph V}
    {X : Set (Sym2 V)} {x y : {v : V // ∃ e ∈ X, v ∈ e}}
    (p : (edgeInducedGraph G X).Walk x y) :
    ∀ (ex ey : {e : G.edgeSet | (e : Sym2 V) ∈ X}),
      x.1 ∈ (ex.1 : Sym2 V) → y.1 ∈ (ey.1 : Sym2 V) →
      (G.lineGraph.induce {e : G.edgeSet | (e : Sym2 V) ∈ X}).Reachable ex ey := by
  induction p with
  | @nil z =>
    intro ex ey hx hy
    by_cases heq : ex = ey
    · rw [heq]
    · refine Adj.reachable ?_
      rw [SimpleGraph.induce_adj, SimpleGraph.lineGraph_adj_iff_exists]
      exact ⟨fun h ↦ heq (Subtype.ext h), z.1, hx, hy⟩
  | @cons a b _ hab _ ih =>
    intro ex ey ha hc
    let eb : {e : G.edgeSet | (e : Sym2 V) ∈ X} := ⟨⟨s(a.1, b.1), hab.2⟩, hab.1⟩
    have ha_eb : (G.lineGraph.induce {e : G.edgeSet | (e : Sym2 V) ∈ X}).Reachable ex eb := by
      by_cases heq : ex = eb
      · rw [heq]
      · refine Adj.reachable ?_
        rw [SimpleGraph.induce_adj, SimpleGraph.lineGraph_adj_iff_exists]
        exact ⟨fun h ↦ heq (Subtype.ext h), a.1, ha, by simp [eb]⟩
    exact ha_eb.trans (ih eb ey (by simp [eb]) hc)

private lemma edgeInduced_reachable_of_lineGraph_walk {V : Type*} {G : SimpleGraph V}
    {X : Set (Sym2 V)} {ex ey : {e : G.edgeSet | (e : Sym2 V) ∈ X}}
    (p : (G.lineGraph.induce {e : G.edgeSet | (e : Sym2 V) ∈ X}).Walk ex ey) :
    ∀ (xu yv : {v : V // ∃ e ∈ X, v ∈ e}),
      xu.1 ∈ (ex.1 : Sym2 V) → yv.1 ∈ (ey.1 : Sym2 V) →
      (edgeInducedGraph G X).Reachable xu yv := by
  induction p with
  | @nil ex₀ =>
    intro xu yv hxu hyu
    by_cases heq : xu = yv
    · rw [heq]
    · exact Adj.reachable (edgeInducedGraph_adj_of_endpoints ex₀.2 ex₀.1.2 heq hxu hyu)
  | @cons ex₁ ez _ hadj _ ih =>
    intro xu yv hxu hyv
    rw [SimpleGraph.induce_adj, SimpleGraph.lineGraph_adj_iff_exists] at hadj
    obtain ⟨_, z, hz_ex, hz_ez⟩ := hadj
    let xz : {v : V // ∃ e ∈ X, v ∈ e} := ⟨z, ex₁.1.1, ex₁.2, hz_ex⟩
    have h1 : (edgeInducedGraph G X).Reachable xu xz := by
      by_cases heq : xu = xz
      · rw [heq]
      · exact Adj.reachable (edgeInducedGraph_adj_of_endpoints ex₁.2 ex₁.1.2 heq hxu hz_ex)
    exact h1.trans (ih xz yv hz_ez hyv)

/-- Equivalence between connectivity of `edgeInducedGraph G X` and connectivity of the induced
subgraph `(G.lineGraph).induce {e : G.edgeSet | (e : Sym2 V) ∈ X}` for `X ⊆ G.edgeSet`. -/
theorem edgeInducedGraph_connected_iff_lineGraph_induce {V : Type*} {G : SimpleGraph V}
    {X : Set (Sym2 V)} (hX : X ⊆ G.edgeSet) :
    (edgeInducedGraph G X).Connected ↔
      (G.lineGraph.induce {e : G.edgeSet | (e : Sym2 V) ∈ X}).Connected := by
  constructor
  · intro hconn
    have hne : Nonempty {e : G.edgeSet | (e : Sym2 V) ∈ X} := by
      obtain ⟨_, e, he, _⟩ := hconn.nonempty
      exact ⟨⟨⟨e, hX he⟩, he⟩⟩
    refine Connected.mk (fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ ?_)
    obtain ⟨u₁, u₂, hu⟩ : ∃ u₁ u₂ : V, e₁.1 = s(u₁, u₂) := by
      induction e₁.1 using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    obtain ⟨v₁, v₂, hv⟩ : ∃ v₁ v₂ : V, e₂.1 = s(v₁, v₂) := by
      induction e₂.1 using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    let su₁ : {v : V // ∃ e ∈ X, v ∈ e} := ⟨u₁, e₁.1, he₁, by rw [hu]; simp⟩
    let sv₁ : {v : V // ∃ e ∈ X, v ∈ e} := ⟨v₁, e₂.1, he₂, by rw [hv]; simp⟩
    obtain ⟨w⟩ := hconn su₁ sv₁
    exact lineGraph_induce_reachable_of_edgeInducedWalk w ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
      (by rw [hu]; simp [su₁]) (by rw [hv]; simp [sv₁])
  · intro hconn
    have hne : Nonempty {v : V // ∃ e ∈ X, v ∈ e} := by
      obtain ⟨e, he⟩ := hconn.nonempty
      induction he_val : e.1 using Sym2.ind with | _ a b =>
      exact ⟨⟨a, e.1, he, by rw [he_val]; simp⟩⟩
    refine Connected.mk (fun ⟨u, e₁, he₁, hue₁⟩ ⟨v, e₂, he₂, hve₂⟩ ↦ ?_)
    obtain ⟨w⟩ := hconn ⟨⟨e₁, hX he₁⟩, he₁⟩ ⟨⟨e₂, hX he₂⟩, he₂⟩
    exact edgeInduced_reachable_of_lineGraph_walk w
      ⟨u, e₁, he₁, hue₁⟩ ⟨v, e₂, he₂, hve₂⟩ hue₁ hve₂

/-- Connected-edge-domination equivalence with induced connectivity in the line graph. -/
theorem isConnectedEdgeDominatingSet_iff_lineGraph_connected {V : Type*} {G : SimpleGraph V}
    {X : Set (Sym2 V)} :
    IsConnectedEdgeDominatingSet G X ↔
      G.IsEdgeDominatingSet X ∧
        (G.lineGraph.induce {e : G.edgeSet | (e : Sym2 V) ∈ X}).Connected := by
  refine ⟨fun h ↦ ⟨h.1, (edgeInducedGraph_connected_iff_lineGraph_induce h.1.1).mp h.2⟩,
    fun h ↦ ⟨h.1, (edgeInducedGraph_connected_iff_lineGraph_induce h.1.1).mpr h.2⟩⟩

/-- For any connected graph `G` with at least one edge, the full edge set `G.edgeSet` is a
connected edge dominating set of `G`. -/
theorem isConnectedEdgeDominatingSet_edgeSet {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G.edgeSet.Nonempty) :
    IsConnectedEdgeDominatingSet G G.edgeSet := by
  refine ⟨G.isEdgeDominatingSet_edgeSet, ?_⟩
  have hne' : Nonempty {v : V // ∃ e ∈ G.edgeSet, v ∈ e} := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ a b => exact ⟨⟨a, s(a, b), he, by simp⟩⟩
  refine Connected.mk (fun u v ↦ ?_)
  obtain ⟨w⟩ := hconn u.1 v.1
  have hlift : ∀ {a b : V} (p : G.Walk a b)
      (ha : ∃ e ∈ G.edgeSet, a ∈ e) (hb : ∃ e ∈ G.edgeSet, b ∈ e),
      (edgeInducedGraph G G.edgeSet).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact Reachable.refl _
    | @cons x y z hxy p' ih =>
      intro hx hz
      have hy : ∃ e ∈ G.edgeSet, y ∈ e := ⟨s(x, y), G.mem_edgeSet.mpr hxy, by simp⟩
      have h1 : (edgeInducedGraph G G.edgeSet).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        rw [edgeInducedGraph_adj]; exact ⟨G.mem_edgeSet.mpr hxy, hxy⟩
      exact h1.reachable.trans (ih hy hz)
  exact hlift w u.2 v.2

/-- The **connected edge domination number** (CED-number) of `G`: the minimum cardinality of a
connected edge dominating set of `G`. -/
noncomputable def cedNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ X : Finset (Sym2 V),
    IsConnectedEdgeDominatingSet G (X : Set (Sym2 V)) ∧ X.card = k}

/-- Definitional expansion of `cedNumber`. -/
theorem cedNumber_def {V : Type*} (G : SimpleGraph V) :
    cedNumber G = sInf {k : ℕ | ∃ X : Finset (Sym2 V),
      IsConnectedEdgeDominatingSet G (X : Set (Sym2 V)) ∧ X.card = k} := by
  unfold cedNumber; rfl

/-- Upper bound on `cedNumber G` from any finite connected edge dominating set. -/
theorem cedNumber_le_of_isConnectedEdgeDominatingSet {V : Type*} {G : SimpleGraph V}
    {X : Finset (Sym2 V)} (hX : IsConnectedEdgeDominatingSet G (X : Set (Sym2 V))) :
    cedNumber G ≤ X.card :=
  Nat.sInf_le ⟨X, hX, rfl⟩

/-- Every finite connected graph with at least one edge admits a connected edge dominating finset
achieving `cedNumber G`. -/
theorem exists_isConnectedEdgeDominatingSet_card_eq_cedNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hne : G.edgeSet.Nonempty) :
    ∃ X : Finset (Sym2 V),
      IsConnectedEdgeDominatingSet G (X : Set (Sym2 V)) ∧ X.card = cedNumber G := by
  classical
  have := Fintype.ofFinite V
  have hced : IsConnectedEdgeDominatingSet G (G.edgeFinset : Set (Sym2 V)) := by
    simpa [G.coe_edgeFinset] using isConnectedEdgeDominatingSet_edgeSet hconn hne
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ X : Finset (Sym2 V),
      IsConnectedEdgeDominatingSet G (X : Set (Sym2 V)) ∧ X.card = k})
    ⟨G.edgeFinset.card, G.edgeFinset, hced, rfl⟩

/-- The **connected edge domination index** (CED-index) $\mathfrak{E}(G)$ of a graph `G`: the
number of minimum-cardinality connected edge dominating finsets of `G`. -/
noncomputable def cedIndex {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {X : Finset (Sym2 V) //
    IsConnectedEdgeDominatingSet G (X : Set (Sym2 V)) ∧ X.card = cedNumber G}

/-- Definitional expansion of `cedIndex`. -/
theorem cedIndex_def {V : Type*} (G : SimpleGraph V) :
    cedIndex G = Nat.card {X : Finset (Sym2 V) //
      IsConnectedEdgeDominatingSet G (X : Set (Sym2 V)) ∧ X.card = cedNumber G} := by
  unfold cedIndex; rfl

/-- `Finset.card` characterization of `cedIndex G` for finite graphs. -/
theorem cedIndex_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    cedIndex G = by
      classical
      exact (G.edgeFinset.powerset.filter fun X : Finset (Sym2 V) ↦
        IsConnectedEdgeDominatingSet G (X : Set (Sym2 V)) ∧ X.card = cedNumber G).card := by
  classical
  rw [cedIndex_def, Nat.card_eq_fintype_card]
  symm
  refine Finset.card_bij (fun X hX ↦ ⟨X, (Finset.mem_filter.mp hX).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨X, hX⟩ _ ↦ ?_)
  refine ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hX⟩, rfl⟩
  intro e he
  exact G.mem_edgeFinset.mpr (hX.1.1.1 he)

/-- The number $\mathfrak{M}(\mathscr{G}_G)$ of vertices in `edgeSetGraph G` attaining the
maximum degree $\Delta(\mathscr{G}_G)$. -/
noncomputable def maxDegCount {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] : ℕ := by
  classical
  exact (Finset.univ.filter fun v : NonemptySubset G.edgeSet ↦
    (edgeSetGraph G).degree v = (edgeSetGraph G).maxDegree).card

/-- Definitional expansion of `maxDegCount`. -/
theorem maxDegCount_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel (edgeSetGraph G).Adj] :
    maxDegCount G = (Finset.univ.filter fun v : NonemptySubset G.edgeSet ↦
      (edgeSetGraph G).degree v = (edgeSetGraph G).maxDegree).card := by
  unfold maxDegCount
  convert rfl

/-- Non-vacuity witness: `pathGraph 4` satisfies the standing hypotheses (finite, nonempty,
connected, nonempty edge set) and has a connected edge dominating set of size `1`. -/
theorem nonvacuity_edgeSetGraph_standing :
    (pathGraph 4).Connected ∧ (pathGraph 4).edgeFinset.Nonempty ∧
      IsConnectedEdgeDominatingSet (pathGraph 4)
        ({s((1 : Fin 4), (2 : Fin 4))} : Set (Sym2 (Fin 4))) := by
  have hadj01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have hadj12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  refine ⟨connected_pathGraph.mpr (by decide), ⟨s(0, 1), by simpa using hadj01⟩, ?_⟩
  refine ⟨⟨by simpa using hadj12, fun e he ↦ ?_⟩, ?_⟩
  · induction e using Sym2.ind with | _ a b =>
    have hab : (pathGraph 4).Adj a b := he
    rw [pathGraph_adj] at hab
    refine ⟨s(1, 2), rfl, ?_⟩
    by_cases ha1 : a = 1
    · exact ⟨1, by simp [ha1], by simp⟩
    · by_cases ha2 : a = 2
      · exact ⟨2, by simp [ha2], by simp⟩
      · by_cases hb1 : b = 1
        · exact ⟨1, by simp [hb1], by simp⟩
        · by_cases hb2 : b = 2
          · exact ⟨2, by simp [hb2], by simp⟩
          · exfalso; omega
  · have : Nonempty {w : Fin 4 // ∃ e ∈ ({s((1 : Fin 4), (2 : Fin 4))} : Set _), w ∈ e} :=
      ⟨⟨1, s(1, 2), rfl, by simp⟩⟩
    refine Connected.mk (fun u v ↦ ?_)
    have hverts : ∀ x : {w : Fin 4 // ∃ e ∈ ({s((1 : Fin 4), (2 : Fin 4))} : Set _), w ∈ e},
        x.1 = 1 ∨ x.1 = 2 := by
      rintro ⟨x, e, he, hxe⟩
      rw [Set.mem_singleton_iff] at he
      subst he
      simpa [Sym2.mem_iff] using hxe
    rcases hverts u with hu | hu <;> rcases hverts v with hv | hv
    · have : u = v := Subtype.ext (hu.trans hv.symm); rw [this]
    · refine Adj.reachable ?_
      rw [edgeInducedGraph_adj, hu, hv]
      exact ⟨rfl, hadj12⟩
    · refine Adj.reachable ?_
      rw [edgeInducedGraph_adj, hu, hv]
      exact ⟨Sym2.eq_swap, hadj12.symm⟩
    · have : u = v := Subtype.ext (hu.trans hv.symm); rw [this]

end

end ConnectedEdgeDomination

end Papers.arxiv_1507_02546
