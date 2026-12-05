module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Ramezani, "On the signed graphs with two
   distinct eigenvalues", arXiv:1511.03511 (v5), https://arxiv.org/abs/1511.03511v5. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import PaperLib.Combinatorics.SpectralGraph.SeidelSwitching
public import Papers.arxiv_1511_03511.SignedGraphSpectrum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regular Two-Graphs, Signed Complete Graphs, and Taylor's Theorem

This module formalizes under standard Lean axioms the theory of regular two-graphs, their
correspondence with switching classes of signed complete graphs, Taylor's spectral characterization
of regular two-graphs via signed complete graphs with two distinct eigenvalues, and the order-`6`
icosahedral/pentagon regular two-graph example from F. Ramezani, *On the signed graphs with two
distinct eigenvalues* (`arXiv:1511.03511v5`, Section 2.1):

1. **Pair degrees and regular two-graphs** (`RegularTwoGraphs`):
   - `twoGraphPairDegree Γ u v`, counting hyperedges of a `3`-uniform hypergraph `Γ` containing
     both `u` and `v`, with symmetry, `Finset` filter and third-vertex formulas, descendant-degree
     compatibility, hypergraph-complement involution, and isomorphism invariance.
   - `IsRegularTwoGraphWith k Γ` and `IsRegularTwoGraph Γ`, with uniqueness of `k` on nontrivial
     vertex sets, closure under `empty` (`k = 0`), `complete` (`k = |V| - 2`), `edgeCompl`
     (`k' = |V| - 2 - k`), and hypergraph isomorphism `Iso`, together with vertex-degree and
     triple-counting identities.
2. **Signed complete graph correspondence and descendant switching** (`CompleteSignedGraphs`):
   - `completeSignatureOfGraph G` on `⊤ : SimpleGraph V` (`-1` on edges of `G`, `+1` on non-edges)
     and `negSubgraph s` recovering `G` from negative edges, packaged as the inverse equivalence
     `completeSignatureEquiv : SimpleGraph V ≃ (⊤ : SimpleGraph V).EdgeLabeling ℤˣ`.
   - Entrywise and matrix agreement `signedAdjMatrix ⊤ (completeSignatureOfGraph G) R =
     G.seidelMatrix R`, switching equivariance `SimpleGraph.switchSet (completeSignatureOfGraph G)
     S = completeSignatureOfGraph (G.seidelSwitch S)`, and equivalence between signed switching on
     `⊤`, Seidel switching on `SimpleGraph V`, and equality of `SimpleGraph.toTwoGraph`.
   - Switching equivalence and full spectral invariance (`charpoly`, `signedSpectrum`,
     `signedEigenvalues`, `HasTwoDistinctSignedEigenvalues`) of
     `completeSignatureOfGraph (Γ.descendantGraph x)` across roots `x, y : V` of any two-graph `Γ`.
3. **Seidel square identity and Taylor's Theorem** (`TaylorsTheorem`):
   - Exact diagonal and off-diagonal entries of `(G.seidelMatrix ℝ) ^ 2` in terms of
     `twoGraphPairDegree G.toTwoGraph`.
   - Taylor's theorem in graph form
     (`isRegularTwoGraph_toTwoGraph_iff_hasTwoDistinctSignedEigenvalues`),
     rooted two-graph form (`isRegularTwoGraph_iff_descendant_hasTwoDistinctSignedEigenvalues`), and
     complete-signed-graph form (`hasTwoDistinctSignedEigenvalues_top_iff_isRegularTwoGraph`), plus
     conference-case (`2 * k + 2 = |V|`) characteristic polynomial and root multiplicities.
4. **Order-`6` regular two-graph example** (`ExampleSix`):
   - `exampleSixTwoGraph : TauCeti.UniformHypergraph 3 (Fin 6)` (`10` triples, `k = 2`), its
     `0`-rooted `5`-cycle descendant graph `{s(1,2), s(1,3), s(2,4), s(3,5), s(4,5)}`, its `6 × 6`
     signed adjacency matrix `exampleSixMatrix` satisfying `exampleSixMatrix ^ 2 = (5 : ℝ) • 1`,
     characteristic polynomial `(X ^ 2 - C 5) ^ 3`, root multiset `3 • {√5} + 3 • {-√5}`, spectrum
     `{√5, -√5}`, and numerical bound `|Real.sqrt 5 - 2.2361| < 1 / 10000`.

## Main declarations

* `Papers.arxiv_1511_03511.twoGraphPairDegree`,
  `Papers.arxiv_1511_03511.IsRegularTwoGraphWith`,
  `Papers.arxiv_1511_03511.IsRegularTwoGraph`,
  `Papers.arxiv_1511_03511.IsRegularTwoGraphWith.edgeCompl`
* `Papers.arxiv_1511_03511.completeSignatureOfGraph`,
  `Papers.arxiv_1511_03511.negSubgraph`,
  `Papers.arxiv_1511_03511.completeSignatureEquiv`,
  `Papers.arxiv_1511_03511.signedAdjMatrix_completeSignatureOfGraph`,
  `Papers.arxiv_1511_03511.switchSet_completeSignatureOfGraph`,
  `Papers.arxiv_1511_03511.isSwitchingEquiv_completeSignatureOfGraph_iff`,
  `Papers.arxiv_1511_03511.isSwitchingEquiv_completeSignatureOfGraph_iff_toTwoGraph_eq`,
  `Papers.arxiv_1511_03511.isSwitchingEquiv_completeSignatureOfGraph_descendantGraph`
* `Papers.arxiv_1511_03511.seidelMatrix_sq_diag`,
  `Papers.arxiv_1511_03511.seidelMatrix_sq_of_ne`,
  `Papers.arxiv_1511_03511.isRegularTwoGraph_toTwoGraph_iff_hasTwoDistinctSignedEigenvalues`,
  `Papers.arxiv_1511_03511.isRegularTwoGraph_iff_descendant_hasTwoDistinctSignedEigenvalues`,
  `Papers.arxiv_1511_03511.hasTwoDistinctSignedEigenvalues_top_iff_isRegularTwoGraph`
* `Papers.arxiv_1511_03511.exampleSixTwoGraph`,
  `Papers.arxiv_1511_03511.isRegularTwoGraphWith_exampleSixTwoGraph`,
  `Papers.arxiv_1511_03511.edgeFinset_descendantGraph_zero_exampleSixTwoGraph`,
  `Papers.arxiv_1511_03511.exampleSixMatrix`,
  `Papers.arxiv_1511_03511.signedAdjMatrix_exampleSixTwoGraph_zero`,
  `Papers.arxiv_1511_03511.exampleSixMatrix_sq`,
  `Papers.arxiv_1511_03511.charpoly_exampleSixMatrix`,
  `Papers.arxiv_1511_03511.roots_charpoly_exampleSixMatrix`,
  `Papers.arxiv_1511_03511.signedSpectrum_exampleSixTwoGraph_zero`,
  `Papers.arxiv_1511_03511.abs_sqrt_five_sub_approx`

## Source correspondence

* Section 2.1, Complete signed graphs (`main.tex` lines 200–252):
  * Two-graphs and regular two-graphs (`main.tex` lines 205–209): `twoGraphPairDegree`,
    `IsRegularTwoGraphWith`, `IsRegularTwoGraph`.
  * Descendant graphs and signed complete graph correspondence (`main.tex` lines 209–222):
    `completeSignatureOfGraph`, `negSubgraph`, `completeSignatureEquiv`,
    `signedAdjMatrix_completeSignatureOfGraph`, `switchSet_completeSignatureOfGraph`,
    `isSwitchingEquiv_completeSignatureOfGraph_iff_toTwoGraph_eq`,
    `isSwitchingEquiv_completeSignatureOfGraph_descendantGraph`,
    `charpoly_completeSignatureOfGraph_descendantGraph`,
    `signedSpectrum_completeSignatureOfGraph_descendantGraph`,
    `signedEigenvalues_completeSignatureOfGraph_descendantGraph`.
  * Taylor's theorem (`main.tex` lines 224–228): `seidelMatrix_sq_diag`, `seidelMatrix_sq_of_ne`,
    `isRegularTwoGraph_toTwoGraph_iff_hasTwoDistinctSignedEigenvalues`,
    `isRegularTwoGraph_iff_descendant_hasTwoDistinctSignedEigenvalues`,
    `hasTwoDistinctSignedEigenvalues_top_iff_isRegularTwoGraph`.
  * Order-`6` regular two-graph example (`main.tex` lines 237–252): `exampleSixTwoGraph`,
    `isRegularTwoGraphWith_exampleSixTwoGraph`,
    `edgeFinset_descendantGraph_zero_exampleSixTwoGraph`, `exampleSixMatrix`,
    `signedAdjMatrix_exampleSixTwoGraph_zero`, `exampleSixMatrix_sq`, `charpoly_exampleSixMatrix`,
    `roots_charpoly_exampleSixMatrix`, `signedSpectrum_exampleSixTwoGraph_zero`,
    `abs_sqrt_five_sub_approx`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1511_03511

/-! ### Pair Degrees and Regular Two-Graphs -/

section RegularTwoGraphs

variable {U V : Type*}

/-- The pair degree (pair codegree) of vertices `u, v : V` in a `3`-uniform hypergraph `Γ`,
defined as the number of hyperedges `e ∈ Γ.edges` containing both `u` and `v`. -/
noncomputable def twoGraphPairDegree (Γ : TauCeti.UniformHypergraph 3 V) (u v : V) : ℕ :=
  Nat.card {e : Γ.edges // u ∈ e.1 ∧ v ∈ e.1}

/-- Definitional unfolding of `twoGraphPairDegree`. -/
theorem twoGraphPairDegree_def (Γ : TauCeti.UniformHypergraph 3 V) (u v : V) :
    twoGraphPairDegree Γ u v = Nat.card {e : Γ.edges // u ∈ e.1 ∧ v ∈ e.1} := by rfl

/-- Symmetry of `twoGraphPairDegree` in its two vertex arguments. -/
theorem twoGraphPairDegree_comm (Γ : TauCeti.UniformHypergraph 3 V) (u v : V) :
    twoGraphPairDegree Γ u v = twoGraphPairDegree Γ v u := by
  rw [twoGraphPairDegree_def, twoGraphPairDegree_def]
  exact Nat.card_congr
    ⟨fun ⟨e, hu, hv⟩ ↦ ⟨e, hv, hu⟩, fun ⟨e, hv, hu⟩ ↦ ⟨e, hu, hv⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Under `[DecidableEq V]`, `twoGraphPairDegree Γ u v` counts the filtered finset of hyperedges
containing `u` and `v`. -/
@[grind =]
theorem twoGraphPairDegree_eq_card_filter [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph 3 V) (u v : V) :
    twoGraphPairDegree Γ u v = (Γ.edges.filter fun e ↦ u ∈ e ∧ v ∈ e).card := by
  rw [twoGraphPairDegree_def]
  let equiv : {e : Γ.edges // u ∈ e.1 ∧ v ∈ e.1} ≃ (Γ.edges.filter fun e ↦ u ∈ e ∧ v ∈ e) :=
    ⟨fun ⟨e, huv⟩ ↦ ⟨e.1, Finset.mem_filter.mpr ⟨e.2, huv⟩⟩,
     fun ⟨e, he⟩ ↦ ⟨⟨e, (Finset.mem_filter.mp he).1⟩, (Finset.mem_filter.mp he).2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Under `[DecidableEq V]`, `twoGraphPairDegree Γ u v` agrees with `Γ.codegree {u, v}`. -/
theorem twoGraphPairDegree_eq_codegree [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph 3 V) (u v : V) :
    twoGraphPairDegree Γ u v = Γ.codegree {u, v} := by
  rw [twoGraphPairDegree_eq_card_filter, TauCeti.UniformHypergraph.codegree_def]
  congr 1; ext e; simp [Finset.insert_subset_iff]

/-- On coinciding vertices, `twoGraphPairDegree Γ u u` equals `Γ.degree u`. -/
@[simp, grind =]
theorem twoGraphPairDegree_self [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph 3 V) (u : V) :
    twoGraphPairDegree Γ u u = Γ.degree u := by
  rw [twoGraphPairDegree_eq_codegree, Finset.pair_eq_singleton,
    TauCeti.UniformHypergraph.codegree_singleton]

/-- Third-vertex `Finset` cardinality formula for `twoGraphPairDegree Γ u v` when `u ≠ v`. -/
theorem twoGraphPairDegree_eq_card_filter_third [Fintype V] [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    twoGraphPairDegree Γ u v =
      (((Finset.univ.erase u).erase v).filter fun w ↦ ({u, v, w} : Finset V) ∈ Γ.edges).card := by
  rw [twoGraphPairDegree_eq_card_filter]
  symm
  refine Finset.card_bij (fun w _ ↦ ({u, v, w} : Finset V)) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, by simp, by simp⟩
  · intro w₁ hw₁ w₂ _ hEq
    have hw₁' := (Finset.mem_filter.mp hw₁).1
    have hmem : w₁ ∈ ({u, v, w₂} : Finset V) := hEq ▸ by simp
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw₁'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact (hw₁'.2 rfl).elim
    · exact (hw₁'.1 rfl).elim
    · rfl
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heΓ, hu, hv⟩
    have hsub : ({u, v} : Finset V) ⊆ e := Finset.insert_subset_iff.mpr ⟨hu, by simpa using hv⟩
    have hcard : (e \ {u, v}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Γ.edge_card e heΓ, Finset.card_pair huv]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hw_mem : w ∈ e \ {u, v} := hw ▸ Finset.mem_singleton_self w
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
    have he_eq : ({u, v, w} : Finset V) = e := by
      have hunion := Finset.union_sdiff_of_subset hsub
      rw [hw] at hunion
      ext x; rw [← hunion]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine ⟨w, Finset.mem_filter.mpr ⟨?_, he_eq.symm ▸ heΓ⟩, he_eq⟩
    simp [hw_mem.2.1, hw_mem.2.2]

/-- For distinct `u ≠ v`, `twoGraphPairDegree Γ u v` equals the vertex degree of `v` in the
`u`-rooted descendant graph `Γ.descendantGraph u`. -/
theorem twoGraphPairDegree_eq_degree_descendantGraph [Finite V]
    (Γ : TauCeti.UniformHypergraph 3 V) {u v : V} [(Γ.descendantGraph u).LocallyFinite]
    (huv : u ≠ v) :
    twoGraphPairDegree Γ u v = (Γ.descendantGraph u).degree v := by
  classical
  have := Fintype.ofFinite V
  rw [twoGraphPairDegree_eq_card_filter_third Γ huv,
    ← (Γ.descendantGraph u).card_neighborFinset_eq_degree]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    SimpleGraph.mem_neighborFinset, TauCeti.UniformHypergraph.descendantGraph_adj]
  exact ⟨fun ⟨⟨hwv, hwu⟩, hmem⟩ ↦ ⟨hwv.symm, huv.symm, hwu, hmem⟩,
    fun ⟨hvw, _, hwu, hmem⟩ ↦ ⟨⟨hvw.symm, hwu⟩, hmem⟩⟩

/-- For distinct `u ≠ v` in a finite vertex type `V`, `twoGraphPairDegree Γ u v ≤ |V| - 2`. -/
theorem twoGraphPairDegree_le_card_sub_two [Fintype V]
    (Γ : TauCeti.UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    twoGraphPairDegree Γ u v ≤ Fintype.card V - 2 := by
  classical
  have hle := Γ.codegree_pair_le_choose (by decide : 2 ≤ 3) huv
  rwa [← twoGraphPairDegree_eq_codegree, Nat.choose_one_right] at hle

/-- Every pair has degree `0` in the empty `3`-uniform hypergraph. -/
@[simp, grind =]
theorem twoGraphPairDegree_empty (u v : V) :
    twoGraphPairDegree (TauCeti.UniformHypergraph.empty 3 V) u v = 0 := by
  classical
  simp [twoGraphPairDegree_eq_card_filter]

/-- Every distinct pair `u ≠ v` has pair degree `|V| - 2` in the complete `3`-uniform hypergraph.
-/
@[simp, grind =]
theorem twoGraphPairDegree_complete [Fintype V] {u v : V} (huv : u ≠ v) :
    twoGraphPairDegree (TauCeti.UniformHypergraph.complete 3 V) u v = Fintype.card V - 2 := by
  classical
  rw [twoGraphPairDegree_eq_card_filter_third _ huv]
  have hfilt : (((Finset.univ.erase u).erase v).filter fun w ↦
      ({u, v, w} : Finset V) ∈ (TauCeti.UniformHypergraph.complete 3 V).edges) =
        (Finset.univ.erase u).erase v := by
    refine Finset.filter_true_of_mem fun w hw ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
    rw [TauCeti.UniformHypergraph.mem_edges_complete]
    simp [huv, hw.2.symm, hw.1.symm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

/-- Partition of third vertices between `Γ` and `Γ.edgeCompl` for distinct `u ≠ v`. -/
theorem twoGraphPairDegree_edgeCompl_add [Fintype V] [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    twoGraphPairDegree Γ.edgeCompl u v + twoGraphPairDegree Γ u v = Fintype.card V - 2 := by
  rw [twoGraphPairDegree_eq_card_filter_third Γ.edgeCompl huv,
    twoGraphPairDegree_eq_card_filter_third Γ huv]
  let W : Finset V := (Finset.univ.erase u).erase v
  have hcardW : W.card = Fintype.card V - 2 := by
    dsimp only [W]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  have hcompl : (W.filter fun w ↦ ({u, v, w} : Finset V) ∈ Γ.edgeCompl.edges) =
      W \ (W.filter fun w ↦ ({u, v, w} : Finset V) ∈ Γ.edges) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_filter, not_and]
    constructor
    · rintro ⟨hwW, hmem⟩
      rw [TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff] at hmem
      exact ⟨hwW, fun _ ↦ hmem.2⟩
    · rintro ⟨hwW, hnot⟩
      have hw' : w ≠ v ∧ w ≠ u := by simpa [W] using hwW
      have hcard3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, hw'.2.symm]), Finset.card_pair hw'.1.symm]
      rw [TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff]
      exact ⟨hwW, hcard3, hnot hwW⟩
  change (W.filter fun w ↦ ({u, v, w} : Finset V) ∈ Γ.edgeCompl.edges).card +
    (W.filter fun w ↦ ({u, v, w} : Finset V) ∈ Γ.edges).card = Fintype.card V - 2
  rw [hcompl, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W), hcardW]

/-- Formula for `twoGraphPairDegree Γ.edgeCompl u v` when `u ≠ v`. -/
@[simp, grind =]
theorem twoGraphPairDegree_edgeCompl [Fintype V] [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    twoGraphPairDegree Γ.edgeCompl u v = Fintype.card V - 2 - twoGraphPairDegree Γ u v := by
  have hsum := twoGraphPairDegree_edgeCompl_add Γ huv
  omega

/-- Hypergraph isomorphisms preserve `twoGraphPairDegree`. -/
theorem twoGraphPairDegree_iso {F : TauCeti.UniformHypergraph 3 U}
    {H : TauCeti.UniformHypergraph 3 V} (φ : F.Iso H) (u v : U) :
    twoGraphPairDegree H (φ u) (φ v) = twoGraphPairDegree F u v := by
  rw [twoGraphPairDegree_def, twoGraphPairDegree_def]
  refine Nat.card_congr
    ⟨fun ⟨e, hu, hv⟩ ↦ ⟨⟨e.1.map φ.toEquiv.symm.toEmbedding, by
        rw [← φ.symm_toEquiv]; exact (φ.symm.map_mem_edges_iff (e := e.1)).mpr e.2⟩,
      Finset.mem_map.mpr ⟨φ u, hu, φ.toEquiv.symm_apply_apply u⟩,
      Finset.mem_map.mpr ⟨φ v, hv, φ.toEquiv.symm_apply_apply v⟩⟩,
     fun ⟨f, hu, hv⟩ ↦ ⟨⟨f.1.map φ.toEquiv.toEmbedding, φ.map_mem_edges_iff.mpr f.2⟩,
      Finset.mem_map.mpr ⟨u, hu, rfl⟩,
      Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩,
     fun ⟨e, _, _⟩ ↦ Subtype.ext <| Subtype.ext <| by
       ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
       refine ⟨?_, fun hx ↦ ⟨φ.toEquiv.symm x, ⟨x, hx, rfl⟩, φ.toEquiv.apply_symm_apply x⟩⟩
       rintro ⟨_, ⟨w, hw, rfl⟩, hwx⟩
       rwa [← hwx, φ.toEquiv.apply_symm_apply],
     fun ⟨f, _, _⟩ ↦ Subtype.ext <| Subtype.ext <| by
       ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
       refine ⟨?_, fun hx ↦ ⟨φ.toEquiv x, ⟨x, hx, rfl⟩, φ.toEquiv.symm_apply_apply x⟩⟩
       rintro ⟨_, ⟨w, hw, rfl⟩, hwx⟩
       rwa [← hwx, φ.toEquiv.symm_apply_apply]⟩

/-- Double-counting identity summing `twoGraphPairDegree Γ u v` over `v ≠ u`: each hyperedge
incident to `u` contains exactly `2` other vertices, so the sum equals `2 * Γ.degree u`. -/
theorem sum_twoGraphPairDegree_erase_eq_two_mul_degree [Fintype V] [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph 3 V) (u : V) :
    ∑ v ∈ Finset.univ.erase u, twoGraphPairDegree Γ u v = 2 * Γ.degree u := by
  simp_rw [twoGraphPairDegree_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm, TauCeti.UniformHypergraph.degree_def,
    TauCeti.UniformHypergraph.incEdges_def, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  by_cases hu : u ∈ e
  · simp only [hu, true_and, ↓reduceIte, mul_one]
    have hfilt : ((Finset.univ.erase u).filter fun v ↦ v ∈ e) = e.erase u := by
      ext v; simp [and_comm]
    rw [← Finset.sum_filter, hfilt, ← Finset.card_eq_sum_ones, Finset.card_erase_of_mem hu,
      Γ.edge_card e he]
  · simp [hu]

/-- A `3`-uniform hypergraph `Γ` on `V` is a *regular two-graph with parameter `k`* if `Γ` is a
two-graph and every pair of distinct vertices lies in `k` hyperedges of `Γ`. -/
def IsRegularTwoGraphWith (k : ℕ) (Γ : TauCeti.UniformHypergraph 3 V) : Prop :=
  Γ.IsTwoGraph ∧ ∀ u v : V, u ≠ v → twoGraphPairDegree Γ u v = k

/-- Definitional unfolding of `IsRegularTwoGraphWith`. -/
theorem isRegularTwoGraphWith_def (k : ℕ) (Γ : TauCeti.UniformHypergraph 3 V) :
    IsRegularTwoGraphWith k Γ ↔
      Γ.IsTwoGraph ∧ ∀ u v : V, u ≠ v → twoGraphPairDegree Γ u v = k := by rfl

/-- Characterization of `IsRegularTwoGraphWith k Γ`. -/
@[grind =]
theorem isRegularTwoGraphWith_iff {k : ℕ} {Γ : TauCeti.UniformHypergraph 3 V} :
    IsRegularTwoGraphWith k Γ ↔
      Γ.IsTwoGraph ∧ ∀ u v : V, u ≠ v → twoGraphPairDegree Γ u v = k := by rfl

/-- Two-graph projection of `IsRegularTwoGraphWith`. -/
theorem IsRegularTwoGraphWith.isTwoGraph {k : ℕ} {Γ : TauCeti.UniformHypergraph 3 V}
    (h : IsRegularTwoGraphWith k Γ) : Γ.IsTwoGraph := h.1

/-- Pair-degree projection of `IsRegularTwoGraphWith`. -/
theorem IsRegularTwoGraphWith.twoGraphPairDegree_eq {k : ℕ} {Γ : TauCeti.UniformHypergraph 3 V}
    (h : IsRegularTwoGraphWith k Γ) {u v : V} (huv : u ≠ v) :
    twoGraphPairDegree Γ u v = k := h.2 u v huv

/-- On a vertex type with at least two distinct vertices, the regularity parameter `k` of a regular
two-graph is unique. -/
theorem IsRegularTwoGraphWith.unique [Nontrivial V] {k₁ k₂ : ℕ}
    {Γ : TauCeti.UniformHypergraph 3 V}
    (h₁ : IsRegularTwoGraphWith k₁ Γ) (h₂ : IsRegularTwoGraphWith k₂ Γ) : k₁ = k₂ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact (h₁.twoGraphPairDegree_eq huv).symm.trans (h₂.twoGraphPairDegree_eq huv)

/-- On a finite nontrivial vertex type `V`, any regularity parameter `k` satisfies
`k ≤ Fintype.card V - 2`. -/
theorem IsRegularTwoGraphWith.le_card_sub_two [Fintype V] [Nontrivial V] {k : ℕ}
    {Γ : TauCeti.UniformHypergraph 3 V} (h : IsRegularTwoGraphWith k Γ) :
    k ≤ Fintype.card V - 2 := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  rw [← h.twoGraphPairDegree_eq huv]
  exact twoGraphPairDegree_le_card_sub_two Γ huv

/-- In a regular two-graph with parameter `k` on a finite vertex set, every vertex `u : V` satisfies
`2 * Γ.degree u = (Fintype.card V - 1) * k`. -/
theorem IsRegularTwoGraphWith.two_mul_degree_eq [Fintype V] [DecidableEq V] {k : ℕ}
    {Γ : TauCeti.UniformHypergraph 3 V} (h : IsRegularTwoGraphWith k Γ) (u : V) :
    2 * Γ.degree u = (Fintype.card V - 1) * k := by
  rw [← sum_twoGraphPairDegree_erase_eq_two_mul_degree Γ u,
    Finset.sum_congr rfl fun v hv ↦ h.twoGraphPairDegree_eq (Finset.ne_of_mem_erase hv).symm,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, smul_eq_mul]

/-- Triple-count identity for a finite regular two-graph with parameter `k`:
`6 * #Γ.edges = |V| * (|V| - 1) * k`. -/
theorem IsRegularTwoGraphWith.six_mul_card_edges_eq [Fintype V] {k : ℕ}
    {Γ : TauCeti.UniformHypergraph 3 V} (h : IsRegularTwoGraphWith k Γ) :
    6 * Γ.edges.card = Fintype.card V * (Fintype.card V - 1) * k := by
  classical
  have hhand := Γ.sum_degree_eq_mul_card_edges
  calc
    6 * Γ.edges.card = 2 * (3 * Γ.edges.card) := by ring
    _ = 2 * ∑ u : V, Γ.degree u := by rw [← hhand]
    _ = ∑ u : V, 2 * Γ.degree u := Finset.mul_sum _ _ _
    _ = ∑ _u : V, (Fintype.card V - 1) * k :=
      Finset.sum_congr rfl fun u _ ↦ h.two_mul_degree_eq u
    _ = Fintype.card V * (Fintype.card V - 1) * k := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]

/-- A `3`-uniform hypergraph `Γ` on `V` is a *regular two-graph* if `IsRegularTwoGraphWith k Γ`
holds for some `k : ℕ`. -/
def IsRegularTwoGraph (Γ : TauCeti.UniformHypergraph 3 V) : Prop :=
  ∃ k : ℕ, IsRegularTwoGraphWith k Γ

/-- Definitional unfolding of `IsRegularTwoGraph`. -/
theorem isRegularTwoGraph_def (Γ : TauCeti.UniformHypergraph 3 V) :
    IsRegularTwoGraph Γ ↔ ∃ k : ℕ, IsRegularTwoGraphWith k Γ := by rfl

/-- Characterization of `IsRegularTwoGraph Γ`. -/
@[grind =]
theorem isRegularTwoGraph_iff {Γ : TauCeti.UniformHypergraph 3 V} :
    IsRegularTwoGraph Γ ↔ ∃ k : ℕ, IsRegularTwoGraphWith k Γ := by rfl

/-- Forgetful implication from `IsRegularTwoGraphWith k Γ` to `IsRegularTwoGraph Γ`. -/
theorem IsRegularTwoGraphWith.isRegularTwoGraph {k : ℕ} {Γ : TauCeti.UniformHypergraph 3 V}
    (h : IsRegularTwoGraphWith k Γ) : IsRegularTwoGraph Γ := ⟨k, h⟩

/-- Every regular two-graph is a two-graph. -/
theorem IsRegularTwoGraph.isTwoGraph {Γ : TauCeti.UniformHypergraph 3 V}
    (h : IsRegularTwoGraph Γ) : Γ.IsTwoGraph :=
  let ⟨_, hk⟩ := h
  hk.isTwoGraph

/-- The empty `3`-uniform hypergraph is a regular two-graph with parameter `0`. -/
@[simp]
theorem isRegularTwoGraphWith_empty :
    IsRegularTwoGraphWith 0 (TauCeti.UniformHypergraph.empty 3 V) :=
  ⟨TauCeti.UniformHypergraph.isTwoGraph_empty, fun u v _ ↦ twoGraphPairDegree_empty u v⟩

/-- The empty `3`-uniform hypergraph is a regular two-graph. -/
@[simp]
theorem isRegularTwoGraph_empty :
    IsRegularTwoGraph (TauCeti.UniformHypergraph.empty 3 V) :=
  isRegularTwoGraphWith_empty.isRegularTwoGraph

/-- The complete `3`-uniform hypergraph on finite `V` is a regular two-graph with parameter
`Fintype.card V - 2`. -/
@[simp]
theorem isRegularTwoGraphWith_complete [Fintype V] :
    IsRegularTwoGraphWith (Fintype.card V - 2) (TauCeti.UniformHypergraph.complete 3 V) :=
  ⟨TauCeti.UniformHypergraph.isTwoGraph_complete, fun _ _ huv ↦ twoGraphPairDegree_complete huv⟩

/-- The complete `3`-uniform hypergraph on finite `V` is a regular two-graph. -/
@[simp]
theorem isRegularTwoGraph_complete [Fintype V] :
    IsRegularTwoGraph (TauCeti.UniformHypergraph.complete 3 V) :=
  isRegularTwoGraphWith_complete.isRegularTwoGraph

/-- Complement closure of `IsRegularTwoGraphWith`: if `Γ` is a regular two-graph with parameter `k`,
then `Γ.edgeCompl` is a regular two-graph with parameter `Fintype.card V - 2 - k`. -/
theorem IsRegularTwoGraphWith.edgeCompl [Fintype V] [DecidableEq V] {k : ℕ}
    {Γ : TauCeti.UniformHypergraph 3 V} (h : IsRegularTwoGraphWith k Γ) :
    IsRegularTwoGraphWith (Fintype.card V - 2 - k) Γ.edgeCompl :=
  ⟨TauCeti.UniformHypergraph.isTwoGraph_compl_iff.mpr h.1, fun u v huv ↦ by
    rw [twoGraphPairDegree_edgeCompl Γ huv, h.twoGraphPairDegree_eq huv]⟩

/-- Complement closure of `IsRegularTwoGraph`. -/
theorem IsRegularTwoGraph.edgeCompl [Fintype V] [DecidableEq V]
    {Γ : TauCeti.UniformHypergraph 3 V} (h : IsRegularTwoGraph Γ) :
    IsRegularTwoGraph Γ.edgeCompl :=
  let ⟨_, hk⟩ := h
  hk.edgeCompl.isRegularTwoGraph

/-- `Γ.edgeCompl` is a regular two-graph if and only if `Γ` is a regular two-graph. -/
@[simp, grind =]
theorem isRegularTwoGraph_edgeCompl_iff [Fintype V] [DecidableEq V]
    {Γ : TauCeti.UniformHypergraph 3 V} :
    IsRegularTwoGraph Γ.edgeCompl ↔ IsRegularTwoGraph Γ :=
  ⟨fun h ↦ Γ.edgeCompl_edgeCompl ▸ h.edgeCompl, IsRegularTwoGraph.edgeCompl⟩

/-- Transport of `IsRegularTwoGraphWith k` along a hypergraph isomorphism `φ : F.Iso H`. -/
theorem IsRegularTwoGraphWith.iso {k : ℕ} {F : TauCeti.UniformHypergraph 3 U}
    {H : TauCeti.UniformHypergraph 3 V} (φ : F.Iso H) (hF : IsRegularTwoGraphWith k F) :
    IsRegularTwoGraphWith k H := by
  refine ⟨φ.isTwoGraph_iff.mp hF.1, fun x y hxy ↦ ?_⟩
  have hne : φ.toEquiv.symm x ≠ φ.toEquiv.symm y := fun h ↦ hxy (φ.toEquiv.symm.injective h)
  have hdeg := twoGraphPairDegree_iso φ (φ.toEquiv.symm x) (φ.toEquiv.symm y)
  have hx : φ (φ.toEquiv.symm x) = x := by rw [← φ.coe_toEquiv, φ.toEquiv.apply_symm_apply]
  have hy : φ (φ.toEquiv.symm y) = y := by rw [← φ.coe_toEquiv, φ.toEquiv.apply_symm_apply]
  rw [hx, hy] at hdeg
  exact hdeg.trans (hF.2 _ _ hne)

/-- Hypergraph isomorphisms preserve and reflect `IsRegularTwoGraphWith k`. -/
theorem isRegularTwoGraphWith_iso_iff {k : ℕ} {F : TauCeti.UniformHypergraph 3 U}
    {H : TauCeti.UniformHypergraph 3 V} (φ : F.Iso H) :
    IsRegularTwoGraphWith k F ↔ IsRegularTwoGraphWith k H :=
  ⟨IsRegularTwoGraphWith.iso φ, IsRegularTwoGraphWith.iso φ.symm⟩

/-- Transport of `IsRegularTwoGraph` along a hypergraph isomorphism `φ : F.Iso H`. -/
theorem IsRegularTwoGraph.iso {F : TauCeti.UniformHypergraph 3 U}
    {H : TauCeti.UniformHypergraph 3 V} (φ : F.Iso H) (hF : IsRegularTwoGraph F) :
    IsRegularTwoGraph H :=
  let ⟨k, hk⟩ := hF
  ⟨k, hk.iso φ⟩

/-- Hypergraph isomorphisms preserve and reflect `IsRegularTwoGraph`. -/
theorem isRegularTwoGraph_iso_iff {F : TauCeti.UniformHypergraph 3 U}
    {H : TauCeti.UniformHypergraph 3 V} (φ : F.Iso H) :
    IsRegularTwoGraph F ↔ IsRegularTwoGraph H :=
  ⟨IsRegularTwoGraph.iso φ, IsRegularTwoGraph.iso φ.symm⟩

end RegularTwoGraphs

/-! ### Signed Complete Graph Correspondence and Descendant Switching -/

section CompleteSignedGraphs

variable {V : Type*}

/-- The signed complete graph signature associated to a simple graph `G : SimpleGraph V` on
`⊤ : SimpleGraph V`, assigning `-1` to edges of `G` and `+1` to non-edges of `G`. -/
noncomputable def completeSignatureOfGraph (G : SimpleGraph V) :
    (⊤ : SimpleGraph V).EdgeLabeling ℤˣ := by
  classical
  exact SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ if G.Adj u v then -1 else 1)
    (fun u v _ ↦ by simp only [G.adj_comm u v])

/-- Definitional unfolding of `completeSignatureOfGraph`. -/
theorem completeSignatureOfGraph_def (G : SimpleGraph V) :
    completeSignatureOfGraph G = by
      classical
      exact SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ if G.Adj u v then -1 else 1)
        (fun u v _ ↦ by simp only [G.adj_comm u v]) := by rfl

/-- Evaluation of `completeSignatureOfGraph G` on a distinct pair `u ≠ v`. -/
@[simp, grind =]
theorem completeSignatureOfGraph_get (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (h : (⊤ : SimpleGraph V).Adj u v) :
    (completeSignatureOfGraph G).get u v h = if G.Adj u v then -1 else 1 := by
  rw [completeSignatureOfGraph_def]
  dsimp only [SimpleGraph.EdgeLabeling.get_mk]
  split_ifs <;> rfl

/-- On an edge `G.Adj u v`, `completeSignatureOfGraph G` assigns `-1`. -/
theorem completeSignatureOfGraph_get_of_adj {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (completeSignatureOfGraph G).get u v (by simp [hadj.ne]) = -1 := by
  classical
  simp [hadj]

/-- On a non-edge `¬ G.Adj u v` (`u ≠ v`), `completeSignatureOfGraph G` assigns `+1`. -/
theorem completeSignatureOfGraph_get_of_not_adj {G : SimpleGraph V} {u v : V}
    (h : (⊤ : SimpleGraph V).Adj u v) (hnadj : ¬G.Adj u v) :
    (completeSignatureOfGraph G).get u v h = 1 := by
  classical
  simp [hnadj]

/-- `completeSignatureOfGraph` of the empty graph `⊥` is the all-positive signature on `⊤`. -/
@[simp, grind =]
theorem completeSignatureOfGraph_bot :
    completeSignatureOfGraph (⊥ : SimpleGraph V) =
      SimpleGraph.allPositiveSignature (⊤ : SimpleGraph V) := by
  classical
  exact SimpleGraph.EdgeLabeling.ext_get fun _ _ _ ↦ by simp

/-- Complementing `G` negates every edge sign of `completeSignatureOfGraph G`. -/
theorem completeSignatureOfGraph_compl_get (G : SimpleGraph V)
    {u v : V} (h : (⊤ : SimpleGraph V).Adj u v) :
    (completeSignatureOfGraph Gᶜ).get u v h = -(completeSignatureOfGraph G).get u v h := by
  classical
  have hne : u ≠ v := by simpa using h
  by_cases hadj : G.Adj u v <;> simp [hne, hadj]

/-- The signed adjacency matrix of `(⊤, completeSignatureOfGraph G)` over any ring `R` equals the
Seidel matrix `G.seidelMatrix R`. -/
theorem signedAdjMatrix_completeSignatureOfGraph [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Ring R] :
    signedAdjMatrix (⊤ : SimpleGraph V) (completeSignatureOfGraph G) R = G.seidelMatrix R := by
  ext u v
  rw [SimpleGraph.seidelMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have htop : (⊤ : SimpleGraph V).Adj u v := by simp [huv]
    rw [signedAdjMatrix_apply_of_adj _ R htop, completeSignatureOfGraph_get]
    simp only [huv, ↓reduceIte]
    split_ifs <;> simp

/-- The spanning simple graph of negative edges of a signed graph `(G, s)`, where `u` and `v` are
adjacent if and only if `G.Adj u v` and `s` assigns `-1` to `{u, v}`. -/
def negSubgraph {G : SimpleGraph V} (s : G.EdgeLabeling ℤˣ) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, s.get u v h = -1
  symm := ⟨fun _ _ ⟨h, hs⟩ ↦ ⟨h.symm, by rwa [SimpleGraph.EdgeLabeling.get_comm]⟩⟩
  loopless := ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩

/-- Definitional unfolding of `negSubgraph`. -/
theorem negSubgraph_def {G : SimpleGraph V} (s : G.EdgeLabeling ℤˣ) :
    negSubgraph s =
      { Adj := fun u v ↦ ∃ h : G.Adj u v, s.get u v h = -1
        symm := ⟨fun _ _ ⟨h, hs⟩ ↦ ⟨h.symm, by rwa [SimpleGraph.EdgeLabeling.get_comm]⟩⟩
        loopless := ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩ } := by rfl

@[simp, grind =]
theorem negSubgraph_adj {G : SimpleGraph V} {s : G.EdgeLabeling ℤˣ} {u v : V} :
    (negSubgraph s).Adj u v ↔ ∃ h : G.Adj u v, s.get u v h = -1 := by rfl

/-- Decidability of adjacency in `negSubgraph s` when `G.Adj` is decidable. -/
instance instDecidableRelNegSubgraphAdj {G : SimpleGraph V} [DecidableRel G.Adj]
    (s : G.EdgeLabeling ℤˣ) : DecidableRel (negSubgraph s).Adj := fun u v ↦
  if h : G.Adj u v then
    decidable_of_iff (s.get u v h = -1)
      ⟨fun hs ↦ negSubgraph_adj.mpr ⟨h, hs⟩, fun hadj ↦ let ⟨_, hs⟩ := negSubgraph_adj.mp hadj; hs⟩
  else
    isFalse fun hadj ↦ let ⟨h', _⟩ := negSubgraph_adj.mp hadj; h h'

/-- The edge finset of `negSubgraph s` coincides with `SimpleGraph.negEdgeFinset s`. -/
@[simp, grind =]
theorem edgeFinset_negSubgraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (s : G.EdgeLabeling ℤˣ) :
    (negSubgraph s).edgeFinset = SimpleGraph.negEdgeFinset s := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.sym2_mem_negEdgeFinset_iff, negSubgraph_adj]

/-- Adjacency in `G` is recovered from the negative-sign edges of `completeSignatureOfGraph G`. -/
theorem adj_iff_completeSignatureOfGraph_get_eq_neg_one (G : SimpleGraph V) (u v : V) :
    G.Adj u v ↔
      u ≠ v ∧ ∀ h : (⊤ : SimpleGraph V).Adj u v, (completeSignatureOfGraph G).get u v h = -1 := by
  classical
  refine ⟨fun hadj ↦ ⟨hadj.ne, fun _ ↦ by simp [hadj]⟩, fun ⟨hne, hneg⟩ ↦ ?_⟩
  have h := hneg (by simp [hne])
  by_cases hadj : G.Adj u v
  · exact hadj
  · simp [hadj] at h

/-- On distinct vertices `u ≠ v`, `G.Adj u v` holds iff `completeSignatureOfGraph G` assigns `-1`.
-/
theorem adj_iff_completeSignatureOfGraph_get_eq_neg_one_of_ne (G : SimpleGraph V)
    {u v : V} (h : u ≠ v) :
    G.Adj u v ↔ (completeSignatureOfGraph G).get u v (by simp [h]) = -1 := by
  classical
  by_cases hadj : G.Adj u v <;> simp [hadj]

/-- Taking the negative-edge subgraph of `completeSignatureOfGraph G` recovers `G`. -/
@[simp, grind =]
theorem negSubgraph_completeSignatureOfGraph (G : SimpleGraph V) :
    negSubgraph (completeSignatureOfGraph G) = G := by
  ext u v
  rw [negSubgraph_adj]
  refine ⟨fun ⟨h, hs⟩ ↦ (adj_iff_completeSignatureOfGraph_get_eq_neg_one_of_ne G
    (by simpa using h)).mpr hs, fun hadj ↦ ⟨by simp [hadj.ne],
      completeSignatureOfGraph_get_of_adj hadj⟩⟩

/-- Rebuilding `completeSignatureOfGraph` from `negSubgraph s` on `⊤` recovers `s`. -/
@[simp, grind =]
theorem completeSignatureOfGraph_negSubgraph (s : (⊤ : SimpleGraph V).EdgeLabeling ℤˣ) :
    completeSignatureOfGraph (negSubgraph s) = s := by
  classical
  refine SimpleGraph.EdgeLabeling.ext_get fun u v h ↦ ?_
  rw [completeSignatureOfGraph_get]
  split_ifs with hadj
  · obtain ⟨_, hs⟩ := negSubgraph_adj.mp hadj
    exact hs.symm
  · rcases Int.units_eq_one_or (s.get u v h) with hs | hs
    · exact hs.symm
    · exact (hadj (negSubgraph_adj.mpr ⟨h, hs⟩)).elim

/-- The canonical bijection between simple graphs on `V` and signatures on the complete graph `⊤`,
identifying each graph `G` with the negative-edge subgraph of `(⊤, completeSignatureOfGraph G)`. -/
noncomputable def completeSignatureEquiv :
    SimpleGraph V ≃ (⊤ : SimpleGraph V).EdgeLabeling ℤˣ where
  toFun := completeSignatureOfGraph
  invFun := negSubgraph
  left_inv := negSubgraph_completeSignatureOfGraph
  right_inv := completeSignatureOfGraph_negSubgraph

@[simp, grind =]
theorem completeSignatureEquiv_apply (G : SimpleGraph V) :
    completeSignatureEquiv G = completeSignatureOfGraph G := by rfl

@[simp, grind =]
theorem completeSignatureEquiv_symm_apply (s : (⊤ : SimpleGraph V).EdgeLabeling ℤˣ) :
    completeSignatureEquiv.symm s = negSubgraph s := by rfl

/-- The negative edge finset of `completeSignatureOfGraph G` equals `G.edgeFinset`. -/
@[simp, grind =]
theorem negEdgeFinset_completeSignatureOfGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    SimpleGraph.negEdgeFinset (completeSignatureOfGraph G) = G.edgeFinset := by
  rw [← edgeFinset_negSubgraph]
  ext e
  simp only [SimpleGraph.mem_edgeFinset]
  rw [negSubgraph_completeSignatureOfGraph]

/-- Vertex-set switching of `completeSignatureOfGraph G` at `S` corresponds to Seidel switching of
`G` at `(S : Set V)`. -/
theorem switchSet_completeSignatureOfGraph (G : SimpleGraph V) (S : Finset V) :
    SimpleGraph.switchSet (completeSignatureOfGraph G) S =
      completeSignatureOfGraph (G.seidelSwitch (S : Set V)) := by
  classical
  refine SimpleGraph.EdgeLabeling.ext_get fun u v h ↦ ?_
  have hne : u ≠ v := by simpa using h
  rw [SimpleGraph.switchSet_get, completeSignatureOfGraph_get, completeSignatureOfGraph_get]
  simp only [SimpleGraph.seidelSwitch_adj, Finset.mem_coe, hne, ne_eq, not_false_eq_true, true_and]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hadj : G.Adj u v <;>
    simp [hu, hv, hadj]

/-- Single-vertex switching of `completeSignatureOfGraph G` at `v` corresponds to Seidel switching
of `G` at `{v}`. -/
theorem switchVertex_completeSignatureOfGraph [DecidableEq V] (G : SimpleGraph V) (v : V) :
    SimpleGraph.switchVertex (completeSignatureOfGraph G) v =
      completeSignatureOfGraph (G.seidelSwitch ({v} : Set V)) := by
  rw [← SimpleGraph.switchSet_singleton, switchSet_completeSignatureOfGraph, Finset.coe_singleton]

/-- On a finite vertex set, `completeSignatureOfGraph G₁` and `completeSignatureOfGraph G₂` are
switching-equivalent on `⊤` if and only if `G₁` and `G₂` are Seidel switching equivalent. -/
theorem isSwitchingEquiv_completeSignatureOfGraph_iff [Finite V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} :
    SimpleGraph.IsSwitchingEquiv (completeSignatureOfGraph G₁) (completeSignatureOfGraph G₂) ↔
      G₁.IsSeidelSwitchingEquiv G₂ := by
  have := Fintype.ofFinite V
  rw [SimpleGraph.isSwitchingEquiv_iff_exists_switchSet, SimpleGraph.isSeidelSwitchingEquiv_iff]
  constructor
  · rintro ⟨S, hS⟩
    rw [switchSet_completeSignatureOfGraph] at hS
    exact ⟨(S : Set V), (completeSignatureEquiv.injective hS).symm⟩
  · rintro ⟨U, rfl⟩
    classical
    refine ⟨U.toFinset, ?_⟩
    rw [switchSet_completeSignatureOfGraph, Set.coe_toFinset]

/-- On a finite vertex set, `completeSignatureOfGraph G₁` and `completeSignatureOfGraph G₂` are
switching-equivalent on `⊤` if and only if `G₁` and `G₂` induce the same two-graph. -/
theorem isSwitchingEquiv_completeSignatureOfGraph_iff_toTwoGraph_eq [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} :
    SimpleGraph.IsSwitchingEquiv (completeSignatureOfGraph G₁) (completeSignatureOfGraph G₂) ↔
      G₁.toTwoGraph = G₂.toTwoGraph :=
  isSwitchingEquiv_completeSignatureOfGraph_iff.trans
    SimpleGraph.toTwoGraph_eq_iff_isSeidelSwitchingEquiv.symm

/-- Two signatures on `⊤` are switching-equivalent if and only if their negative-edge subgraphs
induce the same two-graph. -/
theorem isSwitchingEquiv_top_iff_toTwoGraph_negSubgraph_eq [Fintype V] [DecidableEq V]
    {s₁ s₂ : (⊤ : SimpleGraph V).EdgeLabeling ℤˣ} :
    SimpleGraph.IsSwitchingEquiv s₁ s₂ ↔
      (negSubgraph s₁).toTwoGraph = (negSubgraph s₂).toTwoGraph := by
  conv_lhs => rw [← completeSignatureOfGraph_negSubgraph s₁,
    ← completeSignatureOfGraph_negSubgraph s₂]
  exact isSwitchingEquiv_completeSignatureOfGraph_iff_toTwoGraph_eq

/-- For any two-graph `Γ` on finite `V` and any roots `x, y : V`, the descendant graphs
`Γ.descendantGraph x` and `Γ.descendantGraph y` are Seidel switching equivalent. -/
theorem isSeidelSwitchingEquiv_descendantGraph [Finite V]
    {Γ : TauCeti.UniformHypergraph 3 V} (hΓ : Γ.IsTwoGraph) (x y : V) :
    (Γ.descendantGraph x).IsSeidelSwitchingEquiv (Γ.descendantGraph y) := by
  have := Fintype.ofFinite V
  rw [← SimpleGraph.toTwoGraph_eq_iff_isSeidelSwitchingEquiv,
    hΓ.toTwoGraph_descendantGraph x, hΓ.toTwoGraph_descendantGraph y]

/-- For any two-graph `Γ` on finite `V` and any roots `x, y : V`, the associated signed complete
graphs `(⊤, completeSignatureOfGraph (Γ.descendantGraph x))` and
`(⊤, completeSignatureOfGraph (Γ.descendantGraph y))` are switching-equivalent. -/
theorem isSwitchingEquiv_completeSignatureOfGraph_descendantGraph [Finite V] [DecidableEq V]
    {Γ : TauCeti.UniformHypergraph 3 V} (hΓ : Γ.IsTwoGraph) (x y : V) :
    SimpleGraph.IsSwitchingEquiv (completeSignatureOfGraph (Γ.descendantGraph x))
      (completeSignatureOfGraph (Γ.descendantGraph y)) :=
  isSwitchingEquiv_completeSignatureOfGraph_iff.mpr (isSeidelSwitchingEquiv_descendantGraph hΓ x y)

/-- Root invariance of the characteristic polynomial of a two-graph's signed adjacency matrix over
any commutative ring `R`. -/
theorem charpoly_completeSignatureOfGraph_descendantGraph [Fintype V] [DecidableEq V]
    {Γ : TauCeti.UniformHypergraph 3 V} (hΓ : Γ.IsTwoGraph) (x y : V)
    (R : Type*) [CommRing R] :
    (signedAdjMatrix (⊤ : SimpleGraph V) (completeSignatureOfGraph (Γ.descendantGraph x))
      R).charpoly =
      (signedAdjMatrix (⊤ : SimpleGraph V) (completeSignatureOfGraph (Γ.descendantGraph y))
        R).charpoly :=
  charpoly_signedAdjMatrix_of_isSwitchingEquiv
    (isSwitchingEquiv_completeSignatureOfGraph_descendantGraph hΓ x y) R

/-- Root invariance of `signedSpectrum` across all descendant graphs of a two-graph `Γ`. -/
theorem signedSpectrum_completeSignatureOfGraph_descendantGraph [Fintype V] [DecidableEq V]
    {Γ : TauCeti.UniformHypergraph 3 V} (hΓ : Γ.IsTwoGraph) (x y : V) :
    signedSpectrum (⊤ : SimpleGraph V) (completeSignatureOfGraph (Γ.descendantGraph x)) =
      signedSpectrum (⊤ : SimpleGraph V) (completeSignatureOfGraph (Γ.descendantGraph y)) :=
  signedSpectrum_of_isSwitchingEquiv
    (isSwitchingEquiv_completeSignatureOfGraph_descendantGraph hΓ x y)

/-- Root invariance of the ordered eigenvalue tuple `signedEigenvalues` across all descendant graphs
of a two-graph `Γ`. -/
theorem signedEigenvalues_completeSignatureOfGraph_descendantGraph [Fintype V] [DecidableEq V]
    {Γ : TauCeti.UniformHypergraph 3 V} (hΓ : Γ.IsTwoGraph) (x y : V) :
    signedEigenvalues (⊤ : SimpleGraph V) (completeSignatureOfGraph (Γ.descendantGraph x)) =
      signedEigenvalues (⊤ : SimpleGraph V) (completeSignatureOfGraph (Γ.descendantGraph y)) :=
  signedEigenvalues_of_isSwitchingEquiv
    (isSwitchingEquiv_completeSignatureOfGraph_descendantGraph hΓ x y)

/-- Root invariance of `HasTwoDistinctSignedEigenvalues` across all descendant graphs of a two-graph
`Γ`. -/
theorem hasTwoDistinctSignedEigenvalues_descendantGraph_iff [Fintype V] [DecidableEq V]
    {Γ : TauCeti.UniformHypergraph 3 V} (hΓ : Γ.IsTwoGraph) (x y : V) :
    HasTwoDistinctSignedEigenvalues (⊤ : SimpleGraph V)
        (completeSignatureOfGraph (Γ.descendantGraph x)) ↔
      HasTwoDistinctSignedEigenvalues (⊤ : SimpleGraph V)
        (completeSignatureOfGraph (Γ.descendantGraph y)) :=
  hasTwoDistinctSignedEigenvalues_of_isSwitchingEquiv_iff
    (isSwitchingEquiv_completeSignatureOfGraph_descendantGraph hΓ x y)

end CompleteSignedGraphs

/-! ### Seidel Square Identity and Taylor's Theorem -/

section TaylorsTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal entries of `(G.seidelMatrix ℝ) ^ 2`: for every `u : V`,
`((G.seidelMatrix ℝ) ^ 2) u u = (Fintype.card V : ℝ) - 1`. -/
theorem seidelMatrix_sq_diag (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ((G.seidelMatrix ℝ) ^ 2) u u = (Fintype.card V : ℝ) - 1 := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hself : G.seidelMatrix ℝ u u * G.seidelMatrix ℝ u u = 0 := by simp
  have hother : ∀ w ∈ Finset.univ.erase u, G.seidelMatrix ℝ u w * G.seidelMatrix ℝ w u = 1 := by
    intro w hw
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    rw [SimpleGraph.seidelMatrix_apply, SimpleGraph.seidelMatrix_apply]
    simp only [hwu, hwu.symm, ↓reduceIte, G.adj_comm w u]
    split_ifs <;> norm_num
  rw [hself, zero_add, Finset.sum_congr rfl hother, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.cast_sub hpos, Nat.cast_one]

/-- Off-diagonal entries of `(G.seidelMatrix ℝ) ^ 2`: for distinct `u ≠ v`,
`((G.seidelMatrix ℝ) ^ 2) u v = (|V| - 2 - 2 * twoGraphPairDegree G.toTwoGraph u v) * S u v`. -/
theorem seidelMatrix_sq_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) :
    ((G.seidelMatrix ℝ) ^ 2) u v =
      ((Fintype.card V : ℝ) - 2 - 2 * (twoGraphPairDegree G.toTwoGraph u v : ℝ)) *
        G.seidelMatrix ℝ u v := by
  have hcard2 : 2 ≤ Fintype.card V := by
    have h := Finset.card_le_univ ({u, v} : Finset V)
    rwa [Finset.card_pair huv] at h
  let W : Finset V := (Finset.univ.erase u).erase v
  have hcardW : (W.card : ℝ) = (Fintype.card V : ℝ) - 2 := by
    have hW : W.card = Fintype.card V - 2 := by
      dsimp only [W]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    rw [hW, Nat.cast_sub hcard2, Nat.cast_ofNat]
  rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  have hu0 : G.seidelMatrix ℝ u u * G.seidelMatrix ℝ u v = 0 := by simp
  have hv0 : G.seidelMatrix ℝ u v * G.seidelMatrix ℝ v v = 0 := by simp
  rw [hu0, hv0, zero_add, zero_add]
  change ∑ w ∈ W, G.seidelMatrix ℝ u w * G.seidelMatrix ℝ w v = _
  have hterm : ∀ w ∈ W, G.seidelMatrix ℝ u w * G.seidelMatrix ℝ w v =
      (1 - 2 * if ({u, v, w} : Finset V) ∈ G.toTwoGraph.edges then (1 : ℝ) else 0) *
        G.seidelMatrix ℝ u v := by
    intro w hw
    have hw' : w ≠ v ∧ w ≠ u := by simpa [W] using hw
    have huw : u ≠ w := hw'.2.symm
    have hvw : v ≠ w := hw'.1.symm
    have hmem_iff := G.mem_toTwoGraph_edges_triple_iff huv huw hvw
    simp only [hmem_iff, SimpleGraph.seidelMatrix_apply, huw, hw'.1, huv, ↓reduceIte,
      G.adj_comm w v]
    by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj u w <;> by_cases h3 : G.Adj v w <;>
      simp [h1, h2, h3] <;> norm_num
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, hcardW,
    twoGraphPairDegree_eq_card_filter_third G.toTwoGraph huv]

/-- Quadratic matrix equation satisfied by `G.seidelMatrix ℝ` when `G.toTwoGraph` is a regular
two-graph with parameter `k` on a finite vertex set `V`. -/
theorem seidelMatrix_sq_eq_of_isRegularTwoGraphWith
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : IsRegularTwoGraphWith k G.toTwoGraph) :
    (G.seidelMatrix ℝ) ^ 2 =
      ((Fintype.card V : ℝ) - 2 - 2 * (k : ℝ)) • G.seidelMatrix ℝ +
        ((Fintype.card V : ℝ) - 1) • (1 : Matrix V V ℝ) := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [seidelMatrix_sq_diag]
  · rw [seidelMatrix_sq_of_ne G huv, hk.twoGraphPairDegree_eq huv]
    simp [Matrix.one_apply_ne huv, smul_eq_mul]

omit [DecidableEq V] in
/-- If `2 ≤ Fintype.card V`, the signed adjacency matrix of `(⊤, completeSignatureOfGraph G)` is
nonzero. -/
theorem signedAdjMatrix_completeSignatureOfGraph_ne_zero
    (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) :
    signedAdjMatrix (⊤ : SimpleGraph V) (completeSignatureOfGraph G) ℝ ≠ 0 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  intro h0
  have hentry := congr_fun (congr_fun h0 u) v
  rw [signedAdjMatrix_completeSignatureOfGraph G ℝ, SimpleGraph.seidelMatrix_apply] at hentry
  simp only [huv, ↓reduceIte, Matrix.zero_apply] at hentry
  split_ifs at hentry <;> norm_num at hentry

/-- **Taylor's Theorem** (graph formulation): on a finite vertex set with `2 ≤ |V|`, the two-graph
`G.toTwoGraph` of `G : SimpleGraph V` is regular if and only if the associated signed complete graph
`(⊤, completeSignatureOfGraph G)` has exactly two distinct eigenvalues. -/
theorem isRegularTwoGraph_toTwoGraph_iff_hasTwoDistinctSignedEigenvalues
    (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) :
    IsRegularTwoGraph G.toTwoGraph ↔
      HasTwoDistinctSignedEigenvalues (⊤ : SimpleGraph V) (completeSignatureOfGraph G) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [hasTwoDistinctSignedEigenvalues_iff_exists_quad_eq]
  have hne : signedAdjMatrix (⊤ : SimpleGraph V) (completeSignatureOfGraph G) ℝ ≠ 0 :=
    signedAdjMatrix_completeSignatureOfGraph_ne_zero hn G
  rw [signedAdjMatrix_completeSignatureOfGraph G ℝ] at hne ⊢
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨hne, -((Fintype.card V : ℝ) - 2 - 2 * (k : ℝ)), -((Fintype.card V : ℝ) - 1), ?_⟩
    rw [seidelMatrix_sq_eq_of_isRegularTwoGraphWith G hk]
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · rintro ⟨_, a, b, hquad⟩
    obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
    have hformula : ∀ {u v : V}, u ≠ v →
        (twoGraphPairDegree G.toTwoGraph u v : ℝ) = ((Fintype.card V : ℝ) - 2 + a) / 2 := by
      intro u v huv
      have huv_eq := congr_fun (congr_fun hquad u) v
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv,
        Matrix.zero_apply, smul_eq_mul, mul_zero, add_zero] at huv_eq
      rw [seidelMatrix_sq_of_ne G huv] at huv_eq
      have hSuv_ne : G.seidelMatrix ℝ u v ≠ 0 := by
        rw [SimpleGraph.seidelMatrix_apply]
        simp only [huv, ↓reduceIte]
        split_ifs <;> norm_num
      have hlin : ((Fintype.card V : ℝ) - 2 - 2 * (twoGraphPairDegree G.toTwoGraph u v : ℝ) + a) *
          G.seidelMatrix ℝ u v = 0 := by linarith
      have hzero := (mul_eq_zero.mp hlin).resolve_right hSuv_ne
      linarith
    refine ⟨twoGraphPairDegree G.toTwoGraph u₀ v₀, G.isTwoGraph_toTwoGraph, fun u v huv ↦ ?_⟩
    exact Nat.cast_inj.mp ((hformula huv).trans (hformula huv₀).symm)

/-- **Taylor's Theorem** (rooted two-graph formulation): for `2 ≤ |V|`, any two-graph `Γ` on `V`,
and any vertex `x : V`, `Γ` is a regular two-graph if and only if the signed complete graph of
`Γ.descendantGraph x` has two distinct eigenvalues. -/
theorem isRegularTwoGraph_iff_descendant_hasTwoDistinctSignedEigenvalues
    (hn : 2 ≤ Fintype.card V) {Γ : TauCeti.UniformHypergraph 3 V}
    (hΓ : Γ.IsTwoGraph) (x : V) :
    IsRegularTwoGraph Γ ↔
      HasTwoDistinctSignedEigenvalues (⊤ : SimpleGraph V)
        (completeSignatureOfGraph (Γ.descendantGraph x)) := by
  conv_lhs => rw [← hΓ.toTwoGraph_descendantGraph x]
  exact isRegularTwoGraph_toTwoGraph_iff_hasTwoDistinctSignedEigenvalues hn (Γ.descendantGraph x)

/-- **Taylor's Theorem** (complete signed graph formulation): for `2 ≤ |V|` and any signature
`s : (⊤ : SimpleGraph V).EdgeLabeling ℤˣ`, `(⊤, s)` has two distinct eigenvalues if and only if the
two-graph `(negSubgraph s).toTwoGraph` of its negative-edge subgraph is regular. -/
theorem hasTwoDistinctSignedEigenvalues_top_iff_isRegularTwoGraph
    (hn : 2 ≤ Fintype.card V) (s : (⊤ : SimpleGraph V).EdgeLabeling ℤˣ) :
    HasTwoDistinctSignedEigenvalues (⊤ : SimpleGraph V) s ↔
      IsRegularTwoGraph (negSubgraph s).toTwoGraph := by
  conv_lhs => rw [← completeSignatureOfGraph_negSubgraph s]
  exact (isRegularTwoGraph_toTwoGraph_iff_hasTwoDistinctSignedEigenvalues hn (negSubgraph s)).symm

/-- Spectral root and characteristic-polynomial structure of any real symmetric trace-zero matrix
`A : Matrix V V ℝ` satisfying `A ^ 2 = c • 1` with `0 < c` and `|V| = 2 * m`. -/
theorem roots_and_charpoly_of_isSymm_trace_zero_sq_eq {A : Matrix V V ℝ} {c : ℝ} {m : ℕ}
    (hA : A.IsSymm) (htr : A.trace = 0) (hc : 0 < c)
    (hcard : Fintype.card V = 2 * m) (hsq : A ^ 2 = c • (1 : Matrix V V ℝ)) :
    A.charpoly.roots =
        Multiset.replicate m (Real.sqrt c) + Multiset.replicate m (-Real.sqrt c) ∧
      A.charpoly = (Polynomial.X ^ 2 - Polynomial.C c) ^ m := by
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.eq
  let r : ℝ := Real.sqrt c
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hc
  have hr_ne : r ≠ -r := by linarith
  have haeval : Polynomial.aeval A (Polynomial.X ^ 2 - Polynomial.C c) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, sub_eq_zero]
    exact hsq
  have hmem_roots : ∀ μ ∈ A.charpoly.roots, μ = r ∨ μ = -r := fun μ hμ ↦ by
    have hev := (aeval_eq_zero_iff_forall_mem_spectrum hA _).mp haeval μ
      ((Matrix.mem_spectrum_iff_mem_roots_charpoly A μ).mpr hμ)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hev
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hev, Real.sq_sqrt hc.le])
  let a : ℕ := A.charpoly.roots.count r
  let b : ℕ := A.charpoly.roots.count (-r)
  have hdecomp : A.charpoly.roots = Multiset.replicate a r + Multiset.replicate b (-r) := by
    ext x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hxr : x = r
    · subst hxr; simp [a, hr_ne.symm]
    · by_cases hxnr : x = -r
      · subst hxnr; simp [b, hr_ne]
      · simp [Ne.symm hxr, Ne.symm hxnr,
          Multiset.count_eq_zero.mpr fun hx ↦ (hmem_roots x hx).elim hxr hxnr]
  have hcnt : a + b = 2 * m := by
    have hc_roots := hA.card_roots_charpoly_eq_card
    rw [hdecomp, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
      hcard] at hc_roots
    exact hc_roots
  have hsum : (a : ℝ) * r + (b : ℝ) * (-r) = 0 := by
    have htr_roots := Matrix.trace_eq_sum_roots_charpoly_of_splits hA.splits_charpoly_real
    rw [htr, hdecomp, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      nsmul_eq_mul, nsmul_eq_mul] at htr_roots
    exact htr_roots.symm
  have hab_real : (a : ℝ) = (b : ℝ) := by
    rcases mul_eq_zero.mp (show ((a : ℝ) - (b : ℝ)) * r = 0 by linarith) with h0 | h0 <;> linarith
  have hab : a = b := Nat.cast_inj.mp hab_real
  have hroots : A.charpoly.roots = Multiset.replicate m r + Multiset.replicate m (-r) := by
    rw [hdecomp, show a = m by omega, show b = m by omega]
  refine ⟨hroots, ?_⟩
  have hcp : A.charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (hHerm.eigenvalues₀ i)) := by
    rw [hHerm.charpoly_eq]
    exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
      _ _ fun _ ↦ rfl
  have hprod : A.charpoly = (A.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    rw [hHerm.roots_charpoly_eq_eigenvalues₀, Multiset.map_map, hcp]
    rfl
  rw [hroots, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.map_replicate, Multiset.prod_replicate, Multiset.prod_replicate, ← mul_pow] at hprod
  have hquad : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (-r)) =
      Polynomial.X ^ 2 - Polynomial.C c := by
    have hmul : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (-r)) =
        Polynomial.X ^ 2 - Polynomial.C r ^ 2 := by rw [map_neg]; ring
    rw [hmul, ← map_pow, Real.sq_sqrt hc.le]
  rwa [hquad] at hprod

/-- Conference-parameter specialization: if `G.toTwoGraph` is a regular two-graph with parameter `k`
satisfying `2 * k + 2 = Fintype.card V`, then `signedAdjMatrix ⊤ (completeSignatureOfGraph G) ℝ` is
a conference matrix. -/
theorem isConferenceMatrix_of_isRegularTwoGraphWith {G : SimpleGraph V} {k : ℕ}
    (hk : IsRegularTwoGraphWith k G.toTwoGraph) (hconf : 2 * k + 2 = Fintype.card V) :
    IsConferenceMatrix (signedAdjMatrix (⊤ : SimpleGraph V) (completeSignatureOfGraph G) ℝ) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpos : 1 ≤ Fintype.card V := by omega
  rw [isConferenceMatrix_iff]
  refine ⟨signedAdjMatrix_apply_self _ _ ℝ, fun u v huv ↦
    signedAdjMatrix_apply_eq_one_or_neg_one_of_adj _ ℝ (by simp [huv]), ?_⟩
  rw [transpose_signedAdjMatrix, ← sq, signedAdjMatrix_completeSignatureOfGraph G ℝ,
    seidelMatrix_sq_eq_of_isRegularTwoGraphWith G hk]
  have hcoef : (Fintype.card V : ℝ) - 2 - 2 * (k : ℝ) = 0 := by
    have hcast : 2 * (k : ℝ) + 2 = (Fintype.card V : ℝ) := by exact_mod_cast hconf
    linarith
  rw [hcoef, zero_smul, zero_add, Nat.cast_sub hpos, Nat.cast_one]

end TaylorsTheorem

/-! ### Order-`6` Regular Two-Graph Example -/

section ExampleSix

/-- The `10` hyperedges of the regular two-graph on `Fin 6` (`0`-indexed version of the `10` triples
on `{1, 2, 3, 4, 5, 6}`: `{0,1,2}, {0,1,3}, {0,2,4}, {0,3,5}, {0,4,5}, {1,2,5}, {1,3,4}, {1,4,5},
{2,3,4}, {2,3,5}`). -/
def exampleSixEdges : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 5}, {0, 4, 5},
   {1, 2, 5}, {1, 3, 4}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}}

/-- The order-`6` regular two-graph `Γ` on `Fin 6` consisting of `10` triples. -/
def exampleSixTwoGraph : TauCeti.UniformHypergraph 3 (Fin 6) where
  edges := exampleSixEdges
  edge_card := by decide

/-- Definitional unfolding of `exampleSixTwoGraph`. -/
theorem exampleSixTwoGraph_def :
    exampleSixTwoGraph = ⟨exampleSixEdges, by decide⟩ := by rfl

/-- `exampleSixTwoGraph` has exactly `10` triples. -/
@[simp]
theorem card_edges_exampleSixTwoGraph : exampleSixTwoGraph.edges.card = 10 := by decide

/-- `exampleSixTwoGraph` is a two-graph (`IsTwoGraph`). -/
theorem isTwoGraph_exampleSixTwoGraph : exampleSixTwoGraph.IsTwoGraph := by
  rw [TauCeti.UniformHypergraph.isTwoGraph_iff_induce]
  simp_rw [TauCeti.UniformHypergraph.edges_induce]
  decide

/-- Every distinct pair of vertices in `Fin 6` lies in exactly `2` triples of `exampleSixTwoGraph`,
so `exampleSixTwoGraph` satisfies `IsRegularTwoGraphWith 2`. -/
theorem isRegularTwoGraphWith_exampleSixTwoGraph :
    IsRegularTwoGraphWith 2 exampleSixTwoGraph := by
  refine ⟨isTwoGraph_exampleSixTwoGraph, fun u v huv ↦ ?_⟩
  rw [twoGraphPairDegree_eq_card_filter]
  revert u v
  decide

/-- `exampleSixTwoGraph` is a regular two-graph. -/
theorem isRegularTwoGraph_exampleSixTwoGraph : IsRegularTwoGraph exampleSixTwoGraph :=
  isRegularTwoGraphWith_exampleSixTwoGraph.isRegularTwoGraph

/-- Decidability of adjacency in `exampleSixTwoGraph.descendantGraph x`. -/
instance instDecidableRelDescendantExampleSix (x : Fin 6) :
    DecidableRel (exampleSixTwoGraph.descendantGraph x).Adj := fun u v ↦
  decidable_of_iff
    (u ≠ v ∧ u ≠ x ∧ v ≠ x ∧ ({x, u, v} : Finset (Fin 6)) ∈ exampleSixTwoGraph.edges)
    TauCeti.UniformHypergraph.descendantGraph_adj.symm

/-- The `0`-rooted descendant graph of `exampleSixTwoGraph` has edge set
`{s(1, 2), s(1, 3), s(2, 4), s(3, 5), s(4, 5)}` (`0`-indexed version of `23, 24, 35, 46, 56`). -/
theorem edgeFinset_descendantGraph_zero_exampleSixTwoGraph :
    (exampleSixTwoGraph.descendantGraph 0).edgeFinset =
      {s(1, 2), s(1, 3), s(2, 4), s(3, 5), s(4, 5)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      TauCeti.UniformHypergraph.descendantGraph_adj, Finset.mem_insert, Finset.mem_singleton]
    revert u v
    decide

/-- The `6 × 6` signed adjacency matrix of the `0`-rooted signed complete graph associated to
`exampleSixTwoGraph`. -/
def exampleSixMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![0, 1, 1, 1, 1, 1],
              ![1, 0, -1, -1, 1, 1],
              ![1, -1, 0, 1, -1, 1],
              ![1, -1, 1, 0, 1, -1],
              ![1, 1, -1, 1, 0, -1],
              ![1, 1, 1, -1, -1, 0]]

/-- Definitional unfolding of `exampleSixMatrix`. -/
theorem exampleSixMatrix_def :
    exampleSixMatrix =
      Matrix.of ![![0, 1, 1, 1, 1, 1],
                  ![1, 0, -1, -1, 1, 1],
                  ![1, -1, 0, 1, -1, 1],
                  ![1, -1, 1, 0, 1, -1],
                  ![1, 1, -1, 1, 0, -1],
                  ![1, 1, 1, -1, -1, 0]] := by rfl

/-- The Seidel matrix of `exampleSixTwoGraph.descendantGraph 0` equals `exampleSixMatrix`. -/
theorem seidelMatrix_exampleSixTwoGraph_zero :
    (exampleSixTwoGraph.descendantGraph 0).seidelMatrix ℝ = exampleSixMatrix := by
  have hadj : ∀ u v : Fin 6, (exampleSixTwoGraph.descendantGraph 0).Adj u v ↔
      s(u, v) ∈ ({s(1, 2), s(1, 3), s(2, 4), s(3, 5), s(4, 5)} : Finset (Sym2 (Fin 6))) := by
    intro u v
    rw [← edgeFinset_descendantGraph_zero_exampleSixTwoGraph, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
  ext i j
  simp only [SimpleGraph.seidelMatrix_apply, hadj, exampleSixMatrix_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- The signed adjacency matrix of `(⊤, completeSignatureOfGraph (exampleSixTwoGraph.descendantGraph
0))` equals `exampleSixMatrix`. -/
theorem signedAdjMatrix_exampleSixTwoGraph_zero :
    signedAdjMatrix (⊤ : SimpleGraph (Fin 6))
      (completeSignatureOfGraph (exampleSixTwoGraph.descendantGraph 0)) ℝ = exampleSixMatrix := by
  rw [signedAdjMatrix_completeSignatureOfGraph (exampleSixTwoGraph.descendantGraph 0) ℝ,
    seidelMatrix_exampleSixTwoGraph_zero]

/-- `exampleSixMatrix` is symmetric. -/
theorem isSymm_exampleSixMatrix : exampleSixMatrix.IsSymm := by
  rw [← signedAdjMatrix_exampleSixTwoGraph_zero]
  exact isSymm_signedAdjMatrix _ _ ℝ

/-- `exampleSixMatrix` has trace `0`. -/
@[simp]
theorem trace_exampleSixMatrix : exampleSixMatrix.trace = 0 := by
  rw [← signedAdjMatrix_exampleSixTwoGraph_zero]
  exact trace_signedAdjMatrix _ _ ℝ

/-- `exampleSixMatrix` squares to `(5 : ℝ) • 1`. -/
@[simp]
theorem exampleSixMatrix_sq :
    exampleSixMatrix ^ 2 = (5 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  have hreg : IsRegularTwoGraphWith 2 (exampleSixTwoGraph.descendantGraph 0).toTwoGraph := by
    rw [isTwoGraph_exampleSixTwoGraph.toTwoGraph_descendantGraph 0]
    exact isRegularTwoGraphWith_exampleSixTwoGraph
  rw [← seidelMatrix_exampleSixTwoGraph_zero,
    seidelMatrix_sq_eq_of_isRegularTwoGraphWith _ hreg, Fintype.card_fin]
  norm_num

/-- `exampleSixMatrix` is a symmetric `6 × 6` conference matrix. -/
theorem isConferenceMatrix_exampleSixMatrix : IsConferenceMatrix exampleSixMatrix := by
  have hreg : IsRegularTwoGraphWith 2 (exampleSixTwoGraph.descendantGraph 0).toTwoGraph := by
    rw [isTwoGraph_exampleSixTwoGraph.toTwoGraph_descendantGraph 0]
    exact isRegularTwoGraphWith_exampleSixTwoGraph
  rw [← signedAdjMatrix_exampleSixTwoGraph_zero]
  exact isConferenceMatrix_of_isRegularTwoGraphWith hreg (by simp)

/-- The signed complete graph of `exampleSixTwoGraph.descendantGraph 0` has exactly two distinct
eigenvalues. -/
theorem hasTwoDistinctSignedEigenvalues_exampleSixTwoGraph_zero :
    HasTwoDistinctSignedEigenvalues (⊤ : SimpleGraph (Fin 6))
      (completeSignatureOfGraph (exampleSixTwoGraph.descendantGraph 0)) :=
  (isRegularTwoGraph_iff_descendant_hasTwoDistinctSignedEigenvalues (by simp)
    isTwoGraph_exampleSixTwoGraph 0).mp isRegularTwoGraph_exampleSixTwoGraph

/-- The characteristic roots of `exampleSixMatrix` are `√5` with multiplicity `3` and `-√5` with
multiplicity `3`. -/
theorem roots_charpoly_exampleSixMatrix :
    exampleSixMatrix.charpoly.roots =
      Multiset.replicate 3 (Real.sqrt 5) + Multiset.replicate 3 (-Real.sqrt 5) :=
  (roots_and_charpoly_of_isSymm_trace_zero_sq_eq isSymm_exampleSixMatrix trace_exampleSixMatrix
    (by norm_num : (0 : ℝ) < 5) (by simp : Fintype.card (Fin 6) = 2 * 3) exampleSixMatrix_sq).1

/-- The characteristic polynomial of `exampleSixMatrix` equals `(X ^ 2 - C 5) ^ 3`. -/
theorem charpoly_exampleSixMatrix :
    exampleSixMatrix.charpoly = (Polynomial.X ^ 2 - Polynomial.C 5) ^ 3 :=
  (roots_and_charpoly_of_isSymm_trace_zero_sq_eq isSymm_exampleSixMatrix trace_exampleSixMatrix
    (by norm_num : (0 : ℝ) < 5) (by simp : Fintype.card (Fin 6) = 2 * 3) exampleSixMatrix_sq).2

/-- The real spectrum of `exampleSixMatrix` is `{Real.sqrt 5, -Real.sqrt 5}`. -/
theorem spectrum_exampleSixMatrix :
    spectrum ℝ exampleSixMatrix = {Real.sqrt 5, -Real.sqrt 5} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_mem_roots_charpoly, roots_charpoly_exampleSixMatrix]
  simp only [Multiset.mem_add, Multiset.mem_replicate, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The signed spectrum of `(⊤, completeSignatureOfGraph (exampleSixTwoGraph.descendantGraph 0))`
is `{Real.sqrt 5, -Real.sqrt 5}` (and likewise for any root `x : Fin 6`). -/
theorem signedSpectrum_exampleSixTwoGraph_zero :
    signedSpectrum (⊤ : SimpleGraph (Fin 6))
      (completeSignatureOfGraph (exampleSixTwoGraph.descendantGraph 0)) =
      {Real.sqrt 5, -Real.sqrt 5} := by
  rw [signedSpectrum_def, signedAdjMatrix_exampleSixTwoGraph_zero, spectrum_exampleSixMatrix]

/-- For every root `x : Fin 6`, the signed complete graph associated to
`exampleSixTwoGraph.descendantGraph x` has spectrum `{Real.sqrt 5, -Real.sqrt 5}`. -/
theorem signedSpectrum_exampleSixTwoGraph (x : Fin 6) :
    signedSpectrum (⊤ : SimpleGraph (Fin 6))
      (completeSignatureOfGraph (exampleSixTwoGraph.descendantGraph x)) =
      {Real.sqrt 5, -Real.sqrt 5} := by
  rw [signedSpectrum_completeSignatureOfGraph_descendantGraph isTwoGraph_exampleSixTwoGraph x 0,
    signedSpectrum_exampleSixTwoGraph_zero]

/-- Four-decimal numerical approximation bound `|√5 - 2.2361| < 1 / 10000` matching the reported
eigenvalues `±2.2361` of `exampleSixMatrix`. -/
theorem abs_sqrt_five_sub_approx : |Real.sqrt 5 - 2.2361| < 1 / 10000 := by
  have hlo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 5 < 2.2361 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2361)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_lt]
  constructor <;> linarith

end ExampleSix

end Papers.arxiv_1511_03511
