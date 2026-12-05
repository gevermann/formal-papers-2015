module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, N. K. Sudev, K. P. Chithra, "On
   the Pythagorean Holes of Certain Graphs", arXiv:1504.07714 (v1),
   https://arxiv.org/abs/1504.07714. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_1504_07714.Defs

/-!
# Graphical Embodiments of Pythagorean Triples: Construction, Extremality, and Uniqueness

This module formalizes Theorems 2.3 and 2.5 of Kok, Sudev, and Chithra (`arXiv:1504.07714v1`),
establishing exact vertex degrees, order `n₃ + 1`, size `n₁ + n₂ + n₃ - 3`, order/size
minimality, uniqueness up to isomorphism under nested neighborhood attachment, and a minimal
non-nested counterexample `altEmbodiment345` for `(3, 4, 5)`.

## Main declarations

- **Vertex degrees, order, and size (Theorem 2.5)**: `card_embVertex`,
  `graphicalEmbodiment_degree_inl_zero`, `graphicalEmbodiment_degree_inl_one`,
  `graphicalEmbodiment_degree_inl_two`, `graphicalEmbodiment_degree_v1`,
  `graphicalEmbodiment_degree_v2`, `graphicalEmbodiment_degree_v3`,
  `card_edgeFinset_graphicalEmbodiment`.
- **Existence, minimality, and uniqueness up to nested attachment (Theorem 2.3)**:
  `graphicalEmbodiment_has_pythagoreanHole`, `graphicalEmbodiment_min_order_and_size`,
  `graphicalEmbodiment_unique_nested`, and the non-nested counterexample `altEmbodiment345`
  on `Fin 6`.

## Source correspondence

- `Paper-3-Revised.tex:151-156`: Theorem 2.3 (`\label{T-GEPG1}`).
- `Paper-3-Revised.tex:180-197`: Theorem 2.5 (`\label{T-PGO1}`).
-/

namespace Papers.arxiv_1504_07714

open SimpleGraph MeasureTheory intervalIntegral

public section

/-! ### Order, Neighborhoods, Vertex Degrees, and Size (Theorem 2.5) -/

/-- The order (number of vertices) of `graphicalEmbodiment n₁ n₂ n₃` is `n₃ + 1` whenever
`2 ≤ n₁ ≤ n₂ ≤ n₃` (Theorem 2.5(i), `\label{T-PGO1}`). -/
theorem card_embVertex {n₁ n₂ n₃ : ℕ} (h1 : 2 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) :
    Fintype.card (EmbodimentVertex n₁ n₂ n₃) = n₃ + 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private def embV1 {n₁ n₂ n₃ : ℕ} : Fin (n₁ - 2) ↪ EmbodimentVertex n₁ n₂ n₃ where
  toFun x := .inr (.inl x)
  inj' _ _ h := Sum.inl.inj (Sum.inr.inj h)

@[simp]
private lemma embV1_apply {n₁ n₂ n₃ : ℕ} (x : Fin (n₁ - 2)) :
    (embV1 (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) x = .inr (.inl x) := rfl

private def embV2 {n₁ n₂ n₃ : ℕ} : Fin (n₂ - n₁) ↪ EmbodimentVertex n₁ n₂ n₃ where
  toFun y := .inr (.inr (.inl y))
  inj' _ _ h := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))

@[simp]
private lemma embV2_apply {n₁ n₂ n₃ : ℕ} (y : Fin (n₂ - n₁)) :
    (embV2 (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) y = .inr (.inr (.inl y)) := rfl

private def embV3 {n₁ n₂ n₃ : ℕ} : Fin (n₃ - n₂) ↪ EmbodimentVertex n₁ n₂ n₃ where
  toFun z := .inr (.inr (.inr z))
  inj' _ _ h := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))

@[simp]
private lemma embV3_apply {n₁ n₂ n₃ : ℕ} (z : Fin (n₃ - n₂)) :
    (embV3 (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) z = .inr (.inr (.inr z)) := rfl

private lemma neighborFinset_emb_inl_zero (n₁ n₂ n₃ : ℕ) :
    (graphicalEmbodiment n₁ n₂ n₃).neighborFinset (.inl 0) =
      insert (.inl 1) (insert (.inl 2) (Finset.univ.map embV1)) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
    embV1_apply]
  rcases w with j | x | y | z
  · fin_cases j <;> simp
  · exact ⟨fun _ ↦ Or.inr (Or.inr ⟨x, rfl⟩), fun _ ↦ graphicalEmbodiment_adj_inl_v1 0 x⟩
  · simp
  · simp

private lemma neighborFinset_emb_inl_one (n₁ n₂ n₃ : ℕ) :
    (graphicalEmbodiment n₁ n₂ n₃).neighborFinset (.inl 1) =
      insert (.inl 0) (insert (.inl 2)
        (Finset.univ.map embV1 ∪ Finset.univ.map embV2)) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
    Finset.mem_univ, true_and, embV1_apply, embV2_apply]
  rcases w with j | x | y | z
  · fin_cases j <;> simp
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)), fun _ ↦ graphicalEmbodiment_adj_inl_v1 1 x⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr ⟨y, rfl⟩)),
      fun _ ↦ (graphicalEmbodiment_adj_inl_v2 1 y).mpr (Or.inl rfl)⟩
  · simp

private lemma neighborFinset_emb_inl_two (n₁ n₂ n₃ : ℕ) :
    (graphicalEmbodiment n₁ n₂ n₃).neighborFinset (.inl 2) =
      insert (.inl 0) (insert (.inl 1)
        (Finset.univ.map embV1 ∪ Finset.univ.map embV2 ∪ Finset.univ.map embV3)) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
    Finset.mem_univ, true_and, embV1_apply, embV2_apply, embV3_apply]
  rcases w with j | x | y | z
  · fin_cases j <;> simp
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl (Or.inl ⟨x, rfl⟩))),
      fun _ ↦ graphicalEmbodiment_adj_inl_v1 2 x⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl (Or.inr ⟨y, rfl⟩))),
      fun _ ↦ (graphicalEmbodiment_adj_inl_v2 2 y).mpr (Or.inr rfl)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr ⟨z, rfl⟩)),
      fun _ ↦ (graphicalEmbodiment_adj_inl_v3 2 z).mpr rfl⟩

private lemma neighborFinset_emb_v1 {n₁ n₂ n₃ : ℕ} (x : Fin (n₁ - 2)) :
    (graphicalEmbodiment n₁ n₂ n₃).neighborFinset (.inr (.inl x)) =
      {.inl 0, .inl 1, .inl 2} := by
  ext w
  simp only [mem_neighborFinset, adj_comm, Finset.mem_insert, Finset.mem_singleton]
  rcases w with j | x' | y | z
  · fin_cases j <;> simp
  · simp [graphicalEmbodiment_not_adj_inr_inr]
  · simp [graphicalEmbodiment_not_adj_inr_inr]
  · simp [graphicalEmbodiment_not_adj_inr_inr]

private lemma neighborFinset_emb_v2 {n₁ n₂ n₃ : ℕ} (y : Fin (n₂ - n₁)) :
    (graphicalEmbodiment n₁ n₂ n₃).neighborFinset (.inr (.inr (.inl y))) =
      {.inl 1, .inl 2} := by
  ext w
  simp only [mem_neighborFinset, adj_comm, Finset.mem_insert, Finset.mem_singleton]
  rcases w with j | x | y' | z
  · fin_cases j <;> simp
  · simp [graphicalEmbodiment_not_adj_inr_inr]
  · simp [graphicalEmbodiment_not_adj_inr_inr]
  · simp [graphicalEmbodiment_not_adj_inr_inr]

private lemma neighborFinset_emb_v3 {n₁ n₂ n₃ : ℕ} (z : Fin (n₃ - n₂)) :
    (graphicalEmbodiment n₁ n₂ n₃).neighborFinset (.inr (.inr (.inr z))) =
      {.inl 2} := by
  ext w
  simp only [mem_neighborFinset, adj_comm, Finset.mem_singleton]
  rcases w with j | x | y | z'
  · fin_cases j <;> simp
  · simp [graphicalEmbodiment_not_adj_inr_inr]
  · simp [graphicalEmbodiment_not_adj_inr_inr]
  · simp [graphicalEmbodiment_not_adj_inr_inr]

/-- The first core vertex `.inl 0` has degree `n₁` in `graphicalEmbodiment n₁ n₂ n₃` when
`2 ≤ n₁`. -/
theorem graphicalEmbodiment_degree_inl_zero {n₁ n₂ n₃ : ℕ} (h1 : 2 ≤ n₁) :
    (graphicalEmbodiment n₁ n₂ n₃).degree (.inl 0) = n₁ := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_emb_inl_zero]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]
  · omega
  · simp [embV1]
  · simp [embV1]

/-- The second core vertex `.inl 1` has degree `n₂` in `graphicalEmbodiment n₁ n₂ n₃` when
`2 ≤ n₁ ≤ n₂`. -/
theorem graphicalEmbodiment_degree_inl_one {n₁ n₂ n₃ : ℕ} (h1 : 2 ≤ n₁) (h12 : n₁ ≤ n₂) :
    (graphicalEmbodiment n₁ n₂ n₃).degree (.inl 1) = n₂ := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_emb_inl_one]
  have hdisj : Disjoint (Finset.univ.map (embV1 (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)))
      (Finset.univ.map embV2) := by
    rw [Finset.disjoint_left]
    simp [embV1_apply, embV2_apply]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  · omega
  · simp [embV1_apply, embV2_apply]
  · simp [embV1_apply, embV2_apply]

/-- The third core vertex `.inl 2` has degree `n₃` in `graphicalEmbodiment n₁ n₂ n₃` when
`2 ≤ n₁ ≤ n₂ ≤ n₃`. -/
theorem graphicalEmbodiment_degree_inl_two {n₁ n₂ n₃ : ℕ}
    (h1 : 2 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) :
    (graphicalEmbodiment n₁ n₂ n₃).degree (.inl 2) = n₃ := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_emb_inl_two]
  have hd12 : Disjoint (Finset.univ.map (embV1 (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)))
      (Finset.univ.map embV2) := by
    rw [Finset.disjoint_left]; simp [embV1_apply, embV2_apply]
  have hd123 : Disjoint
      (Finset.univ.map (embV1 (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ∪ Finset.univ.map embV2)
      (Finset.univ.map embV3) := by
    rw [Finset.disjoint_left]; simp [embV1_apply, embV2_apply, embV3_apply]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    Finset.card_map, Finset.card_map, Finset.card_map,
    Finset.card_univ, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  · omega
  · simp [embV1_apply, embV2_apply, embV3_apply]
  · simp [embV1_apply, embV2_apply, embV3_apply]

/-- Every vertex in `V₁` has degree `3` in `graphicalEmbodiment n₁ n₂ n₃`. -/
@[simp]
theorem graphicalEmbodiment_degree_v1 {n₁ n₂ n₃ : ℕ} (x : Fin (n₁ - 2)) :
    (graphicalEmbodiment n₁ n₂ n₃).degree (.inr (.inl x)) = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_emb_v1]
  rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp

/-- Every vertex in `V₂` has degree `2` in `graphicalEmbodiment n₁ n₂ n₃`. -/
@[simp]
theorem graphicalEmbodiment_degree_v2 {n₁ n₂ n₃ : ℕ} (y : Fin (n₂ - n₁)) :
    (graphicalEmbodiment n₁ n₂ n₃).degree (.inr (.inr (.inl y))) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_emb_v2]
  rw [Finset.card_pair]; simp

/-- Every vertex in `V₃` has degree `1` in `graphicalEmbodiment n₁ n₂ n₃`. -/
@[simp]
theorem graphicalEmbodiment_degree_v3 {n₁ n₂ n₃ : ℕ} (z : Fin (n₃ - n₂)) :
    (graphicalEmbodiment n₁ n₂ n₃).degree (.inr (.inr (.inr z))) = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_emb_v3, Finset.card_singleton]

/-- The size (number of edges) of `graphicalEmbodiment n₁ n₂ n₃` is `n₁ + n₂ + n₃ - 3` whenever
`2 ≤ n₁ ≤ n₂ ≤ n₃` (Theorem 2.5(ii), `\label{T-PGO1}`). -/
theorem card_edgeFinset_graphicalEmbodiment {n₁ n₂ n₃ : ℕ}
    (h1 : 2 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) :
    (graphicalEmbodiment n₁ n₂ n₃).edgeFinset.card = n₁ + n₂ + n₃ - 3 := by
  have hsum := (graphicalEmbodiment n₁ n₂ n₃).sum_degrees_eq_twice_card_edges
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three,
    graphicalEmbodiment_degree_inl_zero h1,
    graphicalEmbodiment_degree_inl_one h1 h12,
    graphicalEmbodiment_degree_inl_two h1 h12 h23,
    graphicalEmbodiment_degree_v1, graphicalEmbodiment_degree_v2, graphicalEmbodiment_degree_v3,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-! ### Existence, Extremality, and Nested Uniqueness (Theorem 2.3) -/

/-- The core triangle `{.inl 0, .inl 1, .inl 2}` in `graphicalEmbodiment n₁ n₂ n₃` is a
Pythagorean hole realizing `(n₁, n₂, n₃)` (Theorem 2.3, `\label{T-GEPG1}`). -/
theorem graphicalEmbodiment_has_pythagoreanHole {n₁ n₂ n₃ : ℕ}
    (ht : IsOrderedPythagoreanTriple n₁ n₂ n₃) :
    IsPythagoreanHole (graphicalEmbodiment n₁ n₂ n₃)
      ({.inl 0, .inl 1, .inl 2} : Finset (EmbodimentVertex n₁ n₂ n₃)) := by
  have h3 : 3 ≤ n₁ := ht.three_le_left
  have ht' := (isOrderedPythagoreanTriple_iff n₁ n₂ n₃).mp ht
  have h1 : 2 ≤ n₁ := by omega
  have h12 : n₁ ≤ n₂ := by omega
  have h23 : n₂ ≤ n₃ := by omega
  rw [isPythagoreanHole_iff]
  refine ⟨?_, .inl 0, .inl 1, .inl 2, rfl, ?_⟩
  · rw [is3Clique_triple_iff]
    simp
  · rw [graphicalEmbodiment_degree_inl_zero h1, graphicalEmbodiment_degree_inl_one h1 h12,
      graphicalEmbodiment_degree_inl_two h1 h12 h23]
    exact ht

private def outsideTriangle {W : Type*} [Fintype W] [DecidableEq W] (u₁ u₂ u₃ : W) : Finset W :=
  Finset.univ \ {u₁, u₂, u₃}

private def externalNeighbors {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u₁ u₂ u₃ u : W) : Finset W :=
  H.neighborFinset u \ {u₁, u₂, u₃}

private lemma card_externalNeighbors_eq {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {u₁ u₂ u₃ : W}
    (hcl : H.IsNClique 3 {u₁, u₂, u₃}) :
    (externalNeighbors H u₁ u₂ u₃ u₁).card = H.degree u₁ - 2 ∧
    (externalNeighbors H u₁ u₂ u₃ u₂).card = H.degree u₂ - 2 ∧
    (externalNeighbors H u₁ u₂ u₃ u₃).card = H.degree u₃ - 2 := by
  have h3 := (is3Clique_triple_iff).mp hcl
  have h12 : u₁ ≠ u₂ := H.ne_of_adj h3.1
  have h13 : u₁ ≠ u₃ := H.ne_of_adj h3.2.1
  have h23 : u₂ ≠ u₃ := H.ne_of_adj h3.2.2
  have hinter1 : H.neighborFinset u₁ ∩ {u₁, u₂, u₃} = {u₂, u₃} := by
    ext w
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hadj, rfl | rfl | rfl⟩
      · exact absurd hadj H.irrefl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h3.1, Or.inr (Or.inl rfl)⟩
      · exact ⟨h3.2.1, Or.inr (Or.inr rfl)⟩
  have hinter2 : H.neighborFinset u₂ ∩ {u₁, u₂, u₃} = {u₁, u₃} := by
    ext w
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hadj, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd hadj H.irrefl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h3.1.symm, Or.inl rfl⟩
      · exact ⟨h3.2.2, Or.inr (Or.inr rfl)⟩
  have hinter3 : H.neighborFinset u₃ ∩ {u₁, u₂, u₃} = {u₁, u₂} := by
    ext w
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hadj, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hadj H.irrefl
    · rintro (rfl | rfl)
      · exact ⟨h3.2.1.symm, Or.inl rfl⟩
      · exact ⟨h3.2.2.symm, Or.inr (Or.inl rfl)⟩
  refine ⟨?_, ?_, ?_⟩
  · have := Finset.card_sdiff_add_card_inter (H.neighborFinset u₁) {u₁, u₂, u₃}
    rw [hinter1, Finset.card_pair h23, card_neighborFinset_eq_degree] at this
    unfold externalNeighbors; omega
  · have := Finset.card_sdiff_add_card_inter (H.neighborFinset u₂) {u₁, u₂, u₃}
    rw [hinter2, Finset.card_pair h13, card_neighborFinset_eq_degree] at this
    unfold externalNeighbors; omega
  · have := Finset.card_sdiff_add_card_inter (H.neighborFinset u₃) {u₁, u₂, u₃}
    rw [hinter3, Finset.card_pair h12, card_neighborFinset_eq_degree] at this
    unfold externalNeighbors; omega

private def boundaryEdges {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u₁ u₂ u₃ : W) : Finset (Sym2 W) :=
  ((externalNeighbors H u₁ u₂ u₃ u₁).image fun w ↦ s(u₁, w)) ∪
  (((externalNeighbors H u₁ u₂ u₃ u₂).image fun w ↦ s(u₂, w)) ∪
   ((externalNeighbors H u₁ u₂ u₃ u₃).image fun w ↦ s(u₃, w)))

private lemma boundaryEdges_subset {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (u₁ u₂ u₃ : W) :
    boundaryEdges H u₁ u₂ u₃ ⊆ H.edgeFinset \ {s(u₁, u₂), s(u₁, u₃), s(u₂, u₃)} := by
  intro e he
  simp only [boundaryEdges, externalNeighbors, Finset.mem_union, Finset.mem_image,
    Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at he
  rw [Finset.mem_sdiff, mem_edgeFinset]
  rcases he with ⟨w, ⟨hw, hnot⟩, rfl⟩ | ⟨w, ⟨hw, hnot⟩, rfl⟩ | ⟨w, ⟨hw, hnot⟩, rfl⟩
  · refine ⟨hw, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    tauto
  · refine ⟨hw, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    tauto
  · refine ⟨hw, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    tauto

private lemma card_boundaryEdges {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {u₁ u₂ u₃ : W}
    (hcl : H.IsNClique 3 {u₁, u₂, u₃}) :
    (boundaryEdges H u₁ u₂ u₃).card =
      (H.degree u₁ - 2) + (H.degree u₂ - 2) + (H.degree u₃ - 2) := by
  have h3 := (is3Clique_triple_iff).mp hcl
  have h12 : u₁ ≠ u₂ := H.ne_of_adj h3.1
  have h13 : u₁ ≠ u₃ := H.ne_of_adj h3.2.1
  have h23 : u₂ ≠ u₃ := H.ne_of_adj h3.2.2
  have hd23 : Disjoint ((externalNeighbors H u₁ u₂ u₃ u₂).image fun w ↦ s(u₂, w))
      ((externalNeighbors H u₁ u₂ u₃ u₃).image fun w ↦ s(u₃, w)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, externalNeighbors, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    rintro _ ⟨w, ⟨_, hnw⟩, rfl⟩ ⟨w', ⟨_, hnw'⟩, h⟩
    rw [Sym2.eq_iff] at h
    tauto
  have hd123 : Disjoint ((externalNeighbors H u₁ u₂ u₃ u₁).image fun w ↦ s(u₁, w))
      (((externalNeighbors H u₁ u₂ u₃ u₂).image fun w ↦ s(u₂, w)) ∪
       ((externalNeighbors H u₁ u₂ u₃ u₃).image fun w ↦ s(u₃, w))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_union, Finset.mem_image, externalNeighbors, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    rintro _ ⟨w, ⟨_, hnw⟩, rfl⟩ (⟨w', ⟨_, hnw'⟩, h⟩ | ⟨w', ⟨_, hnw'⟩, h⟩) <;>
      rw [Sym2.eq_iff] at h <;> tauto
  have hinj1 : Set.InjOn (fun w : W ↦ s(u₁, w)) (externalNeighbors H u₁ u₂ u₃ u₁) := by
    intro w _ w' _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hinj2 : Set.InjOn (fun w : W ↦ s(u₂, w)) (externalNeighbors H u₁ u₂ u₃ u₂) := by
    intro w _ w' _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hinj3 : Set.InjOn (fun w : W ↦ s(u₃, w)) (externalNeighbors H u₁ u₂ u₃ u₃) := by
    intro w _ w' _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hcards := card_externalNeighbors_eq hcl
  unfold boundaryEdges
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd23,
    Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2,
    Finset.card_image_of_injOn hinj3, hcards.1, hcards.2.1, hcards.2.2]
  omega

/-- Extremal lower bound on order and size (Theorem 2.3, `\label{T-GEPG1}`): any finite simple
graph `H` containing a `3`-clique `{u₁, u₂, u₃}` with degrees `n₁ ≤ n₂ ≤ n₃` has at least
`n₃ + 1` vertices and at least `n₁ + n₂ + n₃ - 3` edges. -/
theorem graphicalEmbodiment_min_order_and_size {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {n₁ n₂ n₃ : ℕ}
    (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) {u₁ u₂ u₃ : W}
    (hcl : H.IsNClique 3 {u₁, u₂, u₃})
    (hd1 : H.degree u₁ = n₁) (hd2 : H.degree u₂ = n₂) (hd3 : H.degree u₃ = n₃) :
    n₃ + 1 ≤ Fintype.card W ∧ n₁ + n₂ + n₃ - 3 ≤ H.edgeFinset.card := by
  have h3 := (is3Clique_triple_iff).mp hcl
  have h12_ne : u₁ ≠ u₂ := H.ne_of_adj h3.1
  have h13_ne : u₁ ≠ u₃ := H.ne_of_adj h3.2.1
  have h23_ne : u₂ ≠ u₃ := H.ne_of_adj h3.2.2
  have hn1 : 2 ≤ n₁ := by
    have hsub : ({u₂, u₃} : Finset W) ⊆ H.neighborFinset u₁ := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact h3.1
      · exact h3.2.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair h23_ne, card_neighborFinset_eq_degree, hd1] at hle
    exact hle
  refine ⟨?_, ?_⟩
  · have hnot : u₃ ∉ H.neighborFinset u₃ := by simp
    have hcard : (insert u₃ (H.neighborFinset u₃)).card = n₃ + 1 := by
      rw [Finset.card_insert_of_notMem hnot, card_neighborFinset_eq_degree, hd3]
    calc
      n₃ + 1 = (insert u₃ (H.neighborFinset u₃)).card := hcard.symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card W := Finset.card_univ
  · let Tedges : Finset (Sym2 W) := {s(u₁, u₂), s(u₁, u₃), s(u₂, u₃)}
    have hTsub : Tedges ⊆ H.edgeFinset := by
      intro e he
      simp only [Tedges, Finset.mem_insert, Finset.mem_singleton] at he
      rw [mem_edgeFinset]
      rcases he with rfl | rfl | rfl
      · exact h3.1
      · exact h3.2.1
      · exact h3.2.2
    have hTcard : Tedges.card = 3 := by
      simp only [Tedges]
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · rw [ne_eq, Sym2.eq_iff]; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; tauto
    have hBsub := boundaryEdges_subset (H := H) u₁ u₂ u₃
    have hBcard := card_boundaryEdges hcl
    rw [hd1, hd2, hd3] at hBcard
    have hdiff := Finset.card_sdiff_add_card_eq_card hTsub
    rw [hTcard] at hdiff
    change (H.edgeFinset \ {s(u₁, u₂), s(u₁, u₃), s(u₂, u₃)}).card + 3 = H.edgeFinset.card at hdiff
    have hle := Finset.card_le_card hBsub
    omega

/-- Uniqueness of the graphical embodiment under nested neighborhood attachment
(Theorem 2.3, `\label{T-GEPG1}`): any finite simple graph `H` of minimum order `n₃ + 1` and
minimum size `n₁ + n₂ + n₃ - 3` containing a `3`-clique `{u₁, u₂, u₃}` with degrees
`(n₁, n₂, n₃)` and nested external neighborhoods `N_R(u₁) ⊆ N_R(u₂)` is isomorphic to
`graphicalEmbodiment n₁ n₂ n₃`. -/
theorem graphicalEmbodiment_unique_nested {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {n₁ n₂ n₃ : ℕ}
    (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃)
    (horder : Fintype.card W = n₃ + 1)
    (hsize : H.edgeFinset.card = n₁ + n₂ + n₃ - 3)
    {u₁ u₂ u₃ : W} (hcl : H.IsNClique 3 {u₁, u₂, u₃})
    (hd1 : H.degree u₁ = n₁) (hd2 : H.degree u₂ = n₂) (hd3 : H.degree u₃ = n₃)
    (hnest : ∀ w, w ≠ u₁ → w ≠ u₂ → w ≠ u₃ → H.Adj u₁ w → H.Adj u₂ w) :
    Nonempty (H ≃g graphicalEmbodiment n₁ n₂ n₃) := by
  have h3 := (is3Clique_triple_iff).mp hcl
  have h12_ne : u₁ ≠ u₂ := H.ne_of_adj h3.1
  have h13_ne : u₁ ≠ u₃ := H.ne_of_adj h3.2.1
  have h23_ne : u₂ ≠ u₃ := H.ne_of_adj h3.2.2
  have hn1 : 2 ≤ n₁ := by
    have hsub : ({u₂, u₃} : Finset W) ⊆ H.neighborFinset u₁ := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact h3.1
      · exact h3.2.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair h23_ne, card_neighborFinset_eq_degree, hd1] at hle; exact hle
  let T : Finset W := {u₁, u₂, u₃}
  have hTcard : T.card = 3 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23_ne]
    simp [h12_ne, h13_ne]
  let R : Finset W := outsideTriangle u₁ u₂ u₃
  have hRcard : R.card = n₃ - 2 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ, horder, hTcard] at this
    change R.card + 3 = n₃ + 1 at this
    omega
  let N₁ : Finset W := externalNeighbors H u₁ u₂ u₃ u₁
  let N₂ : Finset W := externalNeighbors H u₁ u₂ u₃ u₂
  let N₃ : Finset W := externalNeighbors H u₁ u₂ u₃ u₃
  have hNcards := card_externalNeighbors_eq hcl
  have hN1card : N₁.card = n₁ - 2 := by rw [← hd1]; exact hNcards.1
  have hN2card : N₂.card = n₂ - 2 := by rw [← hd2]; exact hNcards.2.1
  have hN3card : N₃.card = n₃ - 2 := by rw [← hd3]; exact hNcards.2.2
  have hN1R : N₁ ⊆ R := fun w hw ↦ by
    simp only [N₁, R, externalNeighbors, outsideTriangle, Finset.mem_sdiff] at hw ⊢
    exact ⟨Finset.mem_univ w, hw.2⟩
  have hN2R : N₂ ⊆ R := fun w hw ↦ by
    simp only [N₂, R, externalNeighbors, outsideTriangle, Finset.mem_sdiff] at hw ⊢
    exact ⟨Finset.mem_univ w, hw.2⟩
  have hN3R : N₃ ⊆ R := fun w hw ↦ by
    simp only [N₃, R, externalNeighbors, outsideTriangle, Finset.mem_sdiff] at hw ⊢
    exact ⟨Finset.mem_univ w, hw.2⟩
  have hN3_eq_R : N₃ = R := Finset.eq_of_subset_of_card_le hN3R (by omega)
  have hN1N2 : N₁ ⊆ N₂ := fun w hw ↦ by
    simp only [N₁, N₂, externalNeighbors, Finset.mem_sdiff, mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    push Not at hw
    exact ⟨hnest w hw.2.1 hw.2.2.1 hw.2.2.2 hw.1, by simp [hw.2]⟩
  let Tedges : Finset (Sym2 W) := {s(u₁, u₂), s(u₁, u₃), s(u₂, u₃)}
  have hTedges_sub : Tedges ⊆ H.edgeFinset := by
    intro e he; simp only [Tedges, Finset.mem_insert, Finset.mem_singleton] at he
    rw [mem_edgeFinset]
    rcases he with rfl | rfl | rfl
    · exact h3.1
    · exact h3.2.1
    · exact h3.2.2
  have hTedges_card : Tedges.card = 3 := by
    simp only [Tedges]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · rw [ne_eq, Sym2.eq_iff]; tauto
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; tauto
  have hB_eq : boundaryEdges H u₁ u₂ u₃ = H.edgeFinset \ Tedges := by
    refine Finset.eq_of_subset_of_card_le (boundaryEdges_subset u₁ u₂ u₃) ?_
    have hdiff := Finset.card_sdiff_add_card_eq_card hTedges_sub
    rw [hTedges_card] at hdiff
    have hBcard := card_boundaryEdges hcl
    rw [hd1, hd2, hd3] at hBcard
    omega
  have hR_indep : ∀ a ∈ R, ∀ b ∈ R, ¬ H.Adj a b := by
    intro a ha b hb hadj
    have he : s(a, b) ∈ H.edgeFinset \ Tedges := by
      rw [Finset.mem_sdiff, mem_edgeFinset]
      refine ⟨hadj, ?_⟩
      simp only [R, outsideTriangle, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton] at ha hb
      simp only [Tedges, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      tauto
    rw [← hB_eq] at he
    simp only [boundaryEdges, externalNeighbors, Finset.mem_union, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at he
    simp only [R, outsideTriangle, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at ha hb
    rcases he with ⟨w, ⟨_, hnw⟩, h⟩ | ⟨w, ⟨_, hnw⟩, h⟩ | ⟨w, ⟨_, hnw⟩, h⟩ <;>
      rw [Sym2.eq_iff] at h <;> tauto
  let W₁ : Finset W := N₁
  let W₂ : Finset W := N₂ \ N₁
  let W₃ : Finset W := R \ N₂
  have hW1card : W₁.card = n₁ - 2 := hN1card
  have hW2card : W₂.card = n₂ - n₁ := by
    have := Finset.card_sdiff_add_card_eq_card hN1N2
    change W₂.card + N₁.card = N₂.card at this
    omega
  have hW3card : W₃.card = n₃ - n₂ := by
    have := Finset.card_sdiff_add_card_eq_card hN2R
    change W₃.card + N₂.card = R.card at this
    omega
  let e₁ : {w : W // w ∈ W₁} ≃ Fin (n₁ - 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW1card])
  let e₂ : {w : W // w ∈ W₂} ≃ Fin (n₂ - n₁) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW2card])
  let e₃ : {w : W // w ∈ W₃} ≃ Fin (n₃ - n₂) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW3card])
  let toEmb (w : W) : EmbodimentVertex n₁ n₂ n₃ :=
    if w = u₁ then .inl 0
    else if w = u₂ then .inl 1
    else if w = u₃ then .inl 2
    else if hw1 : w ∈ W₁ then .inr (.inl (e₁ ⟨w, hw1⟩))
    else if hw2 : w ∈ W₂ then .inr (.inr (.inl (e₂ ⟨w, hw2⟩)))
    else if hw3 : w ∈ W₃ then .inr (.inr (.inr (e₃ ⟨w, hw3⟩)))
    else .inl 0
  have hmem_cases (w : W) :
      w = u₁ ∨ w = u₂ ∨ w = u₃ ∨ w ∈ W₁ ∨ w ∈ W₂ ∨ w ∈ W₃ := by
    by_cases h1 : w = u₁; · exact Or.inl h1
    by_cases h2 : w = u₂; · exact Or.inr (Or.inl h2)
    by_cases h3w : w = u₃; · exact Or.inr (Or.inr (Or.inl h3w))
    have hwR : w ∈ R := by
      simp [R, outsideTriangle, h1, h2, h3w]
    by_cases hw1 : w ∈ N₁
    · exact Or.inr (Or.inr (Or.inr (Or.inl hw1)))
    · by_cases hw2 : w ∈ N₂
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hw2, hw1⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hwR, hw2⟩)))))
  have htoEmb_u1 : toEmb u₁ = .inl 0 := by simp [toEmb]
  have htoEmb_u2 : toEmb u₂ = .inl 1 := by simp [toEmb, h12_ne.symm]
  have htoEmb_u3 : toEmb u₃ = .inl 2 := by simp [toEmb, h13_ne.symm, h23_ne.symm]
  have htoEmb_W1 {w : W} (hw : w ∈ W₁) : toEmb w = .inr (.inl (e₁ ⟨w, hw⟩)) := by
    have hR := hN1R hw
    simp only [R, outsideTriangle, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at hR
    push Not at hR
    simp [toEmb, hR.2.1, hR.2.2.1, hR.2.2.2, hw]
  have htoEmb_W2 {w : W} (hw : w ∈ W₂) : toEmb w = .inr (.inr (.inl (e₂ ⟨w, hw⟩))) := by
    have hw2 := (Finset.mem_sdiff.mp hw).1
    have hw1 : w ∉ W₁ := (Finset.mem_sdiff.mp hw).2
    have hR := hN2R hw2
    simp only [R, outsideTriangle, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at hR
    push Not at hR
    simp [toEmb, hR.2.1, hR.2.2.1, hR.2.2.2, hw1, hw]
  have htoEmb_W3 {w : W} (hw : w ∈ W₃) : toEmb w = .inr (.inr (.inr (e₃ ⟨w, hw⟩))) := by
    have hR := (Finset.mem_sdiff.mp hw).1
    have hw2 := (Finset.mem_sdiff.mp hw).2
    have hw1 : w ∉ W₁ := fun h ↦ hw2 (hN1N2 h)
    have hw2' : w ∉ W₂ := fun h ↦ hw2 (Finset.mem_sdiff.mp h).1
    simp only [R, outsideTriangle, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at hR
    push Not at hR
    simp [toEmb, hR.2.1, hR.2.2.1, hR.2.2.2, hw1, hw2', hw]
  have hinj : Function.Injective toEmb := by
    intro a b hab
    rcases hmem_cases a with ha | ha | ha | ha1 | ha2 | ha3 <;>
    rcases hmem_cases b with hb | hb | hb | hb1 | hb2 | hb3
    all_goals
      try rw [ha] at hab
      try rw [hb] at hab
      try rw [htoEmb_u1] at hab
      try rw [htoEmb_u2] at hab
      try rw [htoEmb_u3] at hab
      try rw [htoEmb_W1 ha1] at hab
      try rw [htoEmb_W2 ha2] at hab
      try rw [htoEmb_W3 ha3] at hab
      try rw [htoEmb_W1 hb1] at hab
      try rw [htoEmb_W2 hb2] at hab
      try rw [htoEmb_W3 hb3] at hab
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.reduceEq,
        EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at hab
    any_goals exact hab
    all_goals exact ha.trans hb.symm
  let equivEmb : W ≃ EmbodimentVertex n₁ n₂ n₃ :=
    Equiv.ofBijective toEmb
      ((Fintype.bijective_iff_injective_and_card toEmb).mpr
        ⟨hinj, by rw [horder, card_embVertex hn1 h12 h23]⟩)
  have hW1_adj : ∀ {w : W}, w ∈ W₁ → H.Adj u₁ w := fun {w} hw ↦
    (SimpleGraph.mem_neighborFinset H u₁ w).mp (Finset.mem_sdiff.mp hw).1
  have hW2_not_u1 : ∀ {w : W}, w ∈ W₂ → ¬ H.Adj u₁ w := fun {w} hw hadj ↦
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mpr
      ⟨(SimpleGraph.mem_neighborFinset H u₁ w).mpr hadj,
       (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2⟩)
  have hW2_adj : ∀ {w : W}, w ∈ W₂ → H.Adj u₂ w := fun {w} hw ↦
    (SimpleGraph.mem_neighborFinset H u₂ w).mp
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1
  have hW3_not_u2 : ∀ {w : W}, w ∈ W₃ → ¬ H.Adj u₂ w := fun {w} hw hadj ↦
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mpr
      ⟨(SimpleGraph.mem_neighborFinset H u₂ w).mpr hadj,
       (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2⟩)
  have hW3_not_u1 : ∀ {w : W}, w ∈ W₃ → ¬ H.Adj u₁ w := fun {w} hw hadj ↦
    (Finset.mem_sdiff.mp hw).2 (hN1N2 (Finset.mem_sdiff.mpr
      ⟨(SimpleGraph.mem_neighborFinset H u₁ w).mpr hadj,
       (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2⟩))
  have hR_adj_u3 : ∀ {w : W}, w ∈ R → H.Adj u₃ w := fun {w} hw ↦ by
    have hw3 : w ∈ N₃ := hN3_eq_R ▸ hw
    exact (SimpleGraph.mem_neighborFinset H u₃ w).mp (Finset.mem_sdiff.mp hw3).1
  refine ⟨{
    toEquiv := equivEmb
    map_rel_iff' := by
      intro a b
      change (graphicalEmbodiment n₁ n₂ n₃).Adj (toEmb a) (toEmb b) ↔ H.Adj a b
      rcases hmem_cases a with ha | ha | ha | ha1 | ha2 | ha3 <;>
      rcases hmem_cases b with hb | hb | hb | hb1 | hb2 | hb3
      · rw [ha, hb]; simp [htoEmb_u1]
      · rw [ha, hb]; simp [htoEmb_u1, htoEmb_u2, h3.1]
      · rw [ha, hb]; simp [htoEmb_u1, htoEmb_u3, h3.2.1]
      · rw [ha, htoEmb_u1, htoEmb_W1 hb1]; simp [hW1_adj hb1]
      · rw [ha, htoEmb_u1, htoEmb_W2 hb2]; simp [hW2_not_u1 hb2]
      · rw [ha, htoEmb_u1, htoEmb_W3 hb3]; simp [hW3_not_u1 hb3]
      · rw [ha, hb]; simp [htoEmb_u2, htoEmb_u1, h3.1.symm]
      · rw [ha, hb]; simp [htoEmb_u2]
      · rw [ha, hb]; simp [htoEmb_u2, htoEmb_u3, h3.2.2]
      · rw [ha, htoEmb_u2, htoEmb_W1 hb1]
        have hadj : H.Adj u₂ b :=
          (SimpleGraph.mem_neighborFinset H u₂ b).mp (Finset.mem_sdiff.mp (hN1N2 hb1)).1
        simp [hadj]
      · rw [ha, htoEmb_u2, htoEmb_W2 hb2]; simp [hW2_adj hb2]
      · rw [ha, htoEmb_u2, htoEmb_W3 hb3]; simp [hW3_not_u2 hb3]
      · rw [ha, hb]; simp [htoEmb_u3, htoEmb_u1, h3.2.1.symm]
      · rw [ha, hb]; simp [htoEmb_u3, htoEmb_u2, h3.2.2.symm]
      · rw [ha, hb]; simp [htoEmb_u3]
      · rw [ha, htoEmb_u3, htoEmb_W1 hb1]; simp [hR_adj_u3 (hN1R hb1)]
      · rw [ha, htoEmb_u3, htoEmb_W2 hb2]
        simp [hR_adj_u3 (hN2R (Finset.mem_sdiff.mp hb2).1)]
      · rw [ha, htoEmb_u3, htoEmb_W3 hb3]
        simp [hR_adj_u3 (Finset.mem_sdiff.mp hb3).1]
      · rw [hb, htoEmb_W1 ha1, htoEmb_u1, adj_comm, H.adj_comm]; simp [hW1_adj ha1]
      · rw [hb, htoEmb_W1 ha1, htoEmb_u2, adj_comm, H.adj_comm]
        have hadj : H.Adj u₂ a :=
          (SimpleGraph.mem_neighborFinset H u₂ a).mp (Finset.mem_sdiff.mp (hN1N2 ha1)).1
        simp [hadj]
      · rw [hb, htoEmb_W1 ha1, htoEmb_u3, adj_comm, H.adj_comm]; simp [hR_adj_u3 (hN1R ha1)]
      · rw [htoEmb_W1 ha1, htoEmb_W1 hb1]
        simp [hR_indep a (hN1R ha1) b (hN1R hb1)]
      · rw [htoEmb_W1 ha1, htoEmb_W2 hb2]
        simp [hR_indep a (hN1R ha1) b (hN2R (Finset.mem_sdiff.mp hb2).1)]
      · rw [htoEmb_W1 ha1, htoEmb_W3 hb3]
        simp [hR_indep a (hN1R ha1) b (Finset.mem_sdiff.mp hb3).1]
      · rw [hb, htoEmb_W2 ha2, htoEmb_u1, adj_comm, H.adj_comm]; simp [hW2_not_u1 ha2]
      · rw [hb, htoEmb_W2 ha2, htoEmb_u2, adj_comm, H.adj_comm]; simp [hW2_adj ha2]
      · rw [hb, htoEmb_W2 ha2, htoEmb_u3, adj_comm, H.adj_comm]
        simp [hR_adj_u3 (hN2R (Finset.mem_sdiff.mp ha2).1)]
      · rw [htoEmb_W2 ha2, htoEmb_W1 hb1]
        simp [hR_indep a (hN2R (Finset.mem_sdiff.mp ha2).1) b (hN1R hb1)]
      · rw [htoEmb_W2 ha2, htoEmb_W2 hb2]
        simp [hR_indep a (hN2R (Finset.mem_sdiff.mp ha2).1) b (hN2R (Finset.mem_sdiff.mp hb2).1)]
      · rw [htoEmb_W2 ha2, htoEmb_W3 hb3]
        simp [hR_indep a (hN2R (Finset.mem_sdiff.mp ha2).1) b (Finset.mem_sdiff.mp hb3).1]
      · rw [hb, htoEmb_W3 ha3, htoEmb_u1, adj_comm, H.adj_comm]; simp [hW3_not_u1 ha3]
      · rw [hb, htoEmb_W3 ha3, htoEmb_u2, adj_comm, H.adj_comm]; simp [hW3_not_u2 ha3]
      · rw [hb, htoEmb_W3 ha3, htoEmb_u3, adj_comm, H.adj_comm]
        simp [hR_adj_u3 (Finset.mem_sdiff.mp ha3).1]
      · rw [htoEmb_W3 ha3, htoEmb_W1 hb1]
        simp [hR_indep a (Finset.mem_sdiff.mp ha3).1 b (hN1R hb1)]
      · rw [htoEmb_W3 ha3, htoEmb_W2 hb2]
        simp [hR_indep a (Finset.mem_sdiff.mp ha3).1 b (hN2R (Finset.mem_sdiff.mp hb2).1)]
      · rw [htoEmb_W3 ha3, htoEmb_W3 hb3]
        simp [hR_indep a (Finset.mem_sdiff.mp ha3).1 b (Finset.mem_sdiff.mp hb3).1]
  }⟩

/-- Boolean adjacency predicate for the non-nested `(3, 4, 5)` counterexample `altEmbodiment345`. -/
@[expose]
def altEmbAdjBool : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => true
  | 0, 3 | 3, 0 | 2, 3 | 3, 2 => true
  | 1, 4 | 4, 1 | 2, 4 | 4, 2 => true
  | 1, 5 | 5, 1 | 2, 5 | 5, 2 => true
  | _, _ => false

/-- An alternative minimal-order (`6` vertices) and minimal-size (`9` edges) simple graph on
`Fin 6` containing a Pythagorean hole `{0, 1, 2}` for `(3, 4, 5)` without nested external
neighborhoods (`3` is attached to `{0, 2}` rather than `{0, 1, 2}`, while `4` and `5` are
attached to `{1, 2}`). -/
@[expose]
def altEmbodiment345 : SimpleGraph (Fin 6) where
  Adj u v := altEmbAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelAltEmbodiment345Adj : DecidableRel altEmbodiment345.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (altEmbAdjBool u v = true))

theorem altEmbodiment345_card_edges : altEmbodiment345.edgeFinset.card = 9 := by
  decide

theorem altEmbodiment345_has_pythagoreanHole :
    IsPythagoreanHole altEmbodiment345 ({0, 1, 2} : Finset (Fin 6)) := by
  rw [isPythagoreanHole_iff]
  refine ⟨by decide, 0, 1, 2, rfl, ?_⟩
  rw [isOrderedPythagoreanTriple_iff]
  decide

theorem pythagoreanHoleFinset_altEmbodiment345 :
    pythagoreanHoleFinset altEmbodiment345 = {({0, 1, 2} : Finset (Fin 6))} := by
  ext s
  rw [mem_pythagoreanHoleFinset_iff, Finset.mem_singleton]
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ altEmbodiment345_has_pythagoreanHole⟩
  rw [isPythagoreanHole_iff] at hs
  rcases hs with ⟨hcl, u, v, w, rfl, hp⟩
  rw [isOrderedPythagoreanTriple_iff] at hp
  revert u v w
  decide

theorem pythagoreanHoleNumber_altEmbodiment345 :
    pythagoreanHoleNumber altEmbodiment345 = 1 := by
  rw [pythagoreanHoleNumber_def, pythagoreanHoleFinset_altEmbodiment345, Finset.card_singleton]

end

end Papers.arxiv_1504_07714
