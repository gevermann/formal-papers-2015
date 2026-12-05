module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lihua You, Yujie Shu, Pingzhi Yuan, "Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications", arXiv:1507.07059 (v1),
https://arxiv.org/abs/1507.07059. Original paper copyright (c) 2015 Lihua You, Yujie Shu,
Pingzhi Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.MultiStar
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Papers.arxiv_1507_07059.MatrixEquality

/-!
# Section 3 Graph Invariants, Matrix Bridges, and Adjacency Spectral Radius Bounds

This module establishes the shared Section 3 graph invariants, pairwise spectral bound functions,
and adjacency/distance matrix bridge lemmas, together with the two-sided pairwise geometric-mean
neighbor-average-degree bounds and equality characterizations (`\label{theo35}`, `\label{eq31}`)
for the adjacency spectral radius $\rho(G)$ of a finite connected simple graph in Subsection 3.1 of
Lihua You, Yujie Shu, and Pingzhi Yuan, *Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications* (`arXiv:1507.07059v1`).

## Main declarations

- **Graph invariants and pairwise bound functions**:
  `Papers.arxiv_1507_07059.Graph.secondDistDegree`,
  `Papers.arxiv_1507_07059.Graph.distSpectralRadius`,
  `Papers.arxiv_1507_07059.Graph.signlessLapPairBound`,
  `Papers.arxiv_1507_07059.Graph.distPairBound`,
  `Papers.arxiv_1507_07059.Graph.distSignlessLapPairBound`,
  `Papers.arxiv_1507_07059.Graph.adjPairs`,
  `Papers.arxiv_1507_07059.Graph.HasBipartiteConstNeighborAvgDegree`.
- **Adjacency and distance matrix bridges**:
  `Papers.arxiv_1507_07059.Graph.adjPairs_nonempty`,
  `Papers.arxiv_1507_07059.Graph.rowSum_adjMatrix`,
  `Papers.arxiv_1507_07059.Graph.secondRowSum_div_rowSum_adjMatrix`,
  `Papers.arxiv_1507_07059.Graph.adjMatrix_diagShiftPairBound_deg`,
  `Papers.arxiv_1507_07059.Graph.adjMatrix_add_diagonal_rowSum`,
  `Papers.arxiv_1507_07059.Graph.isIrreducible_distanceMatrix`,
  `Papers.arxiv_1507_07059.Graph.rowSum_distanceMatrix`,
  `Papers.arxiv_1507_07059.Graph.secondRowSum_distanceMatrix`,
  `Papers.arxiv_1507_07059.Graph.distanceMatrix_diagShiftPairBound_zero`,
  `Papers.arxiv_1507_07059.Graph.distanceMatrix_diagShiftPairBound_tr`,
  `Papers.arxiv_1507_07059.Graph.distanceMatrix_add_diagonal_rowSum`.
- **Subsection 3.1 — Adjacency spectral radius (`\label{theo35}`)**:
  `Papers.arxiv_1507_07059.Graph.min_sqrt_neighborAvgDegree_le_adjSpectralRadius`,
  `Papers.arxiv_1507_07059.Graph.adjSpectralRadius_le_max_sqrt_neighborAvgDegree`,
  `Papers.arxiv_1507_07059.Graph.adjSpectralRadius_eq_max_sqrt_neighborAvgDegree_iff`,
  `Papers.arxiv_1507_07059.Graph.adjSpectralRadius_eq_min_sqrt_neighborAvgDegree_iff`.

## Source correspondence

- `main.tex` (`arXiv:1507.07059v1`, Section 3, Subsection 3.1):
  - `\label{theo35}` (`\label{eq31}`):
    `Papers.arxiv_1507_07059.Graph.min_sqrt_neighborAvgDegree_le_adjSpectralRadius`,
    `Papers.arxiv_1507_07059.Graph.adjSpectralRadius_le_max_sqrt_neighborAvgDegree`,
    `Papers.arxiv_1507_07059.Graph.adjSpectralRadius_eq_max_sqrt_neighborAvgDegree_iff`,
    `Papers.arxiv_1507_07059.Graph.adjSpectralRadius_eq_min_sqrt_neighborAvgDegree_iff`.
-/

public section

namespace Papers.arxiv_1507_07059.Graph

open Matrix SimpleGraph
open scoped Matrix

section Definitions

variable {V : Type*} [Fintype V]

/-- The second distance degree `T_i = ∑ j, d_G(i, j) * Tr_G(j)` of a vertex `i` in `G`. -/
noncomputable def secondDistDegree (G : SimpleGraph V) (i : V) : ℕ :=
  ∑ j : V, G.dist i j * G.transmission j

/-- Definitional unfolding of `secondDistDegree`. -/
lemma secondDistDegree_def (G : SimpleGraph V) (i : V) :
    secondDistDegree G i = ∑ j : V, G.dist i j * G.transmission j := by rfl

/-- The distance spectral radius `ρ^D(G)` of a finite simple graph `G`, defined as the real
spectral radius of `G.distanceMatrix ℝ`. -/
noncomputable def distSpectralRadius (G : SimpleGraph V) : ℝ :=
  (G.distanceMatrix ℝ).realSpectralRadius

/-- Definitional unfolding of `distSpectralRadius`. -/
lemma distSpectralRadius_def (G : SimpleGraph V) :
    distSpectralRadius G = (G.distanceMatrix ℝ).realSpectralRadius := by rfl

/-- The pairwise signless Laplacian bound
`g(i, j) = (d_i + d_j + √((d_i - d_j)² + 4 m_i m_j)) / 2`. -/
noncomputable def signlessLapPairBound (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℝ :=
  ((G.degree i : ℝ) + (G.degree j : ℝ) +
    Real.sqrt (((G.degree i : ℝ) - (G.degree j : ℝ)) ^ 2 +
      4 * G.neighborAvgDegree i * G.neighborAvgDegree j)) / 2

/-- Definitional unfolding of `signlessLapPairBound`. -/
lemma signlessLapPairBound_def (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    signlessLapPairBound G i j =
      ((G.degree i : ℝ) + (G.degree j : ℝ) +
        Real.sqrt (((G.degree i : ℝ) - (G.degree j : ℝ)) ^ 2 +
          4 * G.neighborAvgDegree i * G.neighborAvgDegree j)) / 2 := by rfl

/-- The pairwise distance spectral bound `√((T_i * T_j) / (D_i * D_j))`. -/
noncomputable def distPairBound (G : SimpleGraph V) (i j : V) : ℝ :=
  Real.sqrt (((secondDistDegree G i : ℝ) * (secondDistDegree G j : ℝ)) /
    ((G.transmission i : ℝ) * (G.transmission j : ℝ)))

/-- Definitional unfolding of `distPairBound`. -/
lemma distPairBound_def (G : SimpleGraph V) (i j : V) :
    distPairBound G i j =
      Real.sqrt (((secondDistDegree G i : ℝ) * (secondDistDegree G j : ℝ)) /
        ((G.transmission i : ℝ) * (G.transmission j : ℝ))) := by rfl

/-- The pairwise distance signless Laplacian bound
`h(i, j) = (D_i + D_j + √((D_i - D_j)² + 4 (T_i T_j) / (D_i D_j))) / 2`. -/
noncomputable def distSignlessLapPairBound (G : SimpleGraph V) (i j : V) : ℝ :=
  ((G.transmission i : ℝ) + (G.transmission j : ℝ) +
    Real.sqrt (((G.transmission i : ℝ) - (G.transmission j : ℝ)) ^ 2 +
      4 * ((secondDistDegree G i : ℝ) * (secondDistDegree G j : ℝ)) /
        ((G.transmission i : ℝ) * (G.transmission j : ℝ)))) / 2

/-- Definitional unfolding of `distSignlessLapPairBound`. -/
lemma distSignlessLapPairBound_def (G : SimpleGraph V) (i j : V) :
    distSignlessLapPairBound G i j =
      ((G.transmission i : ℝ) + (G.transmission j : ℝ) +
        Real.sqrt (((G.transmission i : ℝ) - (G.transmission j : ℝ)) ^ 2 +
          4 * ((secondDistDegree G i : ℝ) * (secondDistDegree G j : ℝ)) /
            ((G.transmission i : ℝ) * (G.transmission j : ℝ)))) / 2 := by rfl

/-- The finset of ordered adjacent vertex pairs `(i, j)` with `G.Adj i j`. -/
noncomputable def adjPairs (G : SimpleGraph V) : Finset (V × V) := by
  classical exact Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2

/-- Definitional unfolding of `adjPairs`. -/
lemma adjPairs_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjPairs G = Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 := by
  classical
  unfold adjPairs
  congr 1

/-- Membership characterization of `adjPairs`. -/
@[simp, grind =]
theorem mem_adjPairs {G : SimpleGraph V} {p : V × V} :
    p ∈ adjPairs G ↔ G.Adj p.1 p.2 := by
  classical simp [adjPairs]

/-- Bipartite constant neighbor-average-degree property: `G` is bipartite with a nonempty
bipartition `(U, W)` such that vertices in the same part have equal average neighbor degree. -/
@[expose]
def HasBipartiteConstNeighborAvgDegree (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ U W : Set V, U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
    (∀ u v, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) ∧
    (∀ u₁ ∈ U, ∀ u₂ ∈ U, G.neighborAvgDegree u₁ = G.neighborAvgDegree u₂) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, G.neighborAvgDegree w₁ = G.neighborAvgDegree w₂)

/-- Definitional unfolding of `HasBipartiteConstNeighborAvgDegree`. -/
lemma hasBipartiteConstNeighborAvgDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasBipartiteConstNeighborAvgDegree G ↔
      ∃ U W : Set V, U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
        (∀ u v, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) ∧
        (∀ u₁ ∈ U, ∀ u₂ ∈ U, G.neighborAvgDegree u₁ = G.neighborAvgDegree u₂) ∧
        (∀ w₁ ∈ W, ∀ w₂ ∈ W, G.neighborAvgDegree w₁ = G.neighborAvgDegree w₂) := Iff.rfl

end Definitions

/-! ### Matrix bridges for adjacency and distance matrices of a connected simple graph -/

section Bridges

private lemma adjMatrix_diag_zero {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.adjMatrix ℝ i i = 0 := by
  simp [adjMatrix_apply]

/-- The nonzero entry pairs of `G.adjMatrix ℝ` coincide with `adjPairs G`. -/
lemma adjMatrix_nonzeroEntryPairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    nonzeroEntryPairs (G.adjMatrix ℝ) = adjPairs G := by
  ext ⟨i, j⟩
  simp only [mem_nonzeroEntryPairs, mem_adjPairs, adjMatrix_apply]
  split_ifs with h <;> simp [h]

/-- In a connected simple graph on a nontrivial vertex type, `adjPairs G` is nonempty. -/
theorem adjPairs_nonempty {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : (adjPairs G).Nonempty := by
  classical
  have h := nonzeroEntryPairs_nonempty_of_isIrreducible hG.isIrreducible_adjMatrix
  rwa [adjMatrix_nonzeroEntryPairs] at h

/-- The `i`-th row sum of `G.adjMatrix ℝ` equals `(G.degree i : ℝ)`. -/
lemma rowSum_adjMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) : (G.adjMatrix ℝ).rowSum i = (G.degree i : ℝ) := by
  rw [rowSum_apply]
  have : ∑ j : V, G.adjMatrix ℝ i j = ∑ j : V, if G.Adj i j then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [adjMatrix_apply]
  rw [this, Finset.sum_boole, ← card_neighborFinset_eq_degree]
  congr 1
  refine congrArg Finset.card ?_
  ext j
  simp [mem_neighborFinset]

private lemma secondRowSum_adjMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    secondRowSum (G.adjMatrix ℝ) i = (G.degree i : ℝ) * G.neighborAvgDegree i := by
  rw [secondRowSum_def, degree_mul_neighborAvgDegree]
  have h1 : ∑ j : V, G.adjMatrix ℝ i j * (G.adjMatrix ℝ).rowSum j =
      ∑ j : V, if G.Adj i j then (G.degree j : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [rowSum_adjMatrix, adjMatrix_apply]
      split_ifs <;> simp
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [mem_neighborFinset]

/-- In a connected simple graph on a nontrivial vertex type, `s_i / r_i` for `G.adjMatrix ℝ`
equals the average neighbor degree `G.neighborAvgDegree i`. -/
lemma secondRowSum_div_rowSum_adjMatrix {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (i : V) :
    secondRowSum (G.adjMatrix ℝ) i / (G.adjMatrix ℝ).rowSum i = G.neighborAvgDegree i := by
  have hpos : 0 < (G.adjMatrix ℝ).rowSum i :=
    rowSum_pos_of_isIrreducible hG.isIrreducible_adjMatrix i
  rw [rowSum_adjMatrix] at hpos
  rw [secondRowSum_adjMatrix, rowSum_adjMatrix]
  exact mul_div_cancel_left₀ _ hpos.ne'

private lemma adjMatrix_diagShiftPairBound_zero {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (i j : V) :
    diagShiftPairBound (G.adjMatrix ℝ) (fun _ ↦ 0) i j =
      Real.sqrt (G.neighborAvgDegree i * G.neighborAvgDegree j) := by
  rw [diagShiftPairBound_def]
  have hdiv :
      4 * (secondRowSum (G.adjMatrix ℝ) i * secondRowSum (G.adjMatrix ℝ) j) /
          ((G.adjMatrix ℝ).rowSum i * (G.adjMatrix ℝ).rowSum j) =
        4 * (G.neighborAvgDegree i * G.neighborAvgDegree j) := by
    rw [← secondRowSum_div_rowSum_adjMatrix hG i, ← secondRowSum_div_rowSum_adjMatrix hG j]
    ring
  rw [hdiv]
  simp only [zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- For `G.adjMatrix ℝ` shifted by its row-sum vector, `diagShiftPairBound` equals
`signlessLapPairBound G`. -/
lemma adjMatrix_diagShiftPairBound_deg {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (i j : V) :
    diagShiftPairBound (G.adjMatrix ℝ) (G.adjMatrix ℝ).rowSum i j =
      signlessLapPairBound G i j := by
  rw [diagShiftPairBound_def, signlessLapPairBound_def]
  have hdiv :
      4 * (secondRowSum (G.adjMatrix ℝ) i * secondRowSum (G.adjMatrix ℝ) j) /
          ((G.adjMatrix ℝ).rowSum i * (G.adjMatrix ℝ).rowSum j) =
        4 * G.neighborAvgDegree i * G.neighborAvgDegree j := by
    rw [← secondRowSum_div_rowSum_adjMatrix hG i, ← secondRowSum_div_rowSum_adjMatrix hG j]
    ring
  rw [hdiv, rowSum_adjMatrix, rowSum_adjMatrix]

/-- Adding the diagonal of row sums to `G.adjMatrix ℝ` produces `G.signlessLapMatrix ℝ`. -/
lemma adjMatrix_add_diagonal_rowSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℝ + diagonal (G.adjMatrix ℝ).rowSum = G.signlessLapMatrix ℝ := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.add_apply, rowSum_adjMatrix, adjMatrix_apply]
  · simp [Matrix.add_apply, h, adjMatrix_apply]

/-- For a connected simple graph on a nontrivial vertex type, `G.distanceMatrix ℝ` is
irreducible. -/
theorem isIrreducible_distanceMatrix {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : (G.distanceMatrix ℝ).IsIrreducible := by
  refine ⟨fun i j ↦ distanceMatrix_nonneg G i j, fun i j ↦ ?_⟩
  let _ : Quiver V := (G.distanceMatrix ℝ).toQuiver
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hki⟩ := exists_ne i
    have h1 : 0 < G.distanceMatrix ℝ i k := by
      rw [distanceMatrix_apply]; exact Nat.cast_pos.mpr (hG.pos_dist_of_ne hki.symm)
    have h2 : 0 < G.distanceMatrix ℝ k i := by
      rw [distanceMatrix_apply]; exact Nat.cast_pos.mpr (hG.pos_dist_of_ne hki)
    exact ⟨(Quiver.Hom.toPath (PLift.up h1)).comp (Quiver.Hom.toPath (PLift.up h2)), by
      rw [Quiver.Path.length_comp, Quiver.Path.length_toPath, Quiver.Path.length_toPath]; omega⟩
  · have h1 : 0 < G.distanceMatrix ℝ i j := by
      rw [distanceMatrix_apply]; exact Nat.cast_pos.mpr (hG.pos_dist_of_ne hij)
    exact ⟨Quiver.Hom.toPath (PLift.up h1), by rw [Quiver.Path.length_toPath]; omega⟩

/-- In a connected simple graph, the nonzero entry pairs of `G.distanceMatrix ℝ` coincide with
`offDiagPairs V`. -/
lemma distanceMatrix_nonzeroEntryPairs {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : nonzeroEntryPairs (G.distanceMatrix ℝ) = offDiagPairs V := by
  ext ⟨i, j⟩
  simp only [mem_nonzeroEntryPairs, mem_offDiagPairs, distanceMatrix_apply, ne_eq,
    Nat.cast_eq_zero]
  exact ⟨fun h heq ↦ h (by subst heq; simp), fun hne ↦ (hG.pos_dist_of_ne hne).ne'⟩

/-- The `i`-th row sum of `G.distanceMatrix ℝ` equals `(G.transmission i : ℝ)`. -/
lemma rowSum_distanceMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) :
    (G.distanceMatrix ℝ).rowSum i = (G.transmission i : ℝ) := by
  rw [rowSum_apply, transmission_def, Nat.cast_sum]
  rfl

/-- The `i`-th second row sum of `G.distanceMatrix ℝ` equals `(secondDistDegree G i : ℝ)`. -/
lemma secondRowSum_distanceMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) :
    secondRowSum (G.distanceMatrix ℝ) i = (secondDistDegree G i : ℝ) := by
  rw [secondRowSum_def, secondDistDegree_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [rowSum_distanceMatrix, distanceMatrix_apply, Nat.cast_mul]

/-- With zero diagonal shift, `diagShiftPairBound` on `G.distanceMatrix ℝ` equals
`distPairBound G`. -/
lemma distanceMatrix_diagShiftPairBound_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i j : V) :
    diagShiftPairBound (G.distanceMatrix ℝ) (fun _ ↦ 0) i j = distPairBound G i j := by
  rw [diagShiftPairBound_def, distPairBound_def, rowSum_distanceMatrix,
    rowSum_distanceMatrix, secondRowSum_distanceMatrix, secondRowSum_distanceMatrix]
  simp only [zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- With row-sum diagonal shift, `diagShiftPairBound` on `G.distanceMatrix ℝ` equals
`distSignlessLapPairBound G`. -/
lemma distanceMatrix_diagShiftPairBound_tr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i j : V) :
    diagShiftPairBound (G.distanceMatrix ℝ) (G.distanceMatrix ℝ).rowSum i j =
      distSignlessLapPairBound G i j := by
  rw [diagShiftPairBound_def, distSignlessLapPairBound_def, rowSum_distanceMatrix,
    rowSum_distanceMatrix, secondRowSum_distanceMatrix, secondRowSum_distanceMatrix]

/-- Adding the diagonal of row sums to `G.distanceMatrix ℝ` produces `G.distSignlessLapMatrix ℝ`. -/
lemma distanceMatrix_add_diagonal_rowSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.distanceMatrix ℝ + diagonal (G.distanceMatrix ℝ).rowSum =
      G.distSignlessLapMatrix ℝ := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.add_apply, rowSum_distanceMatrix]
  · simp [Matrix.add_apply, h]

/-- If `|V| ≥ 3`, then `G.distanceMatrix ℝ` of a connected graph `G` cannot have bipartite
support. -/
lemma distanceMatrix_not_hasBipartiteSupport_of_three_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (h3 : 3 ≤ Fintype.card V) {U W : Set V} :
    ¬ HasBipartiteSupport (G.distanceMatrix ℝ) U W := by
  classical
  rintro ⟨_, _, hdisj, _, hsup⟩
  have hcard : 2 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
  obtain ⟨a, _, b, _, hab⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ : Finset V).card)
  have hrem : ((Finset.univ.erase a).erase b).Nonempty := by
    rw [← Finset.card_pos,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a)]
    omega
  obtain ⟨c, hc⟩ := hrem
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hne : ∀ x y : V, x ≠ y → G.distanceMatrix ℝ x y ≠ 0 := fun x y hxy ↦ by
    rw [distanceMatrix_apply, ne_eq, Nat.cast_eq_zero]
    exact (hG.pos_dist_of_ne hxy).ne'
  have hnot : ∀ x, x ∈ U → x ∈ W → False := fun x hxU hxW ↦
    Set.disjoint_left.mp hdisj hxU hxW
  rcases hsup a b (hne a b hab) with ⟨haU, hbW⟩ | ⟨haW, hbU⟩
  · rcases hsup b c (hne b c hcb.symm) with ⟨hbU, _⟩ | ⟨_, hcU⟩
    · exact hnot b hbU hbW
    · rcases hsup a c (hne a c hca.symm) with ⟨_, hcW⟩ | ⟨haW, _⟩
      · exact hnot c hcU hcW
      · exact hnot a haU haW
  · rcases hsup b c (hne b c hcb.symm) with ⟨_, hcW⟩ | ⟨hbW, _⟩
    · rcases hsup a c (hne a c hca.symm) with ⟨haU, _⟩ | ⟨_, hcU⟩
      · exact hnot a haU haW
      · exact hnot c hcU hcW
    · exact hnot b hbU hbW

/-- For `|V| = 2`, a connected simple graph is `K₂`, so `T_i / D_i` is constant across all
vertices. -/
lemma secondDistDegree_div_transmission_const_of_card_eq_two {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (h2 : Fintype.card V = 2) (i j : V) :
    (secondDistDegree G i : ℝ) / (G.transmission i : ℝ) =
      (secondDistDegree G j : ℝ) / (G.transmission j : ℝ) := by
  classical
  have htr : ∀ u : V, G.transmission u = 1 := fun u ↦ by
    rw [transmission_def]
    obtain ⟨v, hvu⟩ := exists_ne u
    have huniv : ({u, v} : Finset V) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_pair hvu.symm, Finset.card_univ, h2])
    have hdist_uv : G.dist u v = 1 := by
      have hadj : G.Adj u v := by
        obtain ⟨w⟩ := hG u v
        cases w with
        | nil => exact absurd rfl hvu.symm
        | @cons _ b _ hub _ =>
          have hmem : b ∈ ({u, v} : Finset V) := huniv.symm ▸ Finset.mem_univ b
          rcases Finset.mem_insert.mp hmem with rfl | hbv
          · exact absurd rfl (G.ne_of_adj hub)
          · rw [Finset.mem_singleton.mp hbv] at hub
            exact hub
      exact dist_eq_one_iff_adj.mpr hadj
    rw [← huniv, Finset.sum_pair hvu.symm, dist_self, hdist_uv, zero_add]
  have hsec : ∀ u : V, secondDistDegree G u = 1 := fun u ↦ by
    rw [secondDistDegree_def]
    simp only [htr, mul_one]
    exact htr u
  simp [htr, hsec]

end Bridges

/-! ### Subsection 3.1: Adjacency spectral radius of a connected graph -/

section AdjacencyBounds

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- Lower pairwise geometric-mean neighbor-average-degree bound on the adjacency spectral radius:
`min_{i ~ j} √(m_i m_j) ≤ ρ(G)`. -/
theorem min_sqrt_neighborAvgDegree_le_adjSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (adjPairs G).inf' (adjPairs_nonempty hG)
        (fun p ↦ Real.sqrt (G.neighborAvgDegree p.1 * G.neighborAvgDegree p.2)) ≤
      G.adjSpectralRadius := by
  classical
  have h := min_diagShiftPairBound_le_realSpectralRadius hG.isIrreducible_adjMatrix
    (adjMatrix_diag_zero G) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [diagonal_zero, add_zero] at h
  rw [adjSpectralRadius_def]
  refine le_trans ?_ h
  rw [Finset.le_inf'_iff]
  intro p hp
  rw [adjMatrix_diagShiftPairBound_zero hG p.1 p.2]
  exact Finset.inf'_le
    (f := fun e : V × V ↦ Real.sqrt (G.neighborAvgDegree e.1 * G.neighborAvgDegree e.2))
    (by rwa [← adjMatrix_nonzeroEntryPairs])

/-- Upper pairwise geometric-mean neighbor-average-degree bound on the adjacency spectral radius:
`ρ(G) ≤ max_{i ~ j} √(m_i m_j)`. -/
theorem adjSpectralRadius_le_max_sqrt_neighborAvgDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius ≤
      (adjPairs G).sup' (adjPairs_nonempty hG)
        (fun p ↦ Real.sqrt (G.neighborAvgDegree p.1 * G.neighborAvgDegree p.2)) := by
  classical
  have h := realSpectralRadius_le_max_diagShiftPairBound hG.isIrreducible_adjMatrix
    (adjMatrix_diag_zero G) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [diagonal_zero, add_zero] at h
  rw [adjSpectralRadius_def]
  refine h.trans ?_
  rw [Finset.sup'_le_iff]
  intro p hp
  rw [adjMatrix_diagShiftPairBound_zero hG p.1 p.2]
  exact Finset.le_sup'
    (f := fun e : V × V ↦ Real.sqrt (G.neighborAvgDegree e.1 * G.neighborAvgDegree e.2))
    (by rwa [← adjMatrix_nonzeroEntryPairs])

private lemma hasBipartiteDiagBalance_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    (∃ U W : Set V, ∃ l : ℝ, HasBipartiteDiagBalance (G.adjMatrix ℝ) (fun _ ↦ 0) U W l) ↔
      HasBipartiteConstNeighborAvgDegree G := by
  have hm_pos : ∀ i : V, 0 < G.neighborAvgDegree i := fun i ↦ by
    rw [← secondRowSum_div_rowSum_adjMatrix hG i]
    exact div_pos (secondRowSum_pos_of_isIrreducible hG.isIrreducible_adjMatrix i)
      (rowSum_pos_of_isIrreducible hG.isIrreducible_adjMatrix i)
  constructor
  · rintro ⟨U, W, l, ⟨hU_ne, hW_ne, hdisj, hunion, hsup⟩, hl, m, hU, hW⟩
    refine ⟨U, W, hU_ne, hW_ne, hdisj, hunion, fun u v huv ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_,
      fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    · exact hsup u v (by simp [adjMatrix_apply, huv])
    · have h1 := hU u₁ hu₁
      have h2 := hU u₂ hu₂
      simp only [zero_add, mul_div_assoc, secondRowSum_div_rowSum_adjMatrix hG] at h1 h2
      exact mul_left_cancel₀ hl.ne' (h1.trans h2.symm)
    · have h1 := hW w₁ hw₁
      have h2 := hW w₂ hw₂
      have hr : ∀ w, secondRowSum (G.adjMatrix ℝ) w / (l * (G.adjMatrix ℝ).rowSum w) =
          G.neighborAvgDegree w / l := fun w ↦ by
        rw [← secondRowSum_div_rowSum_adjMatrix hG w]; ring
      simp only [zero_add, hr] at h1 h2
      exact (div_left_inj₀ hl.ne').mp (h1.trans h2.symm)
  · rintro ⟨U, W, hU_ne, hW_ne, hdisj, hunion, hadj, hU_const, hW_const⟩
    obtain ⟨u₀, hu₀⟩ := hU_ne
    obtain ⟨w₀, hw₀⟩ := hW_ne
    set cU := G.neighborAvgDegree u₀
    set cW := G.neighborAvgDegree w₀
    have hcU : 0 < cU := hm_pos u₀
    have hcW : 0 < cW := hm_pos w₀
    let l : ℝ := Real.sqrt (cW / cU)
    have hl : 0 < l := Real.sqrt_pos.mpr (div_pos hcW hcU)
    refine ⟨U, W, l, ⟨⟨u₀, hu₀⟩, ⟨w₀, hw₀⟩, hdisj, hunion, fun i j hij ↦ ?_⟩, hl,
      Real.sqrt (cU * cW), fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · apply hadj
      by_contra hnot
      exact hij (by simp [adjMatrix_apply, hnot])
    · rw [zero_add, mul_div_assoc, secondRowSum_div_rowSum_adjMatrix hG i, hU_const i hi u₀ hu₀]
      change Real.sqrt (cW / cU) * cU = Real.sqrt (cU * cW)
      rw [Real.sqrt_div hcW.le, Real.sqrt_mul hcU.le, div_mul_eq_mul_div,
        div_eq_iff (Real.sqrt_pos.mpr hcU).ne']
      calc Real.sqrt cW * cU
          = Real.sqrt cW * (Real.sqrt cU * Real.sqrt cU) := by rw [Real.mul_self_sqrt hcU.le]
        _ = (Real.sqrt cU * Real.sqrt cW) * Real.sqrt cU := by ring
    · have hr : secondRowSum (G.adjMatrix ℝ) j / (l * (G.adjMatrix ℝ).rowSum j) =
          G.neighborAvgDegree j / l := by
        rw [← secondRowSum_div_rowSum_adjMatrix hG j]; ring
      rw [zero_add, hr, hW_const j hj w₀ hw₀]
      change cW / Real.sqrt (cW / cU) = Real.sqrt (cU * cW)
      rw [Real.sqrt_div hcW.le, Real.sqrt_mul hcU.le, div_div_eq_mul_div,
        div_eq_iff (Real.sqrt_pos.mpr hcW).ne']
      calc cW * Real.sqrt cU
          = (Real.sqrt cW * Real.sqrt cW) * Real.sqrt cU := by rw [Real.mul_self_sqrt hcW.le]
        _ = (Real.sqrt cU * Real.sqrt cW) * Real.sqrt cW := by ring

/-- Equality characterization for the upper geometric-mean neighbor-average-degree bound:
`ρ(G) = max_{i ~ j} √(m_i m_j)` if and only if either `m_i` is constant or `G` is bipartite with
constant average neighbor degree on each part. -/
theorem adjSpectralRadius_eq_max_sqrt_neighborAvgDegree_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius =
        (adjPairs G).sup' (adjPairs_nonempty hG)
          (fun p ↦ Real.sqrt (G.neighborAvgDegree p.1 * G.neighborAvgDegree p.2)) ↔
      (∀ i j : V, G.neighborAvgDegree i = G.neighborAvgDegree j) ∨
        HasBipartiteConstNeighborAvgDegree G := by
  classical
  have h := realSpectralRadius_eq_max_diagShiftPairBound_iff hG.isIrreducible_adjMatrix
    (adjMatrix_diag_zero G) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [diagonal_zero, add_zero, zero_add, secondRowSum_div_rowSum_adjMatrix hG] at h
  rw [adjSpectralRadius_def, hasBipartiteDiagBalance_zero_iff hG] at *
  have hsup :
      (nonzeroEntryPairs (G.adjMatrix ℝ)).sup'
          (nonzeroEntryPairs_nonempty_of_isIrreducible hG.isIrreducible_adjMatrix)
          (fun p ↦ diagShiftPairBound (G.adjMatrix ℝ) (fun _ ↦ 0) p.1 p.2) =
        (adjPairs G).sup' (adjPairs_nonempty hG)
          (fun p ↦ Real.sqrt (G.neighborAvgDegree p.1 * G.neighborAvgDegree p.2)) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [adjMatrix_diagShiftPairBound_zero hG p.1 p.2]
      exact Finset.le_sup'
        (f := fun e : V × V ↦ Real.sqrt (G.neighborAvgDegree e.1 * G.neighborAvgDegree e.2))
        (by rwa [← adjMatrix_nonzeroEntryPairs])
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [← adjMatrix_diagShiftPairBound_zero hG p.1 p.2]
      exact Finset.le_sup'
        (f := fun e : V × V ↦ diagShiftPairBound (G.adjMatrix ℝ) (fun _ ↦ 0) e.1 e.2)
        (by rwa [adjMatrix_nonzeroEntryPairs])
  rwa [← hsup]

/-- Equality characterization for the lower geometric-mean neighbor-average-degree bound:
`ρ(G) = min_{i ~ j} √(m_i m_j)` if and only if either `m_i` is constant or `G` is bipartite with
constant average neighbor degree on each part. -/
theorem adjSpectralRadius_eq_min_sqrt_neighborAvgDegree_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius =
        (adjPairs G).inf' (adjPairs_nonempty hG)
          (fun p ↦ Real.sqrt (G.neighborAvgDegree p.1 * G.neighborAvgDegree p.2)) ↔
      (∀ i j : V, G.neighborAvgDegree i = G.neighborAvgDegree j) ∨
        HasBipartiteConstNeighborAvgDegree G := by
  classical
  have h := realSpectralRadius_eq_min_diagShiftPairBound_iff hG.isIrreducible_adjMatrix
    (adjMatrix_diag_zero G) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [diagonal_zero, add_zero, zero_add, secondRowSum_div_rowSum_adjMatrix hG] at h
  rw [adjSpectralRadius_def, hasBipartiteDiagBalance_zero_iff hG] at *
  have hinf :
      (nonzeroEntryPairs (G.adjMatrix ℝ)).inf'
          (nonzeroEntryPairs_nonempty_of_isIrreducible hG.isIrreducible_adjMatrix)
          (fun p ↦ diagShiftPairBound (G.adjMatrix ℝ) (fun _ ↦ 0) p.1 p.2) =
        (adjPairs G).inf' (adjPairs_nonempty hG)
          (fun p ↦ Real.sqrt (G.neighborAvgDegree p.1 * G.neighborAvgDegree p.2)) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [← adjMatrix_diagShiftPairBound_zero hG p.1 p.2]
      exact Finset.inf'_le
        (f := fun e : V × V ↦ diagShiftPairBound (G.adjMatrix ℝ) (fun _ ↦ 0) e.1 e.2)
        (by rwa [adjMatrix_nonzeroEntryPairs])
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [adjMatrix_diagShiftPairBound_zero hG p.1 p.2]
      exact Finset.inf'_le
        (f := fun e : V × V ↦ Real.sqrt (G.neighborAvgDegree e.1 * G.neighborAvgDegree e.2))
        (by rwa [← adjMatrix_nonzeroEntryPairs])
  rwa [← hinf]

end AdjacencyBounds

end Papers.arxiv_1507_07059.Graph
