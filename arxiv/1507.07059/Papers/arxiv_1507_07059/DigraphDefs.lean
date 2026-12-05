module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lihua You, Yujie Shu, Pingzhi Yuan, "Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications", arXiv:1507.07059 (v1),
https://arxiv.org/abs/1507.07059. Original paper copyright (c) 2015 Lihua You, Yujie Shu,
Pingzhi Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.Metric
public import Papers.arxiv_1507_07059.MatrixEquality

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Digraph Matrices, Spectral Radii, Pair Bounds, and Irreducibility Bridges

This module defines the digraph invariants, associated matrices, spectral radii, pairwise bound
expressions, and matrix-irreducibility bridges for Section 4 of Lihua You, Yujie Shu, and Pingzhi
Yuan, *Sharp upper and lower bounds for the spectral radius of a nonnegative irreducible matrix and
its applications* (`arXiv:1507.07059v1`).

## Main declarations

- **Digraph invariants and matrices**:
  `Papers.arxiv_1507_07059.DirectedGraph.distanceMatrix`,
  `Papers.arxiv_1507_07059.DirectedGraph.outNeighborAvgDegree`,
  `Papers.arxiv_1507_07059.DirectedGraph.transmission`,
  `Papers.arxiv_1507_07059.DirectedGraph.secondDistOutDegree`,
  `Papers.arxiv_1507_07059.DirectedGraph.signlessLapMatrix`,
  `Papers.arxiv_1507_07059.DirectedGraph.distSignlessLapMatrix`.
- **Spectral radii, arc set, pair bounds, and bipartite predicate**:
  `Papers.arxiv_1507_07059.DirectedGraph.adjSpectralRadius`,
  `Papers.arxiv_1507_07059.DirectedGraph.signlessLapSpectralRadius`,
  `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius`,
  `Papers.arxiv_1507_07059.DirectedGraph.distSignlessLapSpectralRadius`,
  `Papers.arxiv_1507_07059.DirectedGraph.arcPairs`,
  `Papers.arxiv_1507_07059.DirectedGraph.signlessLapPairBound`,
  `Papers.arxiv_1507_07059.DirectedGraph.distPairBound`,
  `Papers.arxiv_1507_07059.DirectedGraph.distSignlessLapPairBound`,
  `Papers.arxiv_1507_07059.DirectedGraph.HasBipartiteConstOutNeighborAvgDegree`.
- **Irreducibility and row-sum bridges**:
  `Papers.arxiv_1507_07059.DirectedGraph.isIrreducible_adjMatrix`,
  `Papers.arxiv_1507_07059.DirectedGraph.arcPairs_nonempty`,
  `Papers.arxiv_1507_07059.DirectedGraph.isIrreducible_distanceMatrix`.

## Source correspondence

- `main.tex` (`arXiv:1507.07059v1`, Sections 1 and 4):
  definitions of $A(\overrightarrow{G})$, $Q(\overrightarrow{G})$,
  $\mathcal{D}(\overrightarrow{G})$, $\mathcal{Q}(\overrightarrow{G})$, $\rho(\overrightarrow{G})$,
  $q(\overrightarrow{G})$, $\rho^{\mathcal{D}}(\overrightarrow{G})$,
  $q^{\mathcal{D}}(\overrightarrow{G})$, $m_i^+$, $D_i^+$, $T_i^+$, $G(i, j)$, and $H(i, j)$,
  together with the matrix-level bridges used for `\label{thm42}`, `\label{thm44}`, `\label{thm47}`,
  and `\label{thm49}`.
-/

public section

namespace Papers.arxiv_1507_07059.DirectedGraph

open Matrix Digraph
open scoped Matrix

section DistanceMatrixDef

variable {V : Type*}

/-- The directed distance matrix `D(D)` of a digraph `D`, with `(i, j)` entry `(D.dist i j : R)`.
-/
noncomputable def distanceMatrix (D : Digraph V) (R : Type*) [NatCast R] : Matrix V V R :=
  Matrix.of fun i j ↦ (D.dist i j : R)

/-- Definitional unfolding of `distanceMatrix`. -/
lemma distanceMatrix_def (D : Digraph V) (R : Type*) [NatCast R] :
    distanceMatrix D R = Matrix.of fun i j ↦ (D.dist i j : R) := by rfl

/-- Entrywise evaluation of `distanceMatrix`. -/
@[simp, grind =]
theorem distanceMatrix_apply (D : Digraph V) (R : Type*) [NatCast R] (i j : V) :
    distanceMatrix D R i j = (D.dist i j : R) := by rfl

end DistanceMatrixDef

section Definitions

variable {V : Type*} [Fintype V]

/-- The average out-degree `m_i^+ = (∑_{i → j} d_j^+) / d_i^+` of the out-neighbors of `i` in `D`
(evaluates to `0` when `D.outDegree i = 0`). -/
noncomputable def outNeighborAvgDegree (D : Digraph V) (i : V) : ℝ := by
  classical
  exact (∑ j : V, if D.Adj i j then (D.outDegree j : ℝ) else 0) / (D.outDegree i : ℝ)

/-- Definitional unfolding of `outNeighborAvgDegree`. -/
lemma outNeighborAvgDegree_def (D : Digraph V) [DecidableRel D.Adj] (i : V) :
    outNeighborAvgDegree D i =
      (∑ j : V, if D.Adj i j then (D.outDegree j : ℝ) else 0) / (D.outDegree i : ℝ) := by
  classical
  unfold outNeighborAvgDegree
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl

/-- The directed transmission (distance out-degree) `D_i^+ = ∑ j, d_D(i, j)` of a vertex `i`. -/
noncomputable def transmission (D : Digraph V) (i : V) : ℕ := ∑ j : V, D.dist i j

/-- Definitional unfolding of `transmission`. -/
lemma transmission_def (D : Digraph V) (i : V) :
    transmission D i = ∑ j : V, D.dist i j := by rfl

/-- The second distance out-degree `T_i^+ = ∑ j, d_D(i, j) * D_j^+` of a vertex `i`. -/
noncomputable def secondDistOutDegree (D : Digraph V) (i : V) : ℕ :=
  ∑ j : V, D.dist i j * transmission D j

/-- Definitional unfolding of `secondDistOutDegree`. -/
lemma secondDistOutDegree_def (D : Digraph V) (i : V) :
    secondDistOutDegree D i = ∑ j : V, D.dist i j * transmission D j := by rfl

/-- The signless Laplacian matrix `Q(D) = diag(d_1^+, …, d_n^+) + A(D)` of a finite digraph `D`. -/
noncomputable def signlessLapMatrix (D : Digraph V) (R : Type*) [AddMonoidWithOne R] :
    Matrix V V R := by
  classical exact Matrix.diagonal (fun i ↦ (D.outDegree i : R)) + D.adjMatrix R

/-- Definitional unfolding of `signlessLapMatrix`. -/
lemma signlessLapMatrix_def [DecidableEq V] (D : Digraph V) (R : Type*) [AddMonoidWithOne R] :
    signlessLapMatrix D R =
      Matrix.diagonal (fun i ↦ (D.outDegree i : R)) + D.adjMatrix R := by
  classical
  unfold signlessLapMatrix
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The distance signless Laplacian matrix `Q^D(D) = diag(D_1^+, …, D_n^+) + D(D)` of a digraph. -/
noncomputable def distSignlessLapMatrix (D : Digraph V) (R : Type*) [AddMonoidWithOne R] :
    Matrix V V R := by
  classical exact Matrix.diagonal (fun i ↦ (transmission D i : R)) + distanceMatrix D R

/-- Definitional unfolding of `distSignlessLapMatrix`. -/
lemma distSignlessLapMatrix_def [DecidableEq V] (D : Digraph V) (R : Type*) [AddMonoidWithOne R] :
    distSignlessLapMatrix D R =
      Matrix.diagonal (fun i ↦ (transmission D i : R)) + distanceMatrix D R := by
  classical
  unfold distSignlessLapMatrix
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The adjacency spectral radius `ρ(D)` of a finite digraph `D`. -/
noncomputable def adjSpectralRadius (D : Digraph V) : ℝ := (D.adjMatrix ℝ).realSpectralRadius

/-- Definitional unfolding of `adjSpectralRadius`. -/
lemma adjSpectralRadius_def (D : Digraph V) :
    adjSpectralRadius D = (D.adjMatrix ℝ).realSpectralRadius := by rfl

/-- The signless Laplacian spectral radius `q(D)` of a finite digraph `D`. -/
noncomputable def signlessLapSpectralRadius (D : Digraph V) : ℝ :=
  (signlessLapMatrix D ℝ).realSpectralRadius

/-- Definitional unfolding of `signlessLapSpectralRadius`. -/
lemma signlessLapSpectralRadius_def (D : Digraph V) :
    signlessLapSpectralRadius D = (signlessLapMatrix D ℝ).realSpectralRadius := by rfl

/-- The distance spectral radius `ρ^D(D)` of a finite digraph `D`. -/
noncomputable def distSpectralRadius (D : Digraph V) : ℝ := (distanceMatrix D ℝ).realSpectralRadius

/-- Definitional unfolding of `distSpectralRadius`. -/
lemma distSpectralRadius_def (D : Digraph V) :
    distSpectralRadius D = (distanceMatrix D ℝ).realSpectralRadius := by rfl

/-- The distance signless Laplacian spectral radius `q^D(D)` of a finite digraph `D`. -/
noncomputable def distSignlessLapSpectralRadius (D : Digraph V) : ℝ :=
  (distSignlessLapMatrix D ℝ).realSpectralRadius

/-- Definitional unfolding of `distSignlessLapSpectralRadius`. -/
lemma distSignlessLapSpectralRadius_def (D : Digraph V) :
    distSignlessLapSpectralRadius D = (distSignlessLapMatrix D ℝ).realSpectralRadius := by rfl

/-- The finset of directed arcs `(i, j)` of `D`. -/
noncomputable def arcPairs (D : Digraph V) : Finset (V × V) := by
  classical exact Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2

/-- Definitional unfolding of `arcPairs`. -/
lemma arcPairs_def (D : Digraph V) [DecidableRel D.Adj] :
    arcPairs D = Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 := by
  classical
  unfold arcPairs
  congr 1

/-- Membership characterization of `arcPairs`. -/
@[simp, grind =]
theorem mem_arcPairs {D : Digraph V} {p : V × V} : p ∈ arcPairs D ↔ D.Adj p.1 p.2 := by
  classical simp [arcPairs]

end Definitions

section PairBoundsAndBipartite

variable {V : Type*} [Fintype V]

/-- The pairwise digraph signless Laplacian bound
`G(i, j) = (d_i^+ + d_j^+ + √((d_i^+ - d_j^+)² + 4 m_i^+ m_j^+)) / 2`. -/
noncomputable def signlessLapPairBound (D : Digraph V) (i j : V) : ℝ :=
  ((D.outDegree i : ℝ) + (D.outDegree j : ℝ) +
    Real.sqrt (((D.outDegree i : ℝ) - (D.outDegree j : ℝ)) ^ 2 +
      4 * outNeighborAvgDegree D i * outNeighborAvgDegree D j)) / 2

/-- Definitional unfolding of `signlessLapPairBound`. -/
lemma signlessLapPairBound_def (D : Digraph V) (i j : V) :
    signlessLapPairBound D i j =
      ((D.outDegree i : ℝ) + (D.outDegree j : ℝ) +
        Real.sqrt (((D.outDegree i : ℝ) - (D.outDegree j : ℝ)) ^ 2 +
          4 * outNeighborAvgDegree D i * outNeighborAvgDegree D j)) / 2 := by rfl

/-- The pairwise digraph distance spectral bound `√((T_i^+ T_j^+) / (D_i^+ D_j^+))`. -/
noncomputable def distPairBound (D : Digraph V) (i j : V) : ℝ :=
  Real.sqrt (((secondDistOutDegree D i : ℝ) * (secondDistOutDegree D j : ℝ)) /
    ((transmission D i : ℝ) * (transmission D j : ℝ)))

/-- Definitional unfolding of `distPairBound`. -/
lemma distPairBound_def (D : Digraph V) (i j : V) :
    distPairBound D i j =
      Real.sqrt (((secondDistOutDegree D i : ℝ) * (secondDistOutDegree D j : ℝ)) /
        ((transmission D i : ℝ) * (transmission D j : ℝ))) := by rfl

/-- The pairwise digraph distance signless Laplacian bound
`H(i, j) = (D_i^+ + D_j^+ + √((D_i^+ - D_j^+)² + 4 (T_i^+ T_j^+) / (D_i^+ D_j^+))) / 2`. -/
noncomputable def distSignlessLapPairBound (D : Digraph V) (i j : V) : ℝ :=
  ((transmission D i : ℝ) + (transmission D j : ℝ) +
    Real.sqrt (((transmission D i : ℝ) - (transmission D j : ℝ)) ^ 2 +
      4 * ((secondDistOutDegree D i : ℝ) * (secondDistOutDegree D j : ℝ)) /
        ((transmission D i : ℝ) * (transmission D j : ℝ)))) / 2

/-- Definitional unfolding of `distSignlessLapPairBound`. -/
lemma distSignlessLapPairBound_def (D : Digraph V) (i j : V) :
    distSignlessLapPairBound D i j =
      ((transmission D i : ℝ) + (transmission D j : ℝ) +
        Real.sqrt (((transmission D i : ℝ) - (transmission D j : ℝ)) ^ 2 +
          4 * ((secondDistOutDegree D i : ℝ) * (secondDistOutDegree D j : ℝ)) /
            ((transmission D i : ℝ) * (transmission D j : ℝ)))) / 2 := by rfl

/-- Bipartite constant average-out-degree property: `D` is bipartite with a nonempty bipartition
`(U, W)` such that vertices in the same part have equal average out-degree. -/
@[expose]
def HasBipartiteConstOutNeighborAvgDegree (D : Digraph V) : Prop :=
  ∃ U W : Set V, U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
    (∀ u v, D.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) ∧
    (∀ u₁ ∈ U, ∀ u₂ ∈ U, outNeighborAvgDegree D u₁ = outNeighborAvgDegree D u₂) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, outNeighborAvgDegree D w₁ = outNeighborAvgDegree D w₂)

/-- Definitional unfolding of `HasBipartiteConstOutNeighborAvgDegree`. -/
lemma hasBipartiteConstOutNeighborAvgDegree_def (D : Digraph V) :
    HasBipartiteConstOutNeighborAvgDegree D ↔
      ∃ U W : Set V, U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
        (∀ u v, D.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) ∧
        (∀ u₁ ∈ U, ∀ u₂ ∈ U, outNeighborAvgDegree D u₁ = outNeighborAvgDegree D u₂) ∧
        (∀ w₁ ∈ W, ∀ w₂ ∈ W, outNeighborAvgDegree D w₁ = outNeighborAvgDegree D w₂) := Iff.rfl

end PairBoundsAndBipartite

/-! ### Matrix bridges for strongly connected loopless digraphs -/

section Bridges

/-- The adjacency matrix of a loopless digraph has zero diagonal. -/
lemma adjMatrix_diag_zero {V : Type*} {D : Digraph V} (hloop : D.IsLoopless) (i : V) :
    D.adjMatrix ℝ i i = 0 :=
  D.adjMatrix_apply_of_not_adj (hloop i)

/-- The nonzero entry pairs of `D.adjMatrix ℝ` coincide with `arcPairs D`. -/
lemma adjMatrix_nonzeroEntryPairs {V : Type*} [Fintype V] (D : Digraph V) :
    nonzeroEntryPairs (D.adjMatrix ℝ) = arcPairs D := by
  classical
  ext ⟨i, j⟩
  simp only [mem_nonzeroEntryPairs, mem_arcPairs, D.adjMatrix_apply]
  split_ifs with h <;> simp [h]

private lemma path_of_reflTransGen {V : Type*} {D : Digraph V} :
    ∀ {u v : V}, Relation.ReflTransGen D.Adj u v →
      ∃ p : @Quiver.Path V (D.adjMatrix ℝ).toQuiver u v,
        (u ≠ v → 0 < @Quiver.Path.length V (D.adjMatrix ℝ).toQuiver _ _ p) := by
  intro u v h
  induction h with
  | refl =>
    exact ⟨@Quiver.Path.nil V (D.adjMatrix ℝ).toQuiver u, fun hne ↦ absurd rfl hne⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, _⟩ := ih
    have hpos : 0 < D.adjMatrix ℝ b c := by
      rw [D.adjMatrix_apply_of_adj hbc]; exact zero_lt_one
    exact ⟨@Quiver.Path.cons V (D.adjMatrix ℝ).toQuiver _ _ _ p (PLift.up hpos), fun _ ↦ by
      rw [@Quiver.Path.length_cons V (D.adjMatrix ℝ).toQuiver]; exact Nat.succ_pos _⟩

/-- For a strongly connected digraph on a nontrivial vertex type, `D.adjMatrix ℝ` is irreducible. -/
theorem isIrreducible_adjMatrix {V : Type*} [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : (D.adjMatrix ℝ).IsIrreducible := by
  classical
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [D.adjMatrix_apply]; split_ifs <;> norm_num
  · obtain ⟨k, hki⟩ := exists_ne i
    obtain ⟨p₁, hp₁⟩ := path_of_reflTransGen (hD i k)
    obtain ⟨p₂, _⟩ := path_of_reflTransGen (hD k j)
    refine ⟨@Quiver.Path.comp V (D.adjMatrix ℝ).toQuiver i k j p₁ p₂, ?_⟩
    rw [@Quiver.Path.length_comp V (D.adjMatrix ℝ).toQuiver]
    exact lt_of_lt_of_le (hp₁ hki.symm) (Nat.le_add_right _ _)

/-- For a strongly connected digraph on a nontrivial finite vertex type, `arcPairs D` is nonempty.
-/
theorem arcPairs_nonempty {V : Type*} [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) : (arcPairs D).Nonempty := by
  have h := nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_adjMatrix hD)
  rwa [adjMatrix_nonzeroEntryPairs] at h

/-- The `i`-th row sum of `D.adjMatrix ℝ` equals the out-degree `(D.outDegree i : ℝ)`. -/
lemma rowSum_adjMatrix {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    (D.adjMatrix ℝ).rowSum i = (D.outDegree i : ℝ) :=
  D.sum_adjMatrix_row ℝ i

private lemma secondRowSum_adjMatrix {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (i : V) :
    secondRowSum (D.adjMatrix ℝ) i =
      ∑ j : V, if D.Adj i j then (D.outDegree j : ℝ) else 0 := by
  rw [secondRowSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rowSum_adjMatrix, D.adjMatrix_apply]
  split_ifs <;> simp

/-- The ratio `secondRowSum (D.adjMatrix ℝ) i / (D.adjMatrix ℝ).rowSum i` equals
`outNeighborAvgDegree D i`. -/
lemma secondRowSum_div_rowSum_adjMatrix {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    secondRowSum (D.adjMatrix ℝ) i / (D.adjMatrix ℝ).rowSum i = outNeighborAvgDegree D i := by
  classical
  rw [secondRowSum_adjMatrix, rowSum_adjMatrix, outNeighborAvgDegree_def]

/-- With zero diagonal shift, `diagShiftPairBound` on `D.adjMatrix ℝ` evaluates to
`√(m_i^+ m_j^+)`. -/
lemma adjMatrix_diagShiftPairBound_zero {V : Type*} [Fintype V] (D : Digraph V)
    (i j : V) :
    diagShiftPairBound (D.adjMatrix ℝ) (fun _ ↦ 0) i j =
      Real.sqrt (outNeighborAvgDegree D i * outNeighborAvgDegree D j) := by
  rw [diagShiftPairBound_def]
  have hdiv :
      4 * (secondRowSum (D.adjMatrix ℝ) i * secondRowSum (D.adjMatrix ℝ) j) /
          ((D.adjMatrix ℝ).rowSum i * (D.adjMatrix ℝ).rowSum j) =
        4 * (outNeighborAvgDegree D i * outNeighborAvgDegree D j) := by
    rw [← secondRowSum_div_rowSum_adjMatrix D i, ← secondRowSum_div_rowSum_adjMatrix D j]
    ring
  rw [hdiv]
  simp only [zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- With out-degree diagonal shift, `diagShiftPairBound` on `D.adjMatrix ℝ` evaluates to
`signlessLapPairBound D i j`. -/
lemma adjMatrix_diagShiftPairBound_deg {V : Type*} [Fintype V] (D : Digraph V) (i j : V) :
    diagShiftPairBound (D.adjMatrix ℝ) (D.adjMatrix ℝ).rowSum i j =
      signlessLapPairBound D i j := by
  rw [diagShiftPairBound_def, signlessLapPairBound_def]
  have hdiv :
      4 * (secondRowSum (D.adjMatrix ℝ) i * secondRowSum (D.adjMatrix ℝ) j) /
          ((D.adjMatrix ℝ).rowSum i * (D.adjMatrix ℝ).rowSum j) =
        4 * outNeighborAvgDegree D i * outNeighborAvgDegree D j := by
    rw [← secondRowSum_div_rowSum_adjMatrix D i, ← secondRowSum_div_rowSum_adjMatrix D j]
    ring
  rw [hdiv, rowSum_adjMatrix, rowSum_adjMatrix]

/-- Adding the row-sum diagonal matrix to `D.adjMatrix ℝ` yields `signlessLapMatrix D ℝ`. -/
lemma adjMatrix_add_diagonal_rowSum {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) :
    D.adjMatrix ℝ + Matrix.diagonal (D.adjMatrix ℝ).rowSum = signlessLapMatrix D ℝ := by
  rw [signlessLapMatrix_def, add_comm]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp [rowSum_adjMatrix]
  · simp [h]

/-- For a strongly connected digraph on a nontrivial vertex type, `distanceMatrix D ℝ` is
irreducible. -/
theorem isIrreducible_distanceMatrix {V : Type*} [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : (distanceMatrix D ℝ).IsIrreducible := by
  refine ⟨fun i j ↦ Nat.cast_nonneg _, fun i j ↦ ?_⟩
  let _ : Quiver V := (distanceMatrix D ℝ).toQuiver
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hki⟩ := exists_ne i
    have h1 : 0 < distanceMatrix D ℝ i k := by
      rw [distanceMatrix_apply]; exact Nat.cast_pos.mpr (hD.dist_pos_of_ne hki.symm)
    have h2 : 0 < distanceMatrix D ℝ k i := by
      rw [distanceMatrix_apply]; exact Nat.cast_pos.mpr (hD.dist_pos_of_ne hki)
    exact ⟨(Quiver.Hom.toPath (PLift.up h1)).comp (Quiver.Hom.toPath (PLift.up h2)), by
      rw [Quiver.Path.length_comp, Quiver.Path.length_toPath, Quiver.Path.length_toPath]; omega⟩
  · have h1 : 0 < distanceMatrix D ℝ i j := by
      rw [distanceMatrix_apply]; exact Nat.cast_pos.mpr (hD.dist_pos_of_ne hij)
    exact ⟨Quiver.Hom.toPath (PLift.up h1), by rw [Quiver.Path.length_toPath]; omega⟩

/-- The directed distance matrix `distanceMatrix D ℝ` has zero diagonal. -/
lemma distanceMatrix_diag_zero {V : Type*} (D : Digraph V) (i : V) :
    distanceMatrix D ℝ i i = 0 := by simp [distanceMatrix_apply]

/-- For a strongly connected digraph, the nonzero entries of `distanceMatrix D ℝ` are precisely
`offDiagPairs V`. -/
lemma distanceMatrix_nonzeroEntryPairs {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : nonzeroEntryPairs (distanceMatrix D ℝ) = offDiagPairs V := by
  ext ⟨i, j⟩
  simp only [mem_nonzeroEntryPairs, mem_offDiagPairs, distanceMatrix_apply, ne_eq,
    Nat.cast_eq_zero]
  exact ⟨fun h heq ↦ h (by subst heq; simp), fun hne ↦ (hD.dist_pos_of_ne hne).ne'⟩

/-- The `i`-th row sum of `distanceMatrix D ℝ` equals `(transmission D i : ℝ)`. -/
lemma rowSum_distanceMatrix {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    (distanceMatrix D ℝ).rowSum i = (transmission D i : ℝ) := by
  rw [Matrix.rowSum_apply, transmission_def, Nat.cast_sum]
  rfl

/-- The `i`-th second row sum of `distanceMatrix D ℝ` equals `(secondDistOutDegree D i : ℝ)`. -/
lemma secondRowSum_distanceMatrix {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    secondRowSum (distanceMatrix D ℝ) i = (secondDistOutDegree D i : ℝ) := by
  rw [secondRowSum_def, secondDistOutDegree_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [rowSum_distanceMatrix, distanceMatrix_apply, Nat.cast_mul]

/-- With zero diagonal shift, `diagShiftPairBound` on `distanceMatrix D ℝ` evaluates to
`distPairBound D i j`. -/
lemma distanceMatrix_diagShiftPairBound_zero {V : Type*} [Fintype V] (D : Digraph V)
    (i j : V) :
    diagShiftPairBound (distanceMatrix D ℝ) (fun _ ↦ 0) i j = distPairBound D i j := by
  rw [diagShiftPairBound_def, distPairBound_def, rowSum_distanceMatrix,
    rowSum_distanceMatrix, secondRowSum_distanceMatrix, secondRowSum_distanceMatrix]
  simp only [zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- With transmission diagonal shift, `diagShiftPairBound` on `distanceMatrix D ℝ` evaluates to
`distSignlessLapPairBound D i j`. -/
lemma distanceMatrix_diagShiftPairBound_tr {V : Type*} [Fintype V] (D : Digraph V)
    (i j : V) :
    diagShiftPairBound (distanceMatrix D ℝ) (distanceMatrix D ℝ).rowSum i j =
      distSignlessLapPairBound D i j := by
  rw [diagShiftPairBound_def, distSignlessLapPairBound_def, rowSum_distanceMatrix,
    rowSum_distanceMatrix, secondRowSum_distanceMatrix, secondRowSum_distanceMatrix]

/-- Adding the row-sum diagonal matrix to `distanceMatrix D ℝ` yields `distSignlessLapMatrix D ℝ`.
-/
lemma distanceMatrix_add_diagonal_rowSum {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) :
    distanceMatrix D ℝ + Matrix.diagonal (distanceMatrix D ℝ).rowSum =
      distSignlessLapMatrix D ℝ := by
  rw [distSignlessLapMatrix_def, add_comm]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp [rowSum_distanceMatrix]
  · simp [h]

/-- On at least `3` vertices, the distance matrix of a strongly connected digraph cannot have
bipartite support because all off-diagonal entries are nonzero. -/
lemma distanceMatrix_not_hasBipartiteSupport_of_three_le {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (h3 : 3 ≤ Fintype.card V) {U W : Set V} :
    ¬ HasBipartiteSupport (distanceMatrix D ℝ) U W := by
  classical
  rintro ⟨_, _, hdisj, _, hsup⟩
  have hcard : 2 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ : Finset V).card)
  have hrem : ((Finset.univ.erase a).erase b).Nonempty := by
    rw [← Finset.card_pos,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a)]
    omega
  obtain ⟨c, hc⟩ := hrem
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hne : ∀ x y : V, x ≠ y → distanceMatrix D ℝ x y ≠ 0 := fun x y hxy ↦ by
    rw [distanceMatrix_apply, ne_eq, Nat.cast_eq_zero]
    exact (hD.dist_pos_of_ne hxy).ne'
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

/-- On `2` vertices, every strongly connected digraph has `T_i^+ / D_i^+ = 1` for all vertices, so
`T_i^+ / D_i^+` is constant. -/
lemma secondDistOutDegree_div_transmission_const_of_card_eq_two {V : Type*} [Fintype V]
    [Nontrivial V] {D : Digraph V} (hD : D.IsStronglyConnected) (h2 : Fintype.card V = 2)
    (i j : V) :
    (secondDistOutDegree D i : ℝ) / (transmission D i : ℝ) =
      (secondDistOutDegree D j : ℝ) / (transmission D j : ℝ) := by
  classical
  have htr : ∀ u : V, transmission D u = 1 := fun u ↦ by
    rw [transmission_def]
    obtain ⟨v, hvu⟩ := exists_ne u
    have huniv : ({u, v} : Finset V) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_pair hvu.symm, Finset.card_univ, h2])
    have hdist_uv : D.dist u v = 1 := by
      have hadj : D.Adj u v := by
        have hstep : ∀ x, Relation.ReflTransGen D.Adj u x → x ≠ u → D.Adj u x := by
          intro x hx
          induction hx with
          | refl => intro hne; exact absurd rfl hne
          | @tail b c _ hbc ih =>
            intro hcu
            have hmem : b ∈ ({u, v} : Finset V) := huniv.symm ▸ Finset.mem_univ b
            rcases Finset.mem_insert.mp hmem with rfl | hbv
            · exact hbc
            · rw [Finset.mem_singleton.mp hbv] at hbc ih
              have huv : D.Adj u v := ih hvu
              have hc_mem : c ∈ ({u, v} : Finset V) := huniv.symm ▸ Finset.mem_univ c
              rcases Finset.mem_insert.mp hc_mem with hcu' | hcv
              · exact absurd hcu' hcu
              · rw [Finset.mem_singleton.mp hcv]; exact huv
        exact hstep v (hD u v) hvu
      exact hD.dist_eq_one_of_adj_of_ne hadj hvu.symm
    rw [← huniv, Finset.sum_pair hvu.symm, dist_self, hdist_uv, zero_add]
  have hsec : ∀ u : V, secondDistOutDegree D u = 1 := fun u ↦ by
    rw [secondDistOutDegree_def]
    simp only [htr, mul_one]
    exact htr u
  simp [htr, hsec]

end Bridges

end Papers.arxiv_1507_07059.DirectedGraph
