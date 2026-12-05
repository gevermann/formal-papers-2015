module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Deprez, Mario V. Wüthrich,
   "Construction of Directed Assortative Configuration Graphs", arXiv:1510.00575v2,
   https://arxiv.org/abs/1510.00575v2. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Degree Distributions, Consistency Conditions, and Directed Multigraphs

This module formalizes the foundational objects from Section 2 of *Construction of Directed
Assortative Configuration Graphs* (`arXiv:1510.00575v2` by Philippe Deprez and Mario V. Wüthrich):

1. **Node-type and edge-type distributions**: the bivariate node-type distribution $P$ on
   $\{0, \ldots, J\} \times \{0, \ldots, K\}$ and edge-type distribution $Q$ on
   $\{1, \ldots, K\} \times \{1, \ldots, J\}$ (indexed by `Fin K × Fin J` via $+1$ shift),
   their marginals `inMarginalP`, `outMarginalP`, `outMarginalQ`, `inMarginalQ`, mean degrees
   `meanOutDegree` and `meanInDegree`, and the consistency conditions `(C1)` and `(C2)` bundled
   in `IsConsistentDegreeDist`, together with positivity of the mean degree and equality of mean
   in- and out-degrees.
2. **Directed multigraphs and erasure**: finite directed multigraphs `MultiDigraph` permitting
   self-loops and parallel edges, vertex in- and out-degrees, node- and edge-type counts,
   self-loop and multiple-edge multiplicities, the erased simple digraph `MultiDigraph.erase`,
   exact edge-count and vertex-degree decompositions under erasure, and total type-count
   identities.
3. **Non-vacuity witnesses**: explicit consistent degree distributions and a concrete
   `MultiDigraph` carrying both a self-loop and parallel edges.

## Main declarations

- `inMarginalP`, `outMarginalP`, `outMarginalQ`, `inMarginalQ`, `meanOutDegree`, `meanInDegree`
- `SatisfiesC1`, `SatisfiesC2`, `IsConsistentDegreeDist`
- `MultiDigraph`, `MultiDigraph.edgeCount`, `MultiDigraph.outDegree`, `MultiDigraph.inDegree`,
  `MultiDigraph.nodeType`, `MultiDigraph.edgeType`, `MultiDigraph.nodeTypeCount`,
  `MultiDigraph.edgeTypeCount`, `MultiDigraph.selfLoopCountAt`, `MultiDigraph.selfLoopCount`,
  `MultiDigraph.multiplicity`, `MultiDigraph.outMultipleEdgeCount`,
  `MultiDigraph.inMultipleEdgeCount`, `MultiDigraph.multipleEdgeCount`, `MultiDigraph.erase`,
  `MultiDigraph.erasedNodeTypeCount`, `MultiDigraph.erasedEdgeTypeCount`,
  `MultiDigraph.erasedEdgeCount`
- `exists_isConsistentDegreeDist`, `exists_multiDigraph_with_loops_and_parallel`

## Source correspondence

- `Final.tex`, Section 2 (Model and main results):
  - Marginal distributions, mean degree, and consistency conditions `(C1)` and `(C2)`.
  - Directed multigraph node-types, edge-types, self-loop and multiple-edge counts, and the
    erased configuration digraph.
-/

@[expose] public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_1510_00575

section DegreeDistributions

/-- In-degree marginal probability $p_j^-$ of a node-type distribution $P$. -/
noncomputable def inMarginalP {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (j : Fin (J + 1)) : ℝ :=
  (P.map Prod.fst j).toReal

/-- Unfolding formula for `inMarginalP`. -/
lemma inMarginalP_def {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) (j : Fin (J + 1)) :
    inMarginalP P j = (P.map Prod.fst j).toReal :=
  rfl

/-- Row-sum formula for `inMarginalP`: $p_j^- = \sum_{k=0}^K p_{j,k}$. -/
theorem inMarginalP_eq_sum {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (j : Fin (J + 1)) :
    inMarginalP P j = ∑ k : Fin (K + 1), (P (j, k)).toReal := by
  rw [inMarginalP, P.map_fst_apply_fintype,
    ENNReal.toReal_sum fun k _ ↦ P.apply_ne_top (j, k)]

/-- Every value of `inMarginalP` is nonnegative. -/
lemma inMarginalP_nonneg {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (j : Fin (J + 1)) :
    0 ≤ inMarginalP P j :=
  ENNReal.toReal_nonneg

/-- The in-degree marginals of $P$ sum to $1$. -/
@[simp]
theorem sum_inMarginalP {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    ∑ j : Fin (J + 1), inMarginalP P j = 1 :=
  (P.map Prod.fst).sum_toReal_eq_one

/-- Every value of `inMarginalP` is at most $1$. -/
lemma inMarginalP_le_one {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (j : Fin (J + 1)) :
    inMarginalP P j ≤ 1 := by
  rw [← sum_inMarginalP P]
  exact Finset.single_le_sum (fun i _ ↦ inMarginalP_nonneg P i) (Finset.mem_univ j)

/-- Out-degree marginal probability $p_k^+$ of a node-type distribution $P$. -/
noncomputable def outMarginalP {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (k : Fin (K + 1)) : ℝ :=
  (P.map Prod.snd k).toReal

/-- Unfolding formula for `outMarginalP`. -/
lemma outMarginalP_def {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) (k : Fin (K + 1)) :
    outMarginalP P k = (P.map Prod.snd k).toReal :=
  rfl

/-- Column-sum formula for `outMarginalP`: $p_k^+ = \sum_{j=0}^J p_{j,k}$. -/
theorem outMarginalP_eq_sum {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (k : Fin (K + 1)) :
    outMarginalP P k = ∑ j : Fin (J + 1), (P (j, k)).toReal := by
  rw [outMarginalP, P.map_snd_apply_fintype,
    ENNReal.toReal_sum fun j _ ↦ P.apply_ne_top (j, k)]

/-- Every value of `outMarginalP` is nonnegative. -/
lemma outMarginalP_nonneg {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (k : Fin (K + 1)) :
    0 ≤ outMarginalP P k :=
  ENNReal.toReal_nonneg

/-- The out-degree marginals of $P$ sum to $1$. -/
@[simp]
theorem sum_outMarginalP {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    ∑ k : Fin (K + 1), outMarginalP P k = 1 :=
  (P.map Prod.snd).sum_toReal_eq_one

/-- Every value of `outMarginalP` is at most $1$. -/
lemma outMarginalP_le_one {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (k : Fin (K + 1)) :
    outMarginalP P k ≤ 1 := by
  rw [← sum_outMarginalP P]
  exact Finset.single_le_sum (fun i _ ↦ outMarginalP_nonneg P i) (Finset.mem_univ k)

/-- Out-degree marginal probability $q_{k+1}^+$ of an edge-type distribution $Q$, where
`k : Fin K` represents out-degree `(k : ℕ) + 1`. -/
noncomputable def outMarginalQ {J K : ℕ} (Q : PMF (Fin K × Fin J)) (k : Fin K) : ℝ :=
  (Q.map Prod.fst k).toReal

/-- Unfolding formula for `outMarginalQ`. -/
lemma outMarginalQ_def {J K : ℕ} (Q : PMF (Fin K × Fin J)) (k : Fin K) :
    outMarginalQ Q k = (Q.map Prod.fst k).toReal :=
  rfl

/-- Row-sum formula for `outMarginalQ`. -/
theorem outMarginalQ_eq_sum {J K : ℕ} (Q : PMF (Fin K × Fin J)) (k : Fin K) :
    outMarginalQ Q k = ∑ j : Fin J, (Q (k, j)).toReal := by
  rw [outMarginalQ, Q.map_fst_apply_fintype,
    ENNReal.toReal_sum fun j _ ↦ Q.apply_ne_top (k, j)]

/-- Every value of `outMarginalQ` is nonnegative. -/
lemma outMarginalQ_nonneg {J K : ℕ} (Q : PMF (Fin K × Fin J)) (k : Fin K) :
    0 ≤ outMarginalQ Q k :=
  ENNReal.toReal_nonneg

/-- The out-degree marginals of $Q$ sum to $1$. -/
@[simp]
theorem sum_outMarginalQ {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    ∑ k : Fin K, outMarginalQ Q k = 1 :=
  (Q.map Prod.fst).sum_toReal_eq_one

/-- Every value of `outMarginalQ` is at most $1$. -/
lemma outMarginalQ_le_one {J K : ℕ} (Q : PMF (Fin K × Fin J)) (k : Fin K) :
    outMarginalQ Q k ≤ 1 := by
  rw [← sum_outMarginalQ Q]
  exact Finset.single_le_sum (fun i _ ↦ outMarginalQ_nonneg Q i) (Finset.mem_univ k)

/-- In-degree marginal probability $q_{j+1}^-$ of an edge-type distribution $Q$, where
`j : Fin J` represents in-degree `(j : ℕ) + 1`. -/
noncomputable def inMarginalQ {J K : ℕ} (Q : PMF (Fin K × Fin J)) (j : Fin J) : ℝ :=
  (Q.map Prod.snd j).toReal

/-- Unfolding formula for `inMarginalQ`. -/
lemma inMarginalQ_def {J K : ℕ} (Q : PMF (Fin K × Fin J)) (j : Fin J) :
    inMarginalQ Q j = (Q.map Prod.snd j).toReal :=
  rfl

/-- Column-sum formula for `inMarginalQ`. -/
theorem inMarginalQ_eq_sum {J K : ℕ} (Q : PMF (Fin K × Fin J)) (j : Fin J) :
    inMarginalQ Q j = ∑ k : Fin K, (Q (k, j)).toReal := by
  rw [inMarginalQ, Q.map_snd_apply_fintype,
    ENNReal.toReal_sum fun k _ ↦ Q.apply_ne_top (k, j)]

/-- Every value of `inMarginalQ` is nonnegative. -/
lemma inMarginalQ_nonneg {J K : ℕ} (Q : PMF (Fin K × Fin J)) (j : Fin J) :
    0 ≤ inMarginalQ Q j :=
  ENNReal.toReal_nonneg

/-- The in-degree marginals of $Q$ sum to $1$. -/
@[simp]
theorem sum_inMarginalQ {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    ∑ j : Fin J, inMarginalQ Q j = 1 :=
  (Q.map Prod.snd).sum_toReal_eq_one

/-- Every value of `inMarginalQ` is at most $1$. -/
lemma inMarginalQ_le_one {J K : ℕ} (Q : PMF (Fin K × Fin J)) (j : Fin J) :
    inMarginalQ Q j ≤ 1 := by
  rw [← sum_inMarginalQ Q]
  exact Finset.single_le_sum (fun i _ ↦ inMarginalQ_nonneg Q i) (Finset.mem_univ j)

/-- The mean out-degree $z = \sum_{k=0}^K k p_k^+$ of a node-type distribution $P$. -/
noncomputable def meanOutDegree {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) : ℝ :=
  ∑ k : Fin (K + 1), (k : ℝ) * outMarginalP P k

/-- Unfolding formula for `meanOutDegree`. -/
lemma meanOutDegree_def {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    meanOutDegree P = ∑ k : Fin (K + 1), (k : ℝ) * outMarginalP P k :=
  rfl

/-- The mean out-degree of $P$ is nonnegative. -/
lemma meanOutDegree_nonneg {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    0 ≤ meanOutDegree P :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (outMarginalP_nonneg P k)

/-- The mean in-degree $\sum_{j=0}^J j p_j^-$ of a node-type distribution $P$. -/
noncomputable def meanInDegree {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) : ℝ :=
  ∑ j : Fin (J + 1), (j : ℝ) * inMarginalP P j

/-- Unfolding formula for `meanInDegree`. -/
lemma meanInDegree_def {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    meanInDegree P = ∑ j : Fin (J + 1), (j : ℝ) * inMarginalP P j :=
  rfl

/-- The mean in-degree of $P$ is nonnegative. -/
lemma meanInDegree_nonneg {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    0 ≤ meanInDegree P :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (inMarginalP_nonneg P j)

/-- First consistency condition `(C1)`: $q_k^+ = k p_k^+ / z$ for all $k \in \{1, \ldots, K\}$. -/
def SatisfiesC1 {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J)) : Prop :=
  ∀ k : Fin K, outMarginalQ Q k = ((k : ℕ) + 1 : ℝ) * outMarginalP P k.succ / meanOutDegree P

/-- Unfolding formula for `SatisfiesC1`. -/
lemma satisfiesC1_def {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J)) :
    SatisfiesC1 P Q = ∀ k : Fin K,
      outMarginalQ Q k = ((k : ℕ) + 1 : ℝ) * outMarginalP P k.succ / meanOutDegree P :=
  rfl

/-- Characterization of `SatisfiesC1`. -/
@[simp, grind =]
theorem satisfiesC1_iff {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)} :
    SatisfiesC1 P Q ↔ ∀ k : Fin K,
      outMarginalQ Q k = ((k : ℕ) + 1 : ℝ) * outMarginalP P k.succ / meanOutDegree P :=
  Iff.rfl

/-- Second consistency condition `(C2)`: $q_j^- = j p_j^- / z$ for all $j \in \{1, \ldots, J\}$. -/
def SatisfiesC2 {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J)) : Prop :=
  ∀ j : Fin J, inMarginalQ Q j = ((j : ℕ) + 1 : ℝ) * inMarginalP P j.succ / meanOutDegree P

/-- Unfolding formula for `SatisfiesC2`. -/
lemma satisfiesC2_def {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J)) :
    SatisfiesC2 P Q = ∀ j : Fin J,
      inMarginalQ Q j = ((j : ℕ) + 1 : ℝ) * inMarginalP P j.succ / meanOutDegree P :=
  rfl

/-- Characterization of `SatisfiesC2`. -/
@[simp, grind =]
theorem satisfiesC2_iff {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)} :
    SatisfiesC2 P Q ↔ ∀ j : Fin J,
      inMarginalQ Q j = ((j : ℕ) + 1 : ℝ) * inMarginalP P j.succ / meanOutDegree P :=
  Iff.rfl

/-- Joint consistency of node-type distribution $P$ and edge-type distribution $Q$, requiring
both `(C1)` and `(C2)`. -/
def IsConsistentDegreeDist {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J)) : Prop :=
  SatisfiesC1 P Q ∧ SatisfiesC2 P Q

/-- Unfolding formula for `IsConsistentDegreeDist`. -/
lemma isConsistentDegreeDist_def {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J)) :
    IsConsistentDegreeDist P Q = (SatisfiesC1 P Q ∧ SatisfiesC2 P Q) :=
  rfl

/-- Characterization of `IsConsistentDegreeDist`. -/
@[simp, grind =]
theorem isConsistentDegreeDist_iff {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)} :
    IsConsistentDegreeDist P Q ↔ SatisfiesC1 P Q ∧ SatisfiesC2 P Q :=
  Iff.rfl

/-- A consistent pair `(P, Q)` satisfies `(C1)`. -/
lemma IsConsistentDegreeDist.satisfiesC1 {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (h : IsConsistentDegreeDist P Q) : SatisfiesC1 P Q :=
  h.1

/-- A consistent pair `(P, Q)` satisfies `(C2)`. -/
lemma IsConsistentDegreeDist.satisfiesC2 {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (h : IsConsistentDegreeDist P Q) : SatisfiesC2 P Q :=
  h.2

/-- Consistency forces the maximal in-degree $J$ to satisfy $1 \le J$. -/
theorem IsConsistentDegreeDist.one_le_left {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (_h : IsConsistentDegreeDist P Q) : 1 ≤ J := by
  by_contra! hJ
  have hzero : J = 0 := by omega
  subst hzero
  have hsum : ∑ j : Fin 0, inMarginalQ Q j = 1 := sum_inMarginalQ Q
  simp at hsum

/-- Consistency forces the maximal out-degree $K$ to satisfy $1 \le K$. -/
theorem IsConsistentDegreeDist.one_le_right {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (_h : IsConsistentDegreeDist P Q) : 1 ≤ K := by
  by_contra! hK
  have hzero : K = 0 := by omega
  subst hzero
  have hsum : ∑ k : Fin 0, outMarginalQ Q k = 1 := sum_outMarginalQ Q
  simp at hsum

/-- Consistency implies that the mean out-degree $z = \sum_{k=0}^K k p_k^+$ is strictly
positive. -/
theorem IsConsistentDegreeDist.meanOutDegree_pos {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (h : IsConsistentDegreeDist P Q) : 0 < meanOutDegree P := by
  rcases lt_or_eq_of_le (meanOutDegree_nonneg P) with hpos | hz
  · exact hpos
  · have hq0 : ∀ k : Fin K, outMarginalQ Q k = 0 := fun k ↦ by
      rw [h.satisfiesC1 k, ← hz, div_zero]
    have hsum : ∑ k : Fin K, outMarginalQ Q k = 0 := Finset.sum_eq_zero fun k _ ↦ hq0 k
    linarith [sum_outMarginalQ Q]

/-- Consistency implies that the mean in-degree equals the mean out-degree. -/
theorem IsConsistentDegreeDist.meanInDegree_eq {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (h : IsConsistentDegreeDist P Q) : meanInDegree P = meanOutDegree P := by
  have hz : meanOutDegree P ≠ 0 := ne_of_gt h.meanOutDegree_pos
  have hterm : ∀ j : Fin J,
      ((j.succ : ℕ) : ℝ) * inMarginalP P j.succ = inMarginalQ Q j * meanOutDegree P := fun j ↦ by
    have hc2 := h.satisfiesC2 j
    rw [eq_div_iff hz] at hc2
    simpa [Fin.val_succ] using hc2.symm
  rw [meanInDegree, Fin.sum_univ_succ]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_mul, zero_add]
  calc
    ∑ j : Fin J, ((j.succ : ℕ) : ℝ) * inMarginalP P j.succ
        = ∑ j : Fin J, inMarginalQ Q j * meanOutDegree P := Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (∑ j : Fin J, inMarginalQ Q j) * meanOutDegree P := (Finset.sum_mul _ _ _).symm
    _ = 1 * meanOutDegree P := by rw [sum_inMarginalQ]
    _ = meanOutDegree P := one_mul _

/-- Consistency implies that the mean in-degree is strictly positive. -/
theorem IsConsistentDegreeDist.meanInDegree_pos {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (h : IsConsistentDegreeDist P Q) : 0 < meanInDegree P := by
  rw [h.meanInDegree_eq]
  exact h.meanOutDegree_pos

/-- Consistency guarantees at least one positive in-degree $j + 1 \in \{1, \ldots, J\}$ with
$p_{j+1}^- > 0$. -/
theorem IsConsistentDegreeDist.exists_inMarginalP_succ_pos {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (h : IsConsistentDegreeDist P Q) : ∃ j : Fin J, 0 < inMarginalP P j.succ := by
  by_contra! hle
  have hzero : ∀ j : Fin J, inMarginalP P j.succ = 0 := fun j ↦
    le_antisymm (hle j) (inMarginalP_nonneg P j.succ)
  have hmean : meanInDegree P = 0 := by
    rw [meanInDegree, Fin.sum_univ_succ]
    simp [hzero]
  linarith [h.meanInDegree_pos]

/-- Consistency guarantees at least one positive out-degree $k + 1 \in \{1, \ldots, K\}$ with
$p_{k+1}^+ > 0$. -/
theorem IsConsistentDegreeDist.exists_outMarginalP_succ_pos {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (h : IsConsistentDegreeDist P Q) : ∃ k : Fin K, 0 < outMarginalP P k.succ := by
  by_contra! hle
  have hzero : ∀ k : Fin K, outMarginalP P k.succ = 0 := fun k ↦
    le_antisymm (hle k) (outMarginalP_nonneg P k.succ)
  have hmean : meanOutDegree P = 0 := by
    rw [meanOutDegree, Fin.sum_univ_succ]
    simp [hzero]
  linarith [h.meanOutDegree_pos]

end DegreeDistributions

section MultiDigraphs

/-- A directed multigraph on vertex type `V`, permitting self-loops and parallel directed edges. -/
@[ext]
structure MultiDigraph (V : Type*) where
  /-- The type of directed edges. -/
  Edge : Type*
  /-- The source (tail) vertex of a directed edge. -/
  src : Edge → V
  /-- The target (head) vertex of a directed edge. -/
  tgt : Edge → V

namespace MultiDigraph

variable {V : Type*}

/-- The total number of directed edges in `G`. -/
def edgeCount (G : MultiDigraph V) [Fintype G.Edge] : ℕ :=
  Fintype.card G.Edge

/-- Unfolding formula for `MultiDigraph.edgeCount`. -/
lemma edgeCount_def (G : MultiDigraph V) [Fintype G.Edge] :
    G.edgeCount = Fintype.card G.Edge :=
  rfl

/-- The out-degree of vertex `v` in `G`, counting directed edges leaving `v`. -/
def outDegree [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (v : V) : ℕ :=
  (Finset.univ.filter fun e ↦ G.src e = v).card

/-- Unfolding formula for `MultiDigraph.outDegree`. -/
lemma outDegree_def [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.outDegree v = (Finset.univ.filter fun e ↦ G.src e = v).card :=
  rfl

/-- The in-degree of vertex `v` in `G`, counting directed edges arriving at `v`. -/
def inDegree [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (v : V) : ℕ :=
  (Finset.univ.filter fun e ↦ G.tgt e = v).card

/-- Unfolding formula for `MultiDigraph.inDegree`. -/
lemma inDegree_def [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.inDegree v = (Finset.univ.filter fun e ↦ G.tgt e = v).card :=
  rfl

/-- The bi-degree node type `(inDegree v, outDegree v)` of a vertex `v` in `G`. -/
def nodeType [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (v : V) : ℕ × ℕ :=
  (G.inDegree v, G.outDegree v)

/-- Unfolding formula for `MultiDigraph.nodeType`. -/
lemma nodeType_def [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.nodeType v = (G.inDegree v, G.outDegree v) :=
  rfl

/-- The edge type `(outDegree (src e), inDegree (tgt e))` of a directed edge `e` in `G`. -/
def edgeType [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (e : G.Edge) : ℕ × ℕ :=
  (G.outDegree (G.src e), G.inDegree (G.tgt e))

/-- Unfolding formula for `MultiDigraph.edgeType`. -/
lemma edgeType_def [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (e : G.Edge) :
    G.edgeType e = (G.outDegree (G.src e), G.inDegree (G.tgt e)) :=
  rfl

/-- The number of vertices of node type `(j, k)` in `G`. -/
def nodeTypeCount [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (j k : ℕ) : ℕ :=
  (Finset.univ.filter fun v ↦ G.nodeType v = (j, k)).card

/-- Unfolding formula for `MultiDigraph.nodeTypeCount`. -/
lemma nodeTypeCount_def [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (j k : ℕ) :
    G.nodeTypeCount j k = (Finset.univ.filter fun v ↦ G.nodeType v = (j, k)).card :=
  rfl

/-- The number of directed edges of edge type `(k, j)` in `G`. -/
def edgeTypeCount [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (k j : ℕ) : ℕ :=
  (Finset.univ.filter fun e ↦ G.edgeType e = (k, j)).card

/-- Unfolding formula for `MultiDigraph.edgeTypeCount`. -/
lemma edgeTypeCount_def [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (k j : ℕ) :
    G.edgeTypeCount k j = (Finset.univ.filter fun e ↦ G.edgeType e = (k, j)).card :=
  rfl

/-- The number of self-loops attached to vertex `v` in `G`. -/
def selfLoopCountAt [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (v : V) : ℕ :=
  (Finset.univ.filter fun e ↦ G.src e = v ∧ G.tgt e = v).card

/-- Unfolding formula for `MultiDigraph.selfLoopCountAt`. -/
lemma selfLoopCountAt_def [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.selfLoopCountAt v = (Finset.univ.filter fun e ↦ G.src e = v ∧ G.tgt e = v).card :=
  rfl

/-- The total number of self-loops in `G`. -/
def selfLoopCount [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] : ℕ :=
  (Finset.univ.filter fun e ↦ G.src e = G.tgt e).card

/-- Unfolding formula for `MultiDigraph.selfLoopCount`. -/
lemma selfLoopCount_def [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] :
    G.selfLoopCount = (Finset.univ.filter fun e ↦ G.src e = G.tgt e).card :=
  rfl

/-- The directed edge multiplicity from `u` to `v` in `G`. -/
def multiplicity [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (u v : V) : ℕ :=
  (Finset.univ.filter fun e ↦ G.src e = u ∧ G.tgt e = v).card

/-- Unfolding formula for `MultiDigraph.multiplicity`. -/
lemma multiplicity_def [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (u v : V) :
    G.multiplicity u v = (Finset.univ.filter fun e ↦ G.src e = u ∧ G.tgt e = v).card :=
  rfl

/-- Note that `G.multiplicity v v` equals `G.selfLoopCountAt v`. -/
@[simp]
lemma multiplicity_self [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.multiplicity v v = G.selfLoopCountAt v :=
  rfl

/-- The number of excess parallel directed edges leaving vertex `v` (excluding self-loops). -/
def outMultipleEdgeCount [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) : ℕ :=
  ∑ w ∈ Finset.univ.filter (· ≠ v), (G.multiplicity v w - 1)

/-- Unfolding formula for `MultiDigraph.outMultipleEdgeCount`. -/
lemma outMultipleEdgeCount_def [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.outMultipleEdgeCount v = ∑ w ∈ Finset.univ.filter (· ≠ v), (G.multiplicity v w - 1) :=
  rfl

/-- The number of excess parallel directed edges arriving at vertex `v` (excluding self-loops). -/
def inMultipleEdgeCount [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) : ℕ :=
  ∑ u ∈ Finset.univ.filter (· ≠ v), (G.multiplicity u v - 1)

/-- Unfolding formula for `MultiDigraph.inMultipleEdgeCount`. -/
lemma inMultipleEdgeCount_def [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.inMultipleEdgeCount v = ∑ u ∈ Finset.univ.filter (· ≠ v), (G.multiplicity u v - 1) :=
  rfl

/-- The total number of excess parallel directed edges in `G` (excluding self-loops). -/
def multipleEdgeCount [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] : ℕ :=
  ∑ u : V, ∑ v ∈ Finset.univ.filter (· ≠ u), (G.multiplicity u v - 1)

/-- Unfolding formula for `MultiDigraph.multipleEdgeCount`. -/
lemma multipleEdgeCount_def [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] :
    G.multipleEdgeCount = ∑ u : V, ∑ v ∈ Finset.univ.filter (· ≠ u), (G.multiplicity u v - 1) :=
  rfl

/-- The erased simple directed graph of `G`, obtained by deleting all self-loops and collapsing
parallel directed edges between distinct vertices. -/
def erase (G : MultiDigraph V) : Digraph V :=
  ⟨fun u v ↦ u ≠ v ∧ ∃ e : G.Edge, G.src e = u ∧ G.tgt e = v⟩

/-- Unfolding formula for `MultiDigraph.erase`. -/
lemma erase_def (G : MultiDigraph V) :
    G.erase = ⟨fun u v ↦ u ≠ v ∧ ∃ e : G.Edge, G.src e = u ∧ G.tgt e = v⟩ :=
  rfl

/-- Adjacency characterization for `G.erase`. -/
@[simp, grind =]
theorem erase_adj (G : MultiDigraph V) (u v : V) :
    G.erase.Adj u v ↔ u ≠ v ∧ ∃ e : G.Edge, G.src e = u ∧ G.tgt e = v :=
  Iff.rfl

/-- The number of vertices of bi-degree `(j, k)` in the erased digraph `G.erase`. -/
noncomputable def erasedNodeTypeCount [Fintype V] (G : MultiDigraph V) (j k : ℕ) : ℕ :=
  (Finset.univ.filter fun v ↦ (G.erase.inDegree v, G.erase.outDegree v) = (j, k)).card

/-- Unfolding formula for `MultiDigraph.erasedNodeTypeCount`. -/
lemma erasedNodeTypeCount_def [Fintype V] (G : MultiDigraph V) (j k : ℕ) :
    G.erasedNodeTypeCount j k =
      (Finset.univ.filter fun v ↦ (G.erase.inDegree v, G.erase.outDegree v) = (j, k)).card :=
  rfl

/-- The number of directed arcs of edge type `(k, j)` in the erased digraph `G.erase`. -/
noncomputable def erasedEdgeTypeCount [Fintype V] (G : MultiDigraph V) (k j : ℕ) : ℕ := by
  classical
  exact (G.erase.arcSet.toFinset.filter
    fun a ↦ (G.erase.outDegree a.1, G.erase.inDegree a.2) = (k, j)).card

/-- Unfolding formula for `MultiDigraph.erasedEdgeTypeCount`. -/
lemma erasedEdgeTypeCount_def [Fintype V] (G : MultiDigraph V) (k j : ℕ) :
    G.erasedEdgeTypeCount k j = by
      classical
      exact (G.erase.arcSet.toFinset.filter
        fun a ↦ (G.erase.outDegree a.1, G.erase.inDegree a.2) = (k, j)).card := by
  classical
  unfold erasedEdgeTypeCount
  congr 1

/-- The total number of directed arcs in the erased digraph `G.erase`. -/
noncomputable def erasedEdgeCount [Fintype V] (G : MultiDigraph V) : ℕ :=
  G.erase.arcCount

/-- Unfolding formula for `MultiDigraph.erasedEdgeCount`. -/
lemma erasedEdgeCount_def [Fintype V] (G : MultiDigraph V) :
    G.erasedEdgeCount = G.erase.arcCount :=
  rfl

/-- The erased digraph `G.erase` is always loopless. -/
theorem isLoopless_erase (G : MultiDigraph V) : G.erase.IsLoopless :=
  fun _ ⟨hne, _⟩ ↦ hne rfl

/-- Directed out-degree handshaking: summing `G.outDegree` over all vertices equals
`G.edgeCount`. -/
theorem sum_outDegree_eq_edgeCount [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] :
    ∑ v : V, G.outDegree v = G.edgeCount := by
  simp_rw [outDegree_def]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [edgeCount_def]

/-- Directed in-degree handshaking: summing `G.inDegree` over all vertices equals
`G.edgeCount`. -/
theorem sum_inDegree_eq_edgeCount [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] :
    ∑ v : V, G.inDegree v = G.edgeCount := by
  simp_rw [inDegree_def]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [edgeCount_def]

/-- The source vertex of any edge `e` has out-degree at least $1$. -/
lemma one_le_outDegree_src [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (e : G.Edge) :
    1 ≤ G.outDegree (G.src e) :=
  Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩

/-- The target vertex of any edge `e` has in-degree at least $1$. -/
lemma one_le_inDegree_tgt [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge] (e : G.Edge) :
    1 ≤ G.inDegree (G.tgt e) :=
  Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩

/-- Summing `G.selfLoopCountAt v` over all vertices gives `G.selfLoopCount`. -/
theorem sum_selfLoopCountAt_eq [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] :
    ∑ v : V, G.selfLoopCountAt v = G.selfLoopCount := by
  have hcard : ∀ v : V, G.selfLoopCountAt v =
      ((Finset.univ.filter fun e : G.Edge ↦ G.src e = G.tgt e).filter
        fun e ↦ G.src e = v).card := fun v ↦ by
    rw [selfLoopCountAt_def, Finset.filter_filter]
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hs, ht⟩ ↦ ⟨hs.trans ht.symm, hs⟩, fun ⟨hst, hs⟩ ↦ ⟨hs, hst.symm.trans hs⟩⟩
  simp_rw [hcard]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [selfLoopCount_def]

/-- Summing `G.outMultipleEdgeCount v` over all vertices gives `G.multipleEdgeCount`. -/
theorem sum_outMultipleEdgeCount_eq [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] :
    ∑ v : V, G.outMultipleEdgeCount v = G.multipleEdgeCount :=
  rfl

/-- Summing `G.inMultipleEdgeCount v` over all vertices gives `G.multipleEdgeCount`. -/
theorem sum_inMultipleEdgeCount_eq [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] :
    ∑ v : V, G.inMultipleEdgeCount v = G.multipleEdgeCount := by
  simp_rw [inMultipleEdgeCount_def, multipleEdgeCount_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [ne_comm]

/-- Out-degree of `v` equals the sum of edge multiplicities from `v` to all vertices `w`. -/
lemma outDegree_eq_sum_multiplicity [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.outDegree v = ∑ w : V, G.multiplicity v w := by
  have hcard : ∀ w : V, G.multiplicity v w =
      ((Finset.univ.filter fun e : G.Edge ↦ G.src e = v).filter fun e ↦ G.tgt e = w).card :=
    fun w ↦ by rw [multiplicity_def, Finset.filter_filter]
  simp_rw [hcard]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [outDegree_def]

/-- In-degree of `v` equals the sum of edge multiplicities from all vertices `u` to `v`. -/
lemma inDegree_eq_sum_multiplicity [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.inDegree v = ∑ u : V, G.multiplicity u v := by
  have hcard : ∀ u : V, G.multiplicity u v =
      ((Finset.univ.filter fun e : G.Edge ↦ G.tgt e = v).filter fun e ↦ G.src e = u).card :=
    fun u ↦ by
      rw [multiplicity_def, Finset.filter_filter]
      congr 1; ext e
      simp [and_comm]
  simp_rw [hcard]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [inDegree_def]

private lemma erase_outDegree_eq_sum [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.erase.outDegree v =
      ∑ w ∈ Finset.univ.filter (· ≠ v), if 1 ≤ G.multiplicity v w then 1 else 0 := by
  classical
  rw [G.erase.outDegree_eq_card_filter]
  have hiff : ∀ w : V, G.erase.Adj v w ↔ w ≠ v ∧ 1 ≤ G.multiplicity v w := fun w ↦ by
    rw [erase_adj, multiplicity_def, Nat.succ_le_iff, Finset.card_pos, ne_comm]
    simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  calc
    #{w : V | G.erase.Adj v w}
        = (Finset.univ.filter fun w ↦ w ≠ v ∧ 1 ≤ G.multiplicity v w).card := by
          refine congrArg Finset.card (Finset.ext fun w ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hiff w
    _ = ((Finset.univ.filter (· ≠ v)).filter fun w ↦ 1 ≤ G.multiplicity v w).card := by
          rw [Finset.filter_filter]
    _ = ∑ w ∈ Finset.univ.filter (· ≠ v), if 1 ≤ G.multiplicity v w then 1 else 0 := by
          rw [Finset.card_filter]

private lemma erase_inDegree_eq_sum [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.erase.inDegree v =
      ∑ u ∈ Finset.univ.filter (· ≠ v), if 1 ≤ G.multiplicity u v then 1 else 0 := by
  classical
  rw [G.erase.inDegree_eq_card_filter]
  have hiff : ∀ u : V, G.erase.Adj u v ↔ u ≠ v ∧ 1 ≤ G.multiplicity u v := fun u ↦ by
    rw [erase_adj, multiplicity_def, Nat.succ_le_iff, Finset.card_pos]
    simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  calc
    #{u : V | G.erase.Adj u v}
        = (Finset.univ.filter fun u ↦ u ≠ v ∧ 1 ≤ G.multiplicity u v).card := by
          refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hiff u
    _ = ((Finset.univ.filter (· ≠ v)).filter fun u ↦ 1 ≤ G.multiplicity u v).card := by
          rw [Finset.filter_filter]
    _ = ∑ u ∈ Finset.univ.filter (· ≠ v), if 1 ≤ G.multiplicity u v then 1 else 0 := by
          rw [Finset.card_filter]

/-- Additive decomposition of `G.outDegree v` into erased out-degree, self-loops at `v`, and
excess outgoing parallel edges at `v`. -/
theorem outDegree_eq_erase_add [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.outDegree v = G.erase.outDegree v + G.selfLoopCountAt v + G.outMultipleEdgeCount v := by
  rw [outDegree_eq_sum_multiplicity, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have herase : Finset.univ.erase v = Finset.univ.filter (· ≠ v) := by
    ext w; simp
  rw [herase, multiplicity_self, erase_outDegree_eq_sum, outMultipleEdgeCount_def]
  have hsplit : ∑ w ∈ Finset.univ.filter (· ≠ v), G.multiplicity v w =
      (∑ w ∈ Finset.univ.filter (· ≠ v), if 1 ≤ G.multiplicity v w then 1 else 0) +
        ∑ w ∈ Finset.univ.filter (· ≠ v), (G.multiplicity v w - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> omega
  omega

/-- Additive decomposition of `G.inDegree v` into erased in-degree, self-loops at `v`, and
excess incoming parallel edges at `v`. -/
theorem inDegree_eq_erase_add [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.inDegree v = G.erase.inDegree v + G.selfLoopCountAt v + G.inMultipleEdgeCount v := by
  rw [inDegree_eq_sum_multiplicity, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have herase : Finset.univ.erase v = Finset.univ.filter (· ≠ v) := by
    ext u; simp
  rw [herase, multiplicity_self, erase_inDegree_eq_sum, inMultipleEdgeCount_def]
  have hsplit : ∑ u ∈ Finset.univ.filter (· ≠ v), G.multiplicity u v =
      (∑ u ∈ Finset.univ.filter (· ≠ v), if 1 ≤ G.multiplicity u v then 1 else 0) +
        ∑ u ∈ Finset.univ.filter (· ≠ v), (G.multiplicity u v - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> omega
  omega

/-- Total edge-count decomposition: `G.edgeCount` equals the sum of erased arcs, self-loops,
and excess parallel edges. -/
theorem edgeCount_eq_erasedEdgeCount_add [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] :
    G.edgeCount = G.erasedEdgeCount + G.selfLoopCount + G.multipleEdgeCount := by
  rw [← sum_outDegree_eq_edgeCount]
  calc
    ∑ v : V, G.outDegree v
        = ∑ v : V, (G.erase.outDegree v + G.selfLoopCountAt v + G.outMultipleEdgeCount v) :=
          Finset.sum_congr rfl fun v _ ↦ outDegree_eq_erase_add G v
    _ = (∑ v : V, G.erase.outDegree v + ∑ v : V, G.selfLoopCountAt v) +
          ∑ v : V, G.outMultipleEdgeCount v := by
          simp only [Finset.sum_add_distrib]
    _ = G.erasedEdgeCount + G.selfLoopCount + G.multipleEdgeCount := by
          rw [G.erase.sum_outDegree_eq_arcCount, erasedEdgeCount_def,
            sum_selfLoopCountAt_eq, sum_outMultipleEdgeCount_eq]

/-- Erasing self-loops and parallel edges does not increase out-degrees. -/
theorem erase_outDegree_le [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.erase.outDegree v ≤ G.outDegree v := by
  have h := outDegree_eq_erase_add G v
  omega

/-- Out-degree loss at `v` under erasure equals `selfLoopCountAt v + outMultipleEdgeCount v`. -/
theorem outDegree_sub_erase [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.outDegree v - G.erase.outDegree v = G.selfLoopCountAt v + G.outMultipleEdgeCount v := by
  have h := outDegree_eq_erase_add G v
  omega

/-- The out-degree of `v` is unchanged by erasure if and only if no self-loop or outgoing
parallel edge is incident to `v`. -/
theorem erase_outDegree_eq_iff [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.erase.outDegree v = G.outDegree v ↔ G.selfLoopCountAt v + G.outMultipleEdgeCount v = 0 := by
  have h := outDegree_eq_erase_add G v
  omega

/-- Erasing self-loops and parallel edges does not increase in-degrees. -/
theorem erase_inDegree_le [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.erase.inDegree v ≤ G.inDegree v := by
  have h := inDegree_eq_erase_add G v
  omega

/-- In-degree loss at `v` under erasure equals `selfLoopCountAt v + inMultipleEdgeCount v`. -/
theorem inDegree_sub_erase [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.inDegree v - G.erase.inDegree v = G.selfLoopCountAt v + G.inMultipleEdgeCount v := by
  have h := inDegree_eq_erase_add G v
  omega

/-- The in-degree of `v` is unchanged by erasure if and only if no self-loop or incoming
parallel edge is incident to `v`. -/
theorem erase_inDegree_eq_iff [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] (v : V) :
    G.erase.inDegree v = G.inDegree v ↔ G.selfLoopCountAt v + G.inMultipleEdgeCount v = 0 := by
  have h := inDegree_eq_erase_add G v
  omega

/-- When all vertex in- and out-degrees are bounded by `J` and `K`, summing `G.nodeTypeCount`
over `Fin (J + 1) × Fin (K + 1)` equals the number of vertices `Fintype.card V`. -/
theorem sum_nodeTypeCount_eq_card [Fintype V] [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] {J K : ℕ}
    (h : ∀ v : V, G.inDegree v ≤ J ∧ G.outDegree v ≤ K) :
    ∑ j : Fin (J + 1), ∑ k : Fin (K + 1), G.nodeTypeCount j k = Fintype.card V := by
  let f : V → Fin (J + 1) × Fin (K + 1) := fun v ↦
    (⟨G.inDegree v, Nat.lt_succ_of_le (h v).1⟩, ⟨G.outDegree v, Nat.lt_succ_of_le (h v).2⟩)
  have hcard : ∀ p : Fin (J + 1) × Fin (K + 1),
      G.nodeTypeCount p.1 p.2 = (Finset.univ.filter fun v ↦ f v = p).card := fun p ↦ by
    rcases p with ⟨j, k⟩
    rw [nodeTypeCount_def]
    refine congrArg Finset.card (Finset.ext fun v ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [nodeType, f]
    rw [Prod.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
  rw [← Fintype.sum_prod_type']
  simp_rw [hcard]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-- When all edge-types lie in `{1, ..., K} × {1, ..., J}`, summing `G.edgeTypeCount` over
shifted indices `(k + 1, j + 1)` for `(k, j) : Fin K × Fin J` equals `G.edgeCount`. -/
theorem sum_edgeTypeCount_eq_edgeCount [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] {J K : ℕ}
    (h : ∀ e : G.Edge,
      1 ≤ G.outDegree (G.src e) ∧ G.outDegree (G.src e) ≤ K ∧
        1 ≤ G.inDegree (G.tgt e) ∧ G.inDegree (G.tgt e) ≤ J) :
    ∑ k : Fin K, ∑ j : Fin J, G.edgeTypeCount ((k : ℕ) + 1) ((j : ℕ) + 1) = G.edgeCount := by
  let g : G.Edge → Fin K × Fin J := fun e ↦
    (⟨G.outDegree (G.src e) - 1, by have he := h e; omega⟩,
      ⟨G.inDegree (G.tgt e) - 1, by have he := h e; omega⟩)
  have hcard : ∀ p : Fin K × Fin J,
      G.edgeTypeCount ((p.1 : ℕ) + 1) ((p.2 : ℕ) + 1) =
        (Finset.univ.filter fun e ↦ g e = p).card := fun p ↦ by
    rcases p with ⟨k, j⟩
    rw [edgeTypeCount_def]
    refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
    have he := h e
    have hk := k.isLt
    have hj := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [edgeType, g]
    rw [Prod.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
    dsimp only
    omega
  rw [← Fintype.sum_prod_type']
  simp_rw [hcard]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [edgeCount_def]

end MultiDigraph

end MultiDigraphs

section Witnesses

/-- Concrete non-vacuity witness for `IsConsistentDegreeDist` on `Fin 3 × Fin 3` and
`Fin 2 × Fin 2`, with node distribution uniform on `(1, 1)` and `(2, 2)` and diagonal edge
distribution `(1/3, 2/3)`. -/
theorem exists_isConsistentDegreeDist :
    ∃ (P : PMF (Fin 3 × Fin 3)) (Q : PMF (Fin 2 × Fin 2)), IsConsistentDegreeDist P Q := by
  let p : Fin 3 × Fin 3 → ℝ := fun x ↦ if x = (1, 1) ∨ x = (2, 2) then 1 / 2 else 0
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp [p]; split_ifs <;> norm_num
    · norm_num [p, Fintype.sum_prod_type, Fin.sum_univ_three]
  let q : Fin 2 × Fin 2 → ℝ := fun x ↦
    if x = (0, 0) then 1 / 3 else if x = (1, 1) then 2 / 3 else 0
  have hq : ProbabilityTheory.IsProbDist q := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp [q]; split_ifs <;> norm_num
    · norm_num [q, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hm : meanOutDegree hp.toPMF = 3 / 2 := by
    rw [meanOutDegree]
    simp_rw [outMarginalP_eq_sum, hp.toReal_toPMF_apply]
    simp [p, Fin.sum_univ_three]
    norm_num
  refine ⟨hp.toPMF, hq.toPMF, ?_, ?_⟩
  · intro k
    rw [outMarginalQ_eq_sum, outMarginalP_eq_sum, hm]
    simp_rw [hp.toReal_toPMF_apply, hq.toReal_toPMF_apply]
    fin_cases k <;> simp [p, q] <;> norm_num
  · intro j
    rw [inMarginalQ_eq_sum, inMarginalP_eq_sum, hm]
    simp_rw [hp.toReal_toPMF_apply, hq.toReal_toPMF_apply]
    fin_cases j <;> simp [p, q] <;> norm_num

/-- Concrete witness of a finite `MultiDigraph` on `Fin 2` with 3 edges (1 self-loop and
2 parallel edges) whose erased digraph has 1 arc. -/
theorem exists_multiDigraph_with_loops_and_parallel :
    ∃ (G : MultiDigraph (Fin 2)) (_ : Fintype G.Edge),
      G.edgeCount = 3 ∧ G.selfLoopCount = 1 ∧
        G.multipleEdgeCount = 1 ∧ G.erasedEdgeCount = 1 := by
  let G : MultiDigraph (Fin 2) :=
    ⟨ULift (Fin 3), fun _ ↦ 0, fun e ↦ if e.down = 0 then 0 else 1⟩
  refine ⟨G, inferInstanceAs (Fintype (ULift (Fin 3))), ?_, ?_, ?_, ?_⟩
  · simp [MultiDigraph.edgeCount_def, G]
  · simp only [MultiDigraph.selfLoopCount_def, G]
    have hcard : (Finset.univ.filter fun e : ULift (Fin 3) ↦
        (0 : Fin 2) = if e.down = 0 then 0 else 1).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨ULift.up 0, ?_⟩
      ext ⟨e⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases e <;> simp [ULift.ext_iff]
    exact hcard
  · simp only [MultiDigraph.multipleEdgeCount_def, MultiDigraph.multiplicity_def, G]
    rw [Fin.sum_univ_two]
    have h0 : (∑ v ∈ Finset.univ.filter (· ≠ (0 : Fin 2)),
        ((Finset.univ.filter fun e : ULift (Fin 3) ↦
          (0 : Fin 2) = 0 ∧ (if e.down = 0 then (0 : Fin 2) else 1) = v).card - 1)) = 1 := by
      have hf : (Finset.univ.filter (· ≠ (0 : Fin 2))) = {1} := by decide
      rw [hf, Finset.sum_singleton]
      have hc : (Finset.univ.filter fun e : ULift (Fin 3) ↦
          (0 : Fin 2) = 0 ∧ (if e.down = 0 then (0 : Fin 2) else 1) = 1).card = 2 := by
        have hset : (Finset.univ.filter fun e : ULift (Fin 3) ↦
            (0 : Fin 2) = 0 ∧ (if e.down = 0 then (0 : Fin 2) else 1) = 1) =
            {ULift.up 1, ULift.up 2} := by
          ext ⟨e⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          fin_cases e <;> simp [ULift.ext_iff]
        rw [hset]
        exact Finset.card_pair (by simp [ULift.ext_iff])
      rw [hc]
    have h1 : (∑ v ∈ Finset.univ.filter (· ≠ (1 : Fin 2)),
        ((Finset.univ.filter fun e : ULift (Fin 3) ↦
          (0 : Fin 2) = 1 ∧ (if e.down = 0 then (0 : Fin 2) else 1) = v).card - 1)) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hc : (Finset.univ.filter fun e : ULift (Fin 3) ↦
          (0 : Fin 2) = 1 ∧ (if e.down = 0 then (0 : Fin 2) else 1) = v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ ⟨h01, _⟩
        exact Fin.zero_ne_one h01
      rw [hc]; rfl
    rw [h0, h1]
  · classical
    rw [MultiDigraph.erasedEdgeCount_def, G.erase.arcCount_eq_card_filter]
    have hcard : #{p : Fin 2 × Fin 2 | G.erase.Adj p.1 p.2} = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨(0, 1), ?_⟩
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, MultiDigraph.erase_adj, G]
      constructor
      · rintro ⟨hne, e, hsrc, _⟩
        have hu : u = 0 := hsrc.symm
        subst hu
        fin_cases v
        · exact (hne rfl).elim
        · exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨Fin.zero_ne_one, ULift.up 1, rfl, rfl⟩
    exact hcard

end Witnesses

end Papers.arxiv_1510_00575
