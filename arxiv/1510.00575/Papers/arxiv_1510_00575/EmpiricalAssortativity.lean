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

public import Papers.arxiv_1510_00575.Model
public import Papers.arxiv_1510_00575.CopulaAssortativity
public import Papers.arxiv_1510_00575.Algorithm
public import Papers.arxiv_1510_00575.EmpiricalDistributions
public import Papers.arxiv_1510_00575.ErasedAsymptotics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of Empirical Assortativity Coefficients

This module formalizes the empirical assortativity convergence claims in Section 4
(`Final.tex:1078–1081`) of *Construction of Directed Assortative Configuration Graphs*
(`arXiv:1510.00575v2` by Philippe Deprez and Mario V. Wüthrich):

1. Normalized empirical edge-type distributions `empiricalEdgePMF` and `erasedEmpiricalEdgePMF`
   on `{1, ..., K} × {1, ..., J}` for finite directed multigraphs and their erased simple digraphs.
2. Empirical assortativity coefficients `empiricalAssortativity` and
   `erasedEmpiricalAssortativity`, together with continuity (`continuousAt_assortativityCoeff`)
   and quantitative $L^1$ modulus (`exists_l1_delta_assortativityCoeff`) of `assortativityCoeff` at
   every edge-type distribution `Q` with strictly positive marginal variances.
3. Convergence in probability of both `empiricalAssortativity` and
   `erasedEmpiricalAssortativity` of `constructedMultiDigraph` to $\rho_Q$ as $N \to \infty$
   (`tendsto_prob_empiricalAssortativity_gt` and `tendsto_prob_erasedEmpiricalAssortativity_gt`).

## Main declarations

- `rawEdgeWindowTotal`, `empiricalEdgePMF`, `empiricalEdgePMF_toReal_of_pos`
- `erasedEdgeWindowTotal`, `erasedEmpiricalEdgePMF`, `erasedEmpiricalEdgePMF_toReal_of_pos`
- `empiricalAssortativity`, `erasedEmpiricalAssortativity`, `assortativityOfWeights`,
  `assortativityCoeff_eq_assortativityOfWeights`
- `continuousAt_assortativityCoeff`, `exists_l1_delta_assortativityCoeff`
- `tendsto_prob_empiricalAssortativity_gt`, `tendsto_prob_erasedEmpiricalAssortativity_gt`

## Source correspondence

- `Final.tex`:
  - Section 4 (Discussion and examples, lines 1078–1081): convergence in probability
    $\hat{\rho}_q \to \rho_q$ as $N \to \infty$.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1510_00575

section EmpiricalAssortativity

/-- Sum of edge-type counts over `{1, ..., K} × {1, ..., J}` in a directed multigraph `G`. -/
def rawEdgeWindowTotal {V : Type*} [DecidableEq V] (J K : ℕ)
    (G : MultiDigraph V) [Fintype G.Edge] : ℕ :=
  ∑ k : Fin K, ∑ j : Fin J, G.edgeTypeCount (k.val + 1) (j.val + 1)

lemma rawEdgeWindowTotal_eq_edgeCount {V : Type*} [DecidableEq V] {J K : ℕ}
    (G : MultiDigraph V) [Fintype G.Edge] (hdeg : ∀ v : V, G.inDegree v ≤ J ∧ G.outDegree v ≤ K) :
    rawEdgeWindowTotal J K G = G.edgeCount :=
  G.sum_edgeTypeCount_eq_edgeCount fun e ↦
    ⟨G.one_le_outDegree_src e, (hdeg (G.src e)).2, G.one_le_inDegree_tgt e, (hdeg (G.tgt e)).1⟩

lemma isProbDist_rawEdgeWeights {V : Type*} [DecidableEq V] {J K : ℕ}
    (G : MultiDigraph V) [Fintype G.Edge] (htot : 0 < rawEdgeWindowTotal J K G) :
    ProbabilityTheory.IsProbDist (fun p : Fin K × Fin J ↦
      (G.edgeTypeCount (p.1.val + 1) (p.2.val + 1) : ℝ) / (rawEdgeWindowTotal J K G : ℝ)) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun p ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [Fintype.sum_prod_type]
  have h1 : (∑ k : Fin K, ∑ j : Fin J,
      (G.edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) / (rawEdgeWindowTotal J K G : ℝ)) =
      (∑ k : Fin K, ∑ j : Fin J,
        (G.edgeTypeCount (k.val + 1) (j.val + 1) : ℝ)) / (rawEdgeWindowTotal J K G : ℝ) := by
    simp_rw [← Finset.sum_div]
  rw [h1]
  have hnum : (∑ k : Fin K, ∑ j : Fin J,
      (G.edgeTypeCount (k.val + 1) (j.val + 1) : ℝ)) = (rawEdgeWindowTotal J K G : ℝ) := by
    simp [rawEdgeWindowTotal, Nat.cast_sum]
  rw [hnum, div_self (Nat.cast_ne_zero.mpr htot.ne')]

/-- Normalized empirical edge-type distribution `PMF (Fin K × Fin J)` of a directed multigraph `G`,
defaulting to `PMF.pure (0, 0)` when no edges have types in `{1, ..., K} × {1, ..., J}`. -/
noncomputable def empiricalEdgePMF {V : Type*} [DecidableEq V] {J K : ℕ}
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (G : MultiDigraph V) [Fintype G.Edge] : PMF (Fin K × Fin J) :=
  if htot : 0 < rawEdgeWindowTotal J K G then
    (isProbDist_rawEdgeWeights G htot).toPMF
  else
    PMF.pure (⟨0, hK⟩, ⟨0, hJ⟩)

/-- Mass evaluation of `empiricalEdgePMF` when the edge-type window total is positive. -/
theorem empiricalEdgePMF_toReal_of_pos {V : Type*} [DecidableEq V] {J K : ℕ}
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (G : MultiDigraph V) [Fintype G.Edge]
    (htot : 0 < rawEdgeWindowTotal J K G) (k : Fin K) (j : Fin J) :
    (empiricalEdgePMF hJ hK G (k, j)).toReal =
      (G.edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) / (rawEdgeWindowTotal J K G : ℝ) := by
  rw [empiricalEdgePMF, dite_eq_left htot, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]

/-- Sum of erased edge-type counts over `{1, ..., K} × {1, ..., J}` in `G.erase`. -/
noncomputable def erasedEdgeWindowTotal {V : Type*} [Fintype V] (J K : ℕ)
    (G : MultiDigraph V) : ℕ :=
  ∑ k : Fin K, ∑ j : Fin J, G.erasedEdgeTypeCount (k.val + 1) (j.val + 1)

lemma erasedEdgeWindowTotal_eq_erasedEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    {J K : ℕ} (G : MultiDigraph V) [Fintype G.Edge]
    (hdeg : ∀ v : V, G.inDegree v ≤ J ∧ G.outDegree v ≤ K) :
    erasedEdgeWindowTotal J K G = G.erasedEdgeCount := by
  classical
  let g : G.erasedArcFinset → Fin K × Fin J := fun a ↦
    have hadj : G.erase.Adj a.1.1 a.1.2 := (mem_erasedArcFinset_iff G a.1).mp a.2
    have ho1 : 1 ≤ G.erase.outDegree a.1.1 := Digraph.outDegree_pos_iff.mpr ⟨a.1.2, hadj⟩
    have hi1 : 1 ≤ G.erase.inDegree a.1.2 := Digraph.inDegree_pos_iff.mpr ⟨a.1.1, hadj⟩
    have hoK : G.erase.outDegree a.1.1 ≤ K := (G.erase_outDegree_le a.1.1).trans (hdeg a.1.1).2
    have hiJ : G.erase.inDegree a.1.2 ≤ J := (G.erase_inDegree_le a.1.2).trans (hdeg a.1.2).1
    (⟨G.erase.outDegree a.1.1 - 1, by omega⟩, ⟨G.erase.inDegree a.1.2 - 1, by omega⟩)
  have hcard : ∀ p : Fin K × Fin J,
      G.erasedEdgeTypeCount (p.1.val + 1) (p.2.val + 1) =
        (Finset.univ.filter fun a : G.erasedArcFinset ↦ g a = p).card := fun p ↦ by
    rcases p with ⟨k, j⟩
    rw [MultiDigraph.erasedEdgeTypeCount_def]
    refine Finset.card_bij
      (fun (a : V × V) (ha : a ∈ G.erase.arcSet.toFinset.filter fun a : V × V ↦
        (G.erase.outDegree a.1, G.erase.inDegree a.2) = (k.val + 1, j.val + 1)) ↦
        (⟨a, (mem_erasedArcFinset_iff G a).mpr
          (Set.mem_toFinset.mp (Finset.mem_filter.mp ha).1)⟩ : G.erasedArcFinset))
      ?_ ?_ ?_
    · intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      have heq := Prod.mk.inj ha'
      dsimp at heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Prod.mk.injEq, Fin.ext_iff]
      omega
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      simp only [g, Prod.mk.injEq, Fin.ext_iff] at ha'
      have hadj : G.erase.Adj a.1.1 a.1.2 := (mem_erasedArcFinset_iff G a.1).mp a.2
      have ho1 : 1 ≤ G.erase.outDegree a.1.1 := Digraph.outDegree_pos_iff.mpr ⟨a.1.2, hadj⟩
      have hi1 : 1 ≤ G.erase.inDegree a.1.2 := Digraph.inDegree_pos_iff.mpr ⟨a.1.1, hadj⟩
      refine ⟨a.1, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hadj, ?_⟩, rfl⟩
      ext <;> dsimp <;> omega
  rw [erasedEdgeWindowTotal, ← Fintype.sum_prod_type']
  simp_rw [hcard]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [card_erasedArcFinset]

lemma isProbDist_erasedEdgeWeights {V : Type*} [Fintype V] {J K : ℕ}
    (G : MultiDigraph V) (htot : 0 < erasedEdgeWindowTotal J K G) :
    ProbabilityTheory.IsProbDist (fun p : Fin K × Fin J ↦
      (G.erasedEdgeTypeCount (p.1.val + 1) (p.2.val + 1) : ℝ) /
        (erasedEdgeWindowTotal J K G : ℝ)) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun p ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [Fintype.sum_prod_type]
  have h1 : (∑ k : Fin K, ∑ j : Fin J,
      (G.erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
        (erasedEdgeWindowTotal J K G : ℝ)) =
      (∑ k : Fin K, ∑ j : Fin J,
        (G.erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ)) /
        (erasedEdgeWindowTotal J K G : ℝ) := by
    simp_rw [← Finset.sum_div]
  rw [h1]
  have hnum : (∑ k : Fin K, ∑ j : Fin J,
      (G.erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ)) =
      (erasedEdgeWindowTotal J K G : ℝ) := by
    simp [erasedEdgeWindowTotal, Nat.cast_sum]
  rw [hnum, div_self (Nat.cast_ne_zero.mpr htot.ne')]

/-- Normalized empirical edge-type distribution `PMF (Fin K × Fin J)` of the erased digraph
`G.erase`, defaulting to `PMF.pure (0, 0)` when `G.erase` has no edges in
`{1, ..., K} × {1, ..., J}`. -/
noncomputable def erasedEmpiricalEdgePMF {V : Type*} [Fintype V] {J K : ℕ}
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (G : MultiDigraph V) : PMF (Fin K × Fin J) :=
  if htot : 0 < erasedEdgeWindowTotal J K G then
    (isProbDist_erasedEdgeWeights G htot).toPMF
  else
    PMF.pure (⟨0, hK⟩, ⟨0, hJ⟩)

/-- Mass evaluation of `erasedEmpiricalEdgePMF` when the erased edge-type window total is positive.
-/
theorem erasedEmpiricalEdgePMF_toReal_of_pos {V : Type*} [Fintype V] {J K : ℕ}
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (G : MultiDigraph V)
    (htot : 0 < erasedEdgeWindowTotal J K G) (k : Fin K) (j : Fin J) :
    (erasedEmpiricalEdgePMF hJ hK G (k, j)).toReal =
      (G.erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
        (erasedEdgeWindowTotal J K G : ℝ) := by
  rw [erasedEmpiricalEdgePMF, dite_eq_left htot, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]

/-- Empirical assortativity coefficient $\hat{\rho}$ computed from the normalized edge-type
frequencies of `G`. -/
noncomputable def empiricalAssortativity {V : Type*} [DecidableEq V] {J K : ℕ}
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (G : MultiDigraph V) [Fintype G.Edge] : ℝ :=
  assortativityCoeff (empiricalEdgePMF hJ hK G)

/-- Erased empirical assortativity coefficient $\hat{\rho}^e$ computed from the normalized
edge-type frequencies of `G.erase`. -/
noncomputable def erasedEmpiricalAssortativity {V : Type*} [Fintype V] {J K : ℕ}
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (G : MultiDigraph V) : ℝ :=
  assortativityCoeff (erasedEmpiricalEdgePMF hJ hK G)

/-- Pearson's assortativity functional on real-valued weight tables `q : Fin K × Fin J → ℝ`. -/
noncomputable def assortativityOfWeights {J K : ℕ} (q : Fin K × Fin J → ℝ) : ℝ :=
  let qOut : Fin K → ℝ := fun k ↦ ∑ j : Fin J, q (k, j)
  let qIn : Fin J → ℝ := fun j ↦ ∑ k : Fin K, q (k, j)
  let mOut : ℝ := ∑ k : Fin K, ((k : ℕ) + 1 : ℝ) * qOut k
  let mIn : ℝ := ∑ j : Fin J, ((j : ℕ) + 1 : ℝ) * qIn j
  let vOut : ℝ := ∑ k : Fin K, ((k : ℕ) + 1 : ℝ) ^ 2 * qOut k - mOut ^ 2
  let vIn : ℝ := ∑ j : Fin J, ((j : ℕ) + 1 : ℝ) ^ 2 * qIn j - mIn ^ 2
  let cov : ℝ := ∑ k : Fin K, ∑ j : Fin J, ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) *
    (q (k, j) - qOut k * qIn j)
  cov / (Real.sqrt vOut * Real.sqrt vIn)

/-- On any `Q : PMF (Fin K × Fin J)`, `assortativityCoeff Q` agrees with `assortativityOfWeights`
evaluated on `fun p ↦ (Q p).toReal`. -/
theorem assortativityCoeff_eq_assortativityOfWeights {J K : ℕ} (Q : PMF (Fin K × Fin J)) :
    assortativityCoeff Q = assortativityOfWeights (fun p ↦ (Q p).toReal) := by
  simp only [assortativityCoeff_def, assortativityOfWeights, edgeCov_def, edgeOutVar_def,
    edgeInVar_def, edgeOutMean_def, edgeInMean_def, outMarginalQ_eq_sum, inMarginalQ_eq_sum]

private lemma continuous_assortativity_den {J K : ℕ} :
    Continuous (fun q : Fin K × Fin J → ℝ ↦
      Real.sqrt (∑ k : Fin K, ((k : ℕ) + 1 : ℝ) ^ 2 * (∑ j : Fin J, q (k, j)) -
        (∑ k : Fin K, ((k : ℕ) + 1 : ℝ) * (∑ j : Fin J, q (k, j))) ^ 2) *
      Real.sqrt (∑ j : Fin J, ((j : ℕ) + 1 : ℝ) ^ 2 * (∑ k : Fin K, q (k, j)) -
        (∑ j : Fin J, ((j : ℕ) + 1 : ℝ) * (∑ k : Fin K, q (k, j))) ^ 2)) := by
  fun_prop

private lemma continuous_assortativity_num {J K : ℕ} :
    Continuous (fun q : Fin K × Fin J → ℝ ↦
      ∑ k : Fin K, ∑ j : Fin J, ((k : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) *
        (q (k, j) - (∑ j' : Fin J, q (k, j')) * (∑ k' : Fin K, q (k', j)))) := by
  fun_prop

/-- Continuity of Pearson's assortativity coefficient `assortativityOfWeights` at the probability
mass vector of any edge-type distribution `Q` with strictly positive marginal variances
(`0 < edgeOutVar Q` and `0 < edgeInVar Q`). -/
theorem continuousAt_assortativityCoeff {J K : ℕ} {Q : PMF (Fin K × Fin J)}
    (hvOut : 0 < edgeOutVar Q) (hvIn : 0 < edgeInVar Q) :
    ContinuousAt (assortativityOfWeights (J := J) (K := K)) (fun p ↦ (Q p).toReal) := by
  have hden : Real.sqrt (edgeOutVar Q) * Real.sqrt (edgeInVar Q) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hvOut).ne' (Real.sqrt_pos.mpr hvIn).ne'
  have hden_eq :
      (Real.sqrt (∑ k : Fin K, ((k : ℕ) + 1 : ℝ) ^ 2 * (∑ j : Fin J, (Q (k, j)).toReal) -
          (∑ k : Fin K, ((k : ℕ) + 1 : ℝ) * (∑ j : Fin J, (Q (k, j)).toReal)) ^ 2) *
        Real.sqrt (∑ j : Fin J, ((j : ℕ) + 1 : ℝ) ^ 2 * (∑ k : Fin K, (Q (k, j)).toReal) -
          (∑ j : Fin J, ((j : ℕ) + 1 : ℝ) * (∑ k : Fin K, (Q (k, j)).toReal)) ^ 2)) ≠ 0 := by
    simpa only [edgeOutVar_def, edgeInVar_def, edgeOutMean_def, edgeInMean_def,
      outMarginalQ_eq_sum, inMarginalQ_eq_sum] using hden
  exact continuous_assortativity_num.continuousAt.div
    continuous_assortativity_den.continuousAt hden_eq

/-- Quantitative $L^1$ continuity of `assortativityCoeff` at any edge-type distribution `Q` with
`0 < edgeOutVar Q` and `0 < edgeInVar Q`. -/
theorem exists_l1_delta_assortativityCoeff {J K : ℕ} {Q : PMF (Fin K × Fin J)}
    (hvOut : 0 < edgeOutVar Q) (hvIn : 0 < edgeInVar Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ Q' : PMF (Fin K × Fin J),
      (∑ k : Fin K, ∑ j : Fin J, |(Q' (k, j)).toReal - (Q (k, j)).toReal| < η) →
      |assortativityCoeff Q' - assortativityCoeff Q| < ε := by
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp
    (continuousAt_assortativityCoeff hvOut hvIn) ε hε
  refine ⟨η, hη, fun Q' hL1 ↦ ?_⟩
  rw [assortativityCoeff_eq_assortativityOfWeights, assortativityCoeff_eq_assortativityOfWeights,
    ← Real.dist_eq]
  refine hcont ((dist_pi_lt_iff hη).mpr fun p ↦ ?_)
  rw [Real.dist_eq]
  have h1 : |(Q' (p.1, p.2)).toReal - (Q (p.1, p.2)).toReal| ≤
      ∑ j : Fin J, |(Q' (p.1, j)).toReal - (Q (p.1, j)).toReal| :=
    Finset.single_le_sum (f := fun j : Fin J ↦ |(Q' (p.1, j)).toReal - (Q (p.1, j)).toReal|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.2)
  have h2 : (∑ j : Fin J, |(Q' (p.1, j)).toReal - (Q (p.1, j)).toReal|) ≤
      ∑ k : Fin K, ∑ j : Fin J, |(Q' (k, j)).toReal - (Q (k, j)).toReal| :=
    Finset.single_le_sum
      (f := fun k : Fin K ↦ ∑ j : Fin J, |(Q' (k, j)).toReal - (Q (k, j)).toReal|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.1)
  exact lt_of_le_of_lt (h1.trans h2) hL1

private lemma tendsto_prob_dite_zero_of_le {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)} {δ : ℝ}
    {E₁ E₂ : ∀ N : ℕ, ValidGraphSize J K δ N → Set (algoSampleAt J K P δ N)}
    (hlim : Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real (E₂ N hN)
      else 0) atTop (nhds 0))
    (hmono : ∀ (N : ℕ) (hN : ValidGraphSize J K δ N),
      (algoMeasureAt J K P Q δ N).real (E₁ N hN) ≤
        (algoMeasureAt J K P Q δ N).real (E₂ N hN)) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real (E₁ N hN)
      else 0) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ by
      split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl])
    (Eventually.of_forall fun N ↦ ?_)
  by_cases hN : ValidGraphSize J K δ N
  · simp only [hN, ↓reduceDIte]; exact hmono N hN
  · simp only [hN, ↓reduceDIte, le_rfl]

/-- Convergence in probability of the empirical assortativity coefficient of
`constructedMultiDigraph` to $\rho_Q$ as $N \to \infty$ (Section 4, `Final.tex:1078–1081`). -/
theorem tendsto_prob_empiricalAssortativity_gt {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) (hvOut : 0 < edgeOutVar Q) (hvIn : 0 < edgeInVar Q)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | ε <
            |empiricalAssortativity hPQ.one_le_left hPQ.one_le_right
              (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω) -
              assortativityCoeff Q|}
      else 0) atTop (nhds 0) := by
  classical
  obtain ⟨η, hη, hcont⟩ := exists_l1_delta_assortativityCoeff hvOut hvIn hε
  refine tendsto_prob_dite_zero_of_le
    (tendsto_prob_empirical_dist_gt hPQ hδ (half_pos hη)) fun N hN ↦ ?_
  let G : algoSampleAt J K P δ N → MultiDigraph (Fin N) :=
    constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  have hMpos : 0 < genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) :=
    genEdgeCount_pos hPQ.meanOutDegree_pos (NDoublePrime_pos_of_valid hN)
  refine MeasureTheory.measureReal_mono fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  rw [not_lt] at hnot
  have hEc_pos : 0 < (G ω).edgeCount := by
    rw [MultiDigraph.edgeCount_def]
    change 0 < Fintype.card (Fin (algoEdgeCount P δ N ω))
    rw [Fintype.card_fin]
    exact algoEdgeCount_pos P δ N hMpos ω
  have htot : rawEdgeWindowTotal J K (G ω) = (G ω).edgeCount :=
    rawEdgeWindowTotal_eq_edgeCount (G ω)
      (constructedMultiDigraph_degree_le hPQ.one_le_left hPQ.one_le_right hN ω)
  have htot_pos : 0 < rawEdgeWindowTotal J K (G ω) := htot.symm ▸ hEc_pos
  have hedge_le := (le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans hnot
  have hL1 : ∑ k : Fin K, ∑ j : Fin J,
      |(empiricalEdgePMF hPQ.one_le_left hPQ.one_le_right (G ω) (k, j)).toReal -
        (Q (k, j)).toReal| < η := by
    have hcongr : (∑ k : Fin K, ∑ j : Fin J,
        |(empiricalEdgePMF hPQ.one_le_left hPQ.one_le_right (G ω) (k, j)).toReal -
          (Q (k, j)).toReal|) =
        ∑ k : Fin K, ∑ j : Fin J,
          |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
            ((G ω).edgeCount : ℝ) - (Q (k, j)).toReal| :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [empiricalEdgePMF_toReal_of_pos _ _ _ htot_pos, htot]
    rw [hcongr]
    linarith
  have hrho := hcont (empiricalEdgePMF hPQ.one_le_left hPQ.one_le_right (G ω)) hL1
  change |empiricalAssortativity hPQ.one_le_left hPQ.one_le_right (G ω) -
    assortativityCoeff Q| < ε at hrho
  linarith

/-- Convergence in probability of the empirical assortativity coefficient of the erased
configuration digraph to $\rho_Q$ as $N \to \infty$ (Section 4, `Final.tex:1078–1081`). -/
theorem tendsto_prob_erasedEmpiricalAssortativity_gt {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) (hvOut : 0 < edgeOutVar Q) (hvIn : 0 < edgeInVar Q)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | ε <
            |erasedEmpiricalAssortativity hPQ.one_le_left hPQ.one_le_right
              (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω) -
              assortativityCoeff Q|}
      else 0) atTop (nhds 0) := by
  classical
  obtain ⟨η, hη, hcont⟩ := exists_l1_delta_assortativityCoeff hvOut hvIn hε
  let C_edge : ℕ := K * J
  let η' : ℝ := η / ((C_edge : ℝ) + 1)
  have hη' : 0 < η' := by positivity
  refine tendsto_prob_dite_zero_of_le (tendsto_prob_erased_empirical_dist_eq_gt hPQ hδ hη')
    fun N hN ↦ ?_
  let G : algoSampleAt J K P δ N → MultiDigraph (Fin N) :=
    constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  refine MeasureTheory.measureReal_mono fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  rw [not_or, not_le] at hnot
  push Not at hnot
  rcases hnot with ⟨_, hedge_lt⟩
  have hEe_pos : (0 : ℝ) < ((G ω).erasedEdgeCount : ℝ) := by
    have hk0 : Fin K := ⟨0, hPQ.one_le_right⟩
    have hj0 : Fin J := ⟨0, hPQ.one_le_left⟩
    have h0 := hedge_lt hk0 hj0
    have habs0 : 0 ≤ |((G ω).erasedEdgeTypeCount (hk0.val + 1) (hj0.val + 1) : ℝ) -
        (Q (hk0, hj0)).toReal * ((G ω).erasedEdgeCount : ℝ)| := abs_nonneg _
    nlinarith
  have hEe_nat_pos : 0 < (G ω).erasedEdgeCount := Nat.cast_pos.mp hEe_pos
  have htot : erasedEdgeWindowTotal J K (G ω) = (G ω).erasedEdgeCount :=
    erasedEdgeWindowTotal_eq_erasedEdgeCount (G ω)
      (constructedMultiDigraph_degree_le hPQ.one_le_left hPQ.one_le_right hN ω)
  have htot_pos : 0 < erasedEdgeWindowTotal J K (G ω) := htot.symm ▸ hEe_nat_pos
  have hcell : ∀ (k : Fin K) (j : Fin J),
      |(erasedEmpiricalEdgePMF hPQ.one_le_left hPQ.one_le_right (G ω) (k, j)).toReal -
        (Q (k, j)).toReal| ≤ η' := fun k j ↦ by
    rw [erasedEmpiricalEdgePMF_toReal_of_pos _ _ _ htot_pos, htot, abs_le]
    have hc := abs_le.mp (hedge_lt k j).le
    refine ⟨?_, ?_⟩
    · rw [le_sub_iff_add_le, le_div_iff₀ hEe_pos]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hEe_pos]; nlinarith
  have hL1 : ∑ k : Fin K, ∑ j : Fin J,
      |(erasedEmpiricalEdgePMF hPQ.one_le_left hPQ.one_le_right (G ω) (k, j)).toReal -
        (Q (k, j)).toReal| < η := by
    calc
      ∑ k : Fin K, ∑ j : Fin J, _ ≤ ∑ _k : Fin K, ∑ _j : Fin J, η' :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hcell k j
      _ = (C_edge : ℝ) * η' := by
        simp [C_edge, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ < η := by
        dsimp [η']
        have hden : (0 : ℝ) < (C_edge : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith
  have hrho := hcont (erasedEmpiricalEdgePMF hPQ.one_le_left hPQ.one_le_right (G ω)) hL1
  change |erasedEmpiricalAssortativity hPQ.one_le_left hPQ.one_le_right (G ω) -
    assortativityCoeff Q| < ε at hrho
  linarith

end EmpiricalAssortativity
end Papers.arxiv_1510_00575
