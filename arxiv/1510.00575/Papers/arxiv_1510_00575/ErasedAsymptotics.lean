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
public import Papers.arxiv_1510_00575.Algorithm
public import Papers.arxiv_1510_00575.Acceptance
public import Papers.arxiv_1510_00575.Errata
public import Papers.arxiv_1510_00575.EmpiricalDistributions
public import Papers.arxiv_1510_00575.RandomTypes
public import Papers.arxiv_1510_00575.ErasedGraph
public import Papers.arxiv_1510_00575.ErasedPerturbation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erased Configuration Graph Asymptotics (Theorem 2.5)

This module formalizes Theorem 2.5 of *Construction of Directed
Assortative Configuration Graphs* (`arXiv:1510.00575v2` by Philippe Deprez and Mario V. Wüthrich):

1. **Erased empirical convergence (`Final.tex:513–518` & `1392–1620`)**: convergence in
   probability of the erased empirical node- and edge-type distributions in both multiplicative
   form (`tendsto_prob_erased_empirical_dist_eq_gt`) and normalized $L^1$ form
   (`tendsto_prob_erased_empirical_dist_gt`).
2. **Erased random-type convergence (`Final.tex:513–518` & `1621–1791`)**: convergence in
   distribution of $s$ uniformly sampled vertex types (`tendsto_expectation_erased_nodeTypes`)
   and $s$ uniformly sampled edge types (`tendsto_expectation_erased_edgeTypes`, returning `(1, 1)`
   when `G.erasedEdgeCount = 0`) to $s$ i.i.d. draws from $P$ and $Q$.

## Main declarations

- `MultiDigraph.erasedNodeType`, `MultiDigraph.erasedEdgeTypeDist`, `erasedEdgeSamplePMF`
- `tendsto_prob_erased_empirical_dist_eq_gt`, `tendsto_prob_erased_empirical_dist_gt`
- `tendsto_expectation_erased_nodeTypes`, `tendsto_expectation_erased_edgeTypes`

## Source correspondence

- `Final.tex`:
  - Section 2, Theorem 2.5 (lines 513–518): erased configuration graph limit
    theorems.
  - Section 5, proof of Theorem 2.5 (lines 1392–1791): asymptotic proofs for the erased
    configuration graph.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1510_00575

section TheoremSimple

private lemma tendsto_prob_dite_zero_of_eventually_le {J K : ℕ}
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
  · simp only [hN, ↓reduceDIte]
    exact hmono N hN
  · simp only [hN, ↓reduceDIte, le_rfl]

/-- **Theorem 2.5 (erased empirical type frequencies, multiplicative edge form, Eq. (5.1))**:
convergence in probability to $0$ of the node-type $L^1$ discrepancy and the edge-type discrepancy
scaled by $\mathcal{E}^e$ (remaining well-defined even when $\mathcal{E}^e = 0$). -/
theorem tendsto_prob_erased_empirical_dist_eq_gt {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | ε ≤
            (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
              |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).erasedNodeTypeCount j.val k.val : ℝ) / (N : ℝ) -
                (P (j, k)).toReal|) ∨
            ∃ k : Fin K, ∃ j : Fin J,
              ε * ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).erasedEdgeCount : ℝ) ≤
                |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                    P δ N hN ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
                  (Q (k, j)).toReal *
                    ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                      P δ N hN ω).erasedEdgeCount : ℝ)|}
      else 0) atTop (nhds 0) := by
  classical
  let C_e : ℕ := 1 + 2 * K + 2 * J
  have hCe_pos : (0 : ℝ) < (C_e : ℝ) := by dsimp [C_e]; positivity
  let η₁ : ℝ := ε / 8
  let η₂ : ℝ := min (1 / 2) (ε / (4 * (C_e : ℝ) + 4))
  have hη₁ : 0 < η₁ := by positivity
  have hη₂ : 0 < η₂ := lt_min (by norm_num) (by positivity)
  have hlim : Tendsto (fun N : ℕ ↦
      (if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | η₁ <
            (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
              |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) -
                (P (j, k)).toReal|) +
            (∑ k : Fin K, ∑ j : Fin J,
              |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
                ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).edgeCount : ℝ) - (Q (k, j)).toReal|)}
      else 0) +
      (if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | η₁ ≤
            (((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).selfLoopCount : ℝ) +
              ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).multipleEdgeCount : ℝ)) / (N : ℝ)}
      else 0) +
      (if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | η₂ ≤
            (((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).selfLoopCount : ℝ) +
              ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).multipleEdgeCount : ℝ)) /
              ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).edgeCount : ℝ)}
      else 0)) atTop (nhds 0) := by
    simpa using ((tendsto_prob_empirical_dist_gt hPQ hδ hη₁).add
      (tendsto_prob_selfLoop_add_multipleEdge_div_natCast_gt hPQ hδ hη₁)).add
      (tendsto_prob_selfLoop_add_multipleEdge_div_edgeCount_gt hPQ hδ hη₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ by
      split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl]) ?_
  filter_upwards [eventually_validGraphSize J K hδ.2, Filter.eventually_ge_atTop 1] with N hN hN1
  simp only [hN, ↓reduceDIte]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set μ := algoMeasureAt J K P Q δ N
  set G := constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  let E_target : Set (algoSampleAt J K P δ N) :=
    {ω | ε ≤
      (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
        |((G ω).erasedNodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal|) ∨
      ∃ k : Fin K, ∃ j : Fin J,
        ε * ((G ω).erasedEdgeCount : ℝ) ≤
          |((G ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
            (Q (k, j)).toReal * ((G ω).erasedEdgeCount : ℝ)|}
  let E_1 : Set (algoSampleAt J K P δ N) :=
    {ω | η₁ <
      (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
        |((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal|) +
      (∑ k : Fin K, ∑ j : Fin J,
        |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
          ((G ω).edgeCount : ℝ) - (Q (k, j)).toReal|)}
  let E_2 : Set (algoSampleAt J K P δ N) :=
    {ω | η₁ ≤ (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) / (N : ℝ)}
  let E_3 : Set (algoSampleAt J K P δ N) :=
    {ω | η₂ ≤ (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) /
      ((G ω).edgeCount : ℝ)}
  have hsub : E_target ⊆ E_1 ∪ (E_2 ∪ E_3) := by
    intro ω hω
    by_contra hnot
    simp only [E_target, E_1, E_2, E_3, Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt,
      not_le] at hω hnot
    rcases hnot with ⟨h1, h2, h3⟩
    have hraw_node_nn : 0 ≤ ∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
        |((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hraw_edge_nn : 0 ≤ ∑ k : Fin K, ∑ j : Fin J,
        |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
          ((G ω).edgeCount : ℝ) - (Q (k, j)).toReal| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hD_N : (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) / (N : ℝ) < η₁ := h2
    have hnode_pert :
        (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
          |((G ω).erasedNodeTypeCount j.val k.val : ℝ) / (N : ℝ) -
            ((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ)|) ≤ 4 * η₁ := by
      have hterm : ∀ (j : Fin (J + 1)) (k : Fin (K + 1)),
          |((G ω).erasedNodeTypeCount j.val k.val : ℝ) / (N : ℝ) -
            ((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ)| =
          |((G ω).erasedNodeTypeCount j.val k.val : ℝ) -
            ((G ω).nodeTypeCount j.val k.val : ℝ)| / (N : ℝ) := fun j k ↦ by
        rw [← sub_div, abs_div, abs_of_pos hNpos]
      simp_rw [hterm, ← Finset.sum_div]
      rw [div_le_iff₀ hNpos]
      have hb := sum_abs_erasedNodeTypeCount_sub_le (J := J) (K := K) (G ω)
      have h24 : 2 * ((G ω).selfLoopCount + 2 * (G ω).multipleEdgeCount : ℕ) ≤
          4 * ((G ω).selfLoopCount + (G ω).multipleEdgeCount) := by omega
      have h24R : (2 * ((G ω).selfLoopCount + 2 * (G ω).multipleEdgeCount : ℕ) : ℝ) ≤
          4 * (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) := by
        exact_mod_cast h24
      have hDN_mul := (div_lt_iff₀ hNpos).mp hD_N
      linarith
    have hnode_sum_lt :
        (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
          |((G ω).erasedNodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal|) < ε := by
      have htri :
          (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
            |((G ω).erasedNodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal|) ≤
          (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
            |((G ω).erasedNodeTypeCount j.val k.val : ℝ) / (N : ℝ) -
              ((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ)|) +
          (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
            |((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simpa using abs_sub_le
          (((G ω).erasedNodeTypeCount j.val k.val : ℝ) / (N : ℝ))
          (((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ))
          ((P (j, k)).toReal)
      dsimp [η₁] at h1 hnode_pert
      linarith
    rcases hω with hnode_ge | ⟨k, j, hedge_ge⟩
    · linarith
    · have hMpos : 0 < genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) :=
        genEdgeCount_pos hPQ.meanOutDegree_pos (NDoublePrime_pos_of_valid hN)
      have hEc_pos_nat : 0 < (G ω).edgeCount := by
        rw [MultiDigraph.edgeCount_def]
        change 0 < Fintype.card (Fin (algoEdgeCount P δ N ω))
        rw [Fintype.card_fin]
        exact algoEdgeCount_pos P δ N hMpos ω
      set E_tot : ℝ := ((G ω).edgeCount : ℝ)
      have hEtot_pos : 0 < E_tot := Nat.cast_pos.mpr hEc_pos_nat
      set D : ℝ := ((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)
      have hD_nn : 0 ≤ D := by positivity
      have hD_lt : D < η₂ * E_tot := (div_lt_iff₀ hEtot_pos).mp h3
      have hEe_eq : ((G ω).erasedEdgeCount : ℝ) = E_tot - D := by
        have hnat := (G ω).edgeCount_eq_erasedEdgeCount_add
        have hnatR : E_tot = ((G ω).erasedEdgeCount : ℝ) + D := by
          dsimp [E_tot, D]; push_cast [hnat]; ring
        linarith
      have hη₂_half : η₂ ≤ 1 / 2 := min_le_left _ _
      have hEe_half : E_tot / 2 ≤ ((G ω).erasedEdgeCount : ℝ) := by
        have : η₂ * E_tot ≤ (1 / 2) * E_tot := mul_le_mul_of_nonneg_right hη₂_half hEtot_pos.le
        linarith
      have hcell_pert :
          |((G ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
            ((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ)| ≤ (C_e : ℝ) * D := by
        have hsingle :
            |((G ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
              ((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ)| ≤
            ∑ k' : Fin K, ∑ j' : Fin J,
              |((G ω).erasedEdgeTypeCount (k'.val + 1) (j'.val + 1) : ℝ) -
                ((G ω).edgeTypeCount (k'.val + 1) (j'.val + 1) : ℝ)| :=
          (Finset.single_le_sum
            (f := fun j' : Fin J ↦
              |((G ω).erasedEdgeTypeCount (k.val + 1) (j'.val + 1) : ℝ) -
                ((G ω).edgeTypeCount (k.val + 1) (j'.val + 1) : ℝ)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum
              (f := fun k' : Fin K ↦ ∑ j' : Fin J,
                |((G ω).erasedEdgeTypeCount (k'.val + 1) (j'.val + 1) : ℝ) -
                  ((G ω).edgeTypeCount (k'.val + 1) (j'.val + 1) : ℝ)|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
        have hpert := sum_abs_erasedEdgeTypeCount_sub_le (G ω)
          (constructedMultiDigraph_degree_le hPQ.one_le_left hPQ.one_le_right hN ω)
        have hpert' :
            ∑ k' : Fin K, ∑ j' : Fin J,
              |((G ω).erasedEdgeTypeCount (k'.val + 1) (j'.val + 1) : ℝ) -
                ((G ω).edgeTypeCount (k'.val + 1) (j'.val + 1) : ℝ)| ≤ (C_e : ℝ) * D := by
          simpa [C_e, D, Nat.cast_add] using hpert
        exact hsingle.trans hpert'
      have hcell_raw :
          |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) / E_tot - (Q (k, j)).toReal| ≤
            η₁ := by
        have hsingle :
            |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) / E_tot - (Q (k, j)).toReal| ≤
            ∑ k' : Fin K, ∑ j' : Fin J,
              |((G ω).edgeTypeCount (k'.val + 1) (j'.val + 1) : ℝ) / E_tot - (Q (k', j')).toReal| :=
          (Finset.single_le_sum
            (f := fun j' : Fin J ↦
              |((G ω).edgeTypeCount (k.val + 1) (j'.val + 1) : ℝ) / E_tot - (Q (k, j')).toReal|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum
              (f := fun k' : Fin K ↦ ∑ j' : Fin J,
                |((G ω).edgeTypeCount (k'.val + 1) (j'.val + 1) : ℝ) / E_tot - (Q (k', j')).toReal|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
        linarith
      have hq_le1 : (Q (k, j)).toReal ≤ 1 := by
        rw [← Q.sum_toReal_eq_one]
        exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (k, j))
      have hdecomp :
          ((G ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
            (Q (k, j)).toReal * ((G ω).erasedEdgeCount : ℝ) =
          (((G ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
            ((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ)) +
          (((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) / E_tot - (Q (k, j)).toReal) * E_tot +
          (Q (k, j)).toReal * D := by
        rw [hEe_eq]; field_simp [hEtot_pos.ne']; ring
      have habs_le :
          |((G ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
            (Q (k, j)).toReal * ((G ω).erasedEdgeCount : ℝ)| ≤
          (C_e : ℝ) * D + η₁ * E_tot + D := by
        rw [hdecomp]
        have htri1 := abs_add_le
          ((((G ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
            ((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ)) +
            (((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) / E_tot - (Q (k, j)).toReal) * E_tot)
          ((Q (k, j)).toReal * D)
        have htri2 := abs_add_le
          (((G ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
            ((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ))
          ((((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) / E_tot - (Q (k, j)).toReal) * E_tot)
        have hmid :
            |(((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) / E_tot - (Q (k, j)).toReal) *
              E_tot| ≤ η₁ * E_tot := by
          rw [abs_mul, abs_of_pos hEtot_pos]
          exact mul_le_mul_of_nonneg_right hcell_raw hEtot_pos.le
        have hlast : |(Q (k, j)).toReal * D| ≤ D := by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg hD_nn]
          exact mul_le_of_le_one_left hD_nn hq_le1
        linarith
      have hCe_mul : ((C_e : ℝ) + 1) * η₂ ≤ ε / 4 := by
        have hη₂_le : η₂ ≤ ε / (4 * (C_e : ℝ) + 4) := min_le_right _ _
        refine (mul_le_mul_of_nonneg_left hη₂_le (by positivity)).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hD_term : ((C_e : ℝ) + 1) * D ≤ (ε / 4) * E_tot := by
        have h1 : ((C_e : ℝ) + 1) * D ≤ ((C_e : ℝ) + 1) * (η₂ * E_tot) :=
          mul_le_mul_of_nonneg_left hD_lt.le (by positivity)
        have h2 : ((C_e : ℝ) + 1) * (η₂ * E_tot) = (((C_e : ℝ) + 1) * η₂) * E_tot := by ring
        have h3 : (((C_e : ℝ) + 1) * η₂) * E_tot ≤ (ε / 4) * E_tot :=
          mul_le_mul_of_nonneg_right hCe_mul hEtot_pos.le
        linarith
      have htot_lt : (C_e : ℝ) * D + η₁ * E_tot + D < ε * ((G ω).erasedEdgeCount : ℝ) := by
        have h1 : (C_e : ℝ) * D + η₁ * E_tot + D = ((C_e : ℝ) + 1) * D + (ε / 8) * E_tot := by
          dsimp [η₁]; ring
        have h2 : (3 * ε / 8) * E_tot < ε * (E_tot / 2) := by nlinarith
        have h3 : ε * (E_tot / 2) ≤ ε * ((G ω).erasedEdgeCount : ℝ) :=
          mul_le_mul_of_nonneg_left hEe_half hε.le
        linarith
      linarith
  calc
    μ.real E_target ≤ μ.real (E_1 ∪ (E_2 ∪ E_3)) := MeasureTheory.measureReal_mono hsub
    _ ≤ μ.real E_1 + μ.real (E_2 ∪ E_3) := MeasureTheory.measureReal_union_le _ _
    _ ≤ μ.real E_1 + (μ.real E_2 + μ.real E_3) :=
          add_le_add le_rfl (MeasureTheory.measureReal_union_le _ _)
    _ = μ.real E_1 + μ.real E_2 + μ.real E_3 := by ring

/-- **Theorem 2.5 (erased empirical type frequencies, normalized $L^1$ form)**:
convergence in probability to $0$ of the total $L^1$ discrepancy between the normalized empirical
node- and edge-type frequencies of `G.erase` and `(P, Q)` as $N \to \infty$. -/
theorem tendsto_prob_erased_empirical_dist_gt {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | ε <
            (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
              |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).erasedNodeTypeCount j.val k.val : ℝ) / (N : ℝ) -
                (P (j, k)).toReal|) +
            (∑ k : Fin K, ∑ j : Fin J,
              |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
                ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).erasedEdgeCount : ℝ) - (Q (k, j)).toReal|)}
      else 0) atTop (nhds 0) := by
  classical
  let C_edge : ℕ := K * J
  let ε' : ℝ := ε / (2 * (C_edge : ℝ) + 2)
  have hε' : 0 < ε' := by positivity
  refine tendsto_prob_dite_zero_of_eventually_le
    (tendsto_prob_erased_empirical_dist_eq_gt hPQ hδ hε') fun N hN ↦ ?_
  set G := constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  refine MeasureTheory.measureReal_mono fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  rw [not_or, not_le] at hnot
  push Not at hnot
  rcases hnot with ⟨hnode_lt, hedge_lt⟩
  have hEe_pos : (0 : ℝ) < ((G ω).erasedEdgeCount : ℝ) := by
    have hk0 : Fin K := ⟨0, hPQ.one_le_right⟩
    have hj0 : Fin J := ⟨0, hPQ.one_le_left⟩
    have h0 := hedge_lt hk0 hj0
    have habs0 : 0 ≤ |((G ω).erasedEdgeTypeCount (hk0.val + 1) (hj0.val + 1) : ℝ) -
        (Q (hk0, hj0)).toReal * ((G ω).erasedEdgeCount : ℝ)| := abs_nonneg _
    nlinarith
  have hedge_cell : ∀ (k : Fin K) (j : Fin J),
      |((G ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
        ((G ω).erasedEdgeCount : ℝ) - (Q (k, j)).toReal| ≤ ε' := fun k j ↦ by
    rw [abs_le]
    have hcell := abs_le.mp (hedge_lt k j).le
    refine ⟨?_, ?_⟩
    · rw [le_sub_iff_add_le, le_div_iff₀ hEe_pos]
      nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hEe_pos]
      nlinarith
  have hedge_sum :
      (∑ k : Fin K, ∑ j : Fin J,
        |((G ω).erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
          ((G ω).erasedEdgeCount : ℝ) - (Q (k, j)).toReal|) ≤ (C_edge : ℝ) * ε' := by
    calc
      ∑ k : Fin K, ∑ j : Fin J, _ ≤ ∑ _k : Fin K, ∑ _j : Fin J, ε' :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hedge_cell k j
      _ = (C_edge : ℝ) * ε' := by
        simp [C_edge, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hbound : ε' + (C_edge : ℝ) * ε' < ε := by
    dsimp [ε']
    have hden : (0 : ℝ) < 2 * (C_edge : ℝ) + 2 := by positivity
    field_simp [hden.ne']
    nlinarith
  linarith

/-- The bi-degree node type `(G.erase.inDegree v, G.erase.outDegree v)` of a vertex `v` in the
erased digraph `G.erase`. -/
noncomputable def MultiDigraph.erasedNodeType {V : Type*} [Fintype V]
    (G : MultiDigraph V) (v : V) : ℕ × ℕ :=
  (G.erase.inDegree v, G.erase.outDegree v)

/-- **Theorem 2.5 (randomly sampled vertex types of the erased graph)**:
convergence in distribution of $s$ uniformly sampled vertex types of the erased configuration
digraph to $s$ i.i.d. $P$-distributed random variables as $N \to \infty$. -/
theorem tendsto_expectation_erased_nodeTypes {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (s : ℕ) (u : (Fin s → ℕ × ℕ) → ℝ) (H : ℝ) (hu : ∀ x, |u x| ≤ H) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        have : NeZero N := ⟨by
          have := two_le_of_validGraphSize hPQ.one_le_left hPQ.one_le_right hN; omega⟩
        ∫ p : algoSampleAt J K P δ N × (Fin s → Fin N),
          u (fun l : Fin s ↦
            (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN p.1).erasedNodeType
              (p.2 l))
          ∂(nodeSamplePMF J K P Q δ N s).toMeasure
      else 0)
      atTop
      (nhds (∫ x : Fin s → Fin (J + 1) × Fin (K + 1),
        u (fun l : Fin s ↦ ((x l).1.val, (x l).2.val))
        ∂(ProbabilityTheory.prodPMF fun _ : Fin s ↦ P).toMeasure)) := by
  classical
  have hH : 0 ≤ H := (abs_nonneg (u 0)).trans (hu 0)
  set E_lim := ∫ x : Fin s → Fin (J + 1) × Fin (K + 1),
    u (fun l : Fin s ↦ ((x l).1.val, (x l).2.val))
    ∂(ProbabilityTheory.prodPMF fun _ : Fin s ↦ P).toMeasure
  have hraw := tendsto_expectation_nodeTypes hPQ hδ s u H hu
  rw [tendsto_iff_norm_sub_tendsto_zero] at hraw ⊢
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let η : ℝ := ε / (16 * (H + 1) * ((s : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hpert_lim := tendsto_prob_selfLoop_add_multipleEdge_div_natCast_gt hPQ hδ hη
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hraw (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hpert_lim (ε / (8 * (H + 1))) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (eventually_validGraphSize J K hδ.2)
  refine ⟨max N₁ (max N₂ (max N₃ 1)), fun N hN_ge ↦ ?_⟩
  have hN : ValidGraphSize J K δ N := hN₃ N
    (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_ge)))
  have hN1 : 1 ≤ N :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_ge))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have : NeZero N := ⟨by omega⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN_ge)
  have h2 := hN₂ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_ge))
  rw [dite_eq_left hN, Real.dist_eq, sub_zero,
    abs_of_nonneg MeasureTheory.measureReal_nonneg] at h2
  rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs] at h1 ⊢
  rw [dite_eq_left hN] at h1 ⊢
  set μ_alg := algoPMF P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N))
  set μ_v := ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin N))
  set G := constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  have h_int_eq : ∀ f : algoSampleAt J K P δ N × (Fin s → Fin N) → ℝ,
      (∫ p, f p ∂(nodeSamplePMF J K P Q δ N s).toMeasure) =
      ∑ ω : algoSampleAt J K P δ N, ∑ v : Fin s → Fin N,
        (μ_alg ω).toReal * (μ_v v).toReal * f (ω, v) := fun f ↦ by
    rw [pmf_integral_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [nodeSamplePMF_apply, ENNReal.toReal_mul]
  rw [h_int_eq] at h1 ⊢
  let B_bad : Set (algoSampleAt J K P δ N) :=
    {ω | η ≤ (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) / (N : ℝ)}
  have hdiff_le :
      |(∑ ω : algoSampleAt J K P δ N, ∑ v : Fin s → Fin N,
          (μ_alg ω).toReal * (μ_v v).toReal *
            u (fun l ↦ (G ω).erasedNodeType (v l))) -
        (∑ ω : algoSampleAt J K P δ N, ∑ v : Fin s → Fin N,
          (μ_alg ω).toReal * (μ_v v).toReal *
            u (fun l ↦ (G ω).nodeType (v l)))| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_ω : ∀ ω : algoSampleAt J K P δ N,
        |(∑ v : Fin s → Fin N, (μ_alg ω).toReal * (μ_v v).toReal *
            u (fun l ↦ (G ω).erasedNodeType (v l))) -
          (∑ v : Fin s → Fin N, (μ_alg ω).toReal * (μ_v v).toReal *
            u (fun l ↦ (G ω).nodeType (v l)))| ≤
        if ω ∈ B_bad then (μ_alg ω).toReal * (2 * H)
        else (μ_alg ω).toReal * (4 * H * (s : ℝ) * η) := fun ω ↦ by
      rw [← Finset.sum_sub_distrib]
      have hpull : (∑ v : Fin s → Fin N,
          ((μ_alg ω).toReal * (μ_v v).toReal * u (fun l ↦ (G ω).erasedNodeType (v l)) -
           (μ_alg ω).toReal * (μ_v v).toReal * u (fun l ↦ (G ω).nodeType (v l)))) =
          (μ_alg ω).toReal * ∑ v : Fin s → Fin N, (μ_v v).toReal *
            (u (fun l ↦ (G ω).erasedNodeType (v l)) - u (fun l ↦ (G ω).nodeType (v l))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hpull, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hbad : ω ∈ B_bad
      · simp only [hbad, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ v : Fin s → Fin N, |(μ_v v).toReal *
              (u (fun l ↦ (G ω).erasedNodeType (v l)) - u (fun l ↦ (G ω).nodeType (v l)))|
              ≤ ∑ v : Fin s → Fin N, (μ_v v).toReal * (2 * H) := by
                refine Finset.sum_le_sum fun v _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                have h2H : |u (fun l ↦ (G ω).erasedNodeType (v l)) -
                    u (fun l ↦ (G ω).nodeType (v l))| ≤ 2 * H := by
                  have htri := abs_sub (u (fun l ↦ (G ω).erasedNodeType (v l)))
                    (u (fun l ↦ (G ω).nodeType (v l)))
                  linarith [hu (fun l ↦ (G ω).erasedNodeType (v l)),
                    hu (fun l ↦ (G ω).nodeType (v l))]
                exact mul_le_mul_of_nonneg_left h2H ENNReal.toReal_nonneg
          _ = 2 * H := by rw [← Finset.sum_mul, μ_v.sum_toReal_eq_one, one_mul]
      · simp only [hbad, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        let V_mod : Finset (Fin N) := Finset.univ.filter fun w : Fin N ↦
          (G ω).erasedNodeType w ≠ (G ω).nodeType w
        have hVmod_le : (V_mod.card : ℝ) / (N : ℝ) ≤ 2 * η := by
          have hcard : (V_mod.card : ℝ) ≤
              2 * (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) := by
            have hnat := card_modified_nodeType_le (G ω)
            have hnat' : (V_mod.card : ℝ) ≤
                ((G ω).selfLoopCount + 2 * (G ω).multipleEdgeCount : ℕ) :=
              Nat.cast_le.mpr hnat
            push_cast at hnat'
            linarith [Nat.cast_nonneg (α := ℝ) (G ω).multipleEdgeCount]
          have hnot_bad : (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) /
              (N : ℝ) < η := lt_of_not_ge hbad
          rw [div_le_iff₀ hNpos]
          have hmul := (div_lt_iff₀ hNpos).mp hnot_bad
          linarith
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ v : Fin s → Fin N, |(μ_v v).toReal *
              (u (fun l ↦ (G ω).erasedNodeType (v l)) - u (fun l ↦ (G ω).nodeType (v l)))|
              ≤ ∑ v : Fin s → Fin N, (μ_v v).toReal *
                  (2 * H * ∑ l : Fin s, if v l ∈ V_mod then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun v _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                by_cases hall : ∀ l : Fin s, (G ω).erasedNodeType (v l) = (G ω).nodeType (v l)
                · have heq : (fun l ↦ (G ω).erasedNodeType (v l)) =
                      (fun l ↦ (G ω).nodeType (v l)) := funext hall
                  rw [heq, sub_self, abs_zero]
                  exact mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
                · push Not at hall
                  rcases hall with ⟨l₀, hl₀⟩
                  have hmem : v l₀ ∈ V_mod :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩
                  have hge1 : (1 : ℝ) ≤ ∑ l : Fin s, if v l ∈ V_mod then (1 : ℝ) else 0 :=
                    (by simp [hmem] : (1 : ℝ) = if v l₀ ∈ V_mod then 1 else 0).trans_le
                      (Finset.single_le_sum
                        (f := fun l : Fin s ↦ if v l ∈ V_mod then (1 : ℝ) else 0)
                        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ l₀))
                  have h2H : |u (fun l ↦ (G ω).erasedNodeType (v l)) -
                      u (fun l ↦ (G ω).nodeType (v l))| ≤ 2 * H := by
                    have htri := abs_sub (u (fun l ↦ (G ω).erasedNodeType (v l)))
                      (u (fun l ↦ (G ω).nodeType (v l)))
                    linarith [hu (fun l ↦ (G ω).erasedNodeType (v l)),
                      hu (fun l ↦ (G ω).nodeType (v l))]
                  nlinarith
          _ = 2 * H * ∑ v : Fin s → Fin N, (μ_v v).toReal *
                ((Finset.univ.filter fun l : Fin s ↦ v l ∈ V_mod).card : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                have hcard : ((Finset.univ.filter fun l : Fin s ↦ v l ∈ V_mod).card : ℝ) =
                    ∑ l : Fin s, if v l ∈ V_mod then (1 : ℝ) else 0 := by
                  rw [Finset.card_filter, Nat.cast_sum]
                  exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
                rw [hcard]; ring
          _ = 2 * H * ((s : ℝ) * ∑ w ∈ V_mod, (uniformPMF (Fin N) w).toReal) := by
                rw [sum_prodPMF_card_filter_mem (uniformPMF (Fin N)) V_mod s]
          _ = 2 * H * ((s : ℝ) * ((V_mod.card : ℝ) / (N : ℝ))) := by
                simp only [uniformPMF_apply, Fintype.card_fin, ENNReal.toReal_inv,
                  ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          _ ≤ 4 * H * (s : ℝ) * η := by
                have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
                calc
                  2 * H * ((s : ℝ) * ((V_mod.card : ℝ) / (N : ℝ)))
                      ≤ 2 * H * ((s : ℝ) * (2 * η)) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hVmod_le hs) (by positivity)
                  _ = 4 * H * (s : ℝ) * η := by ring
    refine (Finset.sum_le_sum fun ω _ ↦ hper_ω ω).trans ?_
    rw [Finset.sum_ite]
    have hbad_sum : (∑ ω ∈ Finset.univ.filter (· ∈ B_bad), (μ_alg ω).toReal * (2 * H)) =
        (2 * H) * (algoMeasureAt J K P Q δ N).real B_bad := by
      rw [← Finset.sum_mul, mul_comm, algoMeasureAt_def, algoMeasure_def, pmf_measureReal_eq_sum]
    have hgood_sum : (∑ ω ∈ Finset.univ.filter (· ∉ B_bad),
        (μ_alg ω).toReal * (4 * H * (s : ℝ) * η)) ≤ 4 * H * (s : ℝ) * η := by
      rw [← Finset.sum_mul]
      have hle1 : (∑ ω ∈ Finset.univ.filter (· ∉ B_bad), (μ_alg ω).toReal) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq μ_alg.sum_toReal_eq_one
      exact mul_le_of_le_one_left (by positivity) hle1
    have hterm_bad : (2 * H) * (algoMeasureAt J K P Q δ N).real B_bad ≤ ε / 4 := by
      have h3 : (2 * H) * (algoMeasureAt J K P Q δ N).real B_bad ≤
          (2 * (H + 1)) * (ε / (8 * (H + 1))) := by
        nlinarith [MeasureTheory.measureReal_nonneg (μ := algoMeasureAt J K P Q δ N) (s := B_bad)]
      have h4 : (2 * (H + 1)) * (ε / (8 * (H + 1))) = ε / 4 := by field_simp; ring
      linarith
    have hterm_good : 4 * H * (s : ℝ) * η ≤ ε / 4 := by
      have hden : (0 : ℝ) < 16 * (H + 1) * ((s : ℝ) + 1) := by positivity
      have h1 : 4 * H * (s : ℝ) * η =
          (4 * H * (s : ℝ) * ε) / (16 * (H + 1) * ((s : ℝ) + 1)) := by
        dsimp [η]; ring
      have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      rw [h1, div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    linarith
  have htri_all := abs_sub_le
    (∑ ω : algoSampleAt J K P δ N, ∑ v : Fin s → Fin N,
      (μ_alg ω).toReal * (μ_v v).toReal * u (fun l ↦ (G ω).erasedNodeType (v l)))
    (∑ ω : algoSampleAt J K P δ N, ∑ v : Fin s → Fin N,
      (μ_alg ω).toReal * (μ_v v).toReal * u (fun l ↦ (G ω).nodeType (v l)))
    E_lim
  linarith

/-- Single-edge type distribution of `G.erase` valued in `Fin (K + 1) × Fin (J + 1)` (clamping
degrees at `(K, J)`, and returning `(min 1 K, min 1 J)` when `G.erasedEdgeCount = 0`). -/
noncomputable def MultiDigraph.erasedEdgeTypeDistFin {V : Type*} [Fintype V]
    (G : MultiDigraph V) (K J : ℕ) : PMF (Fin (K + 1) × Fin (J + 1)) :=
  if h : G.erasedArcFinset.Nonempty then
    have : Nonempty G.erasedArcFinset := h.to_subtype
    (uniformPMF G.erasedArcFinset).map fun a ↦
      (⟨min (G.erase.outDegree a.1.1) K, Nat.lt_succ_of_le (min_le_right _ _)⟩,
       ⟨min (G.erase.inDegree a.1.2) J, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  else
    PMF.pure
      (⟨min 1 K, Nat.lt_succ_of_le (min_le_right _ _)⟩,
       ⟨min 1 J, Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- Single-edge type distribution of `G.erase`: uniform over `G.erasedArcFinset` when nonempty,
and `PMF.pure (1, 1)` when `G.erasedEdgeCount = 0` (`Final.tex:1776–1785`). -/
noncomputable def MultiDigraph.erasedEdgeTypeDist {V : Type*} [Fintype V]
    (G : MultiDigraph V) : PMF (ℕ × ℕ) :=
  if h : G.erasedArcFinset.Nonempty then
    have : Nonempty G.erasedArcFinset := h.to_subtype
    (uniformPMF G.erasedArcFinset).map
      fun a ↦ (G.erase.outDegree a.1.1, G.erase.inDegree a.1.2)
  else
    PMF.pure (1, 1)

/-- Joint `PMF` sampling `s` independent edge types from the erased configuration digraph
`constructedMultiDigraph` (defaulting to `(1, 1)` when all edges are self-loops). -/
noncomputable def erasedEdgeSamplePMF {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) (δ : ℝ) (N : ℕ) (hN : ValidGraphSize J K δ N)
    (s : ℕ) : PMF (Fin s → ℕ × ℕ) :=
  (algoPMF P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N))).bind
    fun ω ↦ (ProbabilityTheory.prodPMF fun _ : Fin s ↦
      (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).erasedEdgeTypeDistFin
        K J).map (fun y l ↦ ((y l).1.val, (y l).2.val))

private lemma abs_sum_prodPMF_sub_le {α : Type*} [Fintype α] (μ₁ μ₂ : PMF α)
    {H δ₁ : ℝ}
    (h1 : ∀ g : α → ℝ, (∀ a, |g a| ≤ H) →
      |∑ a : α, (μ₁ a).toReal * g a - ∑ a : α, (μ₂ a).toReal * g a| ≤ δ₁)
    (s : ℕ) (u : (Fin s → α) → ℝ) (hu : ∀ y, |u y| ≤ H) :
    |∑ y : Fin s → α, (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ μ₁) y).toReal * u y -
      ∑ y : Fin s → α, (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ μ₂) y).toReal * u y| ≤
      (s : ℝ) * δ₁ := by
  induction s with
  | zero =>
    have huniq : ∀ y : Fin 0 → α, y = Fin.elim0 := fun y ↦ funext fun i ↦ Fin.elim0 i
    simp_rw [huniq]
    simp [Finset.univ_unique]
  | succ s ih =>
    let Θ : Fin (s + 1) → Type _ := fun _ ↦ α
    rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := Θ) 0,
      ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := Θ) 0]
    let eOther : Fin s ≃ {l : Fin (s + 1) // l ≠ 0} :=
      { toFun := fun l ↦ ⟨l.succ, Fin.succ_ne_zero l⟩
        invFun := fun l ↦ l.1.pred l.2
        left_inv := fun l ↦ by simp
        right_inv := fun l ↦ by ext; simp }
    let inner : (PMF α) → α → ℝ := fun μ a ↦
      ∑ y : Fin s → α, (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ μ) y).toReal *
        u (ProbabilityTheory.extendProfile 0 a (fun l ↦ y (eOther.symm l)))
    have hrew : ∀ (μ : PMF α) (a : α),
        (∑ xo : ProbabilityTheory.OtherTypes Θ 0,
          (ProbabilityTheory.prodPMF (fun _ : Fin (s + 1) ↦ μ)
            (ProbabilityTheory.extendProfile 0 a xo)).toReal *
            u (ProbabilityTheory.extendProfile 0 a xo)) =
          (μ a).toReal * inner μ a := fun μ a ↦ by
      simp_rw [toReal_prodPMF_extendProfile, mul_assoc, ← Finset.mul_sum]
      congr 1
      refine (eOther.piCongrLeft (fun _ ↦ α)).sum_comp (fun xo ↦
        (ProbabilityTheory.prodPMF (fun _ : {l : Fin (s + 1) // l ≠ 0} ↦ μ) xo).toReal *
          u (ProbabilityTheory.extendProfile 0 a xo)) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      refine congrArg₂ (· * ·) ?_ ?_
      · simp only [ProbabilityTheory.toReal_prodPMF_apply]
        refine (Finset.prod_congr rfl fun l _ ↦ ?_).trans
          (eOther.symm.prod_comp fun i ↦ (μ (y i)).toReal)
        simp [Equiv.piCongrLeft]
      · congr 2; ext l; simp [Equiv.piCongrLeft]
    simp_rw [hrew]
    have hinner_bound : ∀ (μ : PMF α) (a : α), |inner μ a| ≤ H := fun μ a ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ y : Fin s → α, |(ProbabilityTheory.prodPMF (fun _ : Fin s ↦ μ) y).toReal *
            u (ProbabilityTheory.extendProfile 0 a (fun l ↦ y (eOther.symm l)))|
            ≤ ∑ y : Fin s → α, (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ μ) y).toReal * H := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hu _) ENNReal.toReal_nonneg
        _ = H := by
              rw [← Finset.sum_mul,
                (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ μ)).sum_toReal_eq_one, one_mul]
    have hinner_diff : ∀ a : α, |inner μ₁ a - inner μ₂ a| ≤ (s : ℝ) * δ₁ := fun a ↦
      ih (fun y ↦ u (ProbabilityTheory.extendProfile 0 a (fun l ↦ y (eOther.symm l))))
        (fun y ↦ hu _)
    have hsplit : (∑ a : α, (μ₁ a).toReal * inner μ₁ a) - (∑ a : α, (μ₂ a).toReal * inner μ₂ a) =
        (∑ a : α, (μ₁ a).toReal * (inner μ₁ a - inner μ₂ a)) +
        ((∑ a : α, (μ₁ a).toReal * inner μ₂ a) - (∑ a : α, (μ₂ a).toReal * inner μ₂ a)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ a : α, (μ₁ a).toReal * inner μ₁ a - (μ₂ a).toReal * inner μ₂ a =
          (μ₁ a).toReal * (inner μ₁ a - inner μ₂ a) +
          ((μ₁ a).toReal * inner μ₂ a - (μ₂ a).toReal * inner μ₂ a) := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit]
    have hpart1 : |∑ a : α, (μ₁ a).toReal * (inner μ₁ a - inner μ₂ a)| ≤ (s : ℝ) * δ₁ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ a : α, |(μ₁ a).toReal * (inner μ₁ a - inner μ₂ a)|
            ≤ ∑ a : α, (μ₁ a).toReal * ((s : ℝ) * δ₁) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hinner_diff a) ENNReal.toReal_nonneg
        _ = (s : ℝ) * δ₁ := by rw [← Finset.sum_mul, μ₁.sum_toReal_eq_one, one_mul]
    have hpart2 :
        |(∑ a : α, (μ₁ a).toReal * inner μ₂ a) - (∑ a : α, (μ₂ a).toReal * inner μ₂ a)| ≤ δ₁ :=
      h1 (inner μ₂) (hinner_bound μ₂)
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

private def clampEdgeType {N : ℕ} (G : MultiDigraph (Fin N)) [Fintype G.Edge]
    (K J : ℕ) (e : G.Edge) : Fin (K + 1) × Fin (J + 1) :=
  (⟨min (G.outDegree (G.src e)) K, Nat.lt_succ_of_le (min_le_right _ _)⟩,
   ⟨min (G.inDegree (G.tgt e)) J, Nat.lt_succ_of_le (min_le_right _ _)⟩)

private lemma clampEdgeType_val {N : ℕ} (G : MultiDigraph (Fin N)) [Fintype G.Edge]
    {K J : ℕ} (hdeg : ∀ v : Fin N, G.inDegree v ≤ J ∧ G.outDegree v ≤ K) (e : G.Edge) :
    (((clampEdgeType G K J e).1.val, (clampEdgeType G K J e).2.val) : ℕ × ℕ) = G.edgeType e := by
  simp only [clampEdgeType, MultiDigraph.edgeType_def, Prod.mk.injEq]
  exact ⟨Nat.min_eq_left (hdeg (G.src e)).2, Nat.min_eq_left (hdeg (G.tgt e)).1⟩

private lemma single_erased_edge_expectation_sub_le {N J K : ℕ}
    (G : MultiDigraph (Fin N)) [Fintype G.Edge] [Nonempty G.Edge] (hEc : 0 < G.edgeCount)
    (hdeg : ∀ v : Fin N, G.inDegree v ≤ J ∧ G.outDegree v ≤ K)
    {η : ℝ} (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hD : (((G.selfLoopCount : ℝ) + (G.multipleEdgeCount : ℝ)) / (G.edgeCount : ℝ)) ≤ η)
    {H : ℝ} (hH : 0 ≤ H) (g : Fin (K + 1) × Fin (J + 1) → ℝ) (hg : ∀ x, |g x| ≤ H) :
    |(∑ x : Fin (K + 1) × Fin (J + 1), (G.erasedEdgeTypeDistFin K J x).toReal * g x) -
      (∑ e : G.Edge, (uniformPMF G.Edge e).toReal * g (clampEdgeType G K J e))| ≤
      2 * H * ((1 + K + J : ℕ) : ℝ) * (2 * η) := by
  classical
  set E_tot : ℝ := (G.edgeCount : ℝ)
  have hEtot_pos : 0 < E_tot := Nat.cast_pos.mpr hEc
  set D : ℝ := (G.selfLoopCount : ℝ) + (G.multipleEdgeCount : ℝ)
  have hD_nn : 0 ≤ D := by positivity
  have hD_le : D ≤ η * E_tot := (div_le_iff₀ hEtot_pos).mp hD
  have hEe_eq : (G.erasedEdgeCount : ℝ) = E_tot - D := by
    have hnat := G.edgeCount_eq_erasedEdgeCount_add
    have hnatR : E_tot = (G.erasedEdgeCount : ℝ) + D := by
      dsimp [E_tot, D]; push_cast [hnat]; ring
    linarith
  have hEe_half : E_tot / 2 ≤ (G.erasedEdgeCount : ℝ) := by
    have : η * E_tot ≤ (1 / 2) * E_tot := mul_le_mul_of_nonneg_right hη_half hEtot_pos.le
    linarith
  have hEe_pos : 0 < (G.erasedEdgeCount : ℝ) := by linarith
  have hEe_nat_pos : 0 < G.erasedEdgeCount := Nat.cast_pos.mp hEe_pos
  have hne_arc : G.erasedArcFinset.Nonempty :=
    Finset.card_pos.mp (by rw [card_erasedArcFinset]; exact hEe_nat_pos)
  let rep : G.erasedArcFinset → G.Edge := fun a ↦
    Classical.choose (((G.erase_adj a.1.1 a.1.2).mp ((mem_erasedArcFinset_iff G a.1).mp a.2)).2)
  have hrep_src : ∀ a : G.erasedArcFinset, G.src (rep a) = a.1.1 := fun a ↦
    (Classical.choose_spec
      (((G.erase_adj a.1.1 a.1.2).mp ((mem_erasedArcFinset_iff G a.1).mp a.2)).2)).1
  have hrep_tgt : ∀ a : G.erasedArcFinset, G.tgt (rep a) = a.1.2 := fun a ↦
    (Classical.choose_spec
      (((G.erase_adj a.1.1 a.1.2).mp ((mem_erasedArcFinset_iff G a.1).mp a.2)).2)).2
  have hrep_inj : Function.Injective rep := by
    intro a b h
    ext1
    exact Prod.ext
      ((hrep_src a).symm.trans ((congrArg G.src h).trans (hrep_src b)))
      ((hrep_tgt a).symm.trans ((congrArg G.tgt h).trans (hrep_tgt b)))
  let Kept : Finset G.Edge := Finset.univ.image rep
  let Erased : Finset G.Edge := Finset.univ \ Kept
  have hKept_card : Kept.card = G.erasedEdgeCount := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_coe,
      card_erasedArcFinset]
  have hErased_card : Erased.card = G.selfLoopCount + G.multipleEdgeCount := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Kept)
    change Erased.card + Kept.card = Finset.univ.card at hsum
    rw [hKept_card, Finset.card_univ, ← MultiDigraph.edgeCount_def,
      G.edgeCount_eq_erasedEdgeCount_add] at hsum
    omega
  let clampArc : G.erasedArcFinset → Fin (K + 1) × Fin (J + 1) := fun a ↦
    (⟨min (G.erase.outDegree a.1.1) K, Nat.lt_succ_of_le (min_le_right _ _)⟩,
     ⟨min (G.erase.inDegree a.1.2) J, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  let clampErasedEdge : G.Edge → Fin (K + 1) × Fin (J + 1) := fun e ↦
    (⟨min (G.erase.outDegree (G.src e)) K, Nat.lt_succ_of_le (min_le_right _ _)⟩,
     ⟨min (G.erase.inDegree (G.tgt e)) J, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  let M_edge : Finset G.Edge := Kept.filter fun e : G.Edge ↦
    clampErasedEdge e ≠ clampEdgeType G K J e
  have herased_sum :
      (∑ x : Fin (K + 1) × Fin (J + 1), (G.erasedEdgeTypeDistFin K J x).toReal * g x) =
      (∑ e ∈ Kept, g (clampErasedEdge e)) / (G.erasedEdgeCount : ℝ) := by
    have : Nonempty G.erasedArcFinset := hne_arc.to_subtype
    have hdist : G.erasedEdgeTypeDistFin K J = (uniformPMF G.erasedArcFinset).map clampArc :=
      dite_eq_left hne_arc
    rw [hdist]
    have hmap : ∀ x : Fin (K + 1) × Fin (J + 1),
        (((uniformPMF G.erasedArcFinset).map clampArc) x).toReal =
        ∑ a : G.erasedArcFinset,
          if x = clampArc a then (uniformPMF G.erasedArcFinset a).toReal else 0 := fun x ↦ by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [hne_arc.ne_empty]]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hmap, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ a : G.erasedArcFinset,
        (∑ x : Fin (K + 1) × Fin (J + 1),
          (if x = clampArc a then (uniformPMF G.erasedArcFinset a).toReal else 0) * g x) =
        (uniformPMF G.erasedArcFinset a).toReal * g (clampArc a) := fun a ↦ by
      rw [Finset.sum_eq_single (clampArc a)]
      · simp
      · intro x _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner]
    simp only [uniformPMF_apply, Fintype.card_coe, card_erasedArcFinset,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, Finset.mul_sum, mul_comm]
    refine Finset.sum_bij (fun (a : G.erasedArcFinset) _ ↦ rep a)
      (fun a _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun _ _ _ _ h ↦ hrep_inj h)
      (fun e he ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
        exact ⟨a, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ by dsimp [clampArc, clampErasedEdge]; rw [hrep_src, hrep_tgt, mul_comm])
  have hraw_sum :
      (∑ e : G.Edge, (uniformPMF G.Edge e).toReal * g (clampEdgeType G K J e)) =
      (∑ e : G.Edge, g (clampEdgeType G K J e)) / E_tot := by
    simp only [uniformPMF_apply, ← MultiDigraph.edgeCount_def, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv, Finset.mul_sum, mul_comm]
    rfl
  rw [herased_sum, hraw_sum]
  have hsplit_raw : (∑ e : G.Edge, g (clampEdgeType G K J e)) =
      (∑ e ∈ Kept, g (clampEdgeType G K J e)) +
        (∑ e ∈ Erased, g (clampEdgeType G K J e)) := by
    have huniv : (Finset.univ : Finset G.Edge) = Kept ∪ Erased := by ext e; simp [Erased]
    rw [← Finset.sum_union Finset.disjoint_sdiff, ← huniv]
  have hdecomp :
      (∑ e ∈ Kept, g (clampErasedEdge e)) / (G.erasedEdgeCount : ℝ) -
      (∑ e : G.Edge, g (clampEdgeType G K J e)) / E_tot =
      ((∑ e ∈ Kept, (g (clampErasedEdge e) - g (clampEdgeType G K J e))) -
        (∑ e ∈ Erased, g (clampEdgeType G K J e))) / (G.erasedEdgeCount : ℝ) +
      (∑ e : G.Edge, g (clampEdgeType G K J e)) * (D / ((G.erasedEdgeCount : ℝ) * E_tot)) := by
    rw [hsplit_raw, hEe_eq, Finset.sum_sub_distrib]
    have hsub_ne : E_tot - D ≠ 0 := by linarith
    field_simp [hEe_pos.ne', hEtot_pos.ne', hsub_ne]
    ring
  rw [hdecomp]
  have hMcard : M_edge.card ≤ (K + J) * (G.selfLoopCount + G.multipleEdgeCount) := by
    let V_out : Finset (Fin N) :=
      Finset.univ.filter fun u : Fin N ↦ G.erase.outDegree u ≠ G.outDegree u
    let V_in : Finset (Fin N) :=
      Finset.univ.filter fun v : Fin N ↦ G.erase.inDegree v ≠ G.inDegree v
    have hsub : M_edge ⊆ (Finset.univ.filter fun e : G.Edge ↦ G.src e ∈ V_out) ∪
        (Finset.univ.filter fun e : G.Edge ↦ G.tgt e ∈ V_in) := by
      intro e he
      have hne := (Finset.mem_filter.mp he).2
      have hor : G.erase.outDegree (G.src e) ≠ G.outDegree (G.src e) ∨
          G.erase.inDegree (G.tgt e) ≠ G.inDegree (G.tgt e) := by
        by_contra hall
        push Not at hall
        apply hne
        simp [clampErasedEdge, clampEdgeType, hall.1, hall.2]
      rcases hor with ho | hi
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    have hout_edges :
        (Finset.univ.filter fun e : G.Edge ↦ G.src e ∈ V_out).card ≤ V_out.card * K := by
      have hfib : (Finset.univ.filter fun e : G.Edge ↦ G.src e ∈ V_out).card =
          ∑ u ∈ V_out, G.outDegree u := by
        simp_rw [MultiDigraph.outDegree_def]
        rw [← Finset.card_biUnion]
        · refine congrArg Finset.card (Finset.ext fun e ↦ ?_); simp
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro e h₁ h₂
          exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      rw [hfib]
      calc
        ∑ u ∈ V_out, G.outDegree u ≤ ∑ _u ∈ V_out, K :=
          Finset.sum_le_sum fun u _ ↦ (hdeg u).2
        _ = V_out.card * K := by rw [Finset.sum_const, smul_eq_mul]
    have hin_edges :
        (Finset.univ.filter fun e : G.Edge ↦ G.tgt e ∈ V_in).card ≤ V_in.card * J := by
      have hfib : (Finset.univ.filter fun e : G.Edge ↦ G.tgt e ∈ V_in).card =
          ∑ v ∈ V_in, G.inDegree v := by
        simp_rw [MultiDigraph.inDegree_def]
        rw [← Finset.card_biUnion]
        · refine congrArg Finset.card (Finset.ext fun e ↦ ?_); simp
        · intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro e h₁ h₂
          exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      rw [hfib]
      calc
        ∑ v ∈ V_in, G.inDegree v ≤ ∑ _v ∈ V_in, J :=
          Finset.sum_le_sum fun v _ ↦ (hdeg v).1
        _ = V_in.card * J := by rw [Finset.sum_const, smul_eq_mul]
    have hVout : V_out.card ≤ G.selfLoopCount + G.multipleEdgeCount := by
      calc
        V_out.card = ∑ u : Fin N, if G.erase.outDegree u ≠ G.outDegree u then 1 else 0 := by
          rw [Finset.card_filter]
        _ ≤ ∑ u : Fin N, (G.selfLoopCountAt u + G.outMultipleEdgeCount u) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          split_ifs with hu
          · rw [ne_eq, G.erase_outDegree_eq_iff] at hu; omega
          · exact Nat.zero_le _
        _ = G.selfLoopCount + G.multipleEdgeCount := by
          rw [Finset.sum_add_distrib, G.sum_selfLoopCountAt_eq, G.sum_outMultipleEdgeCount_eq]
    have hVin : V_in.card ≤ G.selfLoopCount + G.multipleEdgeCount := by
      calc
        V_in.card = ∑ v : Fin N, if G.erase.inDegree v ≠ G.inDegree v then 1 else 0 := by
          rw [Finset.card_filter]
        _ ≤ ∑ v : Fin N, (G.selfLoopCountAt v + G.inMultipleEdgeCount v) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs with hv
          · rw [ne_eq, G.erase_inDegree_eq_iff] at hv; omega
          · exact Nat.zero_le _
        _ = G.selfLoopCount + G.multipleEdgeCount := by
          rw [Finset.sum_add_distrib, G.sum_selfLoopCountAt_eq, G.sum_inMultipleEdgeCount_eq]
    have hunion : M_edge.card ≤ V_out.card * K + V_in.card * J :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (add_le_add hout_edges hin_edges))
    have hmul1 : V_out.card * K ≤ (G.selfLoopCount + G.multipleEdgeCount) * K :=
      Nat.mul_le_mul_right K hVout
    have hmul2 : V_in.card * J ≤ (G.selfLoopCount + G.multipleEdgeCount) * J :=
      Nat.mul_le_mul_right J hVin
    calc
      M_edge.card ≤ (G.selfLoopCount + G.multipleEdgeCount) * K +
          (G.selfLoopCount + G.multipleEdgeCount) * J := by omega
      _ = (K + J) * (G.selfLoopCount + G.multipleEdgeCount) := by ring
  have hmod_sum :
      |∑ e ∈ Kept, (g (clampErasedEdge e) - g (clampEdgeType G K J e))| ≤
      2 * H * ((K + J : ℕ) : ℝ) * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hfilt : (∑ e ∈ Kept, |g (clampErasedEdge e) - g (clampEdgeType G K J e)|) ≤
        ∑ _e ∈ M_edge, (2 * H) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hm : clampErasedEdge e ≠ clampEdgeType G K J e
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
        have htri := abs_sub (g (clampErasedEdge e)) (g (clampEdgeType G K J e))
        linarith [hg (clampErasedEdge e), hg (clampEdgeType G K J e)]
      · push Not at hm
        simp [hm]
    have hMcardR : (M_edge.card : ℝ) ≤ ((K + J : ℕ) : ℝ) * D := by
      dsimp [D]; exact_mod_cast hMcard
    calc
      ∑ e ∈ Kept, _ ≤ ∑ _e ∈ M_edge, (2 * H) := hfilt
      _ = (M_edge.card : ℝ) * (2 * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * H * ((K + J : ℕ) : ℝ) * D := by nlinarith
  have herased_del : |∑ e ∈ Erased, g (clampEdgeType G K J e)| ≤ H * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hEcardR : (Erased.card : ℝ) = D := by dsimp [D]; exact_mod_cast hErased_card
    calc
      ∑ e ∈ Erased, |g (clampEdgeType G K J e)| ≤ ∑ _e ∈ Erased, H :=
        Finset.sum_le_sum fun e _ ↦ hg (clampEdgeType G K J e)
      _ = (Erased.card : ℝ) * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = H * D := by rw [hEcardR]; ring
  have hall_raw : |∑ e : G.Edge, g (clampEdgeType G K J e)| ≤ H * E_tot := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ e : G.Edge, |g (clampEdgeType G K J e)| ≤ ∑ _e : G.Edge, H :=
        Finset.sum_le_sum fun e _ ↦ hg (clampEdgeType G K J e)
      _ = E_tot * H := by rw [Finset.sum_const, Finset.card_univ, ← MultiDigraph.edgeCount_def,
          nsmul_eq_mul]
      _ = H * E_tot := by ring
  have hpart1 :
      |((∑ e ∈ Kept, (g (clampErasedEdge e) - g (clampEdgeType G K J e))) -
        (∑ e ∈ Erased, g (clampEdgeType G K J e))) / (G.erasedEdgeCount : ℝ)| ≤
      (2 * H * ((K + J : ℕ) : ℝ) * D + H * D) / (G.erasedEdgeCount : ℝ) := by
    rw [abs_div, abs_of_pos hEe_pos]
    refine div_le_div_of_nonneg_right ?_ hEe_pos.le
    exact (abs_sub _ _).trans (add_le_add hmod_sum herased_del)
  have hpart2 :
      |(∑ e : G.Edge, g (clampEdgeType G K J e)) * (D / ((G.erasedEdgeCount : ℝ) * E_tot))| ≤
      (H * D) / (G.erasedEdgeCount : ℝ) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ D / ((G.erasedEdgeCount : ℝ) * E_tot) by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hall_raw
      (show 0 ≤ D / ((G.erasedEdgeCount : ℝ) * E_tot) by positivity)
    have h2 : H * E_tot * (D / ((G.erasedEdgeCount : ℝ) * E_tot)) =
        (H * D) / (G.erasedEdgeCount : ℝ) := by
      field_simp [hEe_pos.ne', hEtot_pos.ne']
    linarith
  have hnum_le :
      (2 * H * ((K + J : ℕ) : ℝ) * D + H * D) + H * D ≤
      2 * H * ((1 + K + J : ℕ) : ℝ) * (η * E_tot) := by
    have hcast : ((1 + K + J : ℕ) : ℝ) = 1 + ((K + J : ℕ) : ℝ) := by push_cast; ring
    have hfac : (2 * H * ((K + J : ℕ) : ℝ) * D + H * D) + H * D =
        (2 * H * (1 + ((K + J : ℕ) : ℝ))) * D := by ring
    have hmul : (2 * H * (1 + ((K + J : ℕ) : ℝ))) * D ≤
        (2 * H * (1 + ((K + J : ℕ) : ℝ))) * (η * E_tot) :=
      mul_le_mul_of_nonneg_left hD_le (by positivity)
    rw [hcast, hfac]; linarith
  have hdiv_half :
      (2 * H * ((1 + K + J : ℕ) : ℝ) * (η * E_tot)) / (G.erasedEdgeCount : ℝ) ≤
      2 * H * ((1 + K + J : ℕ) : ℝ) * (2 * η) := by
    rw [div_le_iff₀ hEe_pos]
    have h1 : (2 * H * ((1 + K + J : ℕ) : ℝ) * (2 * η)) * (E_tot / 2) ≤
        (2 * H * ((1 + K + J : ℕ) : ℝ) * (2 * η)) * (G.erasedEdgeCount : ℝ) :=
      mul_le_mul_of_nonneg_left hEe_half (by positivity)
    have h2 : (2 * H * ((1 + K + J : ℕ) : ℝ) * (2 * η)) * (E_tot / 2) =
        2 * H * ((1 + K + J : ℕ) : ℝ) * (η * E_tot) := by ring
    linarith
  calc
    |((∑ e ∈ Kept, (g (clampErasedEdge e) - g (clampEdgeType G K J e))) -
        (∑ e ∈ Erased, g (clampEdgeType G K J e))) / (G.erasedEdgeCount : ℝ) +
      (∑ e : G.Edge, g (clampEdgeType G K J e)) * (D / ((G.erasedEdgeCount : ℝ) * E_tot))|
        ≤ (2 * H * ((K + J : ℕ) : ℝ) * D + H * D) / (G.erasedEdgeCount : ℝ) +
            (H * D) / (G.erasedEdgeCount : ℝ) :=
          (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
    _ = ((2 * H * ((K + J : ℕ) : ℝ) * D + H * D) + H * D) / (G.erasedEdgeCount : ℝ) := by
          ring
    _ ≤ (2 * H * ((1 + K + J : ℕ) : ℝ) * (η * E_tot)) / (G.erasedEdgeCount : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hEe_pos.le
    _ ≤ 2 * H * ((1 + K + J : ℕ) : ℝ) * (2 * η) := hdiv_half

/-- **Theorem 2.5 (randomly sampled edge types of the erased graph)**:
convergence in distribution of $s$ uniformly sampled edge types of the erased configuration
digraph (returning `(1, 1)` when $\mathcal{E}^e = 0$, `Final.tex:1776–1785`) to $s$ i.i.d.
$Q$-distributed random variables as $N \to \infty$. -/
theorem tendsto_expectation_erased_edgeTypes {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (s : ℕ) (u : (Fin s → ℕ × ℕ) → ℝ) (H : ℝ) (hu : ∀ x, |u x| ≤ H) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        ∫ y : Fin s → ℕ × ℕ, u y ∂(erasedEdgeSamplePMF hPQ δ N hN s).toMeasure
      else 0)
      atTop
      (nhds (∫ y : Fin s → Fin K × Fin J,
        u (fun l : Fin s ↦ ((y l).1.val + 1, (y l).2.val + 1))
        ∂(ProbabilityTheory.prodPMF fun _ : Fin s ↦ Q).toMeasure)) := by
  classical
  have hH : 0 ≤ H := (abs_nonneg (u 0)).trans (hu 0)
  set E_lim := ∫ y : Fin s → Fin K × Fin J,
    u (fun l : Fin s ↦ ((y l).1.val + 1, (y l).2.val + 1))
    ∂(ProbabilityTheory.prodPMF fun _ : Fin s ↦ Q).toMeasure
  have hraw := tendsto_expectation_edgeTypes hPQ hδ s u H hu
  rw [tendsto_iff_norm_sub_tendsto_zero] at hraw ⊢
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let C_e : ℕ := 1 + K + J
  let η : ℝ := min (1 / 2) (ε / (16 * (H + 1) * ((s : ℝ) + 1) * (C_e : ℝ)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hpert_lim := tendsto_prob_selfLoop_add_multipleEdge_div_edgeCount_gt hPQ hδ hη
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hraw (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hpert_lim (ε / (8 * (H + 1))) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (eventually_validGraphSize J K hδ.2)
  refine ⟨max N₁ (max N₂ N₃), fun N hN_ge ↦ ?_⟩
  have hN : ValidGraphSize J K δ N := hN₃ N
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_ge))
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN_ge)
  have h2 := hN₂ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_ge))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    split_ifs; exact MeasureTheory.measureReal_nonneg)] at h2
  rw [dite_eq_left hN] at h2
  rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs] at h1 ⊢
  rw [dite_eq_left hN] at h1
  rw [dite_eq_left hN]
  have hMpos : 0 < genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) :=
    genEdgeCount_pos hPQ.meanOutDegree_pos (NDoublePrime_pos_of_valid hN)
  set μ_alg := algoPMF P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N))
  set G := constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  let lift : (Fin s → Fin (K + 1) × Fin (J + 1)) → (Fin s → ℕ × ℕ) :=
    fun y l ↦ ((y l).1.val, (y l).2.val)
  let uFin : (Fin s → Fin (K + 1) × Fin (J + 1)) → ℝ := fun y ↦ u (lift y)
  have huFin : ∀ y, |uFin y| ≤ H := fun y ↦ hu (lift y)
  have hE_erased :
      (∫ y : Fin s → ℕ × ℕ, u y ∂(erasedEdgeSamplePMF hPQ δ N hN s).toMeasure) =
      ∑ ω : algoSampleAt J K P δ N, (μ_alg ω).toReal *
        ∑ y : Fin s → Fin (K + 1) × Fin (J + 1),
          (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ (G ω).erasedEdgeTypeDistFin K J) y).toReal *
            uFin y := by
    let μ_fin : PMF (Fin s → Fin (K + 1) × Fin (J + 1)) :=
      μ_alg.bind fun ω ↦ ProbabilityTheory.prodPMF fun _ : Fin s ↦
        (G ω).erasedEdgeTypeDistFin K J
    have hmap_eq : erasedEdgeSamplePMF hPQ δ N hN s = μ_fin.map lift := by
      dsimp [erasedEdgeSamplePMF, μ_fin, μ_alg, G]
      rw [PMF.map_bind]
    have h_int_map :
        (∫ z : Fin s → ℕ × ℕ, u z ∂(μ_fin.map lift).toMeasure) =
        ∫ y : Fin s → Fin (K + 1) × Fin (J + 1), uFin y ∂μ_fin.toMeasure := by
      rw [← PMF.toMeasure_map _ _ Measurable.of_discrete,
        MeasureTheory.integral_map (Measurable.of_discrete.aemeasurable)
          (Measurable.of_discrete.aestronglyMeasurable)]
    rw [hmap_eq, h_int_map, pmf_integral_eq_sum]
    have happly : ∀ y : Fin s → Fin (K + 1) × Fin (J + 1),
        (μ_fin y).toReal =
        ∑ ω : algoSampleAt J K P δ N, (μ_alg ω).toReal *
          (ProbabilityTheory.prodPMF
            (fun _ : Fin s ↦ (G ω).erasedEdgeTypeDistFin K J) y).toReal := fun y ↦ by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun ω _ ↦ ENNReal.mul_ne_top (μ_alg.apply_ne_top ω)
          (PMF.apply_ne_top _ y)]
      refine Finset.sum_congr rfl fun ω _ ↦ ENNReal.toReal_mul
    simp_rw [happly, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
  have hE_raw :
      (∫ p : Σ ω : algoSampleAt J K P δ N, Fin s → (G ω).Edge,
        u (fun l : Fin s ↦ (G p.1).edgeType (p.2 l))
        ∂(edgeSamplePMF hPQ δ N hN s).toMeasure) =
      ∑ ω : algoSampleAt J K P δ N, (μ_alg ω).toReal *
        have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
        ∑ e : Fin s → (G ω).Edge,
          (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
            uFin (fun l : Fin s ↦ clampEdgeType (G ω) K J (e l)) := by
    have : MeasurableSingletonClass (Σ ω : algoSampleAt J K P δ N, Fin s → (G ω).Edge) :=
      ⟨fun p ↦ MeasurableSpace.measurableSet_iInf.mpr fun ω ↦
        (MeasurableSet.of_discrete : MeasurableSet (Sigma.mk ω ⁻¹' ({p} : Set _)))⟩
    have hdeg := fun ω : algoSampleAt J K P δ N ↦
      constructedMultiDigraph_degree_le (P := P) hPQ.one_le_left hPQ.one_le_right hN ω
    rw [pmf_integral_eq_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [edgeSamplePMF_apply, ENNReal.toReal_mul, mul_assoc]
    congr 2
    dsimp [uFin, lift]
    congr 1
    funext l
    exact (clampEdgeType_val (G ω) (hdeg ω) (e l)).symm
  rw [hE_erased]
  rw [hE_raw] at h1
  let B_bad : Set (algoSampleAt J K P δ N) :=
    {ω | η ≤ (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) /
      ((G ω).edgeCount : ℝ)}
  have hdiff_le :
      |(∑ ω : algoSampleAt J K P δ N, (μ_alg ω).toReal *
          ∑ y : Fin s → Fin (K + 1) × Fin (J + 1),
            (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ (G ω).erasedEdgeTypeDistFin K J) y).toReal *
              uFin y) -
        (∑ ω : algoSampleAt J K P δ N, (μ_alg ω).toReal *
          have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
          ∑ e : Fin s → (G ω).Edge,
            (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
              uFin (fun l : Fin s ↦ clampEdgeType (G ω) K J (e l)))| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_ω : ∀ ω : algoSampleAt J K P δ N,
        |(μ_alg ω).toReal *
          (∑ y : Fin s → Fin (K + 1) × Fin (J + 1),
            (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ (G ω).erasedEdgeTypeDistFin K J) y).toReal *
              uFin y) -
          (μ_alg ω).toReal *
            (have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
             ∑ e : Fin s → (G ω).Edge,
               (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
                 uFin (fun l : Fin s ↦ clampEdgeType (G ω) K J (e l)))| ≤
        if ω ∈ B_bad then (μ_alg ω).toReal * (2 * H)
        else (μ_alg ω).toReal * ((s : ℝ) * (2 * H * (C_e : ℝ) * (2 * η))) := fun ω ↦ by
      have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hbad : ω ∈ B_bad
      · simp only [hbad, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hb1 : |∑ y : Fin s → Fin (K + 1) × Fin (J + 1),
            (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ (G ω).erasedEdgeTypeDistFin K J) y).toReal *
              uFin y| ≤ H := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            ∑ y : Fin s → Fin (K + 1) × Fin (J + 1),
                |(ProbabilityTheory.prodPMF
                  (fun _ : Fin s ↦ (G ω).erasedEdgeTypeDistFin K J) y).toReal * uFin y| ≤
                ∑ y : Fin s → Fin (K + 1) × Fin (J + 1),
                  (ProbabilityTheory.prodPMF
                    (fun _ : Fin s ↦ (G ω).erasedEdgeTypeDistFin K J) y).toReal * H := by
                  refine Finset.sum_le_sum fun y _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                  exact mul_le_mul_of_nonneg_left (huFin y) ENNReal.toReal_nonneg
            _ = H := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        have hb2 : |∑ e : Fin s → (G ω).Edge,
            (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
              uFin (fun l : Fin s ↦ clampEdgeType (G ω) K J (e l))| ≤ H := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            ∑ e : Fin s → (G ω).Edge,
                |(ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
                  uFin (fun l : Fin s ↦ clampEdgeType (G ω) K J (e l))| ≤
                ∑ e : Fin s → (G ω).Edge,
                  (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
                    H := by
                  refine Finset.sum_le_sum fun e _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                  exact mul_le_mul_of_nonneg_left (huFin _) ENNReal.toReal_nonneg
            _ = H := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        exact (abs_sub _ _).trans (by linarith)
      · simp only [hbad, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hEc : 0 < (G ω).edgeCount := by
          rw [MultiDigraph.edgeCount_def]
          change 0 < Fintype.card (Fin (algoEdgeCount P δ N ω))
          rw [Fintype.card_fin]
          exact algoEdgeCount_pos P δ N hMpos ω
        let μ_raw : PMF (Fin (K + 1) × Fin (J + 1)) :=
          (uniformPMF (G ω).Edge).map (clampEdgeType (G ω) K J)
        have hraw_map :
            (∑ e : Fin s → (G ω).Edge,
              (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
                uFin (fun l : Fin s ↦ clampEdgeType (G ω) K J (e l))) =
            ∑ y : Fin s → Fin (K + 1) × Fin (J + 1),
              (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ μ_raw) y).toReal * uFin y := by
          have hpmf : (ProbabilityTheory.prodPMF fun _ : Fin s ↦ uniformPMF (G ω).Edge).map
              (fun e : Fin s → (G ω).Edge ↦ fun l ↦ clampEdgeType (G ω) K J (e l)) =
              ProbabilityTheory.prodPMF fun _ : Fin s ↦ μ_raw := by
            ext y
            simp only [μ_raw, ProbabilityTheory.prodPMF_apply, PMF.map_apply, tsum_fintype]
            have hprod_sum :
                (∑ e : Fin s → (G ω).Edge,
                  if y = fun l ↦ clampEdgeType (G ω) K J (e l) then
                    ∏ l : Fin s, uniformPMF (G ω).Edge (e l)
                  else 0) =
                ∏ l : Fin s, ∑ e₀ : (G ω).Edge,
                  if y l = clampEdgeType (G ω) K J e₀ then
                    uniformPMF (G ω).Edge e₀
                  else 0 := by
              rw [Fintype.prod_sum]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              by_cases hy : y = fun l ↦ clampEdgeType (G ω) K J (e l)
              · subst hy
                simp
              · rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim)]
                have hex : ∃ l : Fin s, y l ≠ clampEdgeType (G ω) K J (e l) := by
                  by_contra hall
                  push Not at hall
                  exact hy (funext hall)
                rcases hex with ⟨l₀, hl₀⟩
                exact (Finset.prod_eq_zero (Finset.mem_univ l₀)
                  (ite_eq_right_iff.mpr fun h ↦ (hl₀ h).elim)).symm
            convert hprod_sum
          rw [← hpmf]
          have hmap_y : ∀ y : Fin s → Fin (K + 1) × Fin (J + 1),
              (((ProbabilityTheory.prodPMF fun _ : Fin s ↦ uniformPMF (G ω).Edge).map
                (fun e ↦ fun l ↦ clampEdgeType (G ω) K J (e l))) y).toReal =
              ∑ e : Fin s → (G ω).Edge,
                if y = fun l ↦ clampEdgeType (G ω) K J (e l) then
                  (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal
                else 0 := fun y ↦ by
            rw [PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum fun e _ ↦ by split_ifs <;> simp]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            split_ifs <;> simp
          simp_rw [hmap_y, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_eq_single (fun l ↦ clampEdgeType (G ω) K J (e l))]
          · simp
          · intro y _ hne; simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hraw_map]
        refine abs_sum_prodPMF_sub_le ((G ω).erasedEdgeTypeDistFin K J) μ_raw
          (fun g hg ↦ ?_) s uFin huFin
        have hraw1 : (∑ x : Fin (K + 1) × Fin (J + 1), (μ_raw x).toReal * g x) =
            ∑ e : (G ω).Edge,
              (uniformPMF (G ω).Edge e).toReal * g (clampEdgeType (G ω) K J e) := by
          have hmx : ∀ x : Fin (K + 1) × Fin (J + 1), (μ_raw x).toReal =
              ∑ e : (G ω).Edge, if x = clampEdgeType (G ω) K J e then
                (uniformPMF (G ω).Edge e).toReal else 0 := fun x ↦ by
            rw [PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum fun e _ ↦ by split_ifs <;> simp]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            split_ifs <;> simp
          simp_rw [hmx, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_eq_single (clampEdgeType (G ω) K J e)]
          · simp
          · intro x _ hne; simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hraw1]
        exact single_erased_edge_expectation_sub_le (G ω) hEc
          (constructedMultiDigraph_degree_le hPQ.one_le_left hPQ.one_le_right hN ω)
          hη hη_half (le_of_not_ge hbad) hH g hg
    refine (Finset.sum_le_sum fun ω _ ↦ hper_ω ω).trans ?_
    rw [Finset.sum_ite]
    have hbad_sum : (∑ ω ∈ Finset.univ.filter (· ∈ B_bad), (μ_alg ω).toReal * (2 * H)) =
        (2 * H) * (algoMeasureAt J K P Q δ N).real B_bad := by
      rw [← Finset.sum_mul, mul_comm, algoMeasureAt_def, algoMeasure_def, pmf_measureReal_eq_sum]
    have hgood_sum : (∑ ω ∈ Finset.univ.filter (· ∉ B_bad),
        (μ_alg ω).toReal * ((s : ℝ) * (2 * H * (C_e : ℝ) * (2 * η)))) ≤
        (s : ℝ) * (2 * H * (C_e : ℝ) * (2 * η)) := by
      rw [← Finset.sum_mul]
      have hle1 : (∑ ω ∈ Finset.univ.filter (· ∉ B_bad), (μ_alg ω).toReal) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq μ_alg.sum_toReal_eq_one
      exact mul_le_of_le_one_left (by positivity) hle1
    have hterm_bad : (2 * H) * (algoMeasureAt J K P Q δ N).real B_bad ≤ ε / 4 := by
      have h3 : (2 * H) * (algoMeasureAt J K P Q δ N).real B_bad ≤
          (2 * (H + 1)) * (ε / (8 * (H + 1))) := by
        nlinarith [MeasureTheory.measureReal_nonneg (μ := algoMeasureAt J K P Q δ N) (s := B_bad)]
      have h4 : (2 * (H + 1)) * (ε / (8 * (H + 1))) = ε / 4 := by field_simp; ring
      linarith
    have hterm_good : (s : ℝ) * (2 * H * (C_e : ℝ) * (2 * η)) ≤ ε / 4 := by
      have hη_le : η ≤ ε / (16 * (H + 1) * ((s : ℝ) + 1) * (C_e : ℝ)) := min_le_right _ _
      have hCe_pos : (0 : ℝ) < (C_e : ℝ) := by dsimp [C_e]; positivity
      have h1 : (s : ℝ) * (2 * H * (C_e : ℝ) * (2 * η)) ≤
          ((s : ℝ) + 1) * (2 * (H + 1) * (C_e : ℝ) *
            (2 * (ε / (16 * (H + 1) * ((s : ℝ) + 1) * (C_e : ℝ))))) := by
        gcongr
        · linarith
        · linarith
      have h2' : ((s : ℝ) + 1) * (2 * (H + 1) * (C_e : ℝ) *
          (2 * (ε / (16 * (H + 1) * ((s : ℝ) + 1) * (C_e : ℝ))))) = ε / 4 := by
        field_simp; ring
      linarith
    linarith
  have htri_all := abs_sub_le
    (∑ ω : algoSampleAt J K P δ N, (μ_alg ω).toReal *
      ∑ y : Fin s → Fin (K + 1) × Fin (J + 1),
        (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ (G ω).erasedEdgeTypeDistFin K J) y).toReal *
          uFin y)
    (∑ ω : algoSampleAt J K P δ N, (μ_alg ω).toReal *
      have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
      ∑ e : Fin s → (G ω).Edge,
        (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
          uFin (fun l : Fin s ↦ clampEdgeType (G ω) K J (e l)))
    E_lim
  linarith

end TheoremSimple

end Papers.arxiv_1510_00575
