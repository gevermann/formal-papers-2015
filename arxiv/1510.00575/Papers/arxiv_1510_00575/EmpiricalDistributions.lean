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

public import Papers.arxiv_1510_00575.Acceptance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence in Probability of Empirical Type Frequencies

This module formalizes Theorem 2.4 of *Construction of Directed Assortative Configuration Graphs*
(`arXiv:1510.00575v2` by Philippe Deprez and Mario V. Wüthrich):

- **Convergence in probability of empirical node- and edge-type distributions**: convergence of the
  total $L^1$ deviation between the empirical vertex- and edge-type frequencies of
  `constructedMultiDigraph` and $(P, Q)$ to $0$ in probability (`tendsto_prob_empirical_dist_gt`)
  as $N \to \infty$ for any consistent pair $(P, Q)$ and $\delta \in (1/2, 1)$.

## Main declarations

- `tendsto_prob_empirical_dist_gt`

## Source correspondence

- `Final.tex`:
  - Section 2, Theorem 2.4: `tendsto_prob_empirical_dist_gt`.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1510_00575

section AsymptoticEmpiricalDistributions

private lemma tendsto_prob_nodeTypeFreq_gt {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (j : Fin (J + 1)) (k : Fin (K + 1)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | η <
            |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).nodeTypeCount
              j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal|}
      else 0) atTop (nhds 0) := by
  classical
  set p := (P (j, k)).toReal
  let S : Finset (Fin (J + 1) × Fin (K + 1)) := {(j, k)}
  have hpS : ∑ a ∈ S, (P a).toReal = p := Finset.sum_singleton (f := fun a ↦ (P a).toReal) _
  have hsmall : ∀ᶠ N : ℕ in atTop,
      2 * (((N - NPrime J K δ N : ℕ) : ℝ) / (N : ℝ)) < η / 2 := by
    have hlim := (tendsto_sub_NPrime_div_natCast J K hδ.2).const_mul 2
    rw [mul_zero] at hlim
    exact (tendsto_order.mp hlim).2 (η / 2) (by positivity)
  have hcheb : Tendsto (fun N : ℕ ↦
      (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
      (4 / η ^ 2) * (N : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_prob_not_isAccepted hPQ hδ).add
      ((tendsto_natCast_rpow_neg_atTop zero_lt_one).const_mul (4 / η ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb
    (Eventually.of_forall fun N ↦ by
      split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl]) ?_
  filter_upwards [eventually_validGraphSize J K hδ.2, hsmall, Filter.eventually_ge_atTop 1]
    with N hN hsm hN1
  rw [dite_eq_left hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set μ := algoMeasureAt J K P Q δ N
  set N' := NPrime J K δ N
  set G := constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  let E_cell : Set (algoSampleAt J K P δ N) :=
    {ω | η < |((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - p|}
  let E_rej : Set (algoSampleAt J K P δ N) :=
    {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices}
  let E_raw : Set (algoSampleAt J K P δ N) :=
    {ω | (N : ℝ) * (η / 2) <
      |((Finset.univ.filter fun v : Fin N' ↦ ω.nodeChoices v ∈ S).card : ℝ) -
        (N' : ℝ) * ∑ a ∈ S, (P a).toReal|}
  have hsub : E_cell ⊆ E_rej ∪ E_raw := by
    intro ω hω
    by_cases hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices
    · refine Set.mem_union_right _ ?_
      simp only [E_cell, E_raw, Set.mem_ofPred_eq] at hω ⊢
      let raw : ℕ := (Finset.univ.filter fun v : Fin N' ↦ ω.nodeChoices v ∈ S).card
      have hsplit_card : (G ω).nodeTypeCount j.val k.val =
          (Finset.univ.filter fun v : Fin N' ↦
            (G ω).nodeType (Fin.castLE (NPrime_le J K δ N) v) = (j.val, k.val)).card +
          (Finset.univ.filter fun i : Fin (N - N') ↦
            (G ω).nodeType ((Fin.natAdd N' i).cast (Nat.add_sub_of_le (NPrime_le J K δ N))) =
              (j.val, k.val)).card := by
        let heq : Fin N' ⊕ Fin (N - N') ≃ Fin N :=
          finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le (NPrime_le J K δ N))).toEquiv
        rw [MultiDigraph.nodeTypeCount_def,
          Finset.card_equiv (t := Finset.univ.filter fun x : Fin N' ⊕ Fin (N - N') ↦
            (G ω).nodeType (heq x) = (j.val, k.val)) heq.symm (fun _ ↦ by simp)]
        simp only [Finset.card_filter, Fintype.sum_sum_type]
        congr 1
      have hfirst : (Finset.univ.filter fun v : Fin N' ↦
          (G ω).nodeType (Fin.castLE (NPrime_le J K δ N) v) = (j.val, k.val)).card = raw := by
        dsimp [raw, S]
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [constructedMultiDigraph_nodeType_lt_of_accepted hPQ.one_le_left
          hPQ.one_le_right hN hAcc v.isLt]
        simp [Prod.ext_iff, Fin.ext_iff]
      have hsecond : (Finset.univ.filter fun i : Fin (N - N') ↦
          (G ω).nodeType ((Fin.natAdd N' i).cast (Nat.add_sub_of_le (NPrime_le J K δ N))) =
            (j.val, k.val)).card ≤ N - N' :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
      have hboundsR : (raw : ℝ) ≤ ((G ω).nodeTypeCount j.val k.val : ℝ) ∧
          ((G ω).nodeTypeCount j.val k.val : ℝ) ≤ (raw : ℝ) + ((N - N' : ℕ) : ℝ) :=
        ⟨Nat.cast_le.mpr (by omega), by exact_mod_cast (by omega :
          (G ω).nodeTypeCount j.val k.val ≤ raw + (N - N'))⟩
      have hN'R : ((N - N' : ℕ) : ℝ) = (N : ℝ) - (N' : ℝ) := Nat.cast_sub (NPrime_le J K δ N)
      have hp_le1 : p ≤ 1 := by
        rw [← P.sum_toReal_eq_one]
        exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (j, k))
      have htri : |((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - p| ≤
          |(raw : ℝ) - (N' : ℝ) * p| / (N : ℝ) +
            2 * (((N - N' : ℕ) : ℝ) / (N : ℝ)) := by
        rw [abs_le]
        have hrem_nonneg : 0 ≤ ((N - N' : ℕ) : ℝ) / (N : ℝ) := by positivity
        have hu1 : ((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - p ≤
            |(raw : ℝ) - (N' : ℝ) * p| / (N : ℝ) + 2 * (((N - N' : ℕ) : ℝ) / (N : ℝ)) := by
          have hd1 : ((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) ≤
              ((raw : ℝ) + ((N - N' : ℕ) : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hboundsR.2 hNpos.le
          have hd2 : ((raw : ℝ) - (N' : ℝ) * p) / (N : ℝ) ≤
              |(raw : ℝ) - (N' : ℝ) * p| / (N : ℝ) :=
            div_le_div_of_nonneg_right (le_abs_self _) hNpos.le
          have hp_diff : (N' : ℝ) * p / (N : ℝ) - p ≤ (((N - N' : ℕ) : ℝ) / (N : ℝ)) := by
            have h1 : (N' : ℝ) * p / (N : ℝ) - p = -(((N - N' : ℕ) : ℝ) * p / (N : ℝ)) := by
              rw [hN'R]; field_simp; ring
            have h2 : 0 ≤ ((N - N' : ℕ) : ℝ) * p / (N : ℝ) := by positivity
            linarith
          rw [add_div] at hd1; rw [sub_div] at hd2; linarith
        have hl1 : -(|(raw : ℝ) - (N' : ℝ) * p| / (N : ℝ) + 2 * (((N - N' : ℕ) : ℝ) / (N : ℝ))) ≤
            ((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - p := by
          have hd1 : (raw : ℝ) / (N : ℝ) ≤ ((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right hboundsR.1 hNpos.le
          have hd2 : -(|(raw : ℝ) - (N' : ℝ) * p| / (N : ℝ)) ≤
              ((raw : ℝ) - (N' : ℝ) * p) / (N : ℝ) := by
            rw [← neg_div]
            exact div_le_div_of_nonneg_right (neg_abs_le _) hNpos.le
          have hp_diff : p - (N' : ℝ) * p / (N : ℝ) ≤ (((N - N' : ℕ) : ℝ) / (N : ℝ)) := by
            have h1 : p - (N' : ℝ) * p / (N : ℝ) = ((N - N' : ℕ) : ℝ) * p / (N : ℝ) := by
              rw [hN'R]; field_simp
            rw [h1]
            exact div_le_div_of_nonneg_right
              (mul_le_of_le_one_right (Nat.cast_nonneg _) hp_le1) hNpos.le
          rw [sub_div] at hd2; rw [neg_add]; linarith
        exact ⟨hl1, hu1⟩
      have hgt : η / 2 < |(raw : ℝ) - (N' : ℝ) * p| / (N : ℝ) := by linarith
      rw [lt_div_iff₀ hNpos] at hgt
      rw [hpS]; linarith
    · exact Set.mem_union_left _ hAcc
  have hraw_bound : μ.real E_raw ≤ (4 / η ^ 2) * (N : ℝ) ^ (-(1 : ℝ)) := by
    have hrew : μ.real E_raw =
        (ProbabilityTheory.prodPMF fun _ : Fin N' ↦ P).toMeasure.real
          {nc | (N : ℝ) * (η / 2) <
            |((Finset.univ.filter fun v : Fin N' ↦ nc v ∈ S).card : ℝ) -
              (N' : ℝ) * ∑ a ∈ S, (P a).toReal|} := by
      dsimp [μ, E_raw, N']
      rw [algoMeasureAt_def]
      exact algoMeasure_real_nodeChoices P Q
        (fun nc ↦ (N : ℝ) * (η / 2) <
          |((Finset.univ.filter fun v : Fin N' ↦ nc v ∈ S).card : ℝ) -
            (NPrime J K δ N : ℝ) * ∑ a ∈ S, (P a).toReal|)
    rw [hrew]
    have hε : 0 < (N : ℝ) * (η / 2) := by positivity
    calc
      (ProbabilityTheory.prodPMF fun _ : Fin N' ↦ P).toMeasure.real _
          ≤ (N' : ℝ) * (∑ a ∈ S, (P a).toReal) * (1 - ∑ a ∈ S, (P a).toReal) /
              ((N : ℝ) * (η / 2)) ^ 2 :=
            prodPMF_measureReal_gt_card_filter_mem_le P S N' hε
      _ = (N' : ℝ) * p * (1 - p) / ((N : ℝ) * (η / 2)) ^ 2 := by rw [hpS]
      _ ≤ (N : ℝ) * 1 * 1 / ((N : ℝ) * (η / 2)) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            have hN'le : (N' : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (NPrime_le J K δ N)
            have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
            have hp1 : p ≤ 1 := by
              rw [← P.sum_toReal_eq_one]
              exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (j, k))
            have hpp0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
            have hpp1 : p * (1 - p) ≤ 1 := by nlinarith
            nlinarith
      _ = (4 / η ^ 2) * (N : ℝ) ^ (-(1 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp; norm_num
  calc
    μ.real E_cell ≤ μ.real (E_rej ∪ E_raw) := MeasureTheory.measureReal_mono hsub
    _ ≤ μ.real E_rej + μ.real E_raw := MeasureTheory.measureReal_union_le _ _
    _ ≤ μ.real E_rej + (4 / η ^ 2) * (N : ℝ) ^ (-(1 : ℝ)) := add_le_add le_rfl hraw_bound

private lemma abs_div_sub_div_le_of_bounds {E_kj E_tot raw M R : ℝ}
    (hM : 0 < M) (hEtot1 : M ≤ E_tot) (hEtot2 : E_tot ≤ M + R)
    (hEkj1 : raw ≤ E_kj) (hEkj2 : E_kj ≤ raw + R)
    (hraw0 : 0 ≤ raw) (hrawM : raw ≤ M) :
    |E_kj / E_tot - raw / M| ≤ R * M⁻¹ := by
  have hR0 : 0 ≤ R := by linarith
  have hEtot_pos : 0 < E_tot := lt_of_lt_of_le hM hEtot1
  rw [abs_le]
  constructor
  · have h1 : raw / (M + R) ≤ E_kj / E_tot :=
      div_le_div₀ (by linarith) hEkj1 hEtot_pos hEtot2
    have h2 : raw / M - raw / (M + R) ≤ R * M⁻¹ := by
      have hid : raw / M - raw / (M + R) = (raw / (M + R)) * (R * M⁻¹) := by
        have hMR_ne : M + R ≠ 0 := by linarith
        field_simp; ring
      rw [hid]
      have hfrac : raw / (M + R) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      exact mul_le_of_le_one_left (by positivity) hfrac
    linarith
  · have h1 : E_kj / E_tot ≤ (raw + R) / M :=
      div_le_div₀ (by linarith) hEkj2 hM hEtot1
    have h2 : (raw + R) / M = raw / M + R * M⁻¹ := by
      rw [add_div, div_eq_mul_inv, div_eq_mul_inv]
    linarith

private lemma tendsto_prob_edgeTypeFreq_gt {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (k : Fin K) (j : Fin J) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | η <
            |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).edgeTypeCount
              (k.val + 1) (j.val + 1) : ℝ) /
              ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).edgeCount :
                ℝ) - (Q (k, j)).toReal|}
      else 0) atTop (nhds 0) := by
  classical
  set q := (Q (k, j)).toReal
  let T : Finset (Fin K × Fin J) := {(k, j)}
  have hqT : ∑ b ∈ T, (Q b).toReal = q := Finset.sum_singleton (f := fun b ↦ (Q b).toReal) _
  let R : ℕ := K ^ 2 + J ^ 2
  have hsmall : ∀ᶠ N : ℕ in atTop,
      (R : ℝ) * (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) : ℝ)⁻¹ < η / 2 := by
    have hlim :=
      (tendsto_inv_atTop_zero.comp (tendsto_genEdgeCount_atTop hPQ hδ.2)).const_mul (R : ℝ)
    rw [mul_zero] at hlim
    exact (tendsto_order.mp hlim).2 (η / 2) (by positivity)
  have hcheb : Tendsto (fun N : ℕ ↦
      (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
      (4 / η ^ 2) * (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) : ℝ)⁻¹)
      atTop (nhds 0) := by
    simpa using (tendsto_prob_not_isAccepted hPQ hδ).add
      ((tendsto_inv_atTop_zero.comp (tendsto_genEdgeCount_atTop hPQ hδ.2)).const_mul (4 / η ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb
    (Eventually.of_forall fun N ↦ by
      split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl]) ?_
  filter_upwards [eventually_validGraphSize J K hδ.2, hsmall, Filter.eventually_ge_atTop 1]
    with N hN hsm hN1
  rw [dite_eq_left hN]
  set μ := algoMeasureAt J K P Q δ N
  set M := genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)
  have hMpos : 0 < M := genEdgeCount_pos hPQ.meanOutDegree_pos (NDoublePrime_pos_of_valid hN)
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  set G := constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  let E_cell : Set (algoSampleAt J K P δ N) :=
    {ω | η < |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) / ((G ω).edgeCount : ℝ) - q|}
  let E_rej : Set (algoSampleAt J K P δ N) :=
    {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices}
  let E_raw : Set (algoSampleAt J K P δ N) :=
    {ω | (M : ℝ) * (η / 2) <
      |((Finset.univ.filter fun e₀ : Fin M ↦ ω.edgeChoices e₀ ∈ T).card : ℝ) -
        (M : ℝ) * ∑ b ∈ T, (Q b).toReal|}
  have hsub : E_cell ⊆ E_rej ∪ E_raw := by
    intro ω hω
    by_cases hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices
    · refine Set.mem_union_right _ ?_
      simp only [E_cell, E_raw, Set.mem_ofPred_eq] at hω ⊢
      let raw : ℕ := (Finset.univ.filter fun e₀ : Fin M ↦ ω.edgeChoices e₀ ∈ T).card
      have hraw_leM : raw ≤ M := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin M)
      have hEc : (G ω).edgeCount = step2EdgeCount ω.edgeChoices := by
        rw [MultiDigraph.edgeCount_def]
        change Fintype.card (Fin (algoEdgeCount P δ N ω)) = step2EdgeCount ω.edgeChoices
        rw [Fintype.card_fin, algoEdgeCount_def]; exact ite_eq_left hAcc
      have hEc_bounds : M ≤ (G ω).edgeCount ∧ (G ω).edgeCount ≤ M + R := by
        rw [hEc, step2EdgeCount_def]
        have := remOutTotal_le ω.edgeChoices; have := remInTotal_le ω.edgeChoices
        dsimp [R]; omega
      have hEtc := constructedMultiDigraph_edgeTypeCount_of_accepted hPQ.one_le_left
        hPQ.one_le_right hN hAcc k j
      have hEtc_bounds : raw ≤ (G ω).edgeTypeCount (k.val + 1) (j.val + 1) ∧
          (G ω).edgeTypeCount (k.val + 1) (j.val + 1) ≤ raw + R := by
        have hraw_eq : (Finset.univ.filter fun e₀ ↦ ω.edgeChoices e₀ = (k, j)).card = raw := by
          simp [raw, T, M]
        rw [hEtc, hraw_eq]
        have hr1 : (if j.val = 0 then remOutAt ω.edgeChoices k else 0) ≤
            remOutTotal ω.edgeChoices := by
          split_ifs
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          · exact Nat.zero_le _
        have hr2 : (if k.val = 0 then remInAt ω.edgeChoices j else 0) ≤
            remInTotal ω.edgeChoices := by
          split_ifs
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          · exact Nat.zero_le _
        have := remOutTotal_le ω.edgeChoices; have := remInTotal_le ω.edgeChoices
        dsimp [R]; omega
      set E_tot : ℝ := ((G ω).edgeCount : ℝ)
      set E_kj : ℝ := ((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ)
      have hEtot_b : (M : ℝ) ≤ E_tot ∧ E_tot ≤ (M : ℝ) + (R : ℝ) :=
        ⟨Nat.cast_le.mpr hEc_bounds.1, by dsimp [E_tot]; exact_mod_cast hEc_bounds.2⟩
      have hEkj_b : (raw : ℝ) ≤ E_kj ∧ E_kj ≤ (raw : ℝ) + (R : ℝ) :=
        ⟨Nat.cast_le.mpr hEtc_bounds.1, by dsimp [E_kj]; exact_mod_cast hEtc_bounds.2⟩
      have hraw_leMR : (raw : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hraw_leM
      have hfreq_diff : |E_kj / E_tot - (raw : ℝ) / (M : ℝ)| ≤ (R : ℝ) * (M : ℝ)⁻¹ :=
        abs_div_sub_div_le_of_bounds hMposR hEtot_b.1 hEtot_b.2 hEkj_b.1 hEkj_b.2
          (Nat.cast_nonneg _) hraw_leMR
      have htri : |E_kj / E_tot - q| ≤
          |(raw : ℝ) - (M : ℝ) * q| / (M : ℝ) + (R : ℝ) * (M : ℝ)⁻¹ := by
        have h1 : |E_kj / E_tot - q| ≤
            |E_kj / E_tot - (raw : ℝ) / (M : ℝ)| + |(raw : ℝ) / (M : ℝ) - q| := by
          simpa using abs_sub_le (E_kj / E_tot) ((raw : ℝ) / (M : ℝ)) q
        have h2 : |(raw : ℝ) / (M : ℝ) - q| = |(raw : ℝ) - (M : ℝ) * q| / (M : ℝ) := by
          have heq : (raw : ℝ) / (M : ℝ) - q = ((raw : ℝ) - (M : ℝ) * q) / (M : ℝ) := by field_simp
          rw [heq, abs_div, abs_of_pos hMposR]
        linarith
      have hgt : η / 2 < |(raw : ℝ) - (M : ℝ) * q| / (M : ℝ) := by linarith
      rw [lt_div_iff₀ hMposR] at hgt
      rw [hqT]; linarith
    · exact Set.mem_union_left _ hAcc
  have hraw_bound : μ.real E_raw ≤ (4 / η ^ 2) * (M : ℝ)⁻¹ := by
    have hrew : μ.real E_raw =
        (ProbabilityTheory.prodPMF fun _ : Fin M ↦ Q).toMeasure.real
          {ec | (M : ℝ) * (η / 2) <
            |((Finset.univ.filter fun e₀ : Fin M ↦ ec e₀ ∈ T).card : ℝ) -
              (M : ℝ) * ∑ b ∈ T, (Q b).toReal|} := by
      dsimp [μ, E_raw, M]
      rw [algoMeasureAt_def]
      exact algoMeasure_real_edgeChoices P Q
        (fun ec ↦ (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) : ℝ) * (η / 2) <
          |((Finset.univ.filter fun e₀ : Fin M ↦ ec e₀ ∈ T).card : ℝ) -
            (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) : ℝ) *
              ∑ b ∈ T, (Q b).toReal|)
    rw [hrew]
    have hε : 0 < (M : ℝ) * (η / 2) := by positivity
    calc
      (ProbabilityTheory.prodPMF fun _ : Fin M ↦ Q).toMeasure.real _
          ≤ (M : ℝ) * (∑ b ∈ T, (Q b).toReal) * (1 - ∑ b ∈ T, (Q b).toReal) /
              ((M : ℝ) * (η / 2)) ^ 2 :=
            prodPMF_measureReal_gt_card_filter_mem_le Q T M hε
      _ = (M : ℝ) * q * (1 - q) / ((M : ℝ) * (η / 2)) ^ 2 := by rw [hqT]
      _ ≤ (M : ℝ) * 1 * 1 / ((M : ℝ) * (η / 2)) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
            have hq1 : q ≤ 1 := by
              rw [← Q.sum_toReal_eq_one]
              exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (k, j))
            have hqq0 : 0 ≤ q * (1 - q) := mul_nonneg hq0 (sub_nonneg.mpr hq1)
            have hqq1 : q * (1 - q) ≤ 1 := by nlinarith
            nlinarith
      _ = (4 / η ^ 2) * (M : ℝ)⁻¹ := by field_simp; norm_num
  calc
    μ.real E_cell ≤ μ.real (E_rej ∪ E_raw) := MeasureTheory.measureReal_mono hsub
    _ ≤ μ.real E_rej + μ.real E_raw := MeasureTheory.measureReal_union_le _ _
    _ ≤ μ.real E_rej + (4 / η ^ 2) * (M : ℝ)⁻¹ := add_le_add le_rfl hraw_bound

/-- Convergence in probability to $0$ of the total $L^1$ discrepancy between the empirical
node- and edge-type frequencies of `constructedMultiDigraph` and `(P, Q)` as $N \to \infty$. -/
theorem tendsto_prob_empirical_dist_gt {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | ε <
            (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
              |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) -
                (P (j, k)).toReal|) +
            (∑ k : Fin K, ∑ j : Fin J,
              |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
                ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).edgeCount : ℝ) - (Q (k, j)).toReal|)}
      else 0) atTop (nhds 0) := by
  classical
  let C_card : ℕ := (J + 1) * (K + 1) + K * J
  have hC_pos : 0 < C_card := by dsimp [C_card]; positivity
  let η : ℝ := ε / (2 * (C_card : ℝ))
  have hη : 0 < η := by positivity
  have hsum_lim : Tendsto (fun N : ℕ ↦
      (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
        if hN : ValidGraphSize J K δ N then
          (algoMeasureAt J K P Q δ N).real
            {ω | η <
              |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) -
                (P (j, k)).toReal|}
        else 0) +
      (∑ k : Fin K, ∑ j : Fin J,
        if hN : ValidGraphSize J K δ N then
          (algoMeasureAt J K P Q δ N).real
            {ω | η <
              |((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
                ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                  P δ N hN ω).edgeCount : ℝ) - (Q (k, j)).toReal|}
        else 0)) atTop (nhds 0) := by
    have h1 := tendsto_fin_sum fun j : Fin (J + 1) ↦
      tendsto_fin_sum fun k : Fin (K + 1) ↦ tendsto_prob_nodeTypeFreq_gt hPQ hδ j k hη
    have h2 := tendsto_fin_sum fun k : Fin K ↦
      tendsto_fin_sum fun j : Fin J ↦ tendsto_prob_edgeTypeFreq_gt hPQ hδ k j hη
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun N ↦ by
      split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl])
    (Eventually.of_forall fun N ↦ ?_)
  by_cases hN : ValidGraphSize J K δ N
  · simp only [hN, ↓reduceDIte]
    set μ := algoMeasureAt J K P Q δ N
    set G := constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
    let E_node : Fin (J + 1) → Fin (K + 1) → Set (algoSampleAt J K P δ N) := fun j k ↦
      {ω | η < |((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal|}
    let E_edge : Fin K → Fin J → Set (algoSampleAt J K P δ N) := fun k j ↦
      {ω | η < |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
        ((G ω).edgeCount : ℝ) - (Q (k, j)).toReal|}
    let U_node := ⋃ j ∈ (Finset.univ : Finset (Fin (J + 1))),
      ⋃ k ∈ (Finset.univ : Finset (Fin (K + 1))), E_node j k
    let U_edge := ⋃ k ∈ (Finset.univ : Finset (Fin K)),
      ⋃ j ∈ (Finset.univ : Finset (Fin J)), E_edge k j
    have hcov :
        {ω : algoSampleAt J K P δ N | ε <
          (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
            |((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal|) +
          (∑ k : Fin K, ∑ j : Fin J,
            |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
              ((G ω).edgeCount : ℝ) - (Q (k, j)).toReal|)} ⊆ U_node ∪ U_edge := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hle_node : ∀ (j : Fin (J + 1)) (k : Fin (K + 1)),
          |((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal| ≤ η := fun j k ↦
        not_lt.mp fun hgt ↦ hnot.1 (Set.mem_biUnion (Finset.mem_univ j)
          (Set.mem_biUnion (Finset.mem_univ k) hgt))
      have hle_edge : ∀ (k : Fin K) (j : Fin J),
          |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
            ((G ω).edgeCount : ℝ) - (Q (k, j)).toReal| ≤ η := fun k j ↦
        not_lt.mp fun hgt ↦ hnot.2 (Set.mem_biUnion (Finset.mem_univ k)
          (Set.mem_biUnion (Finset.mem_univ j) hgt))
      have hsum_le :
          (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
            |((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal|) +
          (∑ k : Fin K, ∑ j : Fin J,
            |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
              ((G ω).edgeCount : ℝ) - (Q (k, j)).toReal|) ≤ (C_card : ℝ) * η := by
        have h1 : (∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
            |((G ω).nodeTypeCount j.val k.val : ℝ) / (N : ℝ) - (P (j, k)).toReal|) ≤
            ((J + 1) * (K + 1) : ℕ) * η := by
          calc
            ∑ j : Fin (J + 1), ∑ k : Fin (K + 1), _
                ≤ ∑ _j : Fin (J + 1), ∑ _k : Fin (K + 1), η :=
                  Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hle_node j k
            _ = ((J + 1) * (K + 1) : ℕ) * η := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have h2 : (∑ k : Fin K, ∑ j : Fin J,
            |((G ω).edgeTypeCount (k.val + 1) (j.val + 1) : ℝ) /
              ((G ω).edgeCount : ℝ) - (Q (k, j)).toReal|) ≤
            (K * J : ℕ) * η := by
          calc
            ∑ k : Fin K, ∑ j : Fin J, _
                ≤ ∑ _k : Fin K, ∑ _j : Fin J, η :=
                  Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hle_edge k j
            _ = (K * J : ℕ) * η := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        dsimp [C_card]; push_cast at h1 h2 ⊢; linarith
      have hC_lt : (C_card : ℝ) * η < ε := by
        dsimp [η]
        have hC_ne : (C_card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc
          (C_card : ℝ) * (ε / (2 * (C_card : ℝ))) = ε / 2 := by field_simp
          _ < ε := by linarith
      linarith
    calc
      μ.real {ω | ε < _} ≤ μ.real (U_node ∪ U_edge) := MeasureTheory.measureReal_mono hcov
      _ ≤ μ.real U_node + μ.real U_edge := MeasureTheory.measureReal_union_le _ _
      _ ≤ (∑ j : Fin (J + 1), μ.real (⋃ k ∈ (Finset.univ : Finset (Fin (K + 1))), E_node j k)) +
            (∑ k : Fin K, μ.real (⋃ j ∈ (Finset.univ : Finset (Fin J)), E_edge k j)) :=
            add_le_add (MeasureTheory.measureReal_biUnion_finset_le _ _)
              (MeasureTheory.measureReal_biUnion_finset_le _ _)
      _ ≤ (∑ j : Fin (J + 1), ∑ k : Fin (K + 1), μ.real (E_node j k)) +
            (∑ k : Fin K, ∑ j : Fin J, μ.real (E_edge k j)) :=
            add_le_add
              (Finset.sum_le_sum fun j _ ↦ MeasureTheory.measureReal_biUnion_finset_le _ _)
              (Finset.sum_le_sum fun k _ ↦ MeasureTheory.measureReal_biUnion_finset_le _ _)
  · simp only [hN, ↓reduceDIte, Finset.sum_const_zero, add_zero, le_rfl]

end AsymptoticEmpiricalDistributions

end Papers.arxiv_1510_00575
