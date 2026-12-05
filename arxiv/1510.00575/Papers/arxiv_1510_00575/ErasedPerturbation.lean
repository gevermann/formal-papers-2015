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
public import Papers.arxiv_1510_00575.ErasedGraph

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 5.1 Full-Graph Expectation Bounds and Deterministic Erasure Perturbations

This module lifts the Step 4 self-loop and multiple-edge expectation bounds from `ErasedGraph` to
the constructed multigraph `constructedMultiDigraph`, deduces convergence in probability of
$(S_N + M_N)/N$ and $(S_N + M_N)/\mathcal{E}$ to $0$, and proves deterministic $L^1$ perturbation
bounds for node-type and edge-type counts under `MultiDigraph.erase` in *Construction of Directed
Assortative Configuration Graphs* (`arXiv:1510.00575v2` by Philippe Deprez and Mario V. Wüthrich):

1. **Lemma 5.1 (`Final.tex:1280–1388`)**: uniform upper bounds on
   $\mathbb{E}[S_N \mid A_N]$ and $\mathbb{E}[M_N \mid A_N]$ for `constructedMultiDigraph`
   (`expected_selfLoopCount_cond_accepted_le`, `expected_multipleEdgeCount_cond_accepted_le`,
   `exists_expected_selfLoop_add_multipleEdge_le`), and Markov-inequality convergence in
   probability of $(S_N + M_N)/N$ and $(S_N + M_N)/\mathcal{E}$ to $0$
   (`tendsto_prob_selfLoop_add_multipleEdge_div_natCast_gt`,
   `tendsto_prob_selfLoop_add_multipleEdge_div_edgeCount_gt`).
2. **Deterministic erasure perturbation bounds (`Final.tex:1392–1545`)**: upper bounds on the
   number of vertices whose bi-degree node type changes under `MultiDigraph.erase`
   (`card_modified_nodeType_le`) and on the total $L^1$ deviations of node-type counts
   (`sum_abs_erasedNodeTypeCount_sub_le`) and edge-type counts
   (`sum_abs_erasedEdgeTypeCount_sub_le`).

## Main declarations

- `expected_selfLoopCount_cond_accepted_le`, `expected_multipleEdgeCount_cond_accepted_le`,
  `exists_expected_selfLoop_add_multipleEdge_le`,
  `tendsto_prob_selfLoop_add_multipleEdge_div_natCast_gt`,
  `tendsto_prob_selfLoop_add_multipleEdge_div_edgeCount_gt`
- `card_modified_nodeType_le`, `sum_abs_erasedNodeTypeCount_sub_le`,
  `MultiDigraph.erasedArcFinset`, `mem_erasedArcFinset_iff`, `card_erasedArcFinset`,
  `sum_abs_erasedEdgeTypeCount_sub_le`

## Source correspondence

- `Final.tex`:
  - Section 5, Lemma 5.1 (lines 1280–1388): conditional expectation bounds for
    $S_N + M_N$ (using the positive-support denominator `erratum1SupportMin` from `Errata.lean`).
  - Section 5, proof of Theorem 2.5 (lines 1392–1545): deterministic perturbation bounds
    for vertex and edge types under erasure.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_1510_00575

section ExpectedLoopsAndMultiEdges

private lemma constructedMultiDigraph_selfLoopCount_eq_step4 {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J}
    (hAcc : IsAccepted P δ N nc ec)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)))
    (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j))) :
    (constructedMultiDigraph hJ hK P δ N hN ⟨nc, ec, σ, τ⟩).selfLoopCount =
      (step4MultiDigraph hJ hK hN hAcc σ τ).selfLoopCount := by
  let ω : AlgoSample J K (NPrime J K δ N) M := ⟨nc, ec, σ, τ⟩
  have hcast : algoEdgeCount P δ N ω = step2EdgeCount ec := by
    rw [algoEdgeCount_def]; exact ite_eq_left hAcc
  rw [MultiDigraph.selfLoopCount_def, MultiDigraph.selfLoopCount_def]
  refine Finset.card_equiv
    (t := Finset.univ.filter fun e' : (step4MultiDigraph hJ hK hN hAcc σ τ).Edge ↦
      (step4MultiDigraph hJ hK hN hAcc σ τ).src e' =
        (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e')
    (Fin.castOrderIso hcast).toEquiv fun e ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    constructedMultiDigraph_src_accepted hJ hK hN (ω := ⟨nc, ec, σ, τ⟩) hAcc e,
    constructedMultiDigraph_tgt_accepted hJ hK hN (ω := ⟨nc, ec, σ, τ⟩) hAcc e]; rfl

private lemma constructedMultiDigraph_multipleEdgeCount_eq_step4 {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J}
    (hAcc : IsAccepted P δ N nc ec)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)))
    (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j))) :
    (constructedMultiDigraph hJ hK P δ N hN ⟨nc, ec, σ, τ⟩).multipleEdgeCount =
      (step4MultiDigraph hJ hK hN hAcc σ τ).multipleEdgeCount := by
  let ω : AlgoSample J K (NPrime J K δ N) M := ⟨nc, ec, σ, τ⟩
  have hcast : algoEdgeCount P δ N ω = step2EdgeCount ec := by
    rw [algoEdgeCount_def]; exact ite_eq_left hAcc
  rw [MultiDigraph.multipleEdgeCount_def, MultiDigraph.multipleEdgeCount_def]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  rw [MultiDigraph.multiplicity_def, MultiDigraph.multiplicity_def]
  refine Finset.card_equiv
    (t := Finset.univ.filter fun e' : (step4MultiDigraph hJ hK hN hAcc σ τ).Edge ↦
      (step4MultiDigraph hJ hK hN hAcc σ τ).src e' = u ∧
        (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e' = v)
    (Fin.castOrderIso hcast).toEquiv fun e ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    constructedMultiDigraph_src_accepted hJ hK hN (ω := ⟨nc, ec, σ, τ⟩) hAcc e,
    constructedMultiDigraph_tgt_accepted hJ hK hN (ω := ⟨nc, ec, σ, τ⟩) hAcc e]; rfl

private lemma constructedMultiDigraph_edgeCount_eq_step2 {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {ω : AlgoSample J K (NPrime J K δ N) M}
    (hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices) :
    (constructedMultiDigraph hJ hK P δ N hN ω).edgeCount = step2EdgeCount ω.edgeChoices := by
  rw [MultiDigraph.edgeCount_def]
  change Fintype.card (Fin (algoEdgeCount P δ N ω)) = step2EdgeCount ω.edgeChoices
  rw [Fintype.card_fin, algoEdgeCount_def]; exact ite_eq_left hAcc

private lemma cond_expected_accepted_le {J K M : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    {δ : ℝ} {N : ℕ}
    (hpos : 0 < (MeasureTheory.Measure.real (PMF.toMeasure (algoPMF P Q (NPrime J K δ N) M)))
      {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices})
    (f : AlgoSample J K (NPrime J K δ N) M → ℝ)
    (f_step4 : ∀ (nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
      (ec : Fin M → Fin K × Fin J),
      IsAccepted P δ N nc ec →
      (∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k))) →
      (∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j))) → ℝ)
    (B : ℝ)
    (hf_eq : ∀ (nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
      (ec : Fin M → Fin K × Fin J)
      (hAcc : IsAccepted P δ N nc ec)
      (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)))
      (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j))),
      f ⟨nc, ec, σ, τ⟩ = f_step4 nc ec hAcc σ τ)
    (hstep4 : ∀ (nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
      (ec : Fin M → Fin K × Fin J)
      (hAcc : IsAccepted P δ N nc ec),
      (∑ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
        ∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
          (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
            f_step4 nc ec hAcc σ τ) ≤ B) :
    ((∑ ω : AlgoSample J K (NPrime J K δ N) M,
        if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
          (algoPMF P Q (NPrime J K δ N) M ω).toReal * f ω
        else 0) /
      (MeasureTheory.Measure.real (PMF.toMeasure (algoPMF P Q (NPrime J K δ N) M)))
        {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}) ≤ B := by
  classical
  let N' := NPrime J K δ N
  let w : Step1State J K N' M → ℝ := fun s₁ ↦
    ((∏ v : Fin N', P (s₁.1 v)) * (∏ e : Fin M, Q (s₁.2 e))).toReal
  have hdecomp : ∀ g : AlgoSample J K N' M → ℝ,
      (∑ ω : AlgoSample J K N' M,
        if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
          (algoPMF P Q N' M ω).toReal * g ω
        else 0) =
      ∑ s₁ : Step1State J K N' M,
        if IsAccepted P δ N s₁.1 s₁.2 then
          w s₁ * ∑ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount s₁.2 k)),
            ∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount s₁.2 j)),
              (outPairingPMF s₁.2 σ).toReal * (inPairingPMF s₁.2 τ).toReal *
                g ⟨s₁.1, s₁.2, σ, τ⟩
        else 0 := by
    intro g
    refine (Finset.sum_bij
      (t := (Finset.univ : Finset (Σ s₁ : Step1State J K N' M, PairingState s₁.2)))
      (g := fun p ↦ if IsAccepted P δ N p.1.1 p.1.2 then
        (algoPMF P Q N' M ((algoSampleEquiv J K N' M).symm p)).toReal *
          g ((algoSampleEquiv J K N' M).symm p)
        else 0)
      (fun ω _ ↦ algoSampleEquiv J K N' M ω)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ (algoSampleEquiv J K N' M).injective h)
      (fun p _ ↦ ⟨(algoSampleEquiv J K N' M).symm p, Finset.mem_univ _,
        (algoSampleEquiv J K N' M).apply_symm_apply p⟩)
      (fun _ _ ↦ rfl)).trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    by_cases hAcc : IsAccepted P δ N s₁.1 s₁.2
    · simp only [hAcc, ↓reduceIte, algoSampleEquiv_symm_apply, Fintype.sum_prod_type,
        algoPMF_apply, ENNReal.toReal_mul, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    · simp only [hAcc, ↓reduceIte, Finset.sum_const_zero]
  have hden : (MeasureTheory.Measure.real (PMF.toMeasure (algoPMF P Q N' M)))
      {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices} =
      ∑ s₁ : Step1State J K N' M, if IsAccepted P δ N s₁.1 s₁.2 then w s₁ else 0 := by
    rw [pmf_measureReal_eq_sum, Finset.sum_filter]
    simp only [Set.mem_ofPred_eq]
    have h1 : (∑ ω : AlgoSample J K N' M,
        if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then (algoPMF P Q N' M ω).toReal else 0) =
        ∑ ω : AlgoSample J K N' M,
          if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
            (algoPMF P Q N' M ω).toReal * (1 : ℝ)
          else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [h1, hdecomp (fun _ ↦ 1)]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    by_cases hAcc : IsAccepted P δ N s₁.1 s₁.2
    · simp only [hAcc, ↓reduceIte, mul_one]
      have hτ : ∀ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount s₁.2 k)),
          (∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount s₁.2 j)),
            (outPairingPMF s₁.2 σ).toReal * (inPairingPMF s₁.2 τ).toReal) =
          (outPairingPMF s₁.2 σ).toReal := fun σ ↦ by
        rw [← Finset.mul_sum, (inPairingPMF s₁.2).sum_toReal_eq_one, mul_one]
      simp_rw [hτ]; rw [(outPairingPMF s₁.2).sum_toReal_eq_one, mul_one]
    · simp only [hAcc, ↓reduceIte]
  rw [div_le_iff₀ hpos]
  change (∑ ω : AlgoSample J K N' M,
      if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
        (algoPMF P Q N' M ω).toReal * f ω
      else 0) ≤
    B * (MeasureTheory.Measure.real (PMF.toMeasure (algoPMF P Q N' M)))
      {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}
  rw [hdecomp f, hden, Finset.mul_sum]
  refine Finset.sum_le_sum fun s₁ _ ↦ ?_
  by_cases hAcc : IsAccepted P δ N s₁.1 s₁.2
  · simp only [hAcc, ↓reduceIte]; rw [mul_comm B]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_congr rfl fun σ _ ↦
      Finset.sum_congr rfl fun τ _ ↦ ?_).trans_le (hstep4 s₁.1 s₁.2 hAcc)) ENNReal.toReal_nonneg
    rw [hf_eq]
  · simp only [hAcc, ↓reduceIte, mul_zero, le_rfl]

private lemma cond_expected_constructed_stat_le {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} {N : ℕ} (hN : ValidGraphSize J K δ N)
    (hpos : 0 < (algoMeasureAt J K P Q δ N).real
      {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices})
    (stat : ∀ G : MultiDigraph (Fin N), [Fintype G.Edge] → ℕ) (B : ℝ)
    (hstat : ∀ (nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
      (ec : Fin (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)) → Fin K × Fin J)
      (hAcc : IsAccepted P δ N nc ec)
      (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)))
      (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j))),
      stat (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ⟨nc, ec, σ, τ⟩) =
        stat (step4MultiDigraph hPQ.one_le_left hPQ.one_le_right hN hAcc σ τ))
    (hstep4 : ∀ (nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
      (ec : Fin (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)) → Fin K × Fin J)
      (hAcc : IsAccepted P δ N nc ec),
      (∑ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
        ∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
          (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
            (stat (step4MultiDigraph hPQ.one_le_left hPQ.one_le_right hN hAcc σ τ) : ℝ)) ≤ B) :
    ((∑ ω : algoSampleAt J K P δ N,
        if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
          ((algoPMF P Q (NPrime J K δ N)
            (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)) ω).toReal *
            (stat (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
              P δ N hN ω) : ℝ))
        else 0) /
      (algoMeasureAt J K P Q δ N).real
        {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}) ≤ B := by
  rw [algoMeasureAt_def, algoMeasure_def] at hpos ⊢
  exact cond_expected_accepted_le (M := genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N))
    hpos
    (fun ω ↦ (stat (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω) : ℝ))
    (fun _ _ hAcc σ τ ↦
      (stat (step4MultiDigraph hPQ.one_le_left hPQ.one_le_right hN hAcc σ τ) : ℝ))
    B
    (fun nc ec hAcc σ τ ↦ Nat.cast_inj.mpr (hstat nc ec hAcc σ τ))
    hstep4

/-- **Lemma 5.1 (self-loop conditional expectation bound)**:
For any consistent degree distributions `(P, Q)` and valid graph size `N`, conditional on the
acceptance event $A_N$, the expected number of self-loops in `constructedMultiDigraph` is bounded
above by $K^2 + N K / \max\{1, \mathrm{erratum1SupportMin}\}$. -/
theorem expected_selfLoopCount_cond_accepted_le {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} {N : ℕ} (hN : ValidGraphSize J K δ N)
    (hpos : 0 < (algoMeasureAt J K P Q δ N).real
      {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}) :
    ((∑ ω : algoSampleAt J K P δ N,
        if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
          ((algoPMF P Q (NPrime J K δ N)
            (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)) ω).toReal *
            ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
              P δ N hN ω).selfLoopCount : ℝ))
        else 0) /
      (algoMeasureAt J K P Q δ N).real
        {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}) ≤
      (K : ℝ) ^ 2 +
        (N : ℝ) * (K : ℝ) / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)) :=
  cond_expected_constructed_stat_le hPQ hN hpos
    (fun G _ ↦ G.selfLoopCount)
    ((K : ℝ) ^ 2 +
      (N : ℝ) * (K : ℝ) / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)))
    (fun _ _ hAcc σ τ ↦ constructedMultiDigraph_selfLoopCount_eq_step4
      hPQ.one_le_left hPQ.one_le_right hN hAcc σ τ)
    (fun _ _ hAcc ↦ step4_cond_expected_selfLoop_le
      hPQ.one_le_left hPQ.one_le_right hPQ hN hAcc)

/-- **Lemma 5.1 (multiple-edge conditional expectation bound)**:
For any consistent degree distributions `(P, Q)` and valid graph size `N`, conditional on the
acceptance event $A_N$, the expected number of excess parallel directed edges in
`constructedMultiDigraph` is bounded above by
$2 K^3 + 2 N K^2 / \max\{1, \mathrm{erratum1SupportMin}\}$. -/
theorem expected_multipleEdgeCount_cond_accepted_le {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} {N : ℕ} (hN : ValidGraphSize J K δ N)
    (hpos : 0 < (algoMeasureAt J K P Q δ N).real
      {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}) :
    ((∑ ω : algoSampleAt J K P δ N,
        if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
          ((algoPMF P Q (NPrime J K δ N)
            (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)) ω).toReal *
            ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
              P δ N hN ω).multipleEdgeCount : ℝ))
        else 0) /
      (algoMeasureAt J K P Q δ N).real
        {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}) ≤
      2 * (K : ℝ) ^ 3 +
        2 * (N : ℝ) * (K : ℝ) ^ 2 /
          max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)) :=
  cond_expected_constructed_stat_le hPQ hN hpos
    (fun G _ ↦ G.multipleEdgeCount)
    (2 * (K : ℝ) ^ 3 +
      2 * (N : ℝ) * (K : ℝ) ^ 2 /
        max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)))
    (fun _ _ hAcc σ τ ↦ constructedMultiDigraph_multipleEdgeCount_eq_step4
      hPQ.one_le_left hPQ.one_le_right hN hAcc σ τ)
    (fun _ _ hAcc ↦ step4_cond_expected_multipleEdge_le
      hPQ.one_le_left hPQ.one_le_right hPQ hN hAcc)

/-- **Lemma 5.1**:
For any consistent degree distributions `(P, Q)` and $\delta \in (1/2, 1)$, there exists a constant
$C > 0$ such that for all sufficiently large $N$, the conditional expectation
$\mathbb{E}[S_N + M_N \mid A_N]$ of the total number of self-loops and excess parallel edges
given the acceptance event $A_N$ is bounded above by $C$. -/
theorem exists_expected_selfLoop_add_multipleEdge_le {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ (hN : ValidGraphSize J K δ N),
          0 < (algoMeasureAt J K P Q δ N).real
            {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices} →
          ((∑ ω : algoSampleAt J K P δ N,
              if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
                ((algoPMF P Q (NPrime J K δ N)
                  (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)) ω).toReal *
                  (((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                      P δ N hN ω).selfLoopCount : ℝ) +
                    ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                      P δ N hN ω).multipleEdgeCount : ℝ)))
              else 0) /
            (algoMeasureAt J K P Q δ N).real
              {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}) ≤ C := by
  classical
  obtain ⟨_, C₀, _, hC₀, _, hsupp⟩ := erratum1_support_min_eventually_pos_and_bounded hPQ hδ.2
  refine ⟨(K : ℝ) ^ 2 + 2 * (K : ℝ) ^ 3 + (1 + 2 * (K : ℝ)) * C₀ + 1, by positivity, ?_⟩
  filter_upwards [hsupp] with N hB hN hpos
  have h1 := expected_selfLoopCount_cond_accepted_le hPQ hN hpos
  have h2 := expected_multipleEdgeCount_cond_accepted_le hPQ hN hpos
  set den := (algoMeasureAt J K P Q δ N).real
    {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}
  set p := algoPMF P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N))
  set G := constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  have hsplit : ((∑ ω : algoSampleAt J K P δ N,
        if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
          (p ω).toReal * (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ))
        else 0) / den) =
      ((∑ ω : algoSampleAt J K P δ N,
          if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
            (p ω).toReal * ((G ω).selfLoopCount : ℝ)
          else 0) / den) +
        ((∑ ω : algoSampleAt J K P δ N,
          if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
            (p ω).toReal * ((G ω).multipleEdgeCount : ℝ)
          else 0) / den) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    refine congrArg (· / den) (Finset.sum_congr rfl fun ω _ ↦ ?_)
    by_cases h : IsAccepted P δ N ω.nodeChoices ω.edgeChoices
    · simp only [h, ↓reduceIte, mul_add]
    · simp only [h, ↓reduceIte, add_zero]
  have hB2 :
      2 * (N : ℝ) * (K : ℝ) ^ 2 /
        max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)) ≤ 2 * (K : ℝ) * C₀ := by
    have heq :
        2 * (N : ℝ) * (K : ℝ) ^ 2 /
          max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)) =
        (2 * (K : ℝ)) *
          ((N : ℝ) * (K : ℝ) /
            max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))) := by
      ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hB (by positivity)
  rw [hsplit]; have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K; nlinarith

/-- Convergence in probability of $(S_N + M_N) / N$ to $0$ as $N \to \infty$ for any consistent
degree distributions `(P, Q)` and $\delta \in (1/2, 1)$. -/
theorem tendsto_prob_selfLoop_add_multipleEdge_div_natCast_gt {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | ε ≤
            (((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).selfLoopCount : ℝ) +
              ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).multipleEdgeCount : ℝ)) / (N : ℝ)}
      else 0) atTop (nhds 0) := by
  classical
  obtain ⟨C, hC, hev_C⟩ := exists_expected_selfLoop_add_multipleEdge_le hPQ hδ
  have hacc_pos : ∀ᶠ N : ℕ in atTop,
      0 < (algoMeasureAt J K P Q δ N).real {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices} :=
    (tendsto_order.mp (tendsto_prob_isAccepted hPQ hδ)).1 0 zero_lt_one
  have hlim : Tendsto (fun N : ℕ ↦
      (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
      (C / ε) * (N : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_prob_not_isAccepted hPQ hδ).add
      ((tendsto_natCast_rpow_neg_atTop zero_lt_one).const_mul (C / ε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ by
      split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl]) ?_
  filter_upwards [eventually_validGraphSize J K hδ.2, hev_C, hacc_pos,
    Filter.eventually_ge_atTop 1] with N hN hCN hpos hN1
  rw [dite_eq_left hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set μ := algoMeasureAt J K P Q δ N
  set p := algoPMF P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N))
  set G := constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  let A : Set (algoSampleAt J K P δ N) := {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}
  let E : Set (algoSampleAt J K P δ N) :=
    {ω | ε ≤ (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) / (N : ℝ)}
  have hsub : E ⊆ {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} ∪ (A ∩ E) := fun ω hω ↦ by
    by_cases hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices
    · exact Set.mem_union_right _ ⟨hAcc, hω⟩
    · exact Set.mem_union_left _ hAcc
  have hmarkov : μ.real (A ∩ E) ≤ (C / ε) * (N : ℝ) ^ (-(1 : ℝ)) := by
    have hsum_AE : μ.real (A ∩ E) =
        ∑ ω : algoSampleAt J K P δ N,
          if IsAccepted P δ N ω.nodeChoices ω.edgeChoices ∧ ω ∈ E then (p ω).toReal else 0 := by
      change (algoMeasureAt J K P Q δ N).real (A ∩ E) = _
      rw [algoMeasureAt_def, algoMeasure_def, pmf_measureReal_eq_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun _ _ ↦ rfl
    have hmul_le : (ε * (N : ℝ)) * μ.real (A ∩ E) ≤
        ∑ ω : algoSampleAt J K P δ N,
          if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
            (p ω).toReal * (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ))
          else 0 := by
      rw [hsum_AE, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices
      · by_cases hE : ω ∈ E
        · simp only [hAcc, hE, and_self, ↓reduceIte]
          have hle : ε * (N : ℝ) ≤
              (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) :=
            (le_div_iff₀ hNpos).mp hE
          calc
            (ε * (N : ℝ)) * (p ω).toReal = (p ω).toReal * (ε * (N : ℝ)) := by ring
            _ ≤ (p ω).toReal * (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) :=
                mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
        · simp only [hAcc, hE, and_false, ↓reduceIte, mul_zero]; positivity
      · simp only [hAcc, false_and, ↓reduceIte, mul_zero, le_rfl]
    have hC_mul : (∑ ω : algoSampleAt J K P δ N,
        if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
          (p ω).toReal * (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ))
        else 0) ≤ C := by
      have h1 := (div_le_iff₀ hpos).mp (hCN hN hpos)
      have hA1 : μ.real A ≤ 1 := by
        rw [MeasureTheory.measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using MeasureTheory.prob_le_one)
      nlinarith
    have hbound : μ.real (A ∩ E) ≤ C / (ε * (N : ℝ)) :=
      (le_div_iff₀' (by positivity)).mpr (hmul_le.trans hC_mul)
    refine hbound.trans_eq ?_
    rw [Real.rpow_neg_one]; field_simp [hε.ne', hNpos.ne']
  calc
    μ.real E ≤ μ.real ({ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} ∪ (A ∩ E)) :=
      MeasureTheory.measureReal_mono hsub
    _ ≤ μ.real {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} + μ.real (A ∩ E) :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ μ.real {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
          (C / ε) * (N : ℝ) ^ (-(1 : ℝ)) :=
      add_le_add_right hmarkov _

/-- Convergence in probability of $(S_N + M_N) / \mathcal{E}$ to $0$ as $N \to \infty$ for any
consistent degree distributions `(P, Q)` and $\delta \in (1/2, 1)$. -/
theorem tendsto_prob_selfLoop_add_multipleEdge_div_edgeCount_gt {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | ε ≤
            (((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).selfLoopCount : ℝ) +
              ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).multipleEdgeCount : ℝ)) /
              ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).edgeCount : ℝ)}
      else 0) atTop (nhds 0) := by
  classical
  set z := meanOutDegree P
  have hz : 0 < z := hPQ.meanOutDegree_pos
  let ε' : ℝ := ε * z / 2
  have hε' : 0 < ε' := by positivity
  have hhalf : ∀ᶠ N : ℕ in atTop, (N : ℝ) / 2 ≤ (NDoublePrime J K δ N : ℝ) := by
    have hev := (tendsto_order.mp (tendsto_sub_NPrime_div_natCast J K hδ.2)).2 (1 / 2) (by norm_num)
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hlt hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hNpos] at hlt
    have hsub : ((N - NPrime J K δ N : ℕ) : ℝ) = (N : ℝ) - (NPrime J K δ N : ℝ) :=
      Nat.cast_sub (NPrime_le J K δ N)
    have hnd : (NPrime J K δ N : ℝ) ≤ (NDoublePrime J K δ N : ℝ) := by
      rw [NDoublePrime_def, Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ((N : ℝ) ^ δ))]
    linarith
  have hlim : Tendsto (fun N : ℕ ↦
      (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
      if hN : ValidGraphSize J K δ N then
        (algoMeasureAt J K P Q δ N).real
          {ω | ε' ≤
            (((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).selfLoopCount : ℝ) +
              ((constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right
                P δ N hN ω).multipleEdgeCount : ℝ)) / (N : ℝ)}
      else 0) atTop (nhds 0) := by
    simpa using (tendsto_prob_not_isAccepted hPQ hδ).add
      (tendsto_prob_selfLoop_add_multipleEdge_div_natCast_gt hPQ hδ hε')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ by
      split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl]) ?_
  filter_upwards [eventually_validGraphSize J K hδ.2, hhalf, Filter.eventually_ge_atTop 1]
    with N hN hND hN1
  simp only [hN, ↓reduceDIte]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set μ := algoMeasureAt J K P Q δ N
  set G := constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN
  let E₁ : Set (algoSampleAt J K P δ N) :=
    {ω | ε ≤ (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) /
      ((G ω).edgeCount : ℝ)}
  let E₂ : Set (algoSampleAt J K P δ N) :=
    {ω | ε' ≤ (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) / (N : ℝ)}
  have hsub : E₁ ⊆ {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} ∪ E₂ := fun ω hω ↦ by
    by_cases hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices
    · refine Set.mem_union_right _ ?_
      simp only [E₂, Set.mem_ofPred_eq]
      have hedge_ge : (z / 2) * (N : ℝ) ≤ ((G ω).edgeCount : ℝ) := by
        have hstep : genEdgeCount z (NDoublePrime J K δ N) ≤ (G ω).edgeCount := by
          rw [constructedMultiDigraph_edgeCount_eq_step2 hPQ.one_le_left hPQ.one_le_right hN hAcc]
          exact le_step2EdgeCount ω.edgeChoices
        have hstepR : (genEdgeCount z (NDoublePrime J K δ N) : ℝ) ≤ ((G ω).edgeCount : ℝ) :=
          Nat.cast_le.mpr hstep
        have hceil : z * (NDoublePrime J K δ N : ℝ) ≤
            (genEdgeCount z (NDoublePrime J K δ N) : ℝ) := le_genEdgeCount z _
        nlinarith
      have hedge_pos : (0 : ℝ) < ((G ω).edgeCount : ℝ) := by
        have hzn : (0 : ℝ) < (z / 2) * (N : ℝ) := by positivity
        linarith
      have hnum : ε * ((G ω).edgeCount : ℝ) ≤
          (((G ω).selfLoopCount : ℝ) + ((G ω).multipleEdgeCount : ℝ)) :=
        (le_div_iff₀ hedge_pos).mp hω
      rw [le_div_iff₀ hNpos]
      have hmul : ε' * (N : ℝ) ≤ ε * ((G ω).edgeCount : ℝ) := by dsimp [ε']; nlinarith
      exact hmul.trans hnum
    · exact Set.mem_union_left _ hAcc
  calc
    μ.real E₁ ≤ μ.real ({ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} ∪ E₂) :=
      MeasureTheory.measureReal_mono hsub
    _ ≤ μ.real {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} + μ.real E₂ :=
      MeasureTheory.measureReal_union_le _ _

end ExpectedLoopsAndMultiEdges

section ErasurePerturbation

private lemma abs_card_sub_card_le_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    |(A.card : ℝ) - (B.card : ℝ)| ≤ ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
  have hA : A.card = (A ∩ B).card + (A \ B).card := (Finset.card_inter_add_card_sdiff A B).symm
  have hB : B.card = (B ∩ A).card + (B \ A).card := (Finset.card_inter_add_card_sdiff B A).symm
  rw [Finset.inter_comm] at hB
  rw [hA, hB, Nat.cast_add, Nat.cast_add]
  have heq : (((A ∩ B).card : ℝ) + ((A \ B).card : ℝ)) -
      (((A ∩ B).card : ℝ) + ((B \ A).card : ℝ)) =
      ((A \ B).card : ℝ) - ((B \ A).card : ℝ) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])

private lemma sum_card_le_of_pairwiseDisjoint_subset {ι α : Type*}
    (I : Finset ι) (S : ι → Finset α) (M : Finset α)
    (hsub : ∀ i ∈ I, S i ⊆ M)
    (hdisj : ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) :
    ∑ i ∈ I, (S i).card ≤ M.card := by
  classical
  rw [← Finset.card_biUnion (fun i₁ hi₁ i₂ hi₂ hne ↦ hdisj i₁ hi₁ i₂ hi₂ hne)]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

/-- The number of vertices whose bi-degree node type changes when self-loops and excess
parallel edges are erased is at most `G.selfLoopCount + 2 * G.multipleEdgeCount`. -/
theorem card_modified_nodeType_le {N : ℕ} (G : MultiDigraph (Fin N)) [Fintype G.Edge] :
    (Finset.univ.filter fun v : Fin N ↦
      (G.erase.inDegree v, G.erase.outDegree v) ≠ G.nodeType v).card ≤
      G.selfLoopCount + 2 * G.multipleEdgeCount := by
  have h1 : ∀ v : Fin N, (G.erase.inDegree v, G.erase.outDegree v) ≠ G.nodeType v →
      1 ≤ G.selfLoopCountAt v + G.inMultipleEdgeCount v + G.outMultipleEdgeCount v := by
    intro v hv
    rw [MultiDigraph.nodeType_def, ne_eq, Prod.mk.injEq, not_and_or,
      G.erase_inDegree_eq_iff, G.erase_outDegree_eq_iff] at hv
    omega
  calc
    (Finset.univ.filter fun v : Fin N ↦
        (G.erase.inDegree v, G.erase.outDegree v) ≠ G.nodeType v).card
        = ∑ v : Fin N,
            if (G.erase.inDegree v, G.erase.outDegree v) ≠ G.nodeType v then 1 else 0 := by
          rw [Finset.card_filter]
    _ ≤ ∑ v : Fin N,
          (G.selfLoopCountAt v + G.inMultipleEdgeCount v + G.outMultipleEdgeCount v) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs with hv
          · exact h1 v hv
          · exact Nat.zero_le _
    _ = G.selfLoopCount + 2 * G.multipleEdgeCount := by
          simp only [Finset.sum_add_distrib, G.sum_selfLoopCountAt_eq,
            G.sum_inMultipleEdgeCount_eq, G.sum_outMultipleEdgeCount_eq]
          omega

/-- Total $L^1$ perturbation of node-type counts under erasure of self-loops and parallel edges. -/
theorem sum_abs_erasedNodeTypeCount_sub_le {N J K : ℕ} (G : MultiDigraph (Fin N)) [Fintype G.Edge] :
    ∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
      |(G.erasedNodeTypeCount j.val k.val : ℝ) - (G.nodeTypeCount j.val k.val : ℝ)| ≤
      2 * ((G.selfLoopCount + 2 * G.multipleEdgeCount : ℕ) : ℝ) := by
  let M_node : Finset (Fin N) :=
    Finset.univ.filter fun v : Fin N ↦ (G.erase.inDegree v, G.erase.outDegree v) ≠ G.nodeType v
  let A : Fin (J + 1) × Fin (K + 1) → Finset (Fin N) := fun p ↦
    Finset.univ.filter fun v : Fin N ↦
      (G.erase.inDegree v, G.erase.outDegree v) = (p.1.val, p.2.val)
  let B : Fin (J + 1) × Fin (K + 1) → Finset (Fin N) := fun p ↦
    Finset.univ.filter fun v : Fin N ↦ G.nodeType v = (p.1.val, p.2.val)
  have hcell : ∀ (j : Fin (J + 1)) (k : Fin (K + 1)),
      |(G.erasedNodeTypeCount j.val k.val : ℝ) - (G.nodeTypeCount j.val k.val : ℝ)| ≤
        (((A (j, k) \ B (j, k)).card : ℝ) + ((B (j, k) \ A (j, k)).card : ℝ)) := by
    intro j k
    rw [MultiDigraph.erasedNodeTypeCount_def, MultiDigraph.nodeTypeCount_def]
    exact abs_card_sub_card_le_sdiff (A (j, k)) (B (j, k))
  have hsumAB : ∑ p : Fin (J + 1) × Fin (K + 1), (A p \ B p).card ≤ M_node.card := by
    refine sum_card_le_of_pairwiseDisjoint_subset Finset.univ (fun p ↦ A p \ B p) M_node
      (fun p _ v hv ↦ ?_) (fun p₁ _ p₂ _ hne ↦ ?_)
    · simp only [A, B, M_node, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv ⊢
      exact fun h ↦ hv.2 (h.symm.trans hv.1)
    · rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have heq := hv₁.1.symm.trans hv₂.1
      rw [Prod.mk.injEq] at heq
      exact hne (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
  have hsumBA : ∑ p : Fin (J + 1) × Fin (K + 1), (B p \ A p).card ≤ M_node.card := by
    refine sum_card_le_of_pairwiseDisjoint_subset Finset.univ (fun p ↦ B p \ A p) M_node
      (fun p _ v hv ↦ ?_) (fun p₁ _ p₂ _ hne ↦ ?_)
    · simp only [A, B, M_node, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv ⊢
      exact fun h ↦ hv.2 (h.trans hv.1)
    · rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have heq := hv₁.1.symm.trans hv₂.1
      rw [Prod.mk.injEq] at heq
      exact hne (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
  have hmodR : (M_node.card : ℝ) ≤ ((G.selfLoopCount + 2 * G.multipleEdgeCount : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_modified_nodeType_le G)
  calc
    ∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
        |(G.erasedNodeTypeCount j.val k.val : ℝ) - (G.nodeTypeCount j.val k.val : ℝ)|
        ≤ ∑ j : Fin (J + 1), ∑ k : Fin (K + 1),
            (((A (j, k) \ B (j, k)).card : ℝ) + ((B (j, k) \ A (j, k)).card : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hcell j k
    _ = ((∑ p : Fin (J + 1) × Fin (K + 1), (A p \ B p).card : ℕ) : ℝ) +
          ((∑ p : Fin (J + 1) × Fin (K + 1), (B p \ A p).card : ℕ) : ℝ) := by
          simp only [Finset.sum_add_distrib, ← Fintype.sum_prod_type', Nat.cast_sum]
    _ ≤ (M_node.card : ℝ) + (M_node.card : ℝ) :=
          add_le_add (Nat.cast_le.mpr hsumAB) (Nat.cast_le.mpr hsumBA)
    _ ≤ 2 * ((G.selfLoopCount + 2 * G.multipleEdgeCount : ℕ) : ℝ) := by linarith

/-- The finite set of directed arcs `(u, v)` present in `G.erase`. -/
noncomputable def MultiDigraph.erasedArcFinset {V : Type*} [Fintype V]
    (G : MultiDigraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p : V × V ↦ G.erase.Adj p.1 p.2

/-- Membership characterization for `MultiDigraph.erasedArcFinset`. -/
lemma mem_erasedArcFinset_iff {V : Type*} [Fintype V] (G : MultiDigraph V) (p : V × V) :
    p ∈ G.erasedArcFinset ↔ G.erase.Adj p.1 p.2 := by
  classical
  simp [MultiDigraph.erasedArcFinset]

/-- Cardinality of `MultiDigraph.erasedArcFinset` equals `G.erasedEdgeCount`. -/
lemma card_erasedArcFinset {V : Type*} [Fintype V] (G : MultiDigraph V) :
    G.erasedArcFinset.card = G.erasedEdgeCount := by
  classical
  rw [MultiDigraph.erasedEdgeCount_def, G.erase.arcCount_eq_card_filter]
  refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
  simp [mem_erasedArcFinset_iff]

private lemma exists_edge_of_mem_erasedArcFinset {N : ℕ} (G : MultiDigraph (Fin N))
    {a : Fin N × Fin N} (ha : a ∈ G.erasedArcFinset) :
    ∃ e : G.Edge, G.src e = a.1 ∧ G.tgt e = a.2 := by
  rw [mem_erasedArcFinset_iff, G.erase_adj] at ha
  exact ha.2

private noncomputable def erasedArcRep {N : ℕ} (G : MultiDigraph (Fin N))
    (a : G.erasedArcFinset) : G.Edge :=
  Classical.choose (exists_edge_of_mem_erasedArcFinset G a.2)

private lemma erasedArcRep_src {N : ℕ} (G : MultiDigraph (Fin N))
    (a : G.erasedArcFinset) : G.src (erasedArcRep G a) = a.1.1 :=
  (Classical.choose_spec (exists_edge_of_mem_erasedArcFinset G a.2)).1

private lemma erasedArcRep_tgt {N : ℕ} (G : MultiDigraph (Fin N))
    (a : G.erasedArcFinset) : G.tgt (erasedArcRep G a) = a.1.2 :=
  (Classical.choose_spec (exists_edge_of_mem_erasedArcFinset G a.2)).2

private lemma erasedArcRep_injective {N : ℕ} (G : MultiDigraph (Fin N)) :
    Function.Injective (erasedArcRep G) := by
  intro a b h
  ext1
  exact Prod.ext
    ((erasedArcRep_src G a).symm.trans ((congrArg G.src h).trans (erasedArcRep_src G b)))
    ((erasedArcRep_tgt G a).symm.trans ((congrArg G.tgt h).trans (erasedArcRep_tgt G b)))

private noncomputable def keptEdgeFinset {N : ℕ} (G : MultiDigraph (Fin N)) :
    Finset G.Edge := by
  classical
  exact Finset.univ.image (erasedArcRep G)

private lemma card_keptEdgeFinset {N : ℕ} (G : MultiDigraph (Fin N)) :
    (keptEdgeFinset G).card = G.erasedEdgeCount := by
  classical
  have himg : (keptEdgeFinset G).card = (Finset.univ.image (erasedArcRep G)).card :=
    congrArg Finset.card (Finset.ext fun e ↦ by simp [keptEdgeFinset])
  rw [himg, Finset.card_image_of_injective _ (erasedArcRep_injective G),
    Finset.card_univ, Fintype.card_coe, card_erasedArcFinset]

private lemma card_filter_not_keptEdgeFinset {N : ℕ} (G : MultiDigraph (Fin N))
    [Fintype G.Edge] [DecidableEq G.Edge] :
    (Finset.univ.filter fun e : G.Edge ↦ e ∉ keptEdgeFinset G).card =
      G.selfLoopCount + G.multipleEdgeCount := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G.Edge)) (p := fun e ↦ e ∈ keptEdgeFinset G)
  have hkept : (Finset.univ.filter fun e : G.Edge ↦ e ∈ keptEdgeFinset G) = keptEdgeFinset G := by
    ext e; simp
  rw [hkept, card_keptEdgeFinset, Finset.card_univ, ← MultiDigraph.edgeCount_def,
    G.edgeCount_eq_erasedEdgeCount_add] at hsum
  omega

private lemma erasedEdgeTypeCount_eq_card_erasedArcFinset {V : Type*} [Fintype V]
    (G : MultiDigraph V) (k j : ℕ) :
    G.erasedEdgeTypeCount k j =
      (G.erasedArcFinset.filter fun a : V × V ↦
        (G.erase.outDegree a.1, G.erase.inDegree a.2) = (k, j)).card := by
  classical
  rw [MultiDigraph.erasedEdgeTypeCount_def]
  refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
  simp [mem_erasedArcFinset_iff]

private lemma erasedEdgeTypeCount_eq_card_kept {N : ℕ} (G : MultiDigraph (Fin N))
    (k j : ℕ) :
    G.erasedEdgeTypeCount k j =
      ((keptEdgeFinset G).filter fun e : G.Edge ↦
        (G.erase.outDegree (G.src e), G.erase.inDegree (G.tgt e)) = (k, j)).card := by
  classical
  rw [erasedEdgeTypeCount_eq_card_erasedArcFinset]
  let S_fin : Finset (Fin N × Fin N) := G.erasedArcFinset.filter fun a : Fin N × Fin N ↦
    (G.erase.outDegree a.1, G.erase.inDegree a.2) = (k, j)
  let T_fin : Finset G.Edge := (keptEdgeFinset G).filter fun e : G.Edge ↦
    (G.erase.outDegree (G.src e), G.erase.inDegree (G.tgt e)) = (k, j)
  change S_fin.card = T_fin.card
  refine Finset.card_bij
    (fun (a : Fin N × Fin N) (ha : a ∈ S_fin) ↦
      erasedArcRep G ⟨a, (Finset.mem_filter.mp ha).1⟩)
    (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (erasedArcRep_injective G h))
    (fun e he ↦ ?_)
  · have ha' := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨by simp [keptEdgeFinset], ?_⟩
    rw [erasedArcRep_src, erasedArcRep_tgt]
    exact ha'.2
  · have he' := Finset.mem_filter.mp he
    have hmem : e ∈ Finset.univ.image (erasedArcRep G) := by
      simpa [keptEdgeFinset] using he'.1
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hmem
    refine ⟨a.1, Finset.mem_filter.mpr ⟨a.2, ?_⟩, rfl⟩
    rw [← erasedArcRep_src G a, ← erasedArcRep_tgt G a]
    exact he'.2

private lemma card_modified_keptEdge_le {N J K : ℕ} (G : MultiDigraph (Fin N)) [Fintype G.Edge]
    (hdeg : ∀ v : Fin N, G.inDegree v ≤ J ∧ G.outDegree v ≤ K) :
    ((keptEdgeFinset G).filter fun e : G.Edge ↦
      (G.erase.outDegree (G.src e), G.erase.inDegree (G.tgt e)) ≠ G.edgeType e).card ≤
      (K + J) * (G.selfLoopCount + G.multipleEdgeCount) := by
  classical
  let M_edge : Finset G.Edge := (keptEdgeFinset G).filter fun e : G.Edge ↦
    (G.erase.outDegree (G.src e), G.erase.inDegree (G.tgt e)) ≠ G.edgeType e
  let V_out : Finset (Fin N) :=
    Finset.univ.filter fun u : Fin N ↦ G.erase.outDegree u ≠ G.outDegree u
  let V_in : Finset (Fin N) :=
    Finset.univ.filter fun v : Fin N ↦ G.erase.inDegree v ≠ G.inDegree v
  have hsub : M_edge ⊆ (Finset.univ.filter fun e : G.Edge ↦ G.src e ∈ V_out) ∪
      (Finset.univ.filter fun e : G.Edge ↦ G.tgt e ∈ V_in) := by
    intro e he
    have hne := (Finset.mem_filter.mp he).2
    rw [MultiDigraph.edgeType_def, ne_eq, Prod.mk.injEq, not_and_or] at hne
    rcases hne with ho | hi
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
      · refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
        simp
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
  have hin_edges : (Finset.univ.filter fun e : G.Edge ↦ G.tgt e ∈ V_in).card ≤ V_in.card * J := by
    have hfib : (Finset.univ.filter fun e : G.Edge ↦ G.tgt e ∈ V_in).card =
        ∑ v ∈ V_in, G.inDegree v := by
      simp_rw [MultiDigraph.inDegree_def]
      rw [← Finset.card_biUnion]
      · refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
        simp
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

/-- Total $L^1$ perturbation of edge-type counts under erasure of self-loops and parallel edges
when all vertex degrees are bounded by `(J, K)`. -/
theorem sum_abs_erasedEdgeTypeCount_sub_le {N J K : ℕ} (G : MultiDigraph (Fin N)) [Fintype G.Edge]
    (hdeg : ∀ v : Fin N, G.inDegree v ≤ J ∧ G.outDegree v ≤ K) :
    ∑ k : Fin K, ∑ j : Fin J,
      |(G.erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
        (G.edgeTypeCount (k.val + 1) (j.val + 1) : ℝ)| ≤
      ((1 + 2 * K + 2 * J : ℕ) : ℝ) * ((G.selfLoopCount + G.multipleEdgeCount : ℕ) : ℝ) := by
  classical
  let Kept := keptEdgeFinset G
  let Erased : Finset G.Edge := Finset.univ.filter fun e : G.Edge ↦ e ∉ Kept
  let M_edge : Finset G.Edge := Kept.filter fun e : G.Edge ↦
    (G.erase.outDegree (G.src e), G.erase.inDegree (G.tgt e)) ≠ G.edgeType e
  let A : Fin K × Fin J → Finset G.Edge := fun p ↦
    Kept.filter fun e : G.Edge ↦
      (G.erase.outDegree (G.src e), G.erase.inDegree (G.tgt e)) = (p.1.val + 1, p.2.val + 1)
  let B : Fin K × Fin J → Finset G.Edge := fun p ↦
    Kept.filter fun e : G.Edge ↦ G.edgeType e = (p.1.val + 1, p.2.val + 1)
  let E_del : Fin K × Fin J → Finset G.Edge := fun p ↦
    Erased.filter fun e : G.Edge ↦ G.edgeType e = (p.1.val + 1, p.2.val + 1)
  have hcell : ∀ (k : Fin K) (j : Fin J),
      |(G.erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
        (G.edgeTypeCount (k.val + 1) (j.val + 1) : ℝ)| ≤
        ((E_del (k, j)).card : ℝ) + ((A (k, j) \ B (k, j)).card : ℝ) +
          ((B (k, j) \ A (k, j)).card : ℝ) := by
    intro k j
    rw [erasedEdgeTypeCount_eq_card_kept, MultiDigraph.edgeTypeCount_def]
    have hsplit : (Finset.univ.filter fun e : G.Edge ↦
        G.edgeType e = (k.val + 1, j.val + 1)).card =
        (B (k, j)).card + (E_del (k, j)).card := by
      have huniv : (Finset.univ : Finset G.Edge) = Kept ∪ Erased := by
        ext e; simp [Erased]; tauto
      have hdisj : Disjoint Kept Erased := by
        rw [Finset.disjoint_left]
        intro e heK heE
        exact (Finset.mem_filter.mp heE).2 heK
      rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hsplit, Nat.cast_add]
    have hdiff : ((A (k, j)).card : ℝ) - (((B (k, j)).card : ℝ) + ((E_del (k, j)).card : ℝ)) =
        (((A (k, j)).card : ℝ) - ((B (k, j)).card : ℝ)) - ((E_del (k, j)).card : ℝ) := by ring
    rw [hdiff]
    have h1 := abs_sub (((A (k, j)).card : ℝ) - ((B (k, j)).card : ℝ)) ((E_del (k, j)).card : ℝ)
    have h2 := abs_card_sub_card_le_sdiff (A (k, j)) (B (k, j))
    have hnn : (0 : ℝ) ≤ ((E_del (k, j)).card : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonneg hnn] at h1
    linarith
  have hsumE : ∑ p : Fin K × Fin J, (E_del p).card ≤ Erased.card := by
    refine sum_card_le_of_pairwiseDisjoint_subset Finset.univ E_del Erased
      (fun p _ e he ↦ (Finset.mem_filter.mp he).1) (fun p₁ _ p₂ _ hne ↦ ?_)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have heq := (Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2
    rw [Prod.mk.injEq] at heq
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hsumAB : ∑ p : Fin K × Fin J, (A p \ B p).card ≤ M_edge.card := by
    refine sum_card_le_of_pairwiseDisjoint_subset Finset.univ (fun p ↦ A p \ B p) M_edge
      (fun p _ e he ↦ ?_) (fun p₁ _ p₂ _ hne ↦ ?_)
    · simp only [A, B, M_edge, Finset.mem_sdiff, Finset.mem_filter] at he ⊢
      exact ⟨he.1.1, fun h ↦ he.2 ⟨he.1.1, h.symm.trans he.1.2⟩⟩
    · rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [A, Finset.mem_sdiff, Finset.mem_filter] at he₁ he₂
      have heq := he₁.1.2.symm.trans he₂.1.2
      rw [Prod.mk.injEq] at heq
      exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hsumBA : ∑ p : Fin K × Fin J, (B p \ A p).card ≤ M_edge.card := by
    refine sum_card_le_of_pairwiseDisjoint_subset Finset.univ (fun p ↦ B p \ A p) M_edge
      (fun p _ e he ↦ ?_) (fun p₁ _ p₂ _ hne ↦ ?_)
    · simp only [A, B, M_edge, Finset.mem_sdiff, Finset.mem_filter] at he ⊢
      exact ⟨he.1.1, fun h ↦ he.2 ⟨he.1.1, h.trans he.1.2⟩⟩
    · rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [B, Finset.mem_sdiff, Finset.mem_filter] at he₁ he₂
      have heq := he₁.1.2.symm.trans he₂.1.2
      rw [Prod.mk.injEq] at heq
      exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hErasedR : (Erased.card : ℝ) = ((G.selfLoopCount + G.multipleEdgeCount : ℕ) : ℝ) := by
    exact_mod_cast card_filter_not_keptEdgeFinset G
  have hModR : (M_edge.card : ℝ) ≤
      ((K + J : ℕ) : ℝ) * ((G.selfLoopCount + G.multipleEdgeCount : ℕ) : ℝ) := by
    exact_mod_cast card_modified_keptEdge_le G hdeg
  calc
    ∑ k : Fin K, ∑ j : Fin J,
        |(G.erasedEdgeTypeCount (k.val + 1) (j.val + 1) : ℝ) -
          (G.edgeTypeCount (k.val + 1) (j.val + 1) : ℝ)|
        ≤ ∑ k : Fin K, ∑ j : Fin J,
            (((E_del (k, j)).card : ℝ) + ((A (k, j) \ B (k, j)).card : ℝ) +
              ((B (k, j) \ A (k, j)).card : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hcell k j
    _ = ((∑ p : Fin K × Fin J, (E_del p).card : ℕ) : ℝ) +
          ((∑ p : Fin K × Fin J, (A p \ B p).card : ℕ) : ℝ) +
          ((∑ p : Fin K × Fin J, (B p \ A p).card : ℕ) : ℝ) := by
          simp only [Finset.sum_add_distrib, ← Fintype.sum_prod_type', Nat.cast_sum]
    _ ≤ (Erased.card : ℝ) + (M_edge.card : ℝ) + (M_edge.card : ℝ) :=
          add_le_add (add_le_add (Nat.cast_le.mpr hsumE) (Nat.cast_le.mpr hsumAB))
            (Nat.cast_le.mpr hsumBA)
    _ ≤ ((1 + 2 * K + 2 * J : ℕ) : ℝ) * ((G.selfLoopCount + G.multipleEdgeCount : ℕ) : ℝ) := by
          push_cast at hErasedR hModR ⊢
          linarith

end ErasurePerturbation

end Papers.arxiv_1510_00575
