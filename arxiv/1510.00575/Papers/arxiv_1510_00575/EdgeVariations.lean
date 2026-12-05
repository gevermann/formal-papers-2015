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

public import Papers.arxiv_1510_00575.Algorithm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variations of Edge-Types (Appendix A)

This module formalizes the deterministic and algebraic components of Appendix A
(*Variations of edge-types*) of *Construction of Directed Assortative Configuration Graphs*
(`arXiv:1510.00575v2` by Philippe Deprez and Mario V. Wüthrich), where the type of a directed edge
$e = \langle v, w \rangle$ is defined by the pair of out-degrees
$(k_e, k'_e) = (\mathrm{deg}^+(v), \mathrm{deg}^+(w)) \in \{1, \ldots, K\} \times \{0, \ldots, K\}$:

1. **Out-out edge types and consistency (Eq. (A.1))**: `MultiDigraph.outOutEdgeType`,
   `MultiDigraph.outOutEdgeTypeCount`, left and right marginals `varLeftMarginalQ`,
   `varRightMarginalQ`, right node-degree weighted probability `varRightNodeProb`, consistency
   predicate `SatisfiesVarA1`, positivity of mean out-degree, equality of mean in- and out-degrees,
   and an explicit non-vacuity witness `exists_satisfiesVarA1`.
2. **Repaired integer buffer decomposition and Step 1 acceptance**: `varNPrime`,
   `VarValidGraphSize`, `eventually_varValidGraphSize`, `varNDoublePrime`, Step 1 statistics
   `varNLeft`, `varEdgeOutRaw`, `varELeft`, `varNRight`, `varEdgeInRaw`, `varERight`, the
   acceptance event `VarIsAccepted`, domination bounds, and Step 2–3 node and edge budget bounds.
3. **Modified Steps 2–4 multigraph construction**: explicit multigraph construction
   `varStep4MultiDigraph` and `varConstructedMultiDigraph` preserving exact vertex node-types
   and out-out edge-types on `VarIsAccepted`, together with the sample space `VarAlgoSample`.

## Main declarations

- `MultiDigraph.outOutEdgeType`, `MultiDigraph.outOutEdgeTypeCount`,
  `MultiDigraph.sum_outOutEdgeTypeCount_eq_edgeCount`
- `varLeftMarginalQ`, `varRightMarginalQ`, `varRightNodeProb`, `SatisfiesVarA1`,
  `sum_varRightNodeProb_eq`, `SatisfiesVarA1.meanOutDegree_pos`, `SatisfiesVarA1.meanInDegree_eq`,
  `exists_satisfiesVarA1`
- `varNPrime`, `VarValidGraphSize`, `eventually_varValidGraphSize`, `varNDoublePrime`, `varNLeft`,
  `varEdgeOutRaw`, `varELeft`, `varNRight`, `varEdgeInRaw`, `varERight`, `VarIsAccepted`
- `varRemOutAt`, `varStep2EdgeCount`, `varStep2LeftCount`, `varStep2RightCount`,
  `varStep2EdgeType`, `varStep3BufferCount`, `varStep3OutDeg`, `varStep3InDeg`
- `varStep4MultiDigraph`, `VarAlgoSample`, `varConstructedMultiDigraph`

## Source correspondence

- `Final.tex`, Appendix A:
  - Out-out edge types $(k_e, k'_e)$ and consistency condition Eq. (A.1).
  - Modified Step 1–4 algorithm, acceptance event $A_N$, and Step 2–3 node/edge bounds.

## Implementation notes

- In `Final.tex` (Appendix A, line 1849), $N = N' + 2(1 + z)\lceil N^\delta \rceil + K^2$ is not an
  integer when $2(1 + z)\lceil N^\delta \rceil \notin \mathbb{Z}$, and in line 1936 the Step 2–3
  added-node bound misses a factor of $2$ in $\sum_{k'=0}^K 2(e_{k'}^r - n_{k'}^r) \le
  4 z \lceil N^\delta \rceil$ (stating $2 z \lceil N^\delta \rceil$). We use the repaired integer
  decomposition $N = N' + 2\lceil N^\delta \rceil + 4\lceil z \lceil N^\delta \rceil \rceil + K^2$
  (`varNPrime`), so `varStep3BufferCount ≤ N - varNPrime` holds unconditionally on `VarIsAccepted`.
- In `Final.tex` (Appendix A, line 1947), the Step 2–3 added-edge bound similarly carries a factor
  of $2$ in $K^2 + 2 z K \lceil N^\delta \rceil$ (`VarIsAccepted.step3_edge_budget_le_real`,
  `VarIsAccepted.step3_edge_budget_le`).
-/

@[expose] public section

open Finset Filter
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_1510_00575

section OutOutEdgeTypesAndConsistency

namespace MultiDigraph

/-- The out-out edge type `(outDegree (src e), outDegree (tgt e))` of a directed edge `e` in `G`,
representing $(k_e, k'_e)$ from Appendix A. -/
def outOutEdgeType {V : Type*} [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge]
    (e : G.Edge) : ℕ × ℕ := (G.outDegree (G.src e), G.outDegree (G.tgt e))

/-- Unfolding formula for `MultiDigraph.outOutEdgeType`. -/
lemma outOutEdgeType_def {V : Type*} [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge]
    (e : G.Edge) : G.outOutEdgeType e = (G.outDegree (G.src e), G.outDegree (G.tgt e)) := rfl

/-- The number of directed edges of out-out edge type `(k, k')` in `G`. -/
def outOutEdgeTypeCount {V : Type*} [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge]
    (k k' : ℕ) : ℕ := (Finset.univ.filter fun e ↦ G.outOutEdgeType e = (k, k')).card

/-- Unfolding formula for `MultiDigraph.outOutEdgeTypeCount`. -/
lemma outOutEdgeTypeCount_def {V : Type*} [DecidableEq V] (G : MultiDigraph V) [Fintype G.Edge]
    (k k' : ℕ) : G.outOutEdgeTypeCount k k' =
      (Finset.univ.filter fun e ↦ G.outOutEdgeType e = (k, k')).card := rfl

/-- When all out-out edge types lie in `{1, ..., K} × {0, ..., K}`, summing
`G.outOutEdgeTypeCount` over `(k + 1, k')` for `(k, k') : Fin K × Fin (K + 1)` equals
`G.edgeCount`. -/
theorem sum_outOutEdgeTypeCount_eq_edgeCount {V : Type*} [DecidableEq V]
    (G : MultiDigraph V) [Fintype G.Edge] {K : ℕ}
    (h : ∀ e : G.Edge,
      1 ≤ G.outDegree (G.src e) ∧ G.outDegree (G.src e) ≤ K ∧ G.outDegree (G.tgt e) ≤ K) :
    ∑ k : Fin K, ∑ k' : Fin (K + 1), G.outOutEdgeTypeCount (k.val + 1) k'.val = G.edgeCount := by
  let g : G.Edge → Fin K × Fin (K + 1) := fun e ↦
    (⟨G.outDegree (G.src e) - 1, by have he := h e; omega⟩,
      ⟨G.outDegree (G.tgt e), Nat.lt_succ_of_le (h e).2.2⟩)
  have hcard : ∀ p : Fin K × Fin (K + 1),
      G.outOutEdgeTypeCount (p.1.val + 1) p.2.val =
        (Finset.univ.filter fun e ↦ g e = p).card := fun ⟨k, k'⟩ ↦ by
    rw [outOutEdgeTypeCount_def]
    refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
    have he := h e; have hk := k.isLt; have hk' := k'.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [outOutEdgeType, g]
    rw [Prod.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]; dsimp only; omega
  rw [← Fintype.sum_prod_type']; simp_rw [hcard]
  rw [Finset.sum_card_fiberwise_eq_card_filter]; simp [edgeCount_def]

end MultiDigraph

/-- Left marginal probability $q_{k+1}^l$ of an out-out edge-type distribution $Q$, where
`k : Fin K` represents source out-degree `(k : ℕ) + 1`. -/
noncomputable def varLeftMarginalQ {K : ℕ} (Q : PMF (Fin K × Fin (K + 1))) (k : Fin K) : ℝ :=
  (Q.map Prod.fst k).toReal

/-- Row-sum formula for `varLeftMarginalQ`. -/
theorem varLeftMarginalQ_eq_sum {K : ℕ} (Q : PMF (Fin K × Fin (K + 1))) (k : Fin K) :
    varLeftMarginalQ Q k = ∑ k' : Fin (K + 1), (Q (k, k')).toReal := by
  rw [varLeftMarginalQ, Q.map_fst_apply_fintype,
    ENNReal.toReal_sum fun k' _ ↦ Q.apply_ne_top (k, k')]

/-- The left marginals of $Q$ sum to $1$. -/
@[simp] theorem sum_varLeftMarginalQ {K : ℕ} (Q : PMF (Fin K × Fin (K + 1))) :
    ∑ k : Fin K, varLeftMarginalQ Q k = 1 := (Q.map Prod.fst).sum_toReal_eq_one

/-- Right marginal probability $q_{k'}^r$ of an out-out edge-type distribution $Q$, where
`k' : Fin (K + 1)` represents target out-degree `(k' : ℕ)`. -/
noncomputable def varRightMarginalQ {K : ℕ}
    (Q : PMF (Fin K × Fin (K + 1))) (k' : Fin (K + 1)) : ℝ := (Q.map Prod.snd k').toReal

/-- Column-sum formula for `varRightMarginalQ`. -/
theorem varRightMarginalQ_eq_sum {K : ℕ} (Q : PMF (Fin K × Fin (K + 1))) (k' : Fin (K + 1)) :
    varRightMarginalQ Q k' = ∑ k : Fin K, (Q (k, k')).toReal := by
  rw [varRightMarginalQ, Q.map_snd_apply_fintype,
    ENNReal.toReal_sum fun k _ ↦ Q.apply_ne_top (k, k')]

/-- The right marginals of $Q$ sum to $1$. -/
@[simp] theorem sum_varRightMarginalQ {K : ℕ} (Q : PMF (Fin K × Fin (K + 1))) :
    ∑ k' : Fin (K + 1), varRightMarginalQ Q k' = 1 := (Q.map Prod.snd).sum_toReal_eq_one

/-- Right node-degree weighted probability $p_{k'}^r = \sum_{j=1}^J j p_{j, k'}$ for
`k' : Fin (K + 1)`. -/
noncomputable def varRightNodeProb {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (k' : Fin (K + 1)) : ℝ :=
  ∑ j : Fin J, ((j.val + 1 : ℝ) * (P (j.succ, k')).toReal)

lemma varRightNodeProb_nonneg {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (k' : Fin (K + 1)) :
    0 ≤ varRightNodeProb P k' :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg

/-- Consistency condition `(A.1)` for out-out edge-type distribution $Q$:
$q_{k+1}^l = (k + 1) p_{k+1}^+ / z$ for all $k \in \mathrm{Fin}\,K$ and
$q_{k'}^r = p_{k'}^r / z$ for all $k' \in \mathrm{Fin}\,(K + 1)$. -/
def SatisfiesVarA1 {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin (K + 1))) : Prop :=
  (∀ k : Fin K,
    varLeftMarginalQ Q k = ((k.val + 1 : ℝ) * outMarginalP P k.succ) / meanOutDegree P) ∧
  (∀ k' : Fin (K + 1),
    varRightMarginalQ Q k' = varRightNodeProb P k' / meanOutDegree P)

/-- Characterization of `SatisfiesVarA1`. -/
@[simp, grind =]
theorem satisfiesVarA1_iff {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))} :
    SatisfiesVarA1 P Q ↔
      (∀ k : Fin K,
        varLeftMarginalQ Q k = ((k.val + 1 : ℝ) * outMarginalP P k.succ) / meanOutDegree P) ∧
      (∀ k' : Fin (K + 1),
        varRightMarginalQ Q k' = varRightNodeProb P k' / meanOutDegree P) :=
  Iff.rfl

/-- Summing $p_{k'}^r$ over all $k' \in \{0, \ldots, K\}$ recovers the mean in-degree of $P$. -/
theorem sum_varRightNodeProb_eq {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) :
    ∑ k' : Fin (K + 1), varRightNodeProb P k' = meanInDegree P := by
  simp_rw [varRightNodeProb]; rw [Finset.sum_comm, meanInDegree_def, Fin.sum_univ_succ]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.mul_sum, inMarginalP_eq_sum]; simp [Fin.val_succ]

/-- Consistency `(A.1)` forces $1 \le K$. -/
theorem SatisfiesVarA1.one_le_right {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
    (_h : SatisfiesVarA1 P Q) : 1 ≤ K := by
  by_contra! hK; obtain rfl : K = 0 := by omega
  have hsum : ∑ k : Fin 0, varLeftMarginalQ Q k = 1 := sum_varLeftMarginalQ Q
  simp at hsum

/-- Consistency `(A.1)` implies strict positivity of the mean out-degree $z > 0$. -/
theorem SatisfiesVarA1.meanOutDegree_pos {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
    (h : SatisfiesVarA1 P Q) : 0 < meanOutDegree P := by
  rcases lt_or_eq_of_le (meanOutDegree_nonneg P) with hpos | hz
  · exact hpos
  · have hsum : ∑ k : Fin K, varLeftMarginalQ Q k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [h.1 k, ← hz, div_zero]
    linarith [sum_varLeftMarginalQ Q]

/-- Consistency `(A.1)` implies equality of mean in-degree and mean out-degree. -/
theorem SatisfiesVarA1.meanInDegree_eq {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
    (h : SatisfiesVarA1 P Q) : meanInDegree P = meanOutDegree P := by
  have hz : meanOutDegree P ≠ 0 := ne_of_gt h.meanOutDegree_pos
  have hsum : ∑ k' : Fin (K + 1), varRightMarginalQ Q k' =
      (∑ k' : Fin (K + 1), varRightNodeProb P k') / meanOutDegree P := by
    simp_rw [h.2, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_varRightMarginalQ, sum_varRightNodeProb_eq] at hsum
  exact ((div_eq_iff hz).mp hsum.symm).trans (one_mul _)

/-- Non-vacuity witness for `SatisfiesVarA1` with distinct out-degrees $0$ and $1$ on the target
endpoint (`J = 1`, `K = 1`, `P` supported on `(1, 0)` and `(0, 1)` with equal mass `1/2`, and
`Q` concentrated on `(0, 0)`). -/
theorem exists_satisfiesVarA1 :
    ∃ (P : PMF (Fin 2 × Fin 2)) (Q : PMF (Fin 1 × Fin 2)), SatisfiesVarA1 P Q := by
  let p : Fin 2 × Fin 2 → ℝ := fun x ↦ if x = (1, 0) ∨ x = (0, 1) then 1 / 2 else 0
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp [p]; split_ifs <;> norm_num
    · norm_num [p, Fintype.sum_prod_type, Fin.sum_univ_two]
  let Q : PMF (Fin 1 × Fin 2) := PMF.pure (0, 0)
  have hm : meanOutDegree hp.toPMF = 1 / 2 := by
    rw [meanOutDegree_def]; simp_rw [outMarginalP_eq_sum, hp.toReal_toPMF_apply]
    simp [p, Fin.sum_univ_two]
  refine ⟨hp.toPMF, Q, ?_, ?_⟩
  · intro k; fin_cases k
    rw [varLeftMarginalQ_eq_sum, outMarginalP_eq_sum, hm]; simp_rw [hp.toReal_toPMF_apply]
    simp [Q, p, Fin.sum_univ_two]
  · intro k'
    rw [varRightMarginalQ_eq_sum, varRightNodeProb, hm]; simp_rw [hp.toReal_toPMF_apply]
    fin_cases k' <;> simp [Q, p]

end OutOutEdgeTypesAndConsistency

section SampleSizeStep1AndAcceptance

/-- Number of randomly sampled vertices
$N' = N - (2\lceil N^\delta \rceil + 4\lceil z \lceil N^\delta \rceil \rceil + K^2)$ in
Appendix A. -/
noncomputable def varNPrime {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) : ℕ :=
  N - (2 * Nat.ceil ((N : ℝ) ^ δ) +
    4 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) + K ^ 2)

/-- Validity condition ensuring $N' \ge 1$ in Appendix A's integer buffer decomposition. -/
def VarValidGraphSize {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) : Prop :=
  2 * Nat.ceil ((N : ℝ) ^ δ) +
    4 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) + K ^ 2 < N

/-- Characterization of `VarValidGraphSize`. -/
@[simp, grind =]
theorem varValidGraphSize_iff {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N : ℕ} :
    VarValidGraphSize P δ N ↔
      2 * Nat.ceil ((N : ℝ) ^ δ) +
        4 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) + K ^ 2 < N :=
  Iff.rfl

/-- Augmented sample size $N'' = N' + \lceil N^\delta \rceil$ for Appendix A Step 1 edge
generation. -/
noncomputable def varNDoublePrime {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) : ℕ :=
  varNPrime P δ N + Nat.ceil ((N : ℝ) ^ δ)

lemma varNPrime_le {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) :
    varNPrime P δ N ≤ N := Nat.sub_le _ _

lemma sub_varNPrime_eq {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N : ℕ} (hN : VarValidGraphSize P δ N) :
    N - varNPrime P δ N =
      2 * Nat.ceil ((N : ℝ) ^ δ) +
        4 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) + K ^ 2 := by
  rw [varNPrime]; rw [varValidGraphSize_iff] at hN; omega

lemma two_le_of_varValidGraphSize {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N : ℕ} (hK : 1 ≤ K) (hN : VarValidGraphSize P δ N) : 2 ≤ N := by
  have hk2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  rw [varValidGraphSize_iff] at hN; omega

/-- For any $\delta < 1$, `VarValidGraphSize P δ N` holds for all sufficiently large $N$. -/
theorem eventually_varValidGraphSize {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    {δ : ℝ} (hδ : δ < 1) : ∀ᶠ N : ℕ in atTop, VarValidGraphSize P δ N := by
  have hz : 0 ≤ meanOutDegree P := meanOutDegree_nonneg P
  have hc_pos : (0 : ℝ) < 1 / (4 * (1 + 2 * meanOutDegree P)) := by positivity
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (δ - 1)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - δ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hδ)).comp tendsto_natCast_atTop_atTop
    simpa [neg_sub] using h2
  let M₀ : ℕ := Nat.ceil (2 * (4 * meanOutDegree P + 6 + (K : ℝ) ^ 2))
  filter_upwards [ht.eventually (Iic_mem_nhds hc_pos), eventually_ge_atTop (max 1 M₀)] with N hr hN
  have hNpos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 M₀).trans hN))
  have hrpow : (N : ℝ) ^ δ ≤ (1 / (4 * (1 + 2 * meanOutDegree P))) * (N : ℝ) := by
    have hsplit : (N : ℝ) ^ δ = (N : ℝ) ^ (δ - 1) * (N : ℝ) := by
      calc (N : ℝ) ^ δ = (N : ℝ) ^ ((δ - 1) + 1) := by ring_nf
        _ = (N : ℝ) ^ (δ - 1) * (N : ℝ) := by rw [Real.rpow_add hNpos (δ - 1) 1, Real.rpow_one]
    rw [hsplit]; exact mul_le_mul_of_nonneg_right hr hNpos.le
  have hmul : (2 + 4 * meanOutDegree P) * (N : ℝ) ^ δ ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    calc (2 + 4 * meanOutDegree P) * (N : ℝ) ^ δ
        ≤ (2 + 4 * meanOutDegree P) * ((1 / (4 * (1 + 2 * meanOutDegree P))) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (1 / 2 : ℝ) * (N : ℝ) := by
          have hne : 1 + 2 * meanOutDegree P ≠ 0 := by positivity
          field_simp [hne]; ring
  have hM : 4 * meanOutDegree P + 6 + (K : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    have hleM : (M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right 1 M₀).trans hN
    linarith [Nat.le_ceil (2 * (4 * meanOutDegree P + 6 + (K : ℝ) ^ 2))]
  have hc1 : (Nat.ceil ((N : ℝ) ^ δ) : ℝ) < (N : ℝ) ^ δ + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg hNpos.le δ)
  have hc2 : (Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) : ℝ) <
      meanOutDegree P * ((N : ℝ) ^ δ + 1) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).trans_le (by nlinarith)
  rw [varValidGraphSize_iff, ← Nat.cast_lt (α := ℝ)]; push_cast; linarith

/-- Step 1 count $n_{k+1}^l = \sum_{v=1}^{N'} 1_{\{k_v = k + 1\}}$ of sampled vertices having
out-degree $k + 1$. -/
def varNLeft {J K N' : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun v ↦ (nodeChoices v).2 = k.succ).card

/-- Step 1 count $\sum_e 1_{\{k_e = k + 1\}}$ of sampled edges with source out-degree $k + 1$. -/
def varEdgeOutRaw {K M : ℕ} (edgeChoices : Fin M → Fin K × Fin (K + 1)) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun e ↦ (edgeChoices e).1 = k).card

/-- Step 1 node requirement $e_{k+1}^l = \lceil \frac{1}{k+1} \mathrm{varEdgeOutRaw}_k \rceil$. -/
def varELeft {K M : ℕ} (edgeChoices : Fin M → Fin K × Fin (K + 1)) (k : Fin K) : ℕ :=
  (varEdgeOutRaw edgeChoices k + k.val) / (k.val + 1)

/-- Step 1 count $n_{k'}^r = \sum_{j=1}^J j \sum_{v=1}^{N'} 1_{\{j_v = j, k_v = k'\}}$ of total
in-stubs among sampled vertices with out-degree $k'$. -/
def varNRight {J K N' : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
    (k' : Fin (K + 1)) : ℕ :=
  ∑ j : Fin J, (j.val + 1) *
    (Finset.univ.filter fun v ↦ (nodeChoices v).1 = j.succ ∧ (nodeChoices v).2 = k').card

/-- Step 1 count $\sum_e 1_{\{k'_e = k'\}}$ of sampled edges with target out-degree $k'$. -/
def varEdgeInRaw {K M : ℕ} (edgeChoices : Fin M → Fin K × Fin (K + 1))
    (k' : Fin (K + 1)) : ℕ :=
  (Finset.univ.filter fun e ↦ (edgeChoices e).2 = k').card

/-- Step 1 target-stub requirement $e_{k'}^r = \mathrm{varEdgeInRaw}_{k'}$. -/
def varERight {K M : ℕ} (edgeChoices : Fin M → Fin K × Fin (K + 1))
    (k' : Fin (K + 1)) : ℕ :=
  varEdgeInRaw edgeChoices k'

theorem varELeft_mul_ge {K M : ℕ} (edgeChoices : Fin M → Fin K × Fin (K + 1)) (k : Fin K) :
    varEdgeOutRaw edgeChoices k ≤ (k.val + 1) * varELeft edgeChoices k := by
  have hdm := Nat.div_add_mod (varEdgeOutRaw edgeChoices k + k.val) (k.val + 1)
  have hmod : (varEdgeOutRaw edgeChoices k + k.val) % (k.val + 1) ≤ k.val :=
    Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))
  rw [varELeft]; omega

theorem varELeft_mul_sub_le {K M : ℕ} (edgeChoices : Fin M → Fin K × Fin (K + 1)) (k : Fin K) :
    (k.val + 1) * varELeft edgeChoices k - varEdgeOutRaw edgeChoices k ≤ k.val := by
  have hdm := Nat.div_add_mod (varEdgeOutRaw edgeChoices k + k.val) (k.val + 1)
  rw [varELeft]; omega

/-- Identity expressing $n_{k'}^r$ as the sum of in-degrees of all Step 1 vertices having
out-degree $k'$. -/
theorem varNRight_eq_sum_inDeg {J K N' : ℕ}
    (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)) (k' : Fin (K + 1)) :
    varNRight nodeChoices k' =
      ∑ v ∈ Finset.univ.filter (fun v ↦ (nodeChoices v).2 = k'), (nodeChoices v).1.val := by
  rw [varNRight]
  have hterm : ∀ j : Fin J,
      (j.val + 1) *
        (Finset.univ.filter fun v ↦ (nodeChoices v).1 = j.succ ∧ (nodeChoices v).2 = k').card =
      ∑ v ∈ (Finset.univ.filter fun v ↦ (nodeChoices v).2 = k').filter
        (fun v ↦ (nodeChoices v).1 = j.succ), (nodeChoices v).1.val := fun j ↦ by
    have hfilt : (Finset.univ.filter fun v ↦ (nodeChoices v).1 = j.succ ∧ (nodeChoices v).2 = k') =
        (Finset.univ.filter fun v ↦ (nodeChoices v).2 = k').filter
          (fun v ↦ (nodeChoices v).1 = j.succ) := by ext v; simp [and_comm]
    rw [hfilt, Finset.sum_congr rfl (g := fun _ ↦ j.val + 1) fun v hv ↦ by
      rw [(Finset.mem_filter.mp hv).2, Fin.val_succ], Finset.sum_const, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  have hfib : ∑ j : Fin (J + 1),
      ∑ v ∈ (Finset.univ.filter fun v ↦ (nodeChoices v).2 = k').filter
        (fun v ↦ (nodeChoices v).1 = j), (nodeChoices v).1.val =
      ∑ v ∈ Finset.univ.filter (fun v ↦ (nodeChoices v).2 = k'), (nodeChoices v).1.val := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v ↦ (nodeChoices v).1)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [← hfib, Fin.sum_univ_succ]; simp

/-- The Appendix A Step 1 acceptance event $A_N$. -/
def VarIsAccepted {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) : Prop :=
  (∀ k : Fin K,
    |(varNLeft nodeChoices k : ℝ) - outMarginalP P k.succ * (varNPrime P δ N : ℝ)| ≤
      outMarginalP P k.succ * (N : ℝ) ^ δ / 2 ∧
    |(varELeft edgeChoices k : ℝ) - outMarginalP P k.succ * (varNDoublePrime P δ N : ℝ)| ≤
      outMarginalP P k.succ * (N : ℝ) ^ δ / 2) ∧
  (∀ k' : Fin (K + 1),
    |(varNRight nodeChoices k' : ℝ) - varRightNodeProb P k' * (varNPrime P δ N : ℝ)| ≤
      varRightNodeProb P k' * (N : ℝ) ^ δ / 2 ∧
    |(varERight edgeChoices k' : ℝ) - varRightNodeProb P k' * (varNDoublePrime P δ N : ℝ)| ≤
      varRightNodeProb P k' * (N : ℝ) ^ δ / 2)

/-- Characterization of `VarIsAccepted`. -/
@[simp, grind =]
theorem varIsAccepted_iff {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)} :
    VarIsAccepted P δ N nodeChoices edgeChoices ↔
      (∀ k : Fin K,
        |(varNLeft nodeChoices k : ℝ) - outMarginalP P k.succ * (varNPrime P δ N : ℝ)| ≤
          outMarginalP P k.succ * (N : ℝ) ^ δ / 2 ∧
        |(varELeft edgeChoices k : ℝ) - outMarginalP P k.succ * (varNDoublePrime P δ N : ℝ)| ≤
          outMarginalP P k.succ * (N : ℝ) ^ δ / 2) ∧
      (∀ k' : Fin (K + 1),
        |(varNRight nodeChoices k' : ℝ) - varRightNodeProb P k' * (varNPrime P δ N : ℝ)| ≤
          varRightNodeProb P k' * (N : ℝ) ^ δ / 2 ∧
        |(varERight edgeChoices k' : ℝ) - varRightNodeProb P k' * (varNDoublePrime P δ N : ℝ)| ≤
          varRightNodeProb P k' * (N : ℝ) ^ δ / 2) :=
  Iff.rfl

private lemma var_abs_interval_le_and_gap {a b : ℕ} {p N' c r : ℝ} (hp : 0 ≤ p) (hrc : r ≤ c)
    (ha : |(a : ℝ) - p * N'| ≤ p * r / 2)
    (hb : |(b : ℝ) - p * (N' + c)| ≤ p * r / 2) :
    a ≤ b ∧ (b - a : ℝ) ≤ 2 * p * c := by
  have ha_ub := (abs_sub_le_iff.mp ha).1; have ha_lb := (abs_sub_le_iff.mp ha).2
  have hb_ub := (abs_sub_le_iff.mp hb).1; have hb_lb := (abs_sub_le_iff.mp hb).2
  have hpr : p * r ≤ p * c := mul_le_mul_of_nonneg_left hrc hp
  have hmul : p * (N' + c) = p * N' + p * c := mul_add p N' c
  rw [hmul] at hb_ub hb_lb
  have hle : (a : ℝ) ≤ (b : ℝ) := by linarith
  exact ⟨Nat.cast_le.mp hle, by linarith⟩

section AcceptedBounds

variable {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
  {nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
  {edgeChoices : Fin M → Fin K × Fin (K + 1)}

private lemma varNDoublePrime_cast :
    (varNDoublePrime P δ N : ℝ) = (varNPrime P δ N : ℝ) + (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  rw [varNDoublePrime, Nat.cast_add]

/-- On $A_N$, $n_{k+1}^l \le e_{k+1}^l$ for every $k \in \mathrm{Fin}\,K$. -/
theorem VarIsAccepted.varNLeft_le_varELeft
    (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) (k : Fin K) :
    varNLeft nodeChoices k ≤ varELeft edgeChoices k := by
  have hk := hAcc.1 k; rw [varNDoublePrime_cast] at hk
  exact (var_abs_interval_le_and_gap (outMarginalP_nonneg P k.succ) (Nat.le_ceil _) hk.1 hk.2).1

/-- On $A_N$, $e_{k+1}^l - n_{k+1}^l \le 2 p_{k+1}^+ \lceil N^\delta \rceil$. -/
theorem VarIsAccepted.varELeft_sub_varNLeft_le
    (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) (k : Fin K) :
    ((varELeft edgeChoices k - varNLeft nodeChoices k : ℕ) : ℝ) ≤
      2 * outMarginalP P k.succ * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  have hk := hAcc.1 k; rw [varNDoublePrime_cast] at hk
  have hp := var_abs_interval_le_and_gap (outMarginalP_nonneg P k.succ) (Nat.le_ceil _) hk.1 hk.2
  rw [Nat.cast_sub hp.1]; exact hp.2

/-- On $A_N$, $\sum_k (e_{k+1}^l - n_{k+1}^l) \le 2 \lceil N^\delta \rceil$. -/
theorem VarIsAccepted.sum_varELeft_sub_varNLeft_le
    (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) :
    ∑ k : Fin K, (varELeft edgeChoices k - varNLeft nodeChoices k) ≤
      2 * Nat.ceil ((N : ℝ) ^ δ) := by
  rw [← Nat.cast_le (α := ℝ)]; push_cast
  have hpsum : ∑ k : Fin K, outMarginalP P k.succ ≤ 1 := by
    have := sum_outMarginalP P; rw [Fin.sum_univ_succ] at this; linarith [outMarginalP_nonneg P 0]
  calc ∑ k : Fin K, ((varELeft edgeChoices k - varNLeft nodeChoices k : ℕ) : ℝ)
      ≤ ∑ k : Fin K, 2 * outMarginalP P k.succ * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hAcc.varELeft_sub_varNLeft_le k
    _ = 2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) * ∑ k : Fin K, outMarginalP P k.succ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hpsum (by positivity)
    _ = 2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := mul_one _

/-- On $A_N$, $n_{k'}^r \le e_{k'}^r$ for every $k' \in \mathrm{Fin}\,(K + 1)$. -/
theorem VarIsAccepted.varNRight_le_varERight
    (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) (k' : Fin (K + 1)) :
    varNRight nodeChoices k' ≤ varERight edgeChoices k' := by
  have hk' := hAcc.2 k'; rw [varNDoublePrime_cast] at hk'
  exact (var_abs_interval_le_and_gap (varRightNodeProb_nonneg P k') (Nat.le_ceil _) hk'.1 hk'.2).1

/-- On $A_N$, $e_{k'}^r - n_{k'}^r \le 2 p_{k'}^r \lceil N^\delta \rceil$. -/
theorem VarIsAccepted.varERight_sub_varNRight_le
    (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) (k' : Fin (K + 1)) :
    ((varERight edgeChoices k' - varNRight nodeChoices k' : ℕ) : ℝ) ≤
      2 * varRightNodeProb P k' * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  have hk' := hAcc.2 k'; rw [varNDoublePrime_cast] at hk'
  have hp := var_abs_interval_le_and_gap (varRightNodeProb_nonneg P k') (Nat.le_ceil _) hk'.1 hk'.2
  rw [Nat.cast_sub hp.1]; exact hp.2

/-- On $A_N$ under `(A.1)`, $\sum_{k'=0}^K (e_{k'}^r - n_{k'}^r) \le 2 z \lceil N^\delta \rceil$. -/
theorem VarIsAccepted.sum_varERight_sub_varNRight_le_real {Q : PMF (Fin K × Fin (K + 1))}
    (hCons : SatisfiesVarA1 P Q) (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) :
    ((∑ k' : Fin (K + 1), (varERight edgeChoices k' - varNRight nodeChoices k') : ℕ) : ℝ) ≤
      2 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  push_cast
  calc
    ∑ k' : Fin (K + 1), ((varERight edgeChoices k' - varNRight nodeChoices k' : ℕ) : ℝ)
        ≤ ∑ k' : Fin (K + 1), 2 * varRightNodeProb P k' * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) :=
          Finset.sum_le_sum fun k' _ ↦ hAcc.varERight_sub_varNRight_le k'
    _ = 2 * (∑ k' : Fin (K + 1), varRightNodeProb P k') * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = 2 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
          rw [sum_varRightNodeProb_eq, hCons.meanInDegree_eq]

/-- On $A_N$ under `(A.1)`,
$\sum_{k'=0}^K (e_{k'}^r - n_{k'}^r) \le 2 \lceil z \lceil N^\delta \rceil \rceil$. -/
theorem VarIsAccepted.sum_varERight_sub_varNRight_le {Q : PMF (Fin K × Fin (K + 1))}
    (hCons : SatisfiesVarA1 P Q) (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) :
    ∑ k' : Fin (K + 1), (varERight edgeChoices k' - varNRight nodeChoices k') ≤
      2 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) := by
  rw [← Nat.cast_le (α := ℝ)]; push_cast
  have hreal := hAcc.sum_varERight_sub_varNRight_le_real hCons
  have hceil := Nat.le_ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ))
  push_cast at hreal; linarith

end AcceptedBounds

end SampleSizeStep1AndAcceptance

section Step2AndStep3

/-- Step 2 left remainder $r_{k+1}^l = (k+1) e_{k+1}^l - \mathrm{varEdgeOutRaw}_k$. -/
def varRemOutAt {K M : ℕ} (edgeChoices : Fin M → Fin K × Fin (K + 1)) (k : Fin K) : ℕ :=
  (k.val + 1) * varELeft edgeChoices k - varEdgeOutRaw edgeChoices k

theorem sum_varRemOutAt_le {K M : ℕ} (edgeChoices : Fin M → Fin K × Fin (K + 1)) :
    ∑ k : Fin K, varRemOutAt edgeChoices k ≤ K ^ 2 := by
  calc
    ∑ k : Fin K, varRemOutAt edgeChoices k ≤ ∑ _k : Fin K, K :=
      Finset.sum_le_sum fun k _ ↦ (varELeft_mul_sub_le edgeChoices k).trans k.isLt.le
    _ = K ^ 2 := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, sq]

section Step2Defs

variable {J K N' M : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
  (edgeChoices : Fin M → Fin K × Fin (K + 1))

/-- Total edge count after Step 2 in Appendix A. -/
def varStep2EdgeCount : ℕ :=
  M + (∑ k : Fin K, varRemOutAt edgeChoices k) +
    (∑ k₀ : Fin K, (k₀.val + 1) * (varERight edgeChoices k₀.succ - varNRight nodeChoices k₀.succ))

/-- Total Step 2 edges with left out-degree $k + 1$. -/
def varStep2LeftCount (k : Fin K) : ℕ :=
  (k.val + 1) * (varELeft edgeChoices k +
    (varERight edgeChoices k.succ - varNRight nodeChoices k.succ))

/-- Total Step 2 edges with right out-degree $k'$. -/
def varStep2RightCount (k' : Fin (K + 1)) : ℕ :=
  varERight edgeChoices k' +
    if k'.val = 0 then
      (∑ k : Fin K, varRemOutAt edgeChoices k) +
        (∑ k₀ : Fin K, (k₀.val + 1) *
          (varERight edgeChoices k₀.succ - varNRight nodeChoices k₀.succ))
    else 0

lemma le_varStep2EdgeCount : M ≤ varStep2EdgeCount nodeChoices edgeChoices := by
  rw [varStep2EdgeCount]; omega

/-- Index type for all Step 2 edges in Appendix A. -/
abbrev VarStep2EdgeIndex : Type :=
  (Fin M ⊕ Σ k : Fin K, Fin (varRemOutAt edgeChoices k)) ⊕
    (Σ k₀ : Fin K, Fin ((k₀.val + 1) *
      (varERight edgeChoices k₀.succ - varNRight nodeChoices k₀.succ)))

/-- Canonical equivalence indexing Step 2 edges by
`Fin (varStep2EdgeCount nodeChoices edgeChoices)`. -/
def varStep2EdgeEquiv :
    VarStep2EdgeIndex nodeChoices edgeChoices ≃ Fin (varStep2EdgeCount nodeChoices edgeChoices) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl (Fin M)) (finSigmaFinEquiv (varRemOutAt edgeChoices))).trans
      finSumFinEquiv)
    (finSigmaFinEquiv fun k₀ : Fin K ↦
      (k₀.val + 1) * (varERight edgeChoices k₀.succ - varNRight nodeChoices k₀.succ))).trans
    finSumFinEquiv

/-- The out-out edge type `(k_e, k'_e)` (with `k_e` shifted into `Fin K`) of each Step 2 edge. -/
def varStep2EdgeType (e : Fin (varStep2EdgeCount nodeChoices edgeChoices)) :
    Fin K × Fin (K + 1) :=
  Sum.elim (Sum.elim edgeChoices fun ⟨k, _⟩ ↦ (k, 0))
    (fun ⟨k₀, _⟩ ↦ (k₀, 0)) ((varStep2EdgeEquiv nodeChoices edgeChoices).symm e)

/-- Master counting lemma for predicates on `varStep2EdgeType`. -/
theorem card_filter_varStep2EdgeType (R : Fin K × Fin (K + 1) → Prop) [DecidablePred R] :
    (Finset.univ.filter fun e ↦ R (varStep2EdgeType nodeChoices edgeChoices e)).card =
      (Finset.univ.filter fun e₀ ↦ R (edgeChoices e₀)).card +
        (∑ k : Fin K, if R (k, 0) then varRemOutAt edgeChoices k else 0) +
        (∑ k₀ : Fin K, if R (k₀, 0) then
          (k₀.val + 1) * (varERight edgeChoices k₀.succ - varNRight nodeChoices k₀.succ)
        else 0) := by
  let f : VarStep2EdgeIndex nodeChoices edgeChoices → Fin K × Fin (K + 1) :=
    Sum.elim (Sum.elim edgeChoices fun ⟨k, _⟩ ↦ (k, 0)) fun ⟨k₀, _⟩ ↦ (k₀, 0)
  refine (Finset.card_equiv (t := Finset.univ.filter fun x ↦ R (f x))
    (varStep2EdgeEquiv nodeChoices edgeChoices).symm fun e ↦ ?_).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  · simp only [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma, f,
      Sum.elim_inl, Sum.elim_inr]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hR : R (k, 0) <;> simp [hR]
    · refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
      by_cases hR : R (k₀, 0) <;> simp [hR]

theorem card_filter_varStep2EdgeType_fst (k : Fin K) :
    (Finset.univ.filter fun e ↦ (varStep2EdgeType nodeChoices edgeChoices e).1 = k).card =
      varStep2LeftCount nodeChoices edgeChoices k := by
  rw [card_filter_varStep2EdgeType nodeChoices edgeChoices (fun p ↦ p.1 = k), ← varEdgeOutRaw]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, varStep2LeftCount]
  have hge := varELeft_mul_ge edgeChoices k
  rw [varRemOutAt, mul_add]; omega

theorem card_filter_varStep2EdgeType_snd (k' : Fin (K + 1)) :
    (Finset.univ.filter fun e ↦ (varStep2EdgeType nodeChoices edgeChoices e).2 = k').card =
      varStep2RightCount nodeChoices edgeChoices k' := by
  rw [card_filter_varStep2EdgeType nodeChoices edgeChoices (fun p ↦ p.2 = k'),
    ← varEdgeInRaw, ← varERight, varStep2RightCount]
  by_cases hk0 : k'.val = 0
  · have hkeq : (0 : Fin (K + 1)) = k' := Fin.ext hk0.symm
    simp [hk0, hkeq, add_assoc]
  · have hkne : (0 : Fin (K + 1)) ≠ k' := fun h ↦ hk0 (Fin.ext_iff.mp h).symm
    simp [hk0, hkne]

theorem varStep2EdgeType_castLE (e₀ : Fin M) :
    varStep2EdgeType nodeChoices edgeChoices
      (Fin.castLE (le_varStep2EdgeCount nodeChoices edgeChoices) e₀) = edgeChoices e₀ := by
  have heq : Fin.castLE (le_varStep2EdgeCount nodeChoices edgeChoices) e₀ =
      varStep2EdgeEquiv nodeChoices edgeChoices (.inl (.inl e₀)) := by
    ext; change e₀.val = (Fin.castAdd _ (Fin.castAdd _ e₀)).val; simp
  rw [heq, varStep2EdgeType, Equiv.symm_apply_apply]; rfl

/-- Total number of buffer nodes added in Steps 2–3 of Appendix A. -/
def varStep3BufferCount : ℕ :=
  (∑ k : Fin K, (varRemOutAt edgeChoices k + (varELeft edgeChoices k - varNLeft nodeChoices k))) +
    (∑ k' : Fin (K + 1), 2 * (varERight edgeChoices k' - varNRight nodeChoices k'))

end Step2Defs

section BudgetBounds

variable {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
  {δ : ℝ} {N M : ℕ} {nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
  {edgeChoices : Fin M → Fin K × Fin (K + 1)}

/-- On $A_N$ under `(A.1)`, the total Step 2–3 added nodes satisfy
$\sum_{k=1}^K (r_{k+1}^l + e_{k+1}^l - n_{k+1}^l) + \sum_{k'=0}^K 2(e_{k'}^r - n_{k'}^r)
\le K^2 + 2\lceil N^\delta \rceil + 4 z \lceil N^\delta \rceil$. -/
theorem VarIsAccepted.step3_node_budget_le_real
    (hCons : SatisfiesVarA1 P Q) (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) :
    (varStep3BufferCount nodeChoices edgeChoices : ℝ) ≤
      (K : ℝ) ^ 2 + 2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) +
        4 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  rw [varStep3BufferCount]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrem : ((∑ k : Fin K, varRemOutAt edgeChoices k : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
    exact_mod_cast sum_varRemOutAt_le edgeChoices
  have hleft : ((∑ k : Fin K, (varELeft edgeChoices k - varNLeft nodeChoices k) : ℕ) : ℝ) ≤
      2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
    exact_mod_cast hAcc.sum_varELeft_sub_varNLeft_le
  have hright := hAcc.sum_varERight_sub_varNRight_le_real hCons
  push_cast at hrem hleft hright ⊢; linarith

/-- On $A_N$ under `(A.1)` and `VarValidGraphSize`, the total Step 2–3 added nodes fit inside
the buffer $N - N' = 2\lceil N^\delta \rceil + 4\lceil z \lceil N^\delta \rceil \rceil + K^2$. -/
theorem VarIsAccepted.step3_node_budget_le
    (hCons : SatisfiesVarA1 P Q) (hN : VarValidGraphSize P δ N)
    (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) :
    varStep3BufferCount nodeChoices edgeChoices ≤ N - varNPrime P δ N := by
  rw [sub_varNPrime_eq hN, ← Nat.cast_le (α := ℝ)]
  have hreal := hAcc.step3_node_budget_le_real hCons
  have hceil := Nat.le_ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ))
  push_cast; linarith

/-- On $A_N$ under `(A.1)`, the total Step 2–3 added edges satisfy
$\sum_{k=1}^K r_{k+1}^l + \sum_{k'=0}^K k'(e_{k'}^r - n_{k'}^r)
\le K^2 + 2 z K \lceil N^\delta \rceil$. -/
theorem VarIsAccepted.step3_edge_budget_le_real
    (hCons : SatisfiesVarA1 P Q) (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) :
    (((∑ k : Fin K, varRemOutAt edgeChoices k) +
      (∑ k' : Fin (K + 1), k'.val *
        (varERight edgeChoices k' - varNRight nodeChoices k')) : ℕ) : ℝ) ≤
      (K : ℝ) ^ 2 + 2 * meanOutDegree P * (K : ℝ) * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  have hrem : ((∑ k : Fin K, varRemOutAt edgeChoices k : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
    exact_mod_cast sum_varRemOutAt_le edgeChoices
  have hsum_nat :
      ∑ k' : Fin (K + 1), k'.val * (varERight edgeChoices k' - varNRight nodeChoices k') ≤
        K * ∑ k' : Fin (K + 1), (varERight edgeChoices k' - varNRight nodeChoices k') := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k' _ ↦ Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp k'.isLt)
  have hsum_real :
      ((∑ k' : Fin (K + 1), k'.val *
        (varERight edgeChoices k' - varNRight nodeChoices k') : ℕ) : ℝ) ≤
        (K : ℝ) * (2 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) := by
    have h1 : ((∑ k' : Fin (K + 1), k'.val *
        (varERight edgeChoices k' - varNRight nodeChoices k') : ℕ) : ℝ) ≤
        (K : ℝ) * ((∑ k' : Fin (K + 1),
          (varERight edgeChoices k' - varNRight nodeChoices k') : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    exact h1.trans (mul_le_mul_of_nonneg_left (hAcc.sum_varERight_sub_varNRight_le_real hCons)
      (Nat.cast_nonneg K))
  push_cast at hrem hsum_real ⊢; linarith

/-- Integer bound on total Step 2–3 added edges on $A_N$ under `(A.1)`:
$\sum_{k=1}^K r_{k+1}^l + \sum_{k'=0}^K k'(e_{k'}^r - n_{k'}^r)
\le K^2 + 2 K \lceil z \lceil N^\delta \rceil \rceil$. -/
theorem VarIsAccepted.step3_edge_budget_le
    (hCons : SatisfiesVarA1 P Q) (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) :
    (∑ k : Fin K, varRemOutAt edgeChoices k) +
      (∑ k' : Fin (K + 1), k'.val * (varERight edgeChoices k' - varNRight nodeChoices k')) ≤
      K ^ 2 + 2 * K * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) := by
  have hrem := sum_varRemOutAt_le edgeChoices
  have hright := hAcc.sum_varERight_sub_varNRight_le hCons
  have hsum_nat :
      ∑ k' : Fin (K + 1), k'.val * (varERight edgeChoices k' - varNRight nodeChoices k') ≤
        K * ∑ k' : Fin (K + 1), (varERight edgeChoices k' - varNRight nodeChoices k') := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k' _ ↦ Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp k'.isLt)
  have hmul : K * ∑ k' : Fin (K + 1), (varERight edgeChoices k' - varNRight nodeChoices k') ≤
      2 * K * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) := by
    calc
      K * ∑ k' : Fin (K + 1), (varERight edgeChoices k' - varNRight nodeChoices k')
          ≤ K * (2 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ))) :=
            Nat.mul_le_mul_left K hright
      _ = 2 * K * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) := by ring
  omega

end BudgetBounds

/-- Index type for Step 2–3 buffer vertices in Appendix A. -/
abbrev VarBufIndex {J K N' M : ℕ}
    (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) : Type :=
  ((Σ k : Fin K, Fin (varRemOutAt edgeChoices k)) ⊕
      (Σ k : Fin K, Fin (varELeft edgeChoices k - varNLeft nodeChoices k))) ⊕
    ((Σ k' : Fin (K + 1), Fin (varERight edgeChoices k' - varNRight nodeChoices k')) ⊕
      (Σ k' : Fin (K + 1), Fin (varERight edgeChoices k' - varNRight nodeChoices k')))

lemma card_varBufIndex {J K N' M : ℕ}
    (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) :
    Fintype.card (VarBufIndex nodeChoices edgeChoices) =
      varStep3BufferCount nodeChoices edgeChoices := by
  simp only [VarBufIndex, varStep3BufferCount, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_fin, Finset.sum_add_distrib, two_mul]

/-- Canonical equivalence indexing buffer vertices by
`Fin (varStep3BufferCount nodeChoices edgeChoices)`. -/
noncomputable def varBufEquiv {J K N' M : ℕ}
    (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) :
    VarBufIndex nodeChoices edgeChoices ≃ Fin (varStep3BufferCount nodeChoices edgeChoices) :=
  Fintype.equivFinOfCardEq (card_varBufIndex nodeChoices edgeChoices)

/-- Node type `(j_v, k_v)` assigned to each Step 2–3 buffer vertex. -/
def varBufNodeType {J K N' M : ℕ}
    {nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)} :
    VarBufIndex nodeChoices edgeChoices → ℕ × ℕ
  | .inl (.inl _) => (1, 0)
  | .inl (.inr ⟨k, _⟩) => (0, k.val + 1)
  | .inr (.inl ⟨k', _⟩) => (1, k'.val)
  | .inr (.inr ⟨k', _⟩) => (k'.val, 0)

/-- Deterministic buffer node-type assignment for index `i : ℕ`, defaulting to `(0, 0)`. -/
noncomputable def varBufAssign {J K N' M : ℕ}
    (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) (i : ℕ) : ℕ × ℕ :=
  if hi : i < varStep3BufferCount nodeChoices edgeChoices then
    varBufNodeType ((varBufEquiv nodeChoices edgeChoices).symm ⟨i, hi⟩)
  else (0, 0)

lemma varBufAssign_le {J K N' M : ℕ}
    (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) (i : ℕ) :
    (varBufAssign nodeChoices edgeChoices i).2 ≤ K := by
  unfold varBufAssign; split_ifs with hi
  · rcases (varBufEquiv nodeChoices edgeChoices).symm ⟨i, hi⟩ with
      (⟨_, _⟩ | ⟨k, _⟩) | (⟨k', _⟩ | ⟨_, _⟩)
    · exact Nat.zero_le K
    · exact k.isLt
    · exact Nat.lt_succ_iff.mp k'.isLt
    · exact Nat.zero_le K
  · exact Nat.zero_le K

private lemma card_filter_varBufAssign {J K N' M B : ℕ}
    (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1))
    (hBuf : varStep3BufferCount nodeChoices edgeChoices ≤ B)
    (R : ℕ × ℕ → Prop) [DecidablePred R] (hR0 : ¬ R (0, 0)) :
    (Finset.univ.filter fun i : Fin B ↦ R (varBufAssign nodeChoices edgeChoices i.val)).card =
      (if R (1, 0) then ∑ k : Fin K, varRemOutAt edgeChoices k else 0) +
        (∑ k : Fin K, if R (0, k.val + 1) then
          (varELeft edgeChoices k - varNLeft nodeChoices k) else 0) +
        (∑ k' : Fin (K + 1), if R (1, k'.val) then
          (varERight edgeChoices k' - varNRight nodeChoices k') else 0) +
        (∑ k' : Fin (K + 1), if R (k'.val, 0) then
          (varERight edgeChoices k' - varNRight nodeChoices k') else 0) := by
  refine (Finset.card_bij
    (s := Finset.univ.filter fun b : VarBufIndex nodeChoices edgeChoices ↦ R (varBufNodeType b))
    (t := Finset.univ.filter fun i : Fin B ↦ R (varBufAssign nodeChoices edgeChoices i.val))
    (fun b _ ↦ Fin.castLE hBuf (varBufEquiv nodeChoices edgeChoices b)) ?_ ?_ ?_).symm.trans ?_
  · intro b hb
    have hlt : (Fin.castLE hBuf (varBufEquiv nodeChoices edgeChoices b)).val <
        varStep3BufferCount nodeChoices edgeChoices :=
      (varBufEquiv nodeChoices edgeChoices b).isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    unfold varBufAssign; rw [dite_eq_left hlt]
    simpa [Fin.val_castLE, Fin.eta, Equiv.symm_apply_apply] using hb
  · intro b₁ _ b₂ _ h
    exact (varBufEquiv nodeChoices edgeChoices).injective
      (Fin.ext (by simpa [Fin.ext_iff] using h))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold varBufAssign at hi; split_ifs at hi with hlt
    · refine ⟨(varBufEquiv nodeChoices edgeChoices).symm ⟨i.val, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Fin.ext ?_⟩
      simp
    · exact absurd hi hR0
  · rw [Finset.card_filter]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
    have hconst : ∀ (n : ℕ) (f : Fin n → ℕ × ℕ) (a : ℕ × ℕ), (∀ i, f i = a) →
        (∑ i : Fin n, if R (f i) then (1 : ℕ) else 0) = if R a then n else 0 := fun n f a hf ↦ by
      simp_rw [hf]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun k _ ↦
          hconst _ (fun y ↦ varBufNodeType (.inl (.inl ⟨k, y⟩))) (1, 0) (fun _ ↦ rfl),
        Finset.sum_congr rfl fun k _ ↦
          hconst _ (fun y ↦ varBufNodeType (.inl (.inr ⟨k, y⟩))) (0, k.val + 1) (fun _ ↦ rfl),
        Finset.sum_congr rfl fun k' _ ↦
          hconst _ (fun y ↦ varBufNodeType (.inr (.inl ⟨k', y⟩))) (1, k'.val) (fun _ ↦ rfl),
        Finset.sum_congr rfl fun k' _ ↦
          hconst _ (fun y ↦ varBufNodeType (.inr (.inr ⟨k', y⟩))) (k'.val, 0) (fun _ ↦ rfl)]
    by_cases hR10 : R (1, 0) <;> simp [hR10] <;> ring

/-- Step 3 deterministic out-degree assignment on `Fin N` in Appendix A. -/
noncomputable def varStep3OutDeg {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) (v : Fin N) : ℕ :=
  if hv : v.val < varNPrime P δ N then (nodeChoices ⟨v.val, hv⟩).2.val
  else (varBufAssign nodeChoices edgeChoices (v.val - varNPrime P δ N)).2

/-- Step 3 deterministic in-degree assignment on `Fin N` in Appendix A. -/
noncomputable def varStep3InDeg {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) (v : Fin N) : ℕ :=
  if hv : v.val < varNPrime P δ N then (nodeChoices ⟨v.val, hv⟩).1.val
  else (varBufAssign nodeChoices edgeChoices (v.val - varNPrime P δ N)).1

lemma varStep3OutDeg_lt {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ}
    (nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) {v : Fin N} (hv : v.val < varNPrime P δ N) :
    varStep3OutDeg P δ N nodeChoices edgeChoices v = (nodeChoices ⟨v.val, hv⟩).2.val :=
  dite_eq_left hv

lemma varStep3InDeg_lt {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ}
    (nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) {v : Fin N} (hv : v.val < varNPrime P δ N) :
    varStep3InDeg P δ N nodeChoices edgeChoices v = (nodeChoices ⟨v.val, hv⟩).1.val :=
  dite_eq_left hv

lemma varStep3OutDeg_le {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) (v : Fin N) :
    varStep3OutDeg P δ N nodeChoices edgeChoices v ≤ K := by
  unfold varStep3OutDeg; split_ifs with hv
  · exact Nat.lt_succ_iff.mp (nodeChoices ⟨v.val, hv⟩).2.isLt
  · exact varBufAssign_le _ _ _

private lemma var_card_filter_split {N N' : ℕ} (hN' : N' ≤ N) (f : Fin N → ℕ) (t : ℕ) :
    (Finset.univ.filter fun v : Fin N ↦ f v = t).card =
      (Finset.univ.filter fun v : Fin N' ↦ f (Fin.castLE hN' v) = t).card +
        (Finset.univ.filter fun i : Fin (N - N') ↦
          f ((Fin.natAdd N' i).cast (Nat.add_sub_of_le hN')) = t).card := by
  let heq : Fin N' ⊕ Fin (N - N') ≃ Fin N :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hN')).toEquiv
  have hl : ∀ x : Fin N', heq (.inl x) = Fin.castLE hN' x := fun x ↦ by
    ext; simp [heq, finSumFinEquiv]
  have hr : ∀ x : Fin (N - N'),
      heq (.inr x) = (Fin.natAdd N' x).cast (Nat.add_sub_of_le hN') := fun x ↦ by
    ext; simp [heq, finSumFinEquiv]
  rw [Finset.card_equiv (t := Finset.univ.filter fun x : Fin N' ⊕ Fin (N - N') ↦ f (heq x) = t)
    heq.symm (fun v ↦ by simp)]
  simp only [Finset.card_filter, Fintype.sum_sum_type, hl, hr]

/-- Step 3 left out-degree stub balance on $A_N$. -/
theorem VarIsAccepted.step3Left_stub_balance {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)}
    (hCons : SatisfiesVarA1 P Q) (hN : VarValidGraphSize P δ N)
    (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) (k : Fin K) :
    (k.val + 1) * (Finset.univ.filter fun v : Fin N ↦
        varStep3OutDeg P δ N nodeChoices edgeChoices v = k.val + 1).card =
      varStep2LeftCount nodeChoices edgeChoices k := by
  have hBuf := hAcc.step3_node_budget_le hCons hN
  have hN' := varNPrime_le P δ N
  have hcard : (Finset.univ.filter fun v : Fin N ↦
      varStep3OutDeg P δ N nodeChoices edgeChoices v = k.val + 1).card =
      varELeft edgeChoices k + (varERight edgeChoices k.succ - varNRight nodeChoices k.succ) := by
    rw [var_card_filter_split hN']
    have hl : (Finset.univ.filter fun v : Fin (varNPrime P δ N) ↦
        varStep3OutDeg P δ N nodeChoices edgeChoices (Fin.castLE hN' v) = k.val + 1).card =
        varNLeft nodeChoices k := by
      rw [varNLeft]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [varStep3OutDeg_lt _ _ v.isLt, Fin.ext_iff, Fin.val_succ]; rfl
    have hr : (Finset.univ.filter fun i : Fin (N - varNPrime P δ N) ↦
        varStep3OutDeg P δ N nodeChoices edgeChoices
          ((Fin.natAdd (varNPrime P δ N) i).cast (Nat.add_sub_of_le hN')) = k.val + 1).card =
        (varELeft edgeChoices k - varNLeft nodeChoices k) +
          (varERight edgeChoices k.succ - varNRight nodeChoices k.succ) := by
      have hbuf := card_filter_varBufAssign nodeChoices edgeChoices hBuf
        (fun p ↦ p.2 = k.val + 1) (by simp)
      have hheq : (Finset.univ.filter fun i : Fin (N - varNPrime P δ N) ↦
          varStep3OutDeg P δ N nodeChoices edgeChoices
            ((Fin.natAdd (varNPrime P δ N) i).cast (Nat.add_sub_of_le hN')) = k.val + 1) =
          Finset.univ.filter fun i : Fin (N - varNPrime P δ N) ↦
            (varBufAssign nodeChoices edgeChoices i.val).2 = k.val + 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, varStep3OutDeg]; simp
      rw [hheq, hbuf]
      have hs0 : (if (0 : ℕ) = k.val + 1 then ∑ k₀ : Fin K, varRemOutAt edgeChoices k₀ else 0) =
          0 := by simp
      have hs1 : (∑ k₀ : Fin K, if k₀.val + 1 = k.val + 1 then
          varELeft edgeChoices k₀ - varNLeft nodeChoices k₀ else 0) =
          varELeft edgeChoices k - varNLeft nodeChoices k := by
        rw [Finset.sum_eq_single k]; · simp
        · intro k₀ _ hne; rw [ite_eq_right (fun h ↦ hne (Fin.ext (by omega)))]
        · simp
      have hs2 : (∑ k' : Fin (K + 1), if k'.val = k.val + 1 then
          varERight edgeChoices k' - varNRight nodeChoices k' else 0) =
          varERight edgeChoices k.succ - varNRight nodeChoices k.succ := by
        rw [Finset.sum_eq_single k.succ]; · simp [Fin.val_succ]
        · intro k' _ hne
          rw [ite_eq_right (fun h ↦ hne (Fin.ext (by simpa [Fin.val_succ] using h)))]
        · simp
      have hs3 : (∑ k' : Fin (K + 1), if (0 : ℕ) = k.val + 1 then
          varERight edgeChoices k' - varNRight nodeChoices k' else 0) = 0 := by simp
      rw [hs0, hs1, hs2, hs3, zero_add, add_zero]
    rw [hl, hr]; have hle := hAcc.varNLeft_le_varELeft k; omega
  rw [hcard, varStep2LeftCount]

/-- Step 3 right in-degree stub balance on $A_N$. -/
theorem VarIsAccepted.step3Right_stub_balance {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)}
    (hCons : SatisfiesVarA1 P Q) (hN : VarValidGraphSize P δ N)
    (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices) (k' : Fin (K + 1)) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin N ↦
        varStep3OutDeg P δ N nodeChoices edgeChoices v = k'.val),
      varStep3InDeg P δ N nodeChoices edgeChoices v) =
      varStep2RightCount nodeChoices edgeChoices k' := by
  have hBuf := hAcc.step3_node_budget_le hCons hN
  have hN' := varNPrime_le P δ N
  let heq : Fin (varNPrime P δ N) ⊕ Fin (N - varNPrime P δ N) ≃ Fin N :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hN')).toEquiv
  have hl_eq : ∀ x : Fin (varNPrime P δ N), heq (.inl x) = Fin.castLE hN' x := fun x ↦ by
    ext; simp [heq, finSumFinEquiv]
  have hr_eq : ∀ x : Fin (N - varNPrime P δ N),
      heq (.inr x) = (Fin.natAdd (varNPrime P δ N) x).cast (Nat.add_sub_of_le hN') := fun x ↦ by
    ext; simp [heq, finSumFinEquiv]
  rw [Finset.sum_filter, ← Equiv.sum_comp heq]
  simp only [Fintype.sum_sum_type, hl_eq, hr_eq]
  have hleft_sum : (∑ x : Fin (varNPrime P δ N),
      if varStep3OutDeg P δ N nodeChoices edgeChoices (Fin.castLE hN' x) = k'.val then
        varStep3InDeg P δ N nodeChoices edgeChoices (Fin.castLE hN' x) else 0) =
      varNRight nodeChoices k' := by
    rw [varNRight_eq_sum_inDeg, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [varStep3OutDeg_lt _ _ x.isLt, varStep3InDeg_lt _ _ x.isLt]
    split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]
  have hright_sum : (∑ i : Fin (N - varNPrime P δ N),
      if varStep3OutDeg P δ N nodeChoices edgeChoices
        ((Fin.natAdd (varNPrime P δ N) i).cast (Nat.add_sub_of_le hN')) = k'.val then
        varStep3InDeg P δ N nodeChoices edgeChoices
          ((Fin.natAdd (varNPrime P δ N) i).cast (Nat.add_sub_of_le hN')) else 0) =
      (varERight edgeChoices k' - varNRight nodeChoices k') +
        if k'.val = 0 then
          (∑ k : Fin K, varRemOutAt edgeChoices k) +
            (∑ k₀ : Fin K, (k₀.val + 1) *
              (varERight edgeChoices k₀.succ - varNRight nodeChoices k₀.succ))
        else 0 := by
    have hsimp_i : ∀ i : Fin (N - varNPrime P δ N),
        (if varStep3OutDeg P δ N nodeChoices edgeChoices
            ((Fin.natAdd (varNPrime P δ N) i).cast (Nat.add_sub_of_le hN')) = k'.val then
          varStep3InDeg P δ N nodeChoices edgeChoices
            ((Fin.natAdd (varNPrime P δ N) i).cast (Nat.add_sub_of_le hN')) else 0) =
        if i.val < varStep3BufferCount nodeChoices edgeChoices ∧
            (varBufAssign nodeChoices edgeChoices i.val).2 = k'.val then
          (varBufAssign nodeChoices edgeChoices i.val).1 else 0 := fun i ↦ by
      by_cases hlt : i.val < varStep3BufferCount nodeChoices edgeChoices
      · simp [varStep3OutDeg, varStep3InDeg, hlt]
      · simp [varStep3OutDeg, varStep3InDeg, varBufAssign, hlt]
    simp_rw [hsimp_i, ← Finset.sum_filter]
    refine (Finset.sum_bij
      (s := Finset.univ.filter fun b : VarBufIndex nodeChoices edgeChoices ↦
        (varBufNodeType b).2 = k'.val)
      (t := Finset.univ.filter fun i : Fin (N - varNPrime P δ N) ↦
        i.val < varStep3BufferCount nodeChoices edgeChoices ∧
          (varBufAssign nodeChoices edgeChoices i.val).2 = k'.val)
      (f := fun b ↦ (varBufNodeType b).1)
      (fun b _ ↦ Fin.castLE hBuf (varBufEquiv nodeChoices edgeChoices b)) ?_ ?_ ?_ ?_).symm.trans ?_
    · intro b hb
      have hlt : (Fin.castLE hBuf (varBufEquiv nodeChoices edgeChoices b)).val <
          varStep3BufferCount nodeChoices edgeChoices :=
        (varBufEquiv nodeChoices edgeChoices b).isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      refine ⟨hlt, ?_⟩
      unfold varBufAssign; rw [dite_eq_left hlt]
      simpa [Fin.val_castLE, Fin.eta, Equiv.symm_apply_apply] using hb
    · intro b₁ _ b₂ _ h
      exact (varBufEquiv nodeChoices edgeChoices).injective
        (Fin.ext (by simpa [Fin.ext_iff] using h))
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨hlt, hi⟩
      unfold varBufAssign at hi; rw [dite_eq_left hlt] at hi
      refine ⟨(varBufEquiv nodeChoices edgeChoices).symm ⟨i.val, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Fin.ext ?_⟩
      simp
    · intro b _
      have hlt : (Fin.castLE hBuf (varBufEquiv nodeChoices edgeChoices b)).val <
          varStep3BufferCount nodeChoices edgeChoices :=
        (varBufEquiv nodeChoices edgeChoices b).isLt
      unfold varBufAssign; rw [dite_eq_left hlt]
      simp [Fin.val_castLE, Fin.eta, Equiv.symm_apply_apply]
    · rw [Finset.sum_filter]
      simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
      have hconst : ∀ (n : ℕ) (f : Fin n → ℕ × ℕ) (a : ℕ × ℕ), (∀ i, f i = a) →
          (∑ i : Fin n, if (f i).2 = k'.val then (f i).1 else 0) =
            if a.2 = k'.val then n * a.1 else 0 := fun n f a hf ↦ by
        simp_rw [hf]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun k _ ↦
            hconst _ (fun y ↦ varBufNodeType (.inl (.inl ⟨k, y⟩))) (1, 0) (fun _ ↦ rfl),
          Finset.sum_congr rfl fun k _ ↦
            hconst _ (fun y ↦ varBufNodeType (.inl (.inr ⟨k, y⟩))) (0, k.val + 1) (fun _ ↦ rfl),
          Finset.sum_congr rfl fun k'₀ _ ↦
            hconst _ (fun y ↦ varBufNodeType (.inr (.inl ⟨k'₀, y⟩))) (1, k'₀.val) (fun _ ↦ rfl),
          Finset.sum_congr rfl fun k'₀ _ ↦
            hconst _ (fun y ↦ varBufNodeType (.inr (.inr ⟨k'₀, y⟩))) (k'₀.val, 0) (fun _ ↦ rfl)]
      simp only [mul_one, mul_zero, ite_self, Finset.sum_const_zero, add_zero]
      have hs1 : (∑ k : Fin K, if (0 : ℕ) = k'.val then varRemOutAt edgeChoices k else 0) =
          if k'.val = 0 then ∑ k : Fin K, varRemOutAt edgeChoices k else 0 := by
        by_cases hk0 : k'.val = 0
        · simp [hk0]
        · have h0ne : (0 : ℕ) ≠ k'.val := Ne.symm hk0
          simp [hk0, h0ne]
      have hs3 : (∑ k'₀ : Fin (K + 1), if k'₀.val = k'.val then
          varERight edgeChoices k'₀ - varNRight nodeChoices k'₀ else 0) =
          varERight edgeChoices k' - varNRight nodeChoices k' := by
        rw [Finset.sum_eq_single k']; · simp
        · intro k'₀ _ hne; rw [ite_eq_right (fun h ↦ hne (Fin.ext h))]
        · simp
      have hs4 : (∑ k'₀ : Fin (K + 1), if (0 : ℕ) = k'.val then
          (varERight edgeChoices k'₀ - varNRight nodeChoices k'₀) * k'₀.val else 0) =
          if k'.val = 0 then
            ∑ k₀ : Fin K, (k₀.val + 1) *
              (varERight edgeChoices k₀.succ - varNRight nodeChoices k₀.succ)
          else 0 := by
        by_cases hk0 : k'.val = 0
        · simp only [hk0, ↓reduceIte]; rw [Fin.sum_univ_succ]; simp [Fin.val_succ, Nat.mul_comm]
        · have h0ne : (0 : ℕ) ≠ k'.val := Ne.symm hk0
          simp [hk0, h0ne]
      simp only [hs1, hs3, hs4]; split_ifs <;> omega
  rw [hleft_sum, hright_sum, varStep2RightCount]
  have hle := hAcc.varNRight_le_varERight k'; omega

end Step2AndStep3

section Step4AndConstructedGraph

/-- Target-stub slot `(u, i)` for a vertex `u` with `outDeg u = t` and stub index `i < inDeg u`. -/
abbrev VarTargetSlot {N : ℕ} (outDeg inDeg : Fin N → ℕ) (t : ℕ) : Type :=
  Σ u : {v : Fin N // outDeg v = t}, Fin (inDeg u.1)

/-- Cardinality of `VarTargetSlot outDeg inDeg k'.val` under target-stub balance. -/
lemma card_varTargetSlot {N K : ℕ} (outDeg inDeg : Fin N → ℕ)
    (stubCount : Fin (K + 1) → ℕ)
    (hbal : ∀ k' : Fin (K + 1),
      (∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ outDeg v = k'.val), inDeg v) = stubCount k')
    (k' : Fin (K + 1)) :
    Fintype.card (VarTargetSlot outDeg inDeg k'.val) = stubCount k' := by
  simp only [VarTargetSlot, Fintype.card_sigma, Fintype.card_fin]
  refine (Finset.sum_bij (fun (u : {v : Fin N // outDeg v = k'.val}) _ ↦ u.1)
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).trans (hbal k')

/-- Canonical equivalence indexing target stubs of out-degree `k'` by `Fin (stubCount k')`. -/
noncomputable def varTargetEquiv {N K : ℕ} (outDeg inDeg : Fin N → ℕ)
    (stubCount : Fin (K + 1) → ℕ)
    (hbal : ∀ k' : Fin (K + 1),
      (∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ outDeg v = k'.val), inDeg v) = stubCount k')
    (k' : Fin (K + 1)) :
    VarTargetSlot outDeg inDeg k'.val ≃ Fin (stubCount k') :=
  Fintype.equivFinOfCardEq (card_varTargetSlot outDeg inDeg stubCount hbal k')

/-- Target-stub lookup mapping `x : Fin (stubCount k')` to its owning vertex `v : Fin N`
with `outDeg v = k'.val`. -/
noncomputable def varPairedTargetVertex {N K : ℕ} (outDeg inDeg : Fin N → ℕ)
    (stubCount : Fin (K + 1) → ℕ)
    (hbal : ∀ k' : Fin (K + 1),
      (∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ outDeg v = k'.val), inDeg v) = stubCount k')
    (k' : Fin (K + 1)) (x : Fin (stubCount k')) : Fin N :=
  ((varTargetEquiv outDeg inDeg stubCount hbal k').symm x).1.1

lemma varPairedTargetVertex_outDeg {N K : ℕ} (outDeg inDeg : Fin N → ℕ)
    (stubCount : Fin (K + 1) → ℕ)
    (hbal : ∀ k' : Fin (K + 1),
      (∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ outDeg v = k'.val), inDeg v) = stubCount k')
    (k' : Fin (K + 1)) (x : Fin (stubCount k')) :
    outDeg (varPairedTargetVertex outDeg inDeg stubCount hbal k' x) = k'.val := by
  dsimp [varPairedTargetVertex]
  exact ((varTargetEquiv outDeg inDeg stubCount hbal k').symm x).1.2

theorem card_filter_varPairedTargetVertex {N K : ℕ} (outDeg inDeg : Fin N → ℕ)
    (stubCount : Fin (K + 1) → ℕ)
    (hbal : ∀ k' : Fin (K + 1),
      (∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ outDeg v = k'.val), inDeg v) = stubCount k')
    (k' : Fin (K + 1)) (v : Fin N) :
    (Finset.univ.filter fun x ↦
        varPairedTargetVertex outDeg inDeg stubCount hbal k' x = v).card =
      if outDeg v = k'.val then inDeg v else 0 := by
  split_ifs with hv
  · refine (Finset.card_equiv
      (t := Finset.univ.filter fun p : VarTargetSlot outDeg inDeg k'.val ↦ p.1.1 = v)
      (varTargetEquiv outDeg inDeg stubCount hbal k').symm fun x ↦ ?_).trans ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    · refine (Finset.card_bij (s := Finset.univ)
        (t := Finset.univ.filter fun p : VarTargetSlot outDeg inDeg k'.val ↦ p.1.1 = v)
        (fun a _ ↦ ⟨⟨v, hv⟩, a⟩) ?_ ?_ ?_).symm.trans (Finset.card_fin (inDeg v))
      · intro a _; simp
      · intro a₁ _ a₂ _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      · intro p hp
        have hsub : p.1 = ⟨v, hv⟩ := Subtype.ext (Finset.mem_filter.mp hp).2
        rcases p with ⟨u, a⟩; dsimp only at hsub; subst hsub
        exact ⟨a, Finset.mem_univ _, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hv (hx ▸ varPairedTargetVertex_outDeg outDeg inDeg stubCount hbal k' x)

private lemma card_filter_pairedFiber {N E D : ℕ} (edgeClass : Fin E → Fin D)
    (stubCount : Fin D → ℕ)
    (hedge : ∀ d : Fin D, (Finset.univ.filter fun e : Fin E ↦ edgeClass e = d).card = stubCount d)
    (slotVertex : ∀ d : Fin D, Fin (stubCount d) → Fin N)
    (π : ∀ d : Fin D, Equiv.Perm (Fin (stubCount d)))
    (d₀ : Fin D) (v : Fin N)
    (hunique : ∀ e : Fin E,
      slotVertex (edgeClass e) (π (edgeClass e) (pairedEdgeIdx edgeClass stubCount hedge e)) = v →
      edgeClass e = d₀) :
    (Finset.univ.filter fun e : Fin E ↦
      slotVertex (edgeClass e)
        (π (edgeClass e) (pairedEdgeIdx edgeClass stubCount hedge e)) = v).card =
      (Finset.univ.filter fun x : Fin (stubCount d₀) ↦ slotVertex d₀ x = v).card := by
  let iso := (Finset.univ.filter fun e' : Fin E ↦ edgeClass e' = d₀).orderIsoOfFin (hedge d₀)
  have hsub_iso : ∀ (e : Fin E) (d' : Fin D) (hd' : d' = d₀)
      (hm : e ∈ Finset.univ.filter fun e' : Fin E ↦ edgeClass e' = d'),
      ((Finset.univ.filter fun e' : Fin E ↦ edgeClass e' = d').orderIsoOfFin
        (hedge d')).symm ⟨e, hm⟩ =
      Fin.cast (congrArg stubCount hd'.symm)
        (iso.symm ⟨e, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hd' ▸ (Finset.mem_filter.mp hm).2⟩⟩) := by
    rintro e _ rfl hm; rfl
  refine (Finset.card_bij
    (s := Finset.univ.filter fun x : Fin (stubCount d₀) ↦ slotVertex d₀ x = v)
    (t := Finset.univ.filter fun e : Fin E ↦
      slotVertex (edgeClass e)
        (π (edgeClass e) (pairedEdgeIdx edgeClass stubCount hedge e)) = v)
    (fun x _ ↦ (iso ((π d₀).symm x)).1) ?_ ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    let e : Fin E := (iso ((π d₀).symm x)).1
    have hd_e : edgeClass e = d₀ := (Finset.mem_filter.mp (iso _).2).2
    have hidx : Fin.cast (congrArg stubCount hd_e)
        (pairedEdgeIdx edgeClass stubCount hedge e) = (π d₀).symm x := by
      rw [pairedEdgeIdx_def, hsub_iso e (edgeClass e) hd_e
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)]
      simp [e]
    have hgen : ∀ (d' : Fin D) (hd' : d' = d₀) (y : Fin (stubCount d')),
        slotVertex d' (π d' y) = slotVertex d₀ (π d₀ (Fin.cast (congrArg stubCount hd') y)) := by
      rintro d' rfl y; rfl
    rw [hgen _ hd_e _, hidx, Equiv.apply_symm_apply]; exact hx
  · intro x₁ _ x₂ _ h; exact (π d₀).symm.injective (iso.injective (Subtype.ext h))
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hd_e : edgeClass e = d₀ := hunique e he
    let x : Fin (stubCount d₀) :=
      π d₀ (Fin.cast (congrArg stubCount hd_e) (pairedEdgeIdx edgeClass stubCount hedge e))
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hgen : ∀ (d' : Fin D) (hd' : d' = d₀) (y : Fin (stubCount d')),
          slotVertex d₀ (π d₀ (Fin.cast (congrArg stubCount hd') y)) =
            slotVertex d' (π d' y) := by rintro d' rfl y; rfl
      simpa [x] using (hgen _ hd_e _).trans he
    · dsimp only [x]
      rw [pairedEdgeIdx_def, hsub_iso e (edgeClass e) hd_e
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)]
      simp

/-- Step 4 directed multigraph on `Fin N` constructed on $A_N$ in Appendix A from permutations
`σ` (for left out-degrees) and `τ` (for right out-degrees). -/
noncomputable def varStep4MultiDigraph {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)}
    (hCons : SatisfiesVarA1 P Q) (hN : VarValidGraphSize P δ N)
    (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (varStep2LeftCount nodeChoices edgeChoices k)))
    (τ : ∀ k' : Fin (K + 1), Equiv.Perm (Fin (varStep2RightCount nodeChoices edgeChoices k'))) :
    MultiDigraph (Fin N) where
  Edge := Fin (varStep2EdgeCount nodeChoices edgeChoices)
  src e :=
    let k := (varStep2EdgeType nodeChoices edgeChoices e).1
    pairedVertex (varStep3OutDeg P δ N nodeChoices edgeChoices)
      (varStep2LeftCount nodeChoices edgeChoices) (hAcc.step3Left_stub_balance hCons hN) k
      (σ k (pairedEdgeIdx (fun e' ↦ (varStep2EdgeType nodeChoices edgeChoices e').1)
        (varStep2LeftCount nodeChoices edgeChoices)
        (card_filter_varStep2EdgeType_fst nodeChoices edgeChoices) e))
  tgt e :=
    let k' := (varStep2EdgeType nodeChoices edgeChoices e).2
    varPairedTargetVertex (varStep3OutDeg P δ N nodeChoices edgeChoices)
      (varStep3InDeg P δ N nodeChoices edgeChoices)
      (varStep2RightCount nodeChoices edgeChoices) (hAcc.step3Right_stub_balance hCons hN) k'
      (τ k' (pairedEdgeIdx (fun e' ↦ (varStep2EdgeType nodeChoices edgeChoices e').2)
        (varStep2RightCount nodeChoices edgeChoices)
        (card_filter_varStep2EdgeType_snd nodeChoices edgeChoices) e))

noncomputable instance instFintypeVarStep4Edge {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)}
    (hCons : SatisfiesVarA1 P Q) (hN : VarValidGraphSize P δ N)
    (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (varStep2LeftCount nodeChoices edgeChoices k)))
    (τ : ∀ k' : Fin (K + 1), Equiv.Perm (Fin (varStep2RightCount nodeChoices edgeChoices k'))) :
    Fintype (varStep4MultiDigraph hCons hN hAcc σ τ).Edge :=
  inferInstanceAs (Fintype (Fin (varStep2EdgeCount nodeChoices edgeChoices)))

section Step4Props

variable {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
  {δ : ℝ} {N M : ℕ}
  {nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
  {edgeChoices : Fin M → Fin K × Fin (K + 1)}
  (hCons : SatisfiesVarA1 P Q) (hN : VarValidGraphSize P δ N)
  (hAcc : VarIsAccepted P δ N nodeChoices edgeChoices)
  (σ : ∀ k : Fin K, Equiv.Perm (Fin (varStep2LeftCount nodeChoices edgeChoices k)))
  (τ : ∀ k' : Fin (K + 1), Equiv.Perm (Fin (varStep2RightCount nodeChoices edgeChoices k')))

theorem varStep4MultiDigraph_outDegree (v : Fin N) :
    (varStep4MultiDigraph hCons hN hAcc σ τ).outDegree v =
      varStep3OutDeg P δ N nodeChoices edgeChoices v := by
  let outDeg := varStep3OutDeg P δ N nodeChoices edgeChoices
  let stub := varStep2LeftCount nodeChoices edgeChoices
  let hbal := hAcc.step3Left_stub_balance hCons hN
  change (varStep4MultiDigraph hCons hN hAcc σ τ).outDegree v = outDeg v
  cases hdeg : outDeg v with
  | zero =>
    rw [MultiDigraph.outDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ he
    have hpd := pairedVertex_deg outDeg stub hbal
      (varStep2EdgeType nodeChoices edgeChoices e).1
      (σ _ (pairedEdgeIdx (fun e' ↦ (varStep2EdgeType nodeChoices edgeChoices e').1)
        stub (card_filter_varStep2EdgeType_fst nodeChoices edgeChoices) e))
    change pairedVertex outDeg stub hbal _ _ = v at he
    rw [he, hdeg] at hpd; omega
  | succ d =>
    have hle : d < K := by
      have h1 := varStep3OutDeg_le P δ N nodeChoices edgeChoices v
      change outDeg v ≤ K at h1; omega
    let k₀ : Fin K := ⟨d, hle⟩
    rw [MultiDigraph.outDegree_def]
    refine (card_filter_pairedFiber (fun e' ↦ (varStep2EdgeType nodeChoices edgeChoices e').1)
      stub (card_filter_varStep2EdgeType_fst nodeChoices edgeChoices)
      (pairedVertex outDeg stub hbal) σ k₀ v fun e he ↦ ?_).trans ?_
    · have hpd := pairedVertex_deg outDeg stub hbal
        (varStep2EdgeType nodeChoices edgeChoices e).1
        (σ _ (pairedEdgeIdx (fun e' ↦ (varStep2EdgeType nodeChoices edgeChoices e').1)
          stub (card_filter_varStep2EdgeType_fst nodeChoices edgeChoices) e))
      rw [he, hdeg] at hpd; exact Fin.ext (Nat.succ_injective hpd.symm)
    · rw [card_filter_pairedVertex, ite_eq_left hdeg]

theorem varStep4MultiDigraph_inDegree (v : Fin N) :
    (varStep4MultiDigraph hCons hN hAcc σ τ).inDegree v =
      varStep3InDeg P δ N nodeChoices edgeChoices v := by
  let outDeg := varStep3OutDeg P δ N nodeChoices edgeChoices
  let inDeg := varStep3InDeg P δ N nodeChoices edgeChoices
  let stub := varStep2RightCount nodeChoices edgeChoices
  let hbal := hAcc.step3Right_stub_balance hCons hN
  let k'₀ : Fin (K + 1) :=
    ⟨outDeg v, Nat.lt_succ_of_le (varStep3OutDeg_le P δ N nodeChoices edgeChoices v)⟩
  rw [MultiDigraph.inDegree_def]
  refine (card_filter_pairedFiber (fun e' ↦ (varStep2EdgeType nodeChoices edgeChoices e').2)
    stub (card_filter_varStep2EdgeType_snd nodeChoices edgeChoices)
    (varPairedTargetVertex outDeg inDeg stub hbal) τ k'₀ v fun e he ↦ ?_).trans ?_
  · have hpd := varPairedTargetVertex_outDeg outDeg inDeg stub hbal
      (varStep2EdgeType nodeChoices edgeChoices e).2
      (τ _ (pairedEdgeIdx (fun e' ↦ (varStep2EdgeType nodeChoices edgeChoices e').2)
        stub (card_filter_varStep2EdgeType_snd nodeChoices edgeChoices) e))
    rw [he] at hpd; exact Fin.ext hpd.symm
  · rw [card_filter_varPairedTargetVertex, ite_eq_left rfl]

theorem varStep4MultiDigraph_outOutEdgeType (e : Fin (varStep2EdgeCount nodeChoices edgeChoices)) :
    (varStep4MultiDigraph hCons hN hAcc σ τ).outOutEdgeType e =
      ((varStep2EdgeType nodeChoices edgeChoices e).1.val + 1,
        (varStep2EdgeType nodeChoices edgeChoices e).2.val) := by
  dsimp [MultiDigraph.outOutEdgeType]
  rw [varStep4MultiDigraph_outDegree, varStep4MultiDigraph_outDegree]
  dsimp [varStep4MultiDigraph]; rw [Prod.mk.injEq]
  exact ⟨pairedVertex_deg _ _ _ _ _, varPairedTargetVertex_outDeg _ _ _ _ _ _⟩

end Step4Props

/-- Sample space of the Appendix A randomized construction algorithm. -/
@[ext]
structure VarAlgoSample (J K N' M : ℕ) where
  /-- Step 1 i.i.d. node degree types `(j_v, k_v)`. -/
  nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)
  /-- Step 1 i.i.d. edge types `(k_e, k'_e)`. -/
  edgeChoices : Fin M → Fin K × Fin (K + 1)
  /-- Step 4 left-stub permutations by out-degree class. -/
  leftPerm : ∀ k : Fin K, Equiv.Perm (Fin (varStep2LeftCount nodeChoices edgeChoices k))
  /-- Step 4 right-stub permutations by right-out-degree class. -/
  rightPerm : ∀ k' : Fin (K + 1), Equiv.Perm (Fin (varStep2RightCount nodeChoices edgeChoices k'))
/-- Step 1 random state `(nodeChoices, edgeChoices)` in Appendix A. -/
abbrev VarStep1State (J K N' M : ℕ) : Type :=
  (Fin N' → Fin (J + 1) × Fin (K + 1)) × (Fin M → Fin K × Fin (K + 1))
/-- Step 4 pairing permutations `(leftPerm, rightPerm)` in Appendix A. -/
abbrev VarPairingState {J K N' M : ℕ}
    (nc : Fin N' → Fin (J + 1) × Fin (K + 1)) (ec : Fin M → Fin K × Fin (K + 1)) : Type :=
  (∀ k : Fin K, Equiv.Perm (Fin (varStep2LeftCount nc ec k))) ×
    (∀ k' : Fin (K + 1), Equiv.Perm (Fin (varStep2RightCount nc ec k')))
/-- Equivalence decomposing `VarAlgoSample` into Step 1 state and Step 4 permutations. -/
def varAlgoSampleEquiv (J K N' M : ℕ) :
    VarAlgoSample J K N' M ≃ Σ s₁ : VarStep1State J K N' M, VarPairingState s₁.1 s₁.2 where
  toFun ω := ⟨(ω.nodeChoices, ω.edgeChoices), (ω.leftPerm, ω.rightPerm)⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance instFintypeVarAlgoSample (J K N' M : ℕ) : Fintype (VarAlgoSample J K N' M) :=
  Fintype.ofEquiv _ (varAlgoSampleEquiv J K N' M).symm
instance instDecidableEqVarAlgoSample (J K N' M : ℕ) : DecidableEq (VarAlgoSample J K N' M) :=
  fun a b ↦ decidable_of_iff (varAlgoSampleEquiv J K N' M a = varAlgoSampleEquiv J K N' M b)
    (varAlgoSampleEquiv J K N' M).injective.eq_iff
instance instMeasurableSpaceVarAlgoSample (J K N' M : ℕ) :
    MeasurableSpace (VarAlgoSample J K N' M) := ⊤
instance instDiscreteMeasurableSpaceVarAlgoSample (J K N' M : ℕ) :
    DiscreteMeasurableSpace (VarAlgoSample J K N' M) := ⟨fun _ ↦ trivial⟩

noncomputable instance instDecidableVarIsAccepted {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (varNPrime P δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) :
    Decidable (VarIsAccepted P δ N nodeChoices edgeChoices) :=
  Classical.propDecidable _

/-- Edge count of `varConstructedMultiDigraph`: `varStep2EdgeCount` on $A_N$ and `1` on $A_N^c$. -/
noncomputable def varAlgoEdgeCount {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) {M : ℕ} (ω : VarAlgoSample J K (varNPrime P δ N) M) : ℕ :=
  if VarIsAccepted P δ N ω.nodeChoices ω.edgeChoices then
    varStep2EdgeCount ω.nodeChoices ω.edgeChoices
  else 1

/-- Assembled directed multigraph on `Fin N` produced by the Appendix A algorithm:
Step 4 multigraph on the acceptance event $A_N$, and the single-edge fallback on $A_N^c$. -/
noncomputable def varConstructedMultiDigraph {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
    (hCons : SatisfiesVarA1 P Q) (δ : ℝ) (N : ℕ) (hN : VarValidGraphSize P δ N)
    {M : ℕ} (ω : VarAlgoSample J K (varNPrime P δ N) M) : MultiDigraph (Fin N) where
  Edge := Fin (varAlgoEdgeCount P δ N ω)
  src e :=
    if hAcc : VarIsAccepted P δ N ω.nodeChoices ω.edgeChoices then
      (varStep4MultiDigraph hCons hN hAcc ω.leftPerm ω.rightPerm).src
        (Fin.cast (by unfold varAlgoEdgeCount; exact ite_eq_left hAcc) e)
    else
      (fallbackMultiDigraph N (two_le_of_varValidGraphSize hCons.one_le_right hN)).src
        (Fin.cast (by unfold varAlgoEdgeCount; exact ite_eq_right hAcc) e)
  tgt e :=
    if hAcc : VarIsAccepted P δ N ω.nodeChoices ω.edgeChoices then
      (varStep4MultiDigraph hCons hN hAcc ω.leftPerm ω.rightPerm).tgt
        (Fin.cast (by unfold varAlgoEdgeCount; exact ite_eq_left hAcc) e)
    else
      (fallbackMultiDigraph N (two_le_of_varValidGraphSize hCons.one_le_right hN)).tgt
        (Fin.cast (by unfold varAlgoEdgeCount; exact ite_eq_right hAcc) e)

noncomputable instance instFintypeVarConstructedEdge {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
    (hCons : SatisfiesVarA1 P Q) (δ : ℝ) (N : ℕ) (hN : VarValidGraphSize P δ N)
    {M : ℕ} (ω : VarAlgoSample J K (varNPrime P δ N) M) :
    Fintype (varConstructedMultiDigraph hCons δ N hN ω).Edge :=
  inferInstanceAs (Fintype (Fin (varAlgoEdgeCount P δ N ω)))

section ConstructedProps

variable {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
  (hCons : SatisfiesVarA1 P Q) {δ : ℝ} {N M : ℕ}
  (hN : VarValidGraphSize P δ N) {ω : VarAlgoSample J K (varNPrime P δ N) M}

private lemma varConstructedMultiDigraph_src_accepted
    (hAcc : VarIsAccepted P δ N ω.nodeChoices ω.edgeChoices)
    (e : (varConstructedMultiDigraph hCons δ N hN ω).Edge) :
    (varConstructedMultiDigraph hCons δ N hN ω).src e =
      (varStep4MultiDigraph hCons hN hAcc ω.leftPerm ω.rightPerm).src
        (Fin.cast (by unfold varAlgoEdgeCount; exact ite_eq_left hAcc) e) := dite_eq_left hAcc

private lemma varConstructedMultiDigraph_tgt_accepted
    (hAcc : VarIsAccepted P δ N ω.nodeChoices ω.edgeChoices)
    (e : (varConstructedMultiDigraph hCons δ N hN ω).Edge) :
    (varConstructedMultiDigraph hCons δ N hN ω).tgt e =
      (varStep4MultiDigraph hCons hN hAcc ω.leftPerm ω.rightPerm).tgt
        (Fin.cast (by unfold varAlgoEdgeCount; exact ite_eq_left hAcc) e) := dite_eq_left hAcc

theorem varConstructedMultiDigraph_outDegree_of_accepted
    (hAcc : VarIsAccepted P δ N ω.nodeChoices ω.edgeChoices) (v : Fin N) :
    (varConstructedMultiDigraph hCons δ N hN ω).outDegree v =
      varStep3OutDeg P δ N ω.nodeChoices ω.edgeChoices v := by
  rw [← varStep4MultiDigraph_outDegree hCons hN hAcc ω.leftPerm ω.rightPerm v,
    MultiDigraph.outDegree_def, MultiDigraph.outDegree_def]
  have hcast : varAlgoEdgeCount P δ N ω = varStep2EdgeCount ω.nodeChoices ω.edgeChoices := by
    unfold varAlgoEdgeCount; exact ite_eq_left hAcc
  refine Finset.card_equiv (Fin.castOrderIso hcast).toEquiv fun e ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    varConstructedMultiDigraph_src_accepted hCons hN hAcc e]; rfl

theorem varConstructedMultiDigraph_inDegree_of_accepted
    (hAcc : VarIsAccepted P δ N ω.nodeChoices ω.edgeChoices) (v : Fin N) :
    (varConstructedMultiDigraph hCons δ N hN ω).inDegree v =
      varStep3InDeg P δ N ω.nodeChoices ω.edgeChoices v := by
  rw [← varStep4MultiDigraph_inDegree hCons hN hAcc ω.leftPerm ω.rightPerm v,
    MultiDigraph.inDegree_def, MultiDigraph.inDegree_def]
  have hcast : varAlgoEdgeCount P δ N ω = varStep2EdgeCount ω.nodeChoices ω.edgeChoices := by
    unfold varAlgoEdgeCount; exact ite_eq_left hAcc
  refine Finset.card_equiv (Fin.castOrderIso hcast).toEquiv fun e ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    varConstructedMultiDigraph_tgt_accepted hCons hN hAcc e]; rfl

/-- Every Step 1 vertex $v < N'$ retains its exact sampled node type $(j_v, k_v)$ in
`varConstructedMultiDigraph` on $A_N$. -/
theorem varConstructedMultiDigraph_nodeType_lt_of_accepted
    (hAcc : VarIsAccepted P δ N ω.nodeChoices ω.edgeChoices) {v : Fin N}
    (hv : v.val < varNPrime P δ N) :
    (varConstructedMultiDigraph hCons δ N hN ω).nodeType v =
      ((ω.nodeChoices ⟨v.val, hv⟩).1.val, (ω.nodeChoices ⟨v.val, hv⟩).2.val) := by
  rw [MultiDigraph.nodeType_def, varConstructedMultiDigraph_inDegree_of_accepted hCons hN hAcc,
    varConstructedMultiDigraph_outDegree_of_accepted hCons hN hAcc,
    varStep3InDeg_lt _ _ hv, varStep3OutDeg_lt _ _ hv]

/-- Every Step 1 edge $e_0 : \mathrm{Fin}\,M$ retains its exact sampled out-out edge type
$(k_{e_0} + 1, k'_{e_0})$ in `varConstructedMultiDigraph` on $A_N$. -/
theorem varConstructedMultiDigraph_outOutEdgeType_castLE_of_accepted
    (hAcc : VarIsAccepted P δ N ω.nodeChoices ω.edgeChoices) (e₀ : Fin M) :
    (varConstructedMultiDigraph hCons δ N hN ω).outOutEdgeType
      (Fin.castLE ((le_varStep2EdgeCount ω.nodeChoices ω.edgeChoices).trans
        (by unfold varAlgoEdgeCount; rw [ite_eq_left hAcc])) e₀) =
      ((ω.edgeChoices e₀).1.val + 1, (ω.edgeChoices e₀).2.val) := by
  have ho : ∀ v, (varConstructedMultiDigraph hCons δ N hN ω).outDegree v =
      (varStep4MultiDigraph hCons hN hAcc ω.leftPerm ω.rightPerm).outDegree v := fun v ↦ by
    rw [varConstructedMultiDigraph_outDegree_of_accepted hCons hN hAcc,
      varStep4MultiDigraph_outDegree]
  set e : (varConstructedMultiDigraph hCons δ N hN ω).Edge :=
    Fin.castLE ((le_varStep2EdgeCount ω.nodeChoices ω.edgeChoices).trans
      (by unfold varAlgoEdgeCount; rw [ite_eq_left hAcc])) e₀
  rw [MultiDigraph.outOutEdgeType_def, varConstructedMultiDigraph_src_accepted hCons hN hAcc,
    varConstructedMultiDigraph_tgt_accepted hCons hN hAcc, ho, ho]
  have hcast_eq : Fin.cast (by unfold varAlgoEdgeCount; exact ite_eq_left hAcc) e =
      Fin.castLE (le_varStep2EdgeCount ω.nodeChoices ω.edgeChoices) e₀ := by ext; rfl
  change (varStep4MultiDigraph hCons hN hAcc ω.leftPerm ω.rightPerm).outOutEdgeType _ = _
  rw [hcast_eq, varStep4MultiDigraph_outOutEdgeType, varStep2EdgeType_castLE]

theorem varConstructedMultiDigraph_edgeCount_of_not_accepted
    (hNot : ¬ VarIsAccepted P δ N ω.nodeChoices ω.edgeChoices) :
    (varConstructedMultiDigraph hCons δ N hN ω).edgeCount = 1 := by
  rw [MultiDigraph.edgeCount_def]; change Fintype.card (Fin (varAlgoEdgeCount P δ N ω)) = 1
  rw [Fintype.card_fin]; unfold varAlgoEdgeCount; exact ite_eq_right hNot

end ConstructedProps
end Step4AndConstructedGraph
end Papers.arxiv_1510_00575
