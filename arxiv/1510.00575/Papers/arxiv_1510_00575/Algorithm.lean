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
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Assortative Configuration Graph Construction Algorithm

This module formalizes the exact 6-step randomized construction algorithm from Section 3 of
*Construction of Directed Assortative Configuration Graphs* (`arXiv:1510.00575v2` by Philippe
Deprez and Mario V. Wüthrich), producing a finite directed multigraph `MultiDigraph (Fin N)` on
`N` vertices from a node-type distribution $P$ and edge-type distribution $Q$:

1. **Sample size decomposition and Step 1 statistics**: `NPrime`, `ValidGraphSize`,
   `NDoublePrime`, `genEdgeCount`, node counts `nOutPlus`, `nInMinus`, raw edge counts
   `edgeOutRaw`, `edgeInRaw`, and ceiling node-requirement counts `eOutPlus`, `eInMinus`.
2. **Acceptance event $A_N$**: `IsAccepted`, together with the deterministic domination and gap
   bounds `IsAccepted.nOutPlus_le_eOutPlus`, `IsAccepted.sum_eOutPlus_sub_nOutPlus_le`,
   `IsAccepted.nInMinus_le_eInMinus`, and `IsAccepted.sum_eInMinus_sub_nInMinus_le`.
3. **Step 2 remainders and added edges**: `remOutAt`, `remInAt`, `remOutTotal`, `remInTotal`,
   `step2EdgeCount`, `step2EdgeType`, and exact edge-class cardinalities.
4. **Step 3 deterministic degree matching**: `step3OutDeg`, `step3InDeg`, buffer-budget bounds,
   and exact stub-balance identities matching node degrees to Step 2 edge classes.
5. **Steps 4–6 graph construction and joint probability space**: uniform degree-class stub pairing
   (`step4MultiDigraph`), deterministic single-edge fallback on $A_N^c$ (`fallbackMultiDigraph`),
   the assembled graph `constructedMultiDigraph`, the finite probability space `AlgoSample`,
   `algoPMF`, `algoMeasure`, and exact single- and two-slot permutation counting lemmas.

## Main declarations

- `NPrime`, `ValidGraphSize`, `NDoublePrime`, `genEdgeCount`
- `nOutPlus`, `nInMinus`, `edgeOutRaw`, `edgeInRaw`, `eOutPlus`, `eInMinus`, `IsAccepted`
- `remOutAt`, `remInAt`, `remOutTotal`, `remInTotal`, `step2EdgeCount`, `step2OutCount`,
  `step2InCount`, `step2EdgeType`
- `step3OutDeg`, `step3InDeg`, `step4MultiDigraph`, `fallbackMultiDigraph`,
  `constructedMultiDigraph`
- `AlgoSample`, `uniformPMF`, `step1PMF`, `outPairingPMF`, `inPairingPMF`, `algoPMF`,
  `algoMeasure`, `isProbabilityMeasure_algoMeasure`

## Source correspondence

- `Final.tex`, Section 3 (Construction of directed assortative
  configuration graphs): sample size decomposition, Steps 1–6, and deterministic buffer bounds.
-/

@[expose] public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_1510_00575

section SampleSizeAndStep1

/-- Number of randomly sampled vertices $N' = N - (2\lceil N^\delta \rceil + \max(J^2, K^2))$. -/
noncomputable def NPrime (J K : ℕ) (δ : ℝ) (N : ℕ) : ℕ :=
  N - (2 * Nat.ceil ((N : ℝ) ^ δ) + max (J ^ 2) (K ^ 2))

/-- Unfolding formula for `NPrime`. -/
lemma NPrime_def (J K : ℕ) (δ : ℝ) (N : ℕ) :
    NPrime J K δ N = N - (2 * Nat.ceil ((N : ℝ) ^ δ) + max (J ^ 2) (K ^ 2)) :=
  rfl

/-- Validity condition ensuring $N' \ge 1$ in
$N = N' + 2\lceil N^\delta \rceil + \max(J^2, K^2)$. -/
def ValidGraphSize (J K : ℕ) (δ : ℝ) (N : ℕ) : Prop :=
  2 * Nat.ceil ((N : ℝ) ^ δ) + max (J ^ 2) (K ^ 2) < N

/-- Characterization of `ValidGraphSize`. -/
@[simp, grind =]
theorem validGraphSize_iff {J K : ℕ} {δ : ℝ} {N : ℕ} :
    ValidGraphSize J K δ N ↔ 2 * Nat.ceil ((N : ℝ) ^ δ) + max (J ^ 2) (K ^ 2) < N := Iff.rfl

noncomputable instance instDecidableValidGraphSize (J K : ℕ) (δ : ℝ) (N : ℕ) :
    Decidable (ValidGraphSize J K δ N) :=
  Classical.propDecidable _

/-- Augmented sample size $N'' = N' + \lceil N^\delta \rceil$ for Step 1 edge generation. -/
noncomputable def NDoublePrime (J K : ℕ) (δ : ℝ) (N : ℕ) : ℕ :=
  NPrime J K δ N + Nat.ceil ((N : ℝ) ^ δ)

/-- Unfolding formula for `NDoublePrime`. -/
lemma NDoublePrime_def (J K : ℕ) (δ : ℝ) (N : ℕ) :
    NDoublePrime J K δ N = NPrime J K δ N + Nat.ceil ((N : ℝ) ^ δ) :=
  rfl

/-- Number of edges $\lceil z N'' \rceil$ generated in Step 1. -/
noncomputable def genEdgeCount (z : ℝ) (N'' : ℕ) : ℕ :=
  Nat.ceil (z * (N'' : ℝ))

lemma NPrime_pos_of_valid {J K : ℕ} {δ : ℝ} {N : ℕ} (hN : ValidGraphSize J K δ N) :
    0 < NPrime J K δ N := by
  rw [NPrime]; rw [validGraphSize_iff] at hN; omega

lemma NPrime_le (J K : ℕ) (δ : ℝ) (N : ℕ) : NPrime J K δ N ≤ N := Nat.sub_le _ _

lemma NPrime_lt_of_valid {J K : ℕ} {δ : ℝ} {N : ℕ} (hN : ValidGraphSize J K δ N) :
    NPrime J K δ N < N := by
  rw [validGraphSize_iff] at hN
  have hNpos : 0 < N := by omega
  have hceil : 0 < Nat.ceil ((N : ℝ) ^ δ) :=
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNpos) δ)
  rw [NPrime]; omega

lemma sub_NPrime_eq {J K : ℕ} {δ : ℝ} {N : ℕ} (hN : ValidGraphSize J K δ N) :
    N - NPrime J K δ N = 2 * Nat.ceil ((N : ℝ) ^ δ) + max (J ^ 2) (K ^ 2) := by
  rw [NPrime]; rw [validGraphSize_iff] at hN; omega

lemma NDoublePrime_pos_of_valid {J K : ℕ} {δ : ℝ} {N : ℕ} (hN : ValidGraphSize J K δ N) :
    0 < NDoublePrime J K δ N :=
  lt_of_lt_of_le (NPrime_pos_of_valid hN) (Nat.le_add_right _ _)

lemma NDoublePrime_le_of_valid {J K : ℕ} {δ : ℝ} {N : ℕ} (hN : ValidGraphSize J K δ N) :
    NDoublePrime J K δ N ≤ N := by
  rw [NDoublePrime, NPrime]; rw [validGraphSize_iff] at hN; omega

lemma two_le_of_validGraphSize {J K : ℕ} {δ : ℝ} {N : ℕ}
    (hJ : 1 ≤ J) (_hK : 1 ≤ K) (hN : ValidGraphSize J K δ N) : 2 ≤ N := by
  have hmax : 1 ≤ max (J ^ 2) (K ^ 2) := (one_le_pow₀ hJ).trans (le_max_left _ _)
  rw [validGraphSize_iff] at hN; omega

lemma genEdgeCount_pos {z : ℝ} {N'' : ℕ} (hz : 0 < z) (hN'' : 0 < N'') :
    0 < genEdgeCount z N'' :=
  Nat.ceil_pos.mpr (mul_pos hz (Nat.cast_pos.mpr hN''))

lemma le_genEdgeCount (z : ℝ) (N'' : ℕ) : z * (N'' : ℝ) ≤ (genEdgeCount z N'' : ℝ) :=
  Nat.le_ceil _

/-- Step 1 count $n_{k+1}^+$ of sampled vertices having out-degree $k + 1$. -/
def nOutPlus {J K N' : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun v ↦ (nodeChoices v).2 = k.succ).card

/-- Unfolding formula for `nOutPlus`. -/
lemma nOutPlus_def {J K N' : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)) (k : Fin K) :
    nOutPlus nodeChoices k = (Finset.univ.filter fun v ↦ (nodeChoices v).2 = k.succ).card :=
  rfl

/-- Step 1 count $n_{j+1}^-$ of sampled vertices having in-degree $j + 1$. -/
def nInMinus {J K N' : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)) (j : Fin J) : ℕ :=
  (Finset.univ.filter fun v ↦ (nodeChoices v).1 = j.succ).card

/-- Unfolding formula for `nInMinus`. -/
lemma nInMinus_def {J K N' : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)) (j : Fin J) :
    nInMinus nodeChoices j = (Finset.univ.filter fun v ↦ (nodeChoices v).1 = j.succ).card :=
  rfl

/-- Step 1 count $\sum_e 1_{\{k_e = k + 1\}}$ of sampled edges with source out-degree $k + 1$. -/
def edgeOutRaw {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun e ↦ (edgeChoices e).1 = k).card

/-- Unfolding formula for `edgeOutRaw`. -/
lemma edgeOutRaw_def {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) :
    edgeOutRaw edgeChoices k = (Finset.univ.filter fun e ↦ (edgeChoices e).1 = k).card :=
  rfl

/-- Step 1 count $\sum_e 1_{\{j_e = j + 1\}}$ of sampled edges with target in-degree $j + 1$. -/
def edgeInRaw {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) : ℕ :=
  (Finset.univ.filter fun e ↦ (edgeChoices e).2 = j).card

/-- Unfolding formula for `edgeInRaw`. -/
lemma edgeInRaw_def {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) :
    edgeInRaw edgeChoices j = (Finset.univ.filter fun e ↦ (edgeChoices e).2 = j).card :=
  rfl

/-- Step 1 node requirement $e_{k+1}^+ = \lceil \frac{1}{k+1} \text{edgeOutRaw}_k \rceil$. -/
def eOutPlus {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) : ℕ :=
  (edgeOutRaw edgeChoices k + k.val) / (k.val + 1)

/-- Step 1 node requirement $e_{j+1}^- = \lceil \frac{1}{j+1} \text{edgeInRaw}_j \rceil$. -/
def eInMinus {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) : ℕ :=
  (edgeInRaw edgeChoices j + j.val) / (j.val + 1)

theorem sum_edgeOutRaw_eq {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) :
    ∑ k : Fin K, edgeOutRaw edgeChoices k = M := by
  simp_rw [edgeOutRaw]; rw [Finset.sum_card_fiberwise_eq_card_filter]; simp

theorem sum_edgeInRaw_eq {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) :
    ∑ j : Fin J, edgeInRaw edgeChoices j = M := by
  simp_rw [edgeInRaw]; rw [Finset.sum_card_fiberwise_eq_card_filter]; simp

theorem sum_nOutPlus_le {J K N' : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)) :
    ∑ k : Fin K, nOutPlus nodeChoices k ≤ N' := by
  have hsum : ∑ k : Fin (K + 1), (Finset.univ.filter fun v ↦ (nodeChoices v).2 = k).card = N' := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
  rw [Fin.sum_univ_succ] at hsum; simp only [nOutPlus]; omega

theorem sum_nInMinus_le {J K N' : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)) :
    ∑ j : Fin J, nInMinus nodeChoices j ≤ N' := by
  have hsum : ∑ j : Fin (J + 1), (Finset.univ.filter fun v ↦ (nodeChoices v).1 = j).card = N' := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
  rw [Fin.sum_univ_succ] at hsum; simp only [nInMinus]; omega

private lemma div_add_pred_mul_ge (a k : ℕ) : a ≤ (k + 1) * ((a + k) / (k + 1)) := by
  have hdm := Nat.div_add_mod (a + k) (k + 1)
  have hmod : (a + k) % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos k))
  omega

private lemma div_add_pred_mul_sub_le (a k : ℕ) : (k + 1) * ((a + k) / (k + 1)) - a ≤ k := by
  have hdm := Nat.div_add_mod (a + k) (k + 1); omega

private lemma div_add_pred_eq_ceil (a k : ℕ) :
    (a + k) / (k + 1) = Nat.ceil ((a : ℝ) / ((k : ℝ) + 1)) := by
  by_cases hzero : (a + k) / (k + 1) = 0
  · have hlt : a + k < k + 1 := (Nat.div_eq_zero_iff.mp hzero).resolve_left (Nat.succ_ne_zero k)
    have ha : a = 0 := by omega
    simp [ha]
  · symm; rw [Nat.ceil_eq_iff hzero]
    have h1 := div_add_pred_mul_ge a k
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos : 1 ≤ (a + k) / (k + 1) := Nat.pos_of_ne_zero hzero
    refine ⟨?_, ?_⟩
    · have hdm := Nat.div_mul_le_self (a + k) (k + 1)
      have hsub : ((a + k) / (k + 1) - 1) * (k + 1) + (k + 1) =
          ((a + k) / (k + 1)) * (k + 1) := by
        have h1 : (a + k) / (k + 1) - 1 + 1 = (a + k) / (k + 1) := Nat.sub_add_cancel hpos
        calc ((a + k) / (k + 1) - 1) * (k + 1) + (k + 1)
            = ((a + k) / (k + 1) - 1 + 1) * (k + 1) := by ring
          _ = ((a + k) / (k + 1)) * (k + 1) := by rw [h1]
      have hlt : ((a + k) / (k + 1) - 1) * (k + 1) < a := by omega
      have hltR : (((a + k) / (k + 1) - 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ)) < (a : ℝ) := by
        exact_mod_cast hlt
      push_cast at hltR; rwa [lt_div_iff₀ hkpos]
    · rw [div_le_iff₀ hkpos]
      have h1R : (a : ℝ) ≤ ((k : ℝ) + 1) * (((a + k) / (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      linarith

theorem eOutPlus_mul_ge {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) :
    edgeOutRaw edgeChoices k ≤ (k.val + 1) * eOutPlus edgeChoices k :=
  div_add_pred_mul_ge _ _

theorem eOutPlus_mul_sub_le {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) :
    (k.val + 1) * eOutPlus edgeChoices k - edgeOutRaw edgeChoices k ≤ k.val :=
  div_add_pred_mul_sub_le _ _

theorem eOutPlus_eq_ceil {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) :
    eOutPlus edgeChoices k = Nat.ceil ((edgeOutRaw edgeChoices k : ℝ) / ((k.val : ℝ) + 1)) :=
  div_add_pred_eq_ceil _ _

theorem eInMinus_mul_ge {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) :
    edgeInRaw edgeChoices j ≤ (j.val + 1) * eInMinus edgeChoices j :=
  div_add_pred_mul_ge _ _

theorem eInMinus_mul_sub_le {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) :
    (j.val + 1) * eInMinus edgeChoices j - edgeInRaw edgeChoices j ≤ j.val :=
  div_add_pred_mul_sub_le _ _

theorem eInMinus_eq_ceil {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) :
    eInMinus edgeChoices j = Nat.ceil ((edgeInRaw edgeChoices j : ℝ) / ((j.val : ℝ) + 1)) :=
  div_add_pred_eq_ceil _ _

end SampleSizeAndStep1

section AcceptanceEvent

/-- The Step 1 acceptance event $A_N$. -/
def IsAccepted {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin J) : Prop :=
  (∀ k : Fin K,
    |(nOutPlus nodeChoices k : ℝ) - outMarginalP P k.succ * (NPrime J K δ N : ℝ)| ≤
      outMarginalP P k.succ * (N : ℝ) ^ δ / 2 ∧
    |(eOutPlus edgeChoices k : ℝ) - outMarginalP P k.succ * (NDoublePrime J K δ N : ℝ)| ≤
      outMarginalP P k.succ * (N : ℝ) ^ δ / 2) ∧
  (∀ j : Fin J,
    |(nInMinus nodeChoices j : ℝ) - inMarginalP P j.succ * (NPrime J K δ N : ℝ)| ≤
      inMarginalP P j.succ * (N : ℝ) ^ δ / 2 ∧
    |(eInMinus edgeChoices j : ℝ) - inMarginalP P j.succ * (NDoublePrime J K δ N : ℝ)| ≤
      inMarginalP P j.succ * (N : ℝ) ^ δ / 2)

/-- Characterization of `IsAccepted`. -/
@[simp, grind =]
theorem isAccepted_iff {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} :
    IsAccepted P δ N nodeChoices edgeChoices ↔
      (∀ k : Fin K,
        |(nOutPlus nodeChoices k : ℝ) - outMarginalP P k.succ * (NPrime J K δ N : ℝ)| ≤
          outMarginalP P k.succ * (N : ℝ) ^ δ / 2 ∧
        |(eOutPlus edgeChoices k : ℝ) - outMarginalP P k.succ * (NDoublePrime J K δ N : ℝ)| ≤
          outMarginalP P k.succ * (N : ℝ) ^ δ / 2) ∧
      (∀ j : Fin J,
        |(nInMinus nodeChoices j : ℝ) - inMarginalP P j.succ * (NPrime J K δ N : ℝ)| ≤
          inMarginalP P j.succ * (N : ℝ) ^ δ / 2 ∧
        |(eInMinus edgeChoices j : ℝ) - inMarginalP P j.succ * (NDoublePrime J K δ N : ℝ)| ≤
          inMarginalP P j.succ * (N : ℝ) ^ δ / 2) :=
  Iff.rfl

noncomputable instance instDecidableIsAccepted {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin J) :
    Decidable (IsAccepted P δ N nodeChoices edgeChoices) :=
  Classical.propDecidable _

private lemma abs_interval_le_and_gap {a b : ℕ} {p N' c r : ℝ} (hp : 0 ≤ p) (hrc : r ≤ c)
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

private lemma sum_sub_le_of_marginal {m : ℕ} {a b : Fin m → ℕ} {p : Fin m → ℝ} {c : ℕ}
    (hpsum : ∑ i, p i ≤ 1)
    (hgap : ∀ i, ((b i - a i : ℕ) : ℝ) ≤ 2 * p i * (c : ℝ)) :
    ∑ i, (b i - a i) ≤ 2 * c := by
  rw [← Nat.cast_le (α := ℝ)]; push_cast
  calc
    ∑ i, ((b i - a i : ℕ) : ℝ) ≤ ∑ i, 2 * p i * (c : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hgap i
    _ = 2 * (c : ℝ) * ∑ i, p i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ 2 * (c : ℝ) * 1 := mul_le_mul_of_nonneg_left hpsum (by positivity)
    _ = 2 * (c : ℝ) := mul_one _

/-- On $A_N$, $n_{k+1}^+ \le e_{k+1}^+$ for every $k \in \mathrm{Fin}\,K$. -/
theorem IsAccepted.nOutPlus_le_eOutPlus {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ} {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (k : Fin K) : nOutPlus nodeChoices k ≤ eOutPlus edgeChoices k := by
  have hk := hAcc.1 k
  have hnd : (NDoublePrime J K δ N : ℝ) = (NPrime J K δ N : ℝ) + (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
    rw [NDoublePrime, Nat.cast_add]
  rw [hnd] at hk
  exact (abs_interval_le_and_gap (outMarginalP_nonneg P k.succ) (Nat.le_ceil _) hk.1 hk.2).1

/-- On $A_N$, $e_{k+1}^+ - n_{k+1}^+ \le 2 p_{k+1}^+ \lceil N^\delta \rceil$. -/
theorem IsAccepted.eOutPlus_sub_nOutPlus_le {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ} {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (k : Fin K) :
    ((eOutPlus edgeChoices k - nOutPlus nodeChoices k : ℕ) : ℝ) ≤
      2 * outMarginalP P k.succ * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  have hk := hAcc.1 k
  have hnd : (NDoublePrime J K δ N : ℝ) = (NPrime J K δ N : ℝ) + (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
    rw [NDoublePrime, Nat.cast_add]
  rw [hnd] at hk
  have hp := abs_interval_le_and_gap (outMarginalP_nonneg P k.succ) (Nat.le_ceil _) hk.1 hk.2
  rw [Nat.cast_sub hp.1]; exact hp.2

/-- On $A_N$, $\sum_k (e_{k+1}^+ - n_{k+1}^+) \le 2 \lceil N^\delta \rceil$. -/
theorem IsAccepted.sum_eOutPlus_sub_nOutPlus_le {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices) :
    ∑ k : Fin K, (eOutPlus edgeChoices k - nOutPlus nodeChoices k) ≤
      2 * Nat.ceil ((N : ℝ) ^ δ) :=
  sum_sub_le_of_marginal
    (by have := sum_outMarginalP P; rw [Fin.sum_univ_succ] at this
        linarith [outMarginalP_nonneg P 0])
    hAcc.eOutPlus_sub_nOutPlus_le

/-- On $A_N$, $n_{j+1}^- \le e_{j+1}^-$ for every $j \in \mathrm{Fin}\,J$. -/
theorem IsAccepted.nInMinus_le_eInMinus {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ} {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (j : Fin J) : nInMinus nodeChoices j ≤ eInMinus edgeChoices j := by
  have hj := hAcc.2 j
  have hnd : (NDoublePrime J K δ N : ℝ) = (NPrime J K δ N : ℝ) + (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
    rw [NDoublePrime, Nat.cast_add]
  rw [hnd] at hj
  exact (abs_interval_le_and_gap (inMarginalP_nonneg P j.succ) (Nat.le_ceil _) hj.1 hj.2).1

/-- On $A_N$, $e_{j+1}^- - n_{j+1}^- \le 2 p_{j+1}^- \lceil N^\delta \rceil$. -/
theorem IsAccepted.eInMinus_sub_nInMinus_le {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ} {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (j : Fin J) :
    ((eInMinus edgeChoices j - nInMinus nodeChoices j : ℕ) : ℝ) ≤
      2 * inMarginalP P j.succ * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  have hj := hAcc.2 j
  have hnd : (NDoublePrime J K δ N : ℝ) = (NPrime J K δ N : ℝ) + (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
    rw [NDoublePrime, Nat.cast_add]
  rw [hnd] at hj
  have hp := abs_interval_le_and_gap (inMarginalP_nonneg P j.succ) (Nat.le_ceil _) hj.1 hj.2
  rw [Nat.cast_sub hp.1]; exact hp.2

/-- On $A_N$, $\sum_j (e_{j+1}^- - n_{j+1}^-) \le 2 \lceil N^\delta \rceil$. -/
theorem IsAccepted.sum_eInMinus_sub_nInMinus_le {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices) :
    ∑ j : Fin J, (eInMinus edgeChoices j - nInMinus nodeChoices j) ≤
      2 * Nat.ceil ((N : ℝ) ^ δ) :=
  sum_sub_le_of_marginal
    (by have := sum_inMarginalP P; rw [Fin.sum_univ_succ] at this
        linarith [inMarginalP_nonneg P 0])
    hAcc.eInMinus_sub_nInMinus_le

/-- On $A_N$, $n_{j+1}^- \ge p_{j+1}^- N' - p_{j+1}^- N^\delta / 2$. -/
theorem IsAccepted.nInMinus_ge {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ} {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (j : Fin J) :
    inMarginalP P j.succ * (NPrime J K δ N : ℝ) - inMarginalP P j.succ * (N : ℝ) ^ δ / 2 ≤
      (nInMinus nodeChoices j : ℝ) := by
  linarith [(abs_sub_le_iff.mp (hAcc.2 j).1).2]

end AcceptanceEvent

section Step2AndStep3

/-- Step 2 remainder $r_{k+1}^+ = (k+1) e_{k+1}^+ - \text{edgeOutRaw}_k$. -/
def remOutAt {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) : ℕ :=
  (k.val + 1) * eOutPlus edgeChoices k - edgeOutRaw edgeChoices k

/-- Step 2 remainder $r_{j+1}^- = (j+1) e_{j+1}^- - \text{edgeInRaw}_j$. -/
def remInAt {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) : ℕ :=
  (j.val + 1) * eInMinus edgeChoices j - edgeInRaw edgeChoices j

/-- Total Step 2 added edges $r^+ = \sum_k r_{k+1}^+$ of type $(k + 1, 1)$. -/
def remOutTotal {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) : ℕ :=
  ∑ k : Fin K, remOutAt edgeChoices k

/-- Total Step 2 added edges $r^- = \sum_j r_{j+1}^-$ of type $(1, j + 1)$. -/
def remInTotal {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) : ℕ :=
  ∑ j : Fin J, remInAt edgeChoices j

theorem remOutTotal_le {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) :
    remOutTotal edgeChoices ≤ K ^ 2 := by
  calc
    remOutTotal edgeChoices = ∑ k : Fin K, remOutAt edgeChoices k := rfl
    _ ≤ ∑ _k : Fin K, K :=
      Finset.sum_le_sum fun k _ ↦ (eOutPlus_mul_sub_le edgeChoices k).trans k.isLt.le
    _ = K ^ 2 := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, sq]

theorem remInTotal_le {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) :
    remInTotal edgeChoices ≤ J ^ 2 := by
  calc
    remInTotal edgeChoices = ∑ j : Fin J, remInAt edgeChoices j := rfl
    _ ≤ ∑ _j : Fin J, J :=
      Finset.sum_le_sum fun j _ ↦ (eInMinus_mul_sub_le edgeChoices j).trans j.isLt.le
    _ = J ^ 2 := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, sq]

/-- Total edge count after Step 2: $M + r^+ + r^-$. -/
def step2EdgeCount {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) : ℕ :=
  M + remOutTotal edgeChoices + remInTotal edgeChoices

/-- Unfolding formula for `step2EdgeCount`. -/
lemma step2EdgeCount_def {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) :
    step2EdgeCount edgeChoices = M + remOutTotal edgeChoices + remInTotal edgeChoices :=
  rfl

/-- Number of Step 2 edges with source out-degree $k + 1$. -/
def step2OutCount {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) : ℕ :=
  (k.val + 1) * eOutPlus edgeChoices k + if k.val = 0 then remInTotal edgeChoices else 0

/-- Number of Step 2 edges with target in-degree $j + 1$. -/
def step2InCount {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) : ℕ :=
  (j.val + 1) * eInMinus edgeChoices j + if j.val = 0 then remOutTotal edgeChoices else 0

/-- Unfolding formula for `step2InCount`. -/
lemma step2InCount_def {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) :
    step2InCount edgeChoices j =
      (j.val + 1) * eInMinus edgeChoices j + if j.val = 0 then remOutTotal edgeChoices else 0 :=
  rfl

lemma le_step2EdgeCount {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) :
    M ≤ step2EdgeCount edgeChoices := by
  rw [step2EdgeCount]; omega

/-- Canonical flattening equivalence `(Σ i : Fin n, Fin (q i)) ≃ Fin (∑ i : Fin n, q i)`. -/
def finSigmaFinEquiv : ∀ {n : ℕ} (q : Fin n → ℕ),
    (Σ i : Fin n, Fin (q i)) ≃ Fin (∑ i : Fin n, q i)
  | 0, _ =>
    { toFun := fun ⟨i, _⟩ ↦ Fin.elim0 i
      invFun := fun x ↦ Fin.elim0 x
      left_inv := fun ⟨i, _⟩ ↦ Fin.elim0 i
      right_inv := fun x ↦ Fin.elim0 x }
  | n + 1, q =>
    let split : (Σ i : Fin (n + 1), Fin (q i)) ≃ Fin (q 0) ⊕ (Σ i : Fin n, Fin (q i.succ)) :=
      { toFun := fun ⟨i, a⟩ ↦ Fin.cases (fun a ↦ .inl a) (fun j a ↦ .inr ⟨j, a⟩) i a
        invFun := Sum.elim (fun a ↦ ⟨0, a⟩) (fun ⟨j, a⟩ ↦ ⟨j.succ, a⟩)
        left_inv := fun ⟨i, a⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i a
        right_inv := by rintro (a | ⟨j, a⟩) <;> rfl }
    let sumEq : q 0 + ∑ i : Fin n, q i.succ = ∑ i : Fin (n + 1), q i :=
      (Fin.sum_univ_succ q).symm
    (split.trans ((Equiv.sumCongr (Equiv.refl _) (finSigmaFinEquiv (q ∘ Fin.succ))).trans
      finSumFinEquiv)).trans (Fin.castOrderIso sumEq).toEquiv

/-- Deterministic block assignment returning `k.val + 1` inside block `k` of `finSigmaFinEquiv q`
and `0` for `i ≥ ∑ k, q k`. -/
def assignByQuota {n : ℕ} (q : Fin n → ℕ) (i : ℕ) : ℕ :=
  if hi : i < ∑ k : Fin n, q k then ((finSigmaFinEquiv q).symm ⟨i, hi⟩).1.val + 1 else 0

private lemma assignByQuota_le {n : ℕ} (q : Fin n → ℕ) (i : ℕ) : assignByQuota q i ≤ n := by
  unfold assignByQuota; split_ifs with hi
  · exact ((finSigmaFinEquiv q).symm ⟨i, hi⟩).1.isLt
  · exact Nat.zero_le n

private lemma card_filter_assignByQuota {n B : ℕ} (q : Fin n → ℕ)
    (hsum : ∑ k : Fin n, q k ≤ B) (k : Fin n) :
    (Finset.univ.filter fun i : Fin B ↦ assignByQuota q i.val = k.val + 1).card = q k := by
  refine (Finset.card_bij (s := Finset.univ)
    (t := Finset.univ.filter fun i : Fin B ↦ assignByQuota q i.val = k.val + 1)
    (fun t _ ↦ Fin.castLE hsum (finSigmaFinEquiv q ⟨k, t⟩)) ?_ ?_ ?_).symm.trans
    (Finset.card_fin (q k))
  · intro t _
    have hlt : (Fin.castLE hsum (finSigmaFinEquiv q ⟨k, t⟩)).val < ∑ k', q k' :=
      (finSigmaFinEquiv q ⟨k, t⟩).isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold assignByQuota
    rw [dite_eq_left hlt]
    simp only [Fin.val_castLE, Fin.eta, Equiv.symm_apply_apply]
  · intro t₁ _ t₂ _ h
    have h1 : finSigmaFinEquiv q ⟨k, t₁⟩ = finSigmaFinEquiv q ⟨k, t₂⟩ :=
      Fin.ext (by simpa [Fin.ext_iff] using h)
    have h2 := (finSigmaFinEquiv q).injective h1
    exact eq_of_heq (Sigma.ext_iff.mp h2).2
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold assignByQuota at hi
    split_ifs at hi with hlt
    set p := (finSigmaFinEquiv q).symm ⟨i.val, hlt⟩
    have hpk : p.1 = k := Fin.ext (by omega)
    refine ⟨Fin.cast (congrArg q hpk) p.2, Finset.mem_univ _, Fin.ext ?_⟩
    have hp_eq : (⟨k, Fin.cast (congrArg q hpk) p.2⟩ : Σ j, Fin (q j)) = p := by
      rcases p with ⟨j, a⟩; dsimp only at hpk; subst hpk; rfl
    rw [Fin.val_castLE, hp_eq, Equiv.apply_symm_apply]

/-- Canonical equivalence indexing all Step 2 edges by `Fin (step2EdgeCount edgeChoices)`. -/
def step2EdgeEquiv {J K M : ℕ} (edgeChoices : Fin M → Fin K × Fin J) :
    (Fin M ⊕ Σ k : Fin K, Fin (remOutAt edgeChoices k)) ⊕
        (Σ j : Fin J, Fin (remInAt edgeChoices j)) ≃
      Fin (step2EdgeCount edgeChoices) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl (Fin M)) (finSigmaFinEquiv (remOutAt edgeChoices))).trans
      finSumFinEquiv)
    (finSigmaFinEquiv (remInAt edgeChoices))).trans finSumFinEquiv

/-- The edge type `(k_e, j_e)` (shifted by `-1` into `Fin K × Fin J`) of each Step 2 edge. -/
def step2EdgeType {J K M : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (edgeChoices : Fin M → Fin K × Fin J) (e : Fin (step2EdgeCount edgeChoices)) :
    Fin K × Fin J :=
  Sum.elim (Sum.elim edgeChoices fun ⟨k, _⟩ ↦ (k, ⟨0, hJ⟩))
    (fun ⟨j, _⟩ ↦ (⟨0, hK⟩, j)) ((step2EdgeEquiv edgeChoices).symm e)

/-- Master counting lemma for predicates on `step2EdgeType`. -/
theorem card_filter_step2EdgeType {J K M : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (edgeChoices : Fin M → Fin K × Fin J) (P : Fin K × Fin J → Prop) [DecidablePred P] :
    (Finset.univ.filter fun e ↦ P (step2EdgeType hJ hK edgeChoices e)).card =
      (Finset.univ.filter fun e₀ ↦ P (edgeChoices e₀)).card +
        (∑ k : Fin K, if P (k, ⟨0, hJ⟩) then remOutAt edgeChoices k else 0) +
        (∑ j : Fin J, if P (⟨0, hK⟩, j) then remInAt edgeChoices j else 0) := by
  let f : (Fin M ⊕ Σ k : Fin K, Fin (remOutAt edgeChoices k)) ⊕
      (Σ j : Fin J, Fin (remInAt edgeChoices j)) → Fin K × Fin J :=
    Sum.elim (Sum.elim edgeChoices fun ⟨k, _⟩ ↦ (k, ⟨0, hJ⟩)) fun ⟨j, _⟩ ↦ (⟨0, hK⟩, j)
  refine (Finset.card_equiv (t := Finset.univ.filter fun x ↦ P (f x))
    (step2EdgeEquiv edgeChoices).symm fun e ↦ ?_).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  · simp only [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma, f,
      Sum.elim_inl, Sum.elim_inr]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hP : P (k, ⟨0, hJ⟩) <;> simp [hP]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hP : P (⟨0, hK⟩, j) <;> simp [hP]

theorem card_filter_step2EdgeType_fst {J K M : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) :
    (Finset.univ.filter fun e ↦ (step2EdgeType hJ hK edgeChoices e).1 = k).card =
      step2OutCount edgeChoices k := by
  rw [card_filter_step2EdgeType hJ hK edgeChoices (fun p ↦ p.1 = k), ← edgeOutRaw]
  have hk_sum : (∑ k' : Fin K, if k' = k then remOutAt edgeChoices k' else 0) =
      remOutAt edgeChoices k := by simp
  have hj_sum : (∑ j : Fin J, if (⟨0, hK⟩ : Fin K) = k then remInAt edgeChoices j else 0) =
      if k.val = 0 then remInTotal edgeChoices else 0 := by
    by_cases hk0 : k.val = 0
    · have hk_eq : (⟨0, hK⟩ : Fin K) = k := Fin.ext hk0.symm
      simp [hk0, hk_eq, remInTotal]
    · have hk_ne : (⟨0, hK⟩ : Fin K) ≠ k := fun h ↦ hk0 (Fin.ext_iff.mp h).symm
      simp [hk0, hk_ne]
  rw [hk_sum, hj_sum, step2OutCount]
  have hge := eOutPlus_mul_ge edgeChoices k; rw [remOutAt]; omega

theorem card_filter_step2EdgeType_snd {J K M : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) :
    (Finset.univ.filter fun e ↦ (step2EdgeType hJ hK edgeChoices e).2 = j).card =
      step2InCount edgeChoices j := by
  rw [card_filter_step2EdgeType hJ hK edgeChoices (fun p ↦ p.2 = j), ← edgeInRaw]
  have hk_sum : (∑ k : Fin K, if (⟨0, hJ⟩ : Fin J) = j then remOutAt edgeChoices k else 0) =
      if j.val = 0 then remOutTotal edgeChoices else 0 := by
    by_cases hj0 : j.val = 0
    · have hj_eq : (⟨0, hJ⟩ : Fin J) = j := Fin.ext hj0.symm
      simp [hj0, hj_eq, remOutTotal]
    · have hj_ne : (⟨0, hJ⟩ : Fin J) ≠ j := fun h ↦ hj0 (Fin.ext_iff.mp h).symm
      simp [hj0, hj_ne]
  have hj_sum : (∑ j' : Fin J, if j' = j then remInAt edgeChoices j' else 0) =
      remInAt edgeChoices j := by simp
  rw [hk_sum, hj_sum, step2InCount]
  have hge := eInMinus_mul_ge edgeChoices j; rw [remInAt]; omega

theorem card_filter_step2EdgeType_eq {J K M : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) (j : Fin J) :
    (Finset.univ.filter fun e ↦ step2EdgeType hJ hK edgeChoices e = (k, j)).card =
      (Finset.univ.filter fun e₀ ↦ edgeChoices e₀ = (k, j)).card +
        (if j.val = 0 then remOutAt edgeChoices k else 0) +
        (if k.val = 0 then remInAt edgeChoices j else 0) := by
  rw [card_filter_step2EdgeType hJ hK edgeChoices (fun p ↦ p = (k, j))]
  have hk_sum : (∑ k' : Fin K,
      if (k', (⟨0, hJ⟩ : Fin J)) = (k, j) then remOutAt edgeChoices k' else 0) =
      if j.val = 0 then remOutAt edgeChoices k else 0 := by
    by_cases hj0 : j.val = 0
    · have hj_eq : (⟨0, hJ⟩ : Fin J) = j := Fin.ext hj0.symm
      simp [hj0, hj_eq]
    · have hj_ne : (⟨0, hJ⟩ : Fin J) ≠ j := fun h ↦ hj0 (Fin.ext_iff.mp h).symm
      simp [hj0, hj_ne]
  have hj_sum : (∑ j' : Fin J,
      if ((⟨0, hK⟩ : Fin K), j') = (k, j) then remInAt edgeChoices j' else 0) =
      if k.val = 0 then remInAt edgeChoices j else 0 := by
    by_cases hk0 : k.val = 0
    · have hk_eq : (⟨0, hK⟩ : Fin K) = k := Fin.ext hk0.symm
      simp [hk0, hk_eq]
    · have hk_ne : (⟨0, hK⟩ : Fin K) ≠ k := fun h ↦ hk0 (Fin.ext_iff.mp h).symm
      simp [hk0, hk_ne]
  rw [hk_sum, hj_sum]

/-- The first `M` Step 2 edges retain their original Step 1 edge types `edgeChoices`. -/
theorem step2EdgeType_castLE {J K M : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (edgeChoices : Fin M → Fin K × Fin J) (e₀ : Fin M) :
    step2EdgeType hJ hK edgeChoices (Fin.castLE (le_step2EdgeCount edgeChoices) e₀) =
      edgeChoices e₀ := by
  have heq : Fin.castLE (le_step2EdgeCount edgeChoices) e₀ =
      step2EdgeEquiv edgeChoices (.inl (.inl e₀)) := by
    ext
    change e₀.val = (Fin.castAdd (∑ j, remInAt edgeChoices j)
      (Fin.castAdd (∑ k, remOutAt edgeChoices k) e₀)).val
    simp
  rw [heq, step2EdgeType, Equiv.symm_apply_apply]; rfl

/-- Step 3 out-degree quota $e_{k+1}^+ - n_{k+1}^+ + r^- 1_{\{k=0\}}$ for buffer vertices. -/
def outSurplus {J K N' M : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin J) (k : Fin K) : ℕ :=
  (eOutPlus edgeChoices k - nOutPlus nodeChoices k) +
    if k.val = 0 then remInTotal edgeChoices else 0

/-- Step 3 in-degree quota $e_{j+1}^- - n_{j+1}^- + r^+ 1_{\{j=0\}}$ for buffer vertices. -/
def inSurplus {J K N' M : ℕ} (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin J) (j : Fin J) : ℕ :=
  (eInMinus edgeChoices j - nInMinus nodeChoices j) +
    if j.val = 0 then remOutTotal edgeChoices else 0

/-- Step 3 deterministic out-degree assignment on `Fin N`. -/
noncomputable def step3OutDeg {J K : ℕ} (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin J) (v : Fin N) : ℕ :=
  if hv : v.val < NPrime J K δ N then (nodeChoices ⟨v.val, hv⟩).2.val
  else assignByQuota (outSurplus nodeChoices edgeChoices) (v.val - NPrime J K δ N)

/-- Step 3 deterministic in-degree assignment on `Fin N`. -/
noncomputable def step3InDeg {J K : ℕ} (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin J) (v : Fin N) : ℕ :=
  if hv : v.val < NPrime J K δ N then (nodeChoices ⟨v.val, hv⟩).1.val
  else assignByQuota (inSurplus nodeChoices edgeChoices) (v.val - NPrime J K δ N)

lemma step3OutDeg_lt {J K : ℕ} {δ : ℝ} {N M : ℕ}
    (nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin J) {v : Fin N} (hv : v.val < NPrime J K δ N) :
    step3OutDeg δ N nodeChoices edgeChoices v = (nodeChoices ⟨v.val, hv⟩).2.val :=
  dite_eq_left hv

lemma step3InDeg_lt {J K : ℕ} {δ : ℝ} {N M : ℕ}
    (nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin J) {v : Fin N} (hv : v.val < NPrime J K δ N) :
    step3InDeg δ N nodeChoices edgeChoices v = (nodeChoices ⟨v.val, hv⟩).1.val :=
  dite_eq_left hv

lemma step3OutDeg_le {J K : ℕ} (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin J) (v : Fin N) :
    step3OutDeg δ N nodeChoices edgeChoices v ≤ K := by
  unfold step3OutDeg; split_ifs with hv
  · exact Nat.lt_succ_iff.mp (nodeChoices ⟨v.val, hv⟩).2.isLt
  · exact assignByQuota_le _ _

lemma step3InDeg_le {J K : ℕ} (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin J) (v : Fin N) :
    step3InDeg δ N nodeChoices edgeChoices v ≤ J := by
  unfold step3InDeg; split_ifs with hv
  · exact Nat.lt_succ_iff.mp (nodeChoices ⟨v.val, hv⟩).1.isLt
  · exact assignByQuota_le _ _

/-- On $A_N$, `outSurplus` fits inside the buffer `N - N'`. -/
theorem IsAccepted.step3OutDeg_budget_le {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices) :
    ∑ k : Fin K, outSurplus nodeChoices edgeChoices k ≤ N - NPrime J K δ N := by
  simp_rw [outSurplus, Finset.sum_add_distrib]
  have hdef := hAcc.sum_eOutPlus_sub_nOutPlus_le
  have hrem_sum : (∑ k : Fin K, if k.val = 0 then remInTotal edgeChoices else 0) ≤
      remInTotal edgeChoices := by
    by_cases hK : 0 < K
    · rw [Finset.sum_eq_single ⟨0, hK⟩]
      · simp
      · intro k _ hne; simp [show k.val ≠ 0 from fun hv ↦ hne (Fin.ext hv)]
      · simp
    · obtain rfl : K = 0 := by omega
      simp
  have hrem : remInTotal edgeChoices ≤ max (J ^ 2) (K ^ 2) :=
    (remInTotal_le edgeChoices).trans (le_max_left _ _)
  rw [sub_NPrime_eq hN]; omega

/-- On $A_N$, `inSurplus` fits inside the buffer `N - N'`. -/
theorem IsAccepted.step3InDeg_budget_le {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices) :
    ∑ j : Fin J, inSurplus nodeChoices edgeChoices j ≤ N - NPrime J K δ N := by
  simp_rw [inSurplus, Finset.sum_add_distrib]
  have hdef := hAcc.sum_eInMinus_sub_nInMinus_le
  have hrem_sum : (∑ j : Fin J, if j.val = 0 then remOutTotal edgeChoices else 0) ≤
      remOutTotal edgeChoices := by
    by_cases hJ : 0 < J
    · rw [Finset.sum_eq_single ⟨0, hJ⟩]
      · simp
      · intro j _ hne; simp [show j.val ≠ 0 from fun hv ↦ hne (Fin.ext hv)]
      · simp
    · obtain rfl : J = 0 := by omega
      simp
  have hrem : remOutTotal edgeChoices ≤ max (J ^ 2) (K ^ 2) :=
    (remOutTotal_le edgeChoices).trans (le_max_right _ _)
  rw [sub_NPrime_eq hN]; omega

private lemma card_filter_split_NPrime {N N' : ℕ} (hN' : N' ≤ N) (f : Fin N → ℕ) (t : ℕ) :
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

/-- Step 3 out-stub balance on $A_N$. -/
theorem IsAccepted.step3OutDeg_stub_balance {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (k : Fin K) :
    (k.val + 1) * (Finset.univ.filter fun v : Fin N ↦
        step3OutDeg δ N nodeChoices edgeChoices v = k.val + 1).card =
      step2OutCount edgeChoices k := by
  have hN' := NPrime_le J K δ N
  have hcard : (Finset.univ.filter fun v : Fin N ↦
      step3OutDeg δ N nodeChoices edgeChoices v = k.val + 1).card =
      eOutPlus edgeChoices k + if k.val = 0 then remInTotal edgeChoices else 0 := by
    rw [card_filter_split_NPrime hN']
    have hl : (Finset.univ.filter fun v : Fin (NPrime J K δ N) ↦
        step3OutDeg δ N nodeChoices edgeChoices (Fin.castLE hN' v) = k.val + 1).card =
        nOutPlus nodeChoices k := by
      rw [nOutPlus]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [step3OutDeg_lt _ _ v.isLt, Fin.ext_iff, Fin.val_succ]; rfl
    have hr : (Finset.univ.filter fun i : Fin (N - NPrime J K δ N) ↦
        step3OutDeg δ N nodeChoices edgeChoices
          ((Fin.natAdd (NPrime J K δ N) i).cast (Nat.add_sub_of_le hN')) = k.val + 1).card =
        outSurplus nodeChoices edgeChoices k := by
      rw [← card_filter_assignByQuota (outSurplus nodeChoices edgeChoices)
        (hAcc.step3OutDeg_budget_le hN) k]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [step3OutDeg]
    rw [hl, hr, outSurplus]
    have hle := hAcc.nOutPlus_le_eOutPlus k; omega
  rw [hcard, step2OutCount]
  split_ifs with hk0 <;> simp [hk0, mul_add]

/-- Step 3 in-stub balance on $A_N$. -/
theorem IsAccepted.step3InDeg_stub_balance {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (j : Fin J) :
    (j.val + 1) * (Finset.univ.filter fun v : Fin N ↦
        step3InDeg δ N nodeChoices edgeChoices v = j.val + 1).card =
      step2InCount edgeChoices j := by
  have hN' := NPrime_le J K δ N
  have hcard : (Finset.univ.filter fun v : Fin N ↦
      step3InDeg δ N nodeChoices edgeChoices v = j.val + 1).card =
      eInMinus edgeChoices j + if j.val = 0 then remOutTotal edgeChoices else 0 := by
    rw [card_filter_split_NPrime hN']
    have hl : (Finset.univ.filter fun v : Fin (NPrime J K δ N) ↦
        step3InDeg δ N nodeChoices edgeChoices (Fin.castLE hN' v) = j.val + 1).card =
        nInMinus nodeChoices j := by
      rw [nInMinus]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [step3InDeg_lt _ _ v.isLt, Fin.ext_iff, Fin.val_succ]; rfl
    have hr : (Finset.univ.filter fun i : Fin (N - NPrime J K δ N) ↦
        step3InDeg δ N nodeChoices edgeChoices
          ((Fin.natAdd (NPrime J K δ N) i).cast (Nat.add_sub_of_le hN')) = j.val + 1).card =
        inSurplus nodeChoices edgeChoices j := by
      rw [← card_filter_assignByQuota (inSurplus nodeChoices edgeChoices)
        (hAcc.step3InDeg_budget_le hN) j]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [step3InDeg]
    rw [hl, hr, inSurplus]
    have hle := hAcc.nInMinus_le_eInMinus j; omega
  rw [hcard, step2InCount]
  split_ifs with hj0 <;> simp [hj0, mul_add]

end Step2AndStep3

section Step4ToStep6

/-- Generic vertex-stub lookup: maps stub index `x : Fin (stubCount d)` to the owning vertex in
`{v : Fin N | deg v = d + 1}`. -/
def pairedVertex {N D : ℕ} (deg : Fin N → ℕ) (stubCount : Fin D → ℕ)
    (hbal : ∀ d : Fin D, (d.val + 1) * (Finset.univ.filter fun v : Fin N ↦
      deg v = d.val + 1).card = stubCount d)
    (d : Fin D) (x : Fin (stubCount d)) : Fin N :=
  let S := Finset.univ.filter fun v : Fin N ↦ deg v = d.val + 1
  ((S.orderIsoOfFin (rfl : S.card = S.card))
    (finProdFinEquiv.symm (Fin.cast (hbal d).symm x)).2).1

lemma pairedVertex_deg {N D : ℕ} (deg : Fin N → ℕ) (stubCount : Fin D → ℕ)
    (hbal : ∀ d : Fin D, (d.val + 1) * (Finset.univ.filter fun v : Fin N ↦
      deg v = d.val + 1).card = stubCount d)
    (d : Fin D) (x : Fin (stubCount d)) :
    deg (pairedVertex deg stubCount hbal d x) = d.val + 1 := by
  have hmem := Subtype.coe_prop
    ((Finset.univ.filter fun v : Fin N ↦ deg v = d.val + 1).orderIsoOfFin rfl
      (finProdFinEquiv.symm (Fin.cast (hbal d).symm x)).2)
  exact (Finset.mem_filter.mp hmem).2

theorem card_filter_pairedVertex {N D : ℕ} (deg : Fin N → ℕ) (stubCount : Fin D → ℕ)
    (hbal : ∀ d : Fin D, (d.val + 1) * (Finset.univ.filter fun v : Fin N ↦
      deg v = d.val + 1).card = stubCount d)
    (d : Fin D) (v : Fin N) :
    (Finset.univ.filter fun x ↦ pairedVertex deg stubCount hbal d x = v).card =
      if deg v = d.val + 1 then d.val + 1 else 0 := by
  let S := Finset.univ.filter fun u : Fin N ↦ deg u = d.val + 1
  split_ifs with hv
  · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    let iso := S.orderIsoOfFin (rfl : S.card = S.card)
    let vIdx : Fin S.card := iso.symm ⟨v, hvS⟩
    let eFin : Fin (stubCount d) ≃ Fin (d.val + 1) × Fin S.card :=
      { toFun := fun x ↦ finProdFinEquiv.symm (Fin.cast (hbal d).symm x)
        invFun := fun p ↦ Fin.cast (hbal d) (finProdFinEquiv p)
        left_inv := fun x ↦ by
          dsimp
          rw [Equiv.apply_symm_apply]
          exact Fin.ext rfl
        right_inv := fun p ↦ by
          dsimp
          simp }
    have hiff : ∀ x, pairedVertex deg stubCount hbal d x = v ↔ (eFin x).2 = vIdx := fun x ↦ by
      constructor
      · intro h
        have h1 : iso (eFin x).2 = ⟨v, hvS⟩ := Subtype.ext h
        exact (iso.symm_apply_apply (eFin x).2).symm.trans (congrArg iso.symm h1)
      · intro h
        have h1 := congrArg (fun idx ↦ (iso idx).1) h
        simpa [vIdx, pairedVertex, S, iso, eFin] using h1
    rw [Finset.card_equiv (t := Finset.univ.filter fun p : Fin (d.val + 1) × Fin S.card ↦
      p.2 = vIdx) eFin (fun x ↦ by simp [hiff x]),
      Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp [apply_ite Finset.card, Finset.sum_ite_eq']
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx; exact hv (hx ▸ pairedVertex_deg deg stubCount hbal d x)

/-- Generic edge-class index mapping each edge `e` into `Fin (stubCount (edgeDeg e))`. -/
def pairedEdgeIdx {E D : ℕ} (edgeDeg : Fin E → Fin D) (stubCount : Fin D → ℕ)
    (hedge : ∀ d : Fin D, (Finset.univ.filter fun e : Fin E ↦ edgeDeg e = d).card = stubCount d)
    (e : Fin E) : Fin (stubCount (edgeDeg e)) :=
  ((Finset.univ.filter fun e' : Fin E ↦ edgeDeg e' = edgeDeg e).orderIsoOfFin
    (hedge (edgeDeg e))).symm ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Unfolding formula for `pairedEdgeIdx`. -/
lemma pairedEdgeIdx_def {E D : ℕ} (edgeDeg : Fin E → Fin D) (stubCount : Fin D → ℕ)
    (hedge : ∀ d : Fin D, (Finset.univ.filter fun e : Fin E ↦ edgeDeg e = d).card = stubCount d)
    (e : Fin E) :
    pairedEdgeIdx edgeDeg stubCount hedge e =
      ((Finset.univ.filter fun e' : Fin E ↦ edgeDeg e' = edgeDeg e).orderIsoOfFin
        (hedge (edgeDeg e))).symm ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ :=
  rfl

theorem pairedEdgeIdx_ne_of_ne {E D : ℕ} (edgeDeg : Fin E → Fin D) (stubCount : Fin D → ℕ)
    (hedge : ∀ d : Fin D, (Finset.univ.filter fun e : Fin E ↦ edgeDeg e = d).card = stubCount d)
    {e₁ e₂ : Fin E} (hne : e₁ ≠ e₂) (d : Fin D) (h₁ : edgeDeg e₁ = d) (h₂ : edgeDeg e₂ = d) :
    Fin.cast (congrArg stubCount h₁) (pairedEdgeIdx edgeDeg stubCount hedge e₁) ≠
      Fin.cast (congrArg stubCount h₂) (pairedEdgeIdx edgeDeg stubCount hedge e₂) := by
  intro heq
  let iso := (Finset.univ.filter fun e' : Fin E ↦ edgeDeg e' = d).orderIsoOfFin (hedge d)
  have hb₁ : pairedEdgeIdx edgeDeg stubCount hedge e₁ =
      Fin.cast (congrArg stubCount h₁.symm)
        (iso.symm ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩) := by subst h₁; rfl
  have hb₂ : pairedEdgeIdx edgeDeg stubCount hedge e₂ =
      Fin.cast (congrArg stubCount h₂.symm)
        (iso.symm ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩⟩) := by subst h₂; rfl
  rw [hb₁, hb₂] at heq
  have hfin : iso.symm ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩ =
      iso.symm ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩⟩ :=
    Fin.ext (congrArg Fin.val heq)
  exact hne (congrArg Subtype.val (iso.symm.injective hfin))

private lemma card_filter_pairedEndpoint {N E D : ℕ} (deg : Fin N → ℕ) (hle : ∀ v, deg v ≤ D)
    (edgeDeg : Fin E → Fin D) (stubCount : Fin D → ℕ)
    (hbal : ∀ d : Fin D, (d.val + 1) * (Finset.univ.filter fun v : Fin N ↦
      deg v = d.val + 1).card = stubCount d)
    (hedge : ∀ d : Fin D, (Finset.univ.filter fun e : Fin E ↦ edgeDeg e = d).card = stubCount d)
    (π : ∀ d : Fin D, Equiv.Perm (Fin (stubCount d))) (v : Fin N) :
    (Finset.univ.filter fun e : Fin E ↦ pairedVertex deg stubCount hbal (edgeDeg e)
      (π (edgeDeg e) (pairedEdgeIdx edgeDeg stubCount hedge e)) = v).card = deg v := by
  cases hdeg : deg v with
  | zero =>
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ he
    have := pairedVertex_deg deg stubCount hbal (edgeDeg e)
      (π (edgeDeg e) (pairedEdgeIdx edgeDeg stubCount hedge e))
    rw [he, hdeg] at this; omega
  | succ d =>
    let k : Fin D := ⟨d, by have := hle v; omega⟩
    let iso := (Finset.univ.filter fun e' : Fin E ↦ edgeDeg e' = k).orderIsoOfFin (hedge k)
    have hcard := card_filter_pairedVertex deg stubCount hbal k v
    have hvk : deg v = k.val + 1 := hdeg
    rw [hvk] at hcard; simp only [↓reduceIte] at hcard
    rw [← hcard]
    have hsub_gen : ∀ (e : Fin E) (d₀ : Fin D) (hd₀ : d₀ = k)
        (hm : e ∈ Finset.univ.filter fun e' : Fin E ↦ edgeDeg e' = d₀),
        ((Finset.univ.filter fun e' : Fin E ↦ edgeDeg e' = d₀).orderIsoOfFin
          (hedge d₀)).symm ⟨e, hm⟩ =
        Fin.cast (congrArg stubCount hd₀.symm)
          (iso.symm ⟨e, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hd₀ ▸ (Finset.mem_filter.mp hm).2⟩⟩) := by
      rintro e _ rfl hm; rfl
    refine (Finset.card_bij
      (s := Finset.univ.filter fun x ↦ pairedVertex deg stubCount hbal k x = v)
      (t := Finset.univ.filter fun e : Fin E ↦ pairedVertex deg stubCount hbal (edgeDeg e)
        (π (edgeDeg e) (pairedEdgeIdx edgeDeg stubCount hedge e)) = v)
      (fun x _ ↦ (iso ((π k).symm x)).1) ?_ ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      let e : Fin E := (iso ((π k).symm x)).1
      have he_mem : e ∈ Finset.univ.filter fun e' : Fin E ↦ edgeDeg e' = k := (iso _).2
      have hk_e : edgeDeg e = k := (Finset.mem_filter.mp he_mem).2
      have hidx : Fin.cast (congrArg stubCount hk_e)
          (pairedEdgeIdx edgeDeg stubCount hedge e) = (π k).symm x := by
        rw [pairedEdgeIdx, hsub_gen e (edgeDeg e) hk_e
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)]
        simp [e]
      have hgen : ∀ (k' : Fin D) (hk' : k' = k) (y : Fin (stubCount k')),
          pairedVertex deg stubCount hbal k' (π k' y) =
            pairedVertex deg stubCount hbal k (π k (Fin.cast (congrArg stubCount hk') y)) := by
        rintro k' rfl y; rfl
      rw [hgen _ hk_e _, hidx, Equiv.apply_symm_apply]; exact hx
    · intro x₁ _ x₂ _ h; exact (π k).symm.injective (iso.injective (Subtype.ext h))
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hpd := pairedVertex_deg deg stubCount hbal (edgeDeg e)
        (π (edgeDeg e) (pairedEdgeIdx edgeDeg stubCount hedge e))
      rw [he, hvk] at hpd
      have hk_e : edgeDeg e = k := Fin.ext (by omega)
      let x : Fin (stubCount k) :=
        π k (Fin.cast (congrArg stubCount hk_e) (pairedEdgeIdx edgeDeg stubCount hedge e))
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hgen : ∀ (k' : Fin D) (hk' : k' = k) (y : Fin (stubCount k')),
            pairedVertex deg stubCount hbal k (π k (Fin.cast (congrArg stubCount hk') y)) =
              pairedVertex deg stubCount hbal k' (π k' y) := by rintro k' rfl y; rfl
        simpa [x] using (hgen _ hk_e _).trans he
      · dsimp only [x]
        rw [pairedEdgeIdx, hsub_gen e (edgeDeg e) hk_e
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)]
        simp

/-- Step 4 directed multigraph on `Fin N` constructed on $A_N$ from permutations `σ` and `τ`. -/
noncomputable def step4MultiDigraph {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount edgeChoices k)))
    (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount edgeChoices j))) : MultiDigraph (Fin N) where
  Edge := Fin (step2EdgeCount edgeChoices)
  src e :=
    let k := (step2EdgeType hJ hK edgeChoices e).1
    pairedVertex (step3OutDeg δ N nodeChoices edgeChoices) (step2OutCount edgeChoices)
      (hAcc.step3OutDeg_stub_balance hN) k
      (σ k (pairedEdgeIdx (fun e' ↦ (step2EdgeType hJ hK edgeChoices e').1)
        (step2OutCount edgeChoices) (card_filter_step2EdgeType_fst hJ hK edgeChoices) e))
  tgt e :=
    let j := (step2EdgeType hJ hK edgeChoices e).2
    pairedVertex (step3InDeg δ N nodeChoices edgeChoices) (step2InCount edgeChoices)
      (hAcc.step3InDeg_stub_balance hN) j
      (τ j (pairedEdgeIdx (fun e' ↦ (step2EdgeType hJ hK edgeChoices e').2)
        (step2InCount edgeChoices) (card_filter_step2EdgeType_snd hJ hK edgeChoices) e))

noncomputable instance instFintypeStep4Edge {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount edgeChoices k)))
    (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount edgeChoices j))) :
    Fintype (step4MultiDigraph hJ hK hN hAcc σ τ).Edge :=
  inferInstanceAs (Fintype (Fin (step2EdgeCount edgeChoices)))

theorem step4MultiDigraph_outDegree {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount edgeChoices k)))
    (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount edgeChoices j))) (v : Fin N) :
    (step4MultiDigraph hJ hK hN hAcc σ τ).outDegree v =
      step3OutDeg δ N nodeChoices edgeChoices v :=
  card_filter_pairedEndpoint _ (step3OutDeg_le δ N nodeChoices edgeChoices)
    (fun e' ↦ (step2EdgeType hJ hK edgeChoices e').1) (step2OutCount edgeChoices)
    (hAcc.step3OutDeg_stub_balance hN) (card_filter_step2EdgeType_fst hJ hK edgeChoices) σ v

theorem step4MultiDigraph_inDegree {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount edgeChoices k)))
    (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount edgeChoices j))) (v : Fin N) :
    (step4MultiDigraph hJ hK hN hAcc σ τ).inDegree v =
      step3InDeg δ N nodeChoices edgeChoices v :=
  card_filter_pairedEndpoint _ (step3InDeg_le δ N nodeChoices edgeChoices)
    (fun e' ↦ (step2EdgeType hJ hK edgeChoices e').2) (step2InCount edgeChoices)
    (hAcc.step3InDeg_stub_balance hN) (card_filter_step2EdgeType_snd hJ hK edgeChoices) τ v

theorem step4MultiDigraph_edgeType {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount edgeChoices k)))
    (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount edgeChoices j)))
    (e : Fin (step2EdgeCount edgeChoices)) :
    (step4MultiDigraph hJ hK hN hAcc σ τ).edgeType e =
      ((step2EdgeType hJ hK edgeChoices e).1.val + 1,
        (step2EdgeType hJ hK edgeChoices e).2.val + 1) := by
  change ((step4MultiDigraph hJ hK hN hAcc σ τ).outDegree
      ((step4MultiDigraph hJ hK hN hAcc σ τ).src e),
    (step4MultiDigraph hJ hK hN hAcc σ τ).inDegree
      ((step4MultiDigraph hJ hK hN hAcc σ τ).tgt e)) = _
  rw [step4MultiDigraph_outDegree, step4MultiDigraph_inDegree]
  dsimp [step4MultiDigraph]
  refine Prod.ext ?_ ?_
  · dsimp only; exact pairedVertex_deg _ _ _ _ _
  · dsimp only; exact pairedVertex_deg _ _ _ _ _

/-- Step 5 deterministic fallback multigraph on $A_N^c$, with one directed edge `⟨0, 1⟩`. -/
def fallbackMultiDigraph (N : ℕ) (hN : 2 ≤ N) : MultiDigraph (Fin N) where
  Edge := Fin 1
  src _ := ⟨0, by omega⟩
  tgt _ := ⟨1, by omega⟩

instance instFintypeFallbackEdge (N : ℕ) (hN : 2 ≤ N) :
    Fintype (fallbackMultiDigraph N hN).Edge :=
  inferInstanceAs (Fintype (Fin 1))

theorem fallbackMultiDigraph_edgeCount (N : ℕ) (hN : 2 ≤ N) :
    (fallbackMultiDigraph N hN).edgeCount = 1 := Finset.card_fin 1

theorem fallbackMultiDigraph_selfLoopCount (N : ℕ) (hN : 2 ≤ N) :
    (fallbackMultiDigraph N hN).selfLoopCount = 0 := by
  rw [MultiDigraph.selfLoopCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _; simp [fallbackMultiDigraph, Fin.ext_iff]

/-- The sample space of the 6-step randomized algorithm for fixed `J`, `K`, `N'`, and `M`. -/
@[ext]
structure AlgoSample (J K N' M : ℕ) where
  /-- Step 1 i.i.d. node degree types `(j_v, k_v)`. -/
  nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)
  /-- Step 1 i.i.d. edge degree types `(k_e, j_e)`. -/
  edgeChoices : Fin M → Fin K × Fin J
  /-- Step 4 out-stub permutations by out-degree class. -/
  outPerm : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount edgeChoices k))
  /-- Step 4 in-stub permutations by in-degree class. -/
  inPerm : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount edgeChoices j))

/-- Step 1 random state `(nodeChoices, edgeChoices)`. -/
abbrev Step1State (J K N' M : ℕ) : Type :=
  (Fin N' → Fin (J + 1) × Fin (K + 1)) × (Fin M → Fin K × Fin J)

/-- Step 4 pairing permutations `(outPerm, inPerm)` conditional on `edgeChoices`. -/
abbrev PairingState {J K M : ℕ} (ec : Fin M → Fin K × Fin J) : Type :=
  (∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k))) ×
    (∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)))

/-- Equivalence decomposing `AlgoSample` into Step 1 state and Step 4 permutations. -/
def algoSampleEquiv (J K N' M : ℕ) :
    AlgoSample J K N' M ≃ Σ s₁ : Step1State J K N' M, PairingState s₁.2 where
  toFun ω := ⟨(ω.nodeChoices, ω.edgeChoices), (ω.outPerm, ω.inPerm)⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma algoSampleEquiv_apply (J K N' M : ℕ) (ω : AlgoSample J K N' M) :
    algoSampleEquiv J K N' M ω = ⟨(ω.nodeChoices, ω.edgeChoices), (ω.outPerm, ω.inPerm)⟩ :=
  rfl

@[simp]
lemma algoSampleEquiv_symm_apply (J K N' M : ℕ)
    (p : Σ s₁ : Step1State J K N' M, PairingState s₁.2) :
    (algoSampleEquiv J K N' M).symm p = ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ :=
  rfl

instance instFintypeAlgoSample (J K N' M : ℕ) : Fintype (AlgoSample J K N' M) :=
  Fintype.ofEquiv _ (algoSampleEquiv J K N' M).symm

instance instDecidableEqAlgoSample (J K N' M : ℕ) : DecidableEq (AlgoSample J K N' M) :=
  fun a b ↦ decidable_of_iff (algoSampleEquiv J K N' M a = algoSampleEquiv J K N' M b)
    (algoSampleEquiv J K N' M).injective.eq_iff

instance instMeasurableSpaceAlgoSample (J K N' M : ℕ) :
    MeasurableSpace (AlgoSample J K N' M) := ⊤

instance instDiscreteMeasurableSpaceAlgoSample (J K N' M : ℕ) :
    DiscreteMeasurableSpace (AlgoSample J K N' M) := ⟨fun _ ↦ trivial⟩

/-- Number of edges in `constructedMultiDigraph`: `step2EdgeCount` on $A_N$, `1` on $A_N^c$. -/
noncomputable def algoEdgeCount {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) {M : ℕ} (ω : AlgoSample J K (NPrime J K δ N) M) : ℕ :=
  if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then step2EdgeCount ω.edgeChoices else 1

/-- Unfolding formula for `algoEdgeCount`. -/
lemma algoEdgeCount_def {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) {M : ℕ} (ω : AlgoSample J K (NPrime J K δ N) M) :
    algoEdgeCount P δ N ω =
      if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then step2EdgeCount ω.edgeChoices else 1 :=
  rfl

lemma algoEdgeCount_pos {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) {M : ℕ} (hM : 0 < M) (ω : AlgoSample J K (NPrime J K δ N) M) :
    0 < algoEdgeCount P δ N ω := by
  unfold algoEdgeCount; split_ifs
  · exact lt_of_lt_of_le hM (le_step2EdgeCount ω.edgeChoices)
  · exact Nat.zero_lt_one

/-- Step 6 constructed directed multigraph on `Fin N` returning Step 4 on $A_N$ and Step 5 on
$A_N^c$. -/
noncomputable def constructedMultiDigraph {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) (hN : ValidGraphSize J K δ N)
    {M : ℕ} (ω : AlgoSample J K (NPrime J K δ N) M) : MultiDigraph (Fin N) where
  Edge := Fin (algoEdgeCount P δ N ω)
  src e :=
    if hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
      (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).src
        (Fin.cast (by unfold algoEdgeCount; exact ite_eq_left hAcc) e)
    else
      (fallbackMultiDigraph N (two_le_of_validGraphSize hJ hK hN)).src
        (Fin.cast (by unfold algoEdgeCount; exact ite_eq_right hAcc) e)
  tgt e :=
    if hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
      (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).tgt
        (Fin.cast (by unfold algoEdgeCount; exact ite_eq_left hAcc) e)
    else
      (fallbackMultiDigraph N (two_le_of_validGraphSize hJ hK hN)).tgt
        (Fin.cast (by unfold algoEdgeCount; exact ite_eq_right hAcc) e)

/-- Source-vertex formula for `constructedMultiDigraph`. -/
lemma constructedMultiDigraph_src {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) (hN : ValidGraphSize J K δ N)
    {M : ℕ} (ω : AlgoSample J K (NPrime J K δ N) M)
    (e : Fin (algoEdgeCount P δ N ω)) :
    (constructedMultiDigraph hJ hK P δ N hN ω).src e =
      if hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
        (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).src
          (Fin.cast (by rw [algoEdgeCount_def]; exact ite_eq_left hAcc) e)
      else
        (fallbackMultiDigraph N (two_le_of_validGraphSize hJ hK hN)).src
          (Fin.cast (by rw [algoEdgeCount_def]; exact ite_eq_right hAcc) e) :=
  rfl

/-- Target-vertex formula for `constructedMultiDigraph`. -/
lemma constructedMultiDigraph_tgt {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) (hN : ValidGraphSize J K δ N)
    {M : ℕ} (ω : AlgoSample J K (NPrime J K δ N) M)
    (e : Fin (algoEdgeCount P δ N ω)) :
    (constructedMultiDigraph hJ hK P δ N hN ω).tgt e =
      if hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
        (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).tgt
          (Fin.cast (by rw [algoEdgeCount_def]; exact ite_eq_left hAcc) e)
      else
        (fallbackMultiDigraph N (two_le_of_validGraphSize hJ hK hN)).tgt
          (Fin.cast (by rw [algoEdgeCount_def]; exact ite_eq_right hAcc) e) :=
  rfl

noncomputable instance instFintypeConstructedEdge {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) (hN : ValidGraphSize J K δ N)
    {M : ℕ} (ω : AlgoSample J K (NPrime J K δ N) M) :
    Fintype (constructedMultiDigraph hJ hK P δ N hN ω).Edge :=
  inferInstanceAs (Fintype (Fin (algoEdgeCount P δ N ω)))

lemma constructedMultiDigraph_src_accepted {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {ω : AlgoSample J K (NPrime J K δ N) M}
    (hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices)
    (e : (constructedMultiDigraph hJ hK P δ N hN ω).Edge) :
    (constructedMultiDigraph hJ hK P δ N hN ω).src e =
      (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).src
        (Fin.cast (by unfold algoEdgeCount; exact ite_eq_left hAcc) e) :=
  dite_eq_left hAcc

lemma constructedMultiDigraph_tgt_accepted {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {ω : AlgoSample J K (NPrime J K δ N) M}
    (hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices)
    (e : (constructedMultiDigraph hJ hK P δ N hN ω).Edge) :
    (constructedMultiDigraph hJ hK P δ N hN ω).tgt e =
      (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).tgt
        (Fin.cast (by unfold algoEdgeCount; exact ite_eq_left hAcc) e) :=
  dite_eq_left hAcc

theorem constructedMultiDigraph_outDegree_of_accepted {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {ω : AlgoSample J K (NPrime J K δ N) M}
    (hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices) (v : Fin N) :
    (constructedMultiDigraph hJ hK P δ N hN ω).outDegree v =
      step3OutDeg δ N ω.nodeChoices ω.edgeChoices v := by
  rw [← step4MultiDigraph_outDegree hJ hK hN hAcc ω.outPerm ω.inPerm v,
    MultiDigraph.outDegree_def, MultiDigraph.outDegree_def]
  have hcast : algoEdgeCount P δ N ω = step2EdgeCount ω.edgeChoices := by
    unfold algoEdgeCount; exact ite_eq_left hAcc
  refine Finset.card_equiv
    (t := Finset.univ.filter fun e' : (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).Edge ↦
      (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).src e' = v)
    (Fin.castOrderIso hcast).toEquiv fun e ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    constructedMultiDigraph_src_accepted hJ hK hN hAcc e]
  rfl

theorem constructedMultiDigraph_inDegree_of_accepted {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {ω : AlgoSample J K (NPrime J K δ N) M}
    (hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices) (v : Fin N) :
    (constructedMultiDigraph hJ hK P δ N hN ω).inDegree v =
      step3InDeg δ N ω.nodeChoices ω.edgeChoices v := by
  rw [← step4MultiDigraph_inDegree hJ hK hN hAcc ω.outPerm ω.inPerm v,
    MultiDigraph.inDegree_def, MultiDigraph.inDegree_def]
  have hcast : algoEdgeCount P δ N ω = step2EdgeCount ω.edgeChoices := by
    unfold algoEdgeCount; exact ite_eq_left hAcc
  refine Finset.card_equiv
    (t := Finset.univ.filter fun e' : (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).Edge ↦
      (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).tgt e' = v)
    (Fin.castOrderIso hcast).toEquiv fun e ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    constructedMultiDigraph_tgt_accepted hJ hK hN hAcc e]
  rfl

theorem constructedMultiDigraph_nodeType_lt_of_accepted {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {ω : AlgoSample J K (NPrime J K δ N) M}
    (hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices) {v : Fin N}
    (hv : v.val < NPrime J K δ N) :
    (constructedMultiDigraph hJ hK P δ N hN ω).nodeType v =
      ((ω.nodeChoices ⟨v.val, hv⟩).1.val, (ω.nodeChoices ⟨v.val, hv⟩).2.val) := by
  rw [MultiDigraph.nodeType_def, constructedMultiDigraph_inDegree_of_accepted hJ hK hN hAcc,
    constructedMultiDigraph_outDegree_of_accepted hJ hK hN hAcc,
    step3InDeg_lt _ _ hv, step3OutDeg_lt _ _ hv]

theorem constructedMultiDigraph_edgeTypeCount_of_accepted {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {ω : AlgoSample J K (NPrime J K δ N) M}
    (hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices) (k : Fin K) (j : Fin J) :
    (constructedMultiDigraph hJ hK P δ N hN ω).edgeTypeCount (k.val + 1) (j.val + 1) =
      (Finset.univ.filter fun e₀ ↦ ω.edgeChoices e₀ = (k, j)).card +
        (if j.val = 0 then remOutAt ω.edgeChoices k else 0) +
        (if k.val = 0 then remInAt ω.edgeChoices j else 0) := by
  rw [← card_filter_step2EdgeType_eq hJ hK ω.edgeChoices k j, MultiDigraph.edgeTypeCount_def]
  have hcast : algoEdgeCount P δ N ω = step2EdgeCount ω.edgeChoices := by
    unfold algoEdgeCount; exact ite_eq_left hAcc
  refine Finset.card_equiv
    (t := Finset.univ.filter fun e' ↦ step2EdgeType hJ hK ω.edgeChoices e' = (k, j))
    (Fin.castOrderIso hcast).toEquiv fun e ↦ ?_
  have ho : ∀ v, (constructedMultiDigraph hJ hK P δ N hN ω).outDegree v =
      (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).outDegree v := fun v ↦ by
    rw [constructedMultiDigraph_outDegree_of_accepted hJ hK hN hAcc, step4MultiDigraph_outDegree]
  have hi : ∀ v, (constructedMultiDigraph hJ hK P δ N hN ω).inDegree v =
      (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).inDegree v := fun v ↦ by
    rw [constructedMultiDigraph_inDegree_of_accepted hJ hK hN hAcc, step4MultiDigraph_inDegree]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, MultiDigraph.edgeType_def,
    constructedMultiDigraph_src_accepted hJ hK hN hAcc e,
    constructedMultiDigraph_tgt_accepted hJ hK hN hAcc e, ho, hi]
  change (step4MultiDigraph hJ hK hN hAcc ω.outPerm ω.inPerm).edgeType (Fin.cast hcast e) =
      (k.val + 1, j.val + 1) ↔
    step2EdgeType hJ hK ω.edgeChoices (Fin.cast hcast e) = (k, j)
  rw [step4MultiDigraph_edgeType, Prod.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]; omega

theorem constructedMultiDigraph_edgeCount_of_not_accepted {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {ω : AlgoSample J K (NPrime J K δ N) M}
    (hNot : ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices) :
    (constructedMultiDigraph hJ hK P δ N hN ω).edgeCount = 1 := by
  rw [MultiDigraph.edgeCount_def]
  change Fintype.card (Fin (algoEdgeCount P δ N ω)) = 1
  rw [Fintype.card_fin]; unfold algoEdgeCount; exact ite_eq_right hNot

theorem constructedMultiDigraph_selfLoopCount_of_not_accepted {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {ω : AlgoSample J K (NPrime J K δ N) M}
    (hNot : ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices) :
    (constructedMultiDigraph hJ hK P δ N hN ω).selfLoopCount = 0 := by
  rw [MultiDigraph.selfLoopCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _
  dsimp [constructedMultiDigraph]
  rw [dite_eq_right hNot, dite_eq_right hNot]
  simp [fallbackMultiDigraph, Fin.ext_iff]

theorem constructedMultiDigraph_multipleEdgeCount_of_not_accepted {J K : ℕ} (hJ : 1 ≤ J)
    (hK : 1 ≤ K) {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    (hN : ValidGraphSize J K δ N) {ω : AlgoSample J K (NPrime J K δ N) M}
    (hNot : ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices) :
    (constructedMultiDigraph hJ hK P δ N hN ω).multipleEdgeCount = 0 := by
  rw [MultiDigraph.multipleEdgeCount_def, Finset.sum_eq_zero]
  intro u _; refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hle : (constructedMultiDigraph hJ hK P δ N hN ω).multiplicity u v ≤ 1 := by
    rw [MultiDigraph.multiplicity_def]
    calc (Finset.univ.filter fun e ↦
          (constructedMultiDigraph hJ hK P δ N hN ω).src e = u ∧
          (constructedMultiDigraph hJ hK P δ N hN ω).tgt e = v).card ≤
          Fintype.card (Fin (algoEdgeCount P δ N ω)) := Finset.card_filter_le _ _
      _ = 1 := by rw [Fintype.card_fin]; unfold algoEdgeCount; exact ite_eq_right hNot
  omega

theorem constructedMultiDigraph_degree_le {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    (ω : AlgoSample J K (NPrime J K δ N) M) (v : Fin N) :
    (constructedMultiDigraph hJ hK P δ N hN ω).inDegree v ≤ J ∧
      (constructedMultiDigraph hJ hK P δ N hN ω).outDegree v ≤ K := by
  by_cases hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices
  · rw [constructedMultiDigraph_inDegree_of_accepted hJ hK hN hAcc,
      constructedMultiDigraph_outDegree_of_accepted hJ hK hN hAcc]
    exact ⟨step3InDeg_le _ _ _ _ _, step3OutDeg_le _ _ _ _ _⟩
  · have hcard : Fintype.card (constructedMultiDigraph hJ hK P δ N hN ω).Edge = 1 := by
      change Fintype.card (Fin (algoEdgeCount P δ N ω)) = 1
      rw [Fintype.card_fin]; unfold algoEdgeCount; exact ite_eq_right hAcc
    exact ⟨(Finset.card_filter_le _ _).trans (hcard.trans_le hJ),
      (Finset.card_filter_le _ _).trans (hcard.trans_le hK)⟩

end Step4ToStep6

section ProbabilitySpace

/-- Uniform `PMF` on any nonempty finite type `α`. -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel] <;> simp)

@[simp]
lemma uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    uniformPMF α x = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

/-- Step 1 `PMF` for `N'` independent node draws from `P` and `M` independent edge draws from
`Q`. -/
noncomputable def step1PMF {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (N' M : ℕ) : PMF (Step1State J K N' M) :=
  (ProbabilityTheory.prodPMF fun _ : Fin N' ↦ P).bind fun nc ↦
    (ProbabilityTheory.prodPMF fun _ : Fin M ↦ Q).map fun ec ↦ (nc, ec)

/-- Step 4 independent uniform out-permutation `PMF` given `edgeChoices`. -/
noncomputable def outPairingPMF {J K M : ℕ} (ec : Fin M → Fin K × Fin J) :
    PMF (∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k))) :=
  ProbabilityTheory.prodPMF fun k ↦ uniformPMF (Equiv.Perm (Fin (step2OutCount ec k)))

/-- Step 4 independent uniform in-permutation `PMF` given `edgeChoices`. -/
noncomputable def inPairingPMF {J K M : ℕ} (ec : Fin M → Fin K × Fin J) :
    PMF (∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j))) :=
  ProbabilityTheory.prodPMF fun j ↦ uniformPMF (Equiv.Perm (Fin (step2InCount ec j)))

/-- Joint `PMF` of the full construction algorithm on `AlgoSample J K N' M`. -/
noncomputable def algoPMF {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (N' M : ℕ) : PMF (AlgoSample J K N' M) :=
  (ProbabilityTheory.prodPMF fun _ : Fin N' ↦ P).bind fun nc ↦
    (ProbabilityTheory.prodPMF fun _ : Fin M ↦ Q).bind fun ec ↦
      (outPairingPMF ec).bind fun σ ↦
        (inPairingPMF ec).map fun τ ↦ ⟨nc, ec, σ, τ⟩

/-- Joint probability measure of the construction algorithm on `AlgoSample J K N' M`. -/
noncomputable def algoMeasure {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (N' M : ℕ) : MeasureTheory.Measure (AlgoSample J K N' M) :=
  (algoPMF P Q N' M).toMeasure

/-- Unfolding formula for `algoMeasure`. -/
lemma algoMeasure_def {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (N' M : ℕ) :
    algoMeasure P Q N' M = (algoPMF P Q N' M).toMeasure :=
  rfl

instance isProbabilityMeasure_algoMeasure {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J)) (N' M : ℕ) :
    MeasureTheory.IsProbabilityMeasure (algoMeasure P Q N' M) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem step1PMF_apply {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (N' M : ℕ) (s₁ : Step1State J K N' M) :
    step1PMF P Q N' M s₁ = (∏ v : Fin N', P (s₁.1 v)) * (∏ e : Fin M, Q (s₁.2 e)) := by
  rcases s₁ with ⟨nc, ec⟩
  rw [step1PMF, PMF.bind_apply, tsum_eq_single nc]
  · rw [PMF.map_apply, tsum_eq_single ec]
    · simp [ProbabilityTheory.prodPMF_apply]
    · intro ec' hne; simp [hne.symm]
  · intro nc' hne; simp only [PMF.map_apply, tsum_fintype, mul_eq_zero]
    exact Or.inr <| Finset.sum_eq_zero fun ec' _ ↦
      ite_eq_right fun h ↦ hne (Prod.ext_iff.mp h).1.symm

/-- Exact product formula for `algoPMF`. -/
theorem algoPMF_apply {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (N' M : ℕ) (ω : AlgoSample J K N' M) :
    algoPMF P Q N' M ω =
      (∏ v : Fin N', P (ω.nodeChoices v)) * (∏ e : Fin M, Q (ω.edgeChoices e)) *
        outPairingPMF ω.edgeChoices ω.outPerm * inPairingPMF ω.edgeChoices ω.inPerm := by
  rcases ω with ⟨nc, ec, σ, τ⟩
  rw [algoPMF, PMF.bind_apply, tsum_eq_single nc]
  · rw [PMF.bind_apply, tsum_eq_single ec]
    · rw [PMF.bind_apply, tsum_eq_single σ]
      · rw [PMF.map_apply, tsum_eq_single τ]
        · simp [ProbabilityTheory.prodPMF_apply, mul_assoc]
        · intro τ' hne; simp [hne.symm]
      · intro σ' hne; simp only [PMF.map_apply, tsum_fintype, mul_eq_zero]
        exact Or.inr <| Finset.sum_eq_zero fun τ' _ ↦
          ite_eq_right fun h ↦ hne (eq_of_heq (AlgoSample.mk.inj h).2.2.1.symm)
    · intro ec' hne; simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, mul_eq_zero]
      exact Or.inr <| Finset.sum_eq_zero fun σ' _ ↦ mul_eq_zero.mpr <|
        Or.inr <| Finset.sum_eq_zero fun τ' _ ↦
          ite_eq_right fun h ↦ hne (AlgoSample.mk.inj h).2.1.symm
  · intro nc' hne; simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, mul_eq_zero]
    exact Or.inr <| Finset.sum_eq_zero fun ec' _ ↦ mul_eq_zero.mpr <|
      Or.inr <| Finset.sum_eq_zero fun σ' _ ↦ mul_eq_zero.mpr <|
        Or.inr <| Finset.sum_eq_zero fun τ' _ ↦
          ite_eq_right fun h ↦ hne (AlgoSample.mk.inj h).1.symm

@[simp]
theorem map_step1_algoPMF {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (N' M : ℕ) :
    (algoPMF P Q N' M).map (fun ω ↦ (ω.nodeChoices, ω.edgeChoices)) = step1PMF P Q N' M := by
  ext s₁
  rw [PMF.map_apply, tsum_fintype, step1PMF_apply]
  refine (Finset.sum_bij (M := ℝ≥0∞)
    (t := (Finset.univ : Finset (Σ s : Step1State J K N' M, PairingState s.2)))
    (g := fun p ↦ if s₁ = p.1 then algoPMF P Q N' M ((algoSampleEquiv J K N' M).symm p) else 0)
    (fun ω _ ↦ algoSampleEquiv J K N' M ω)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ (algoSampleEquiv J K N' M).injective h)
    (fun p _ ↦ ⟨(algoSampleEquiv J K N' M).symm p, Finset.mem_univ _,
      (algoSampleEquiv J K N' M).apply_symm_apply p⟩)
    (fun _ _ ↦ by dsimp [algoSampleEquiv]; split_ifs with hs <;> simp [hs])).trans ?_
  have hsum1 : ∀ (α : Type) [Fintype α] (p : PMF α), ∑ x : α, p x = 1 := fun α _ p ↦ by
    simpa [tsum_fintype] using p.tsum_coe
  rw [Fintype.sum_sigma, Finset.sum_eq_single s₁]
  · simp only [↓reduceIte, algoPMF_apply, algoSampleEquiv, Equiv.coe_fn_symm_mk]
    rw [Fintype.sum_prod_type]
    have hτ : ∀ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount s₁.2 k)),
        (∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount s₁.2 j)),
          (∏ v : Fin N', P (s₁.1 v)) * (∏ e : Fin M, Q (s₁.2 e)) *
            outPairingPMF s₁.2 σ * inPairingPMF s₁.2 τ) =
        (∏ v : Fin N', P (s₁.1 v)) * (∏ e : Fin M, Q (s₁.2 e)) * outPairingPMF s₁.2 σ := by
      intro σ
      rw [← Finset.mul_sum, hsum1, mul_one]
    simp_rw [hτ]; rw [← Finset.mul_sum, hsum1, mul_one]
  · intro s _ hne; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun (h : s₁ = s) ↦ hne h.symm
  · intro h; exact absurd (Finset.mem_univ s₁) h

end ProbabilitySpace
end Papers.arxiv_1510_00575
