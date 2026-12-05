module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoping Li, Xiang-Gen Xia, Wenjie Wang,
   Wei Wang, "A Robust Generalized Chinese Remainder Theorem for Two Integers", arXiv:1510.03277
   (v1), https://arxiv.org/abs/1510.03277v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1510_03277.ClusterCases
public import Papers.arxiv_1510_03277.CyclicSort
public import Papers.arxiv_1510_03277.Defs
public import Papers.arxiv_1510_03277.DynamicRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Robust Generalized Chinese Remainder Theorem for Two Integers: Clusters and Examples 3–4

Formalizes Section 4.1 through Corollary 2, Appendices A and B, and Examples 3
and 4 of `arXiv:1510.03277v1` (Li, Xia, Wang, Wang, 2015) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1510_03277.existsUnique_splitIndex_pairedGap_gt`: uniqueness and existence of the
  splitting index $k_0$ with $D_{k_0} + D_{k_0 + K} > M / 2$ (Lemma 2).
- `Papers.arxiv_1510_03277.splitIndex_isMax_pairedGap`: strict maximization characterization of
  $k_0 = \arg\max_k (D_k + D_{k+K})$ (Step 2).
- `Papers.arxiv_1510_03277.cluster1_diam_le`, `Papers.arxiv_1510_03277.cluster2_diam_le`:
  $2\tau$ diameter bounds for $\Omega_1$ and $\Omega_2$.
- `Papers.arxiv_1510_03277.case1_cluster_decomposition`,
  `Papers.arxiv_1510_03277.case2_cluster_decomposition`: structural decompositions of
  $\Omega_1, \Omega_2, \Omega'$, and $\overline\omega_1, \overline\omega_2$ in Cases 1 and 2.
- `Papers.arxiv_1510_03277.omega_m4_membership`, `Papers.arxiv_1510_03277.omega_m4_disjoint`:
  Corollary 2 and strict circular disjointness of $\Omega_1$ and $\Omega_2$.
- `Papers.arxiv_1510_03277.ex3_splitIndex`,
  `Papers.arxiv_1510_03277.ex4_reconstructCoprimePair`:
  verified computations for Examples 3 and 4.

## Source correspondence

- `GCRT_one_cloumn.tex`, Section 4 (Subsection 4.1), Lemma 2,
  Corollary 2, Step 2, Examples 3 and 4, and Appendices A–B.
-/

namespace Papers.arxiv_1510_03277

public section

/-! ### Lemma 2: Splitting Index and Cluster Diameter Bounds -/

/-- Existence and uniqueness of the splitting index with paired gap strictly exceeding $M / 2$. -/
theorem existsUnique_splitIndex_pairedGap_gt {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8) :
    ∃! k : Fin K, M / 2 < pairedGap M (sortedCommonRem M rTilde) k :=
  (d_kM8_core hK hM hr0 hr1 h_mod hΔ hτ).1

/-- Specialization of `existsUnique_splitIndex_pairedGap_gt` to
$\tau = \max_{l,k} |\Delta r_{l,k}|$. -/
theorem existsUnique_splitIndex_pairedGap_gt_maxErr {K : ℕ} (hK : 0 < K) {M r0 r1 : ℝ}
    (hM : 0 < M) (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hτ : maxErr hK Δr < M / 8) :
    ∃! k : Fin K, M / 2 < pairedGap M (sortedCommonRem M rTilde) k :=
  existsUnique_splitIndex_pairedGap_gt hK hM hr0 hr1 h_mod (abs_le_maxErr hK Δr) hτ

/-- The chosen splitting index satisfies $D_{k_0} + D_{k_0 + K} > M / 2$. -/
theorem splitIndex_pairedGap_gt {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8) :
    M / 2 < pairedGap M (sortedCommonRem M rTilde) (splitIndex hK M rTilde) :=
  (d_kM8_core hK hM hr0 hr1 h_mod hΔ hτ).2.1

/-- Specialization of `splitIndex_pairedGap_gt` to $\tau = \max_{l,k} |\Delta r_{l,k}|$. -/
theorem splitIndex_pairedGap_gt_maxErr {K : ℕ} (hK : 0 < K) {M r0 r1 : ℝ}
    (hM : 0 < M) (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hτ : maxErr hK Δr < M / 8) :
    M / 2 < pairedGap M (sortedCommonRem M rTilde) (splitIndex hK M rTilde) :=
  splitIndex_pairedGap_gt hK hM hr0 hr1 h_mod (abs_le_maxErr hK Δr) hτ

/-- Step 2 strict maximization: `splitIndex` uniquely maximizes `D_k + D_{k + K}` over all
$k \in \{0, \ldots, K - 1\}$. -/
theorem splitIndex_isMax_pairedGap {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8)
    {k : Fin K} (hk : k ≠ splitIndex hK M rTilde) :
    pairedGap M (sortedCommonRem M rTilde) k <
      pairedGap M (sortedCommonRem M rTilde) (splitIndex hK M rTilde) := by
  set s := sortedCommonRem M rTilde
  set k0 := splitIndex hK M rTilde
  have hk0_gt : M / 2 < pairedGap M s k0 :=
    splitIndex_pairedGap_gt hK hM hr0 hr1 h_mod hΔ hτ
  have hnonneg : ∀ i : Fin K, 0 ≤ pairedGap M s i := fun i ↦
    pairedGap_nonneg hM (sortedCommonRem_monotone M rTilde)
      (sortedCommonRem_nonneg hM rTilde) (sortedCommonRem_lt hM rTilde) i
  have hsum : ∑ i : Fin K, pairedGap M s i = M := sum_pairedGap hK M s
  have hle : pairedGap M s k0 + pairedGap M s k ≤ ∑ i : Fin K, pairedGap M s i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)]
    have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase k0).erase k, pairedGap M s i :=
      Finset.sum_nonneg fun i _ ↦ hnonneg i
    linarith
  linarith

/-- Diameter bound $\omega_K - \omega_1 \le 2 \tau$ for the first cluster $\Omega_1$. -/
theorem cluster1_diam_le {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8) :
    cluster1 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
      cluster1 hK M rTilde ⟨0, hK⟩ ≤ 2 * τ :=
  (d_kM8_core hK hM hr0 hr1 h_mod hΔ hτ).2.2.1

/-- Specialization of `cluster1_diam_le` to $\tau = \max_{l,k} |\Delta r_{l,k}|$. -/
theorem cluster1_diam_le_maxErr {K : ℕ} (hK : 0 < K) {M r0 r1 : ℝ}
    (hM : 0 < M) (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hτ : maxErr hK Δr < M / 8) :
    cluster1 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
      cluster1 hK M rTilde ⟨0, hK⟩ ≤ 2 * maxErr hK Δr :=
  cluster1_diam_le hK hM hr0 hr1 h_mod (abs_le_maxErr hK Δr) hτ

/-- Diameter bound $\upsilon_K - \upsilon_1 \le 2 \tau$ for the second cluster $\Omega_2$. -/
theorem cluster2_diam_le {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8) :
    cluster2 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
      cluster2 hK M rTilde ⟨0, hK⟩ ≤ 2 * τ :=
  (d_kM8_core hK hM hr0 hr1 h_mod hΔ hτ).2.2.2

/-- Specialization of `cluster2_diam_le` to $\tau = \max_{l,k} |\Delta r_{l,k}|$. -/
theorem cluster2_diam_le_maxErr {K : ℕ} (hK : 0 < K) {M r0 r1 : ℝ}
    (hM : 0 < M) (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hτ : maxErr hK Δr < M / 8) :
    cluster2 hK M rTilde ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ -
      cluster2 hK M rTilde ⟨0, hK⟩ ≤ 2 * maxErr hK Δr :=
  cluster2_diam_le hK hM hr0 hr1 h_mod (abs_le_maxErr hK Δr) hτ

/-! ### Case 1 and Case 2 Cluster Decompositions -/

/-- Structural decomposition of the combined cluster and cluster averages when the circular
distance between common remainders is strictly less than $M / 4$. -/
theorem case1_cluster_decomposition {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8)
    (hcase1 : |circDist M r0 r1| < M / 4) :
    (let δ : ℤ := round ((r0 - r1) / M);
     let r1' : ℝ := r1 + (δ : ℝ) * M;
     -1 ≤ δ ∧ δ ≤ 1 ∧ |r0 - r1'| < M / 4 ∧
       ∃ (S : ℤ) (σ : Equiv.Perm (Fin (2 * K))),
         -1 ≤ S ∧ S ≤ 1 ∧ -1 ≤ S - δ ∧ S - δ ≤ 1 ∧
         (∀ i : Fin (2 * K),
           combinedCluster hK M rTilde i =
             (if h : (σ i).val < K then r0 + Δr 0 ⟨(σ i).val, h⟩
              else r1' + Δr 1 ⟨(σ i).val - K, by omega⟩) - (S : ℝ) * M) ∧
         (∀ i j : Fin (2 * K),
           |combinedCluster hK M rTilde i - combinedCluster hK M rTilde j| < M / 2) ∧
         ((|omegaBar hK M rTilde 0 + (S : ℝ) * M - r0| ≤ τ ∧
             |omegaBar hK M rTilde 1 + (S : ℝ) * M - r1'| ≤ τ) ∨
           (|omegaBar hK M rTilde 0 + (S : ℝ) * M - r1'| ≤ τ ∧
             |omegaBar hK M rTilde 1 + (S : ℝ) * M - r0| ≤ τ))) :=
  (case1_core hK hM hr0 hr1 h_mod hΔ hτ hcase1).2.2.2.2

/-- Structural decomposition of the clusters, cluster selectors, averages, and combined
cluster when the circular distance between common remainders is at least $M / 4$. -/
theorem case2_cluster_decomposition {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8)
    (hcase2 : M / 4 ≤ |circDist M r0 r1|) :
    ∃ (t0 : Fin 2) (s0 s1 : ℤ) (ρ₀ ρ₁ : Equiv.Perm (Fin K)),
      -1 ≤ s0 ∧ s0 ≤ 1 ∧ -1 ≤ s1 ∧ s1 ≤ 1 ∧
      (∀ i j : Fin (2 * K),
        |combinedCluster hK M rTilde i - combinedCluster hK M rTilde j| < M) ∧
      (∀ k : Fin K,
        clusterChoice hK M rTilde 0 k = t0 ∧
        clusterChoice hK M rTilde 1 k = (if t0 = 0 then 1 else 0)) ∧
      ((t0 = 0 ∧
        (∀ j : Fin K, shiftedCluster1 hK M rTilde j = r0 + Δr 0 (ρ₀ j) - (s0 : ℝ) * M) ∧
        (∀ j : Fin K, cluster2 hK M rTilde j = r1 + Δr 1 (ρ₁ j) - (s1 : ℝ) * M) ∧
        omegaBar hK M rTilde 0 = r0 - (s0 : ℝ) * M + (∑ k : Fin K, Δr 0 k) / (K : ℝ) ∧
        omegaBar hK M rTilde 1 = r1 - (s1 : ℝ) * M + (∑ k : Fin K, Δr 1 k) / (K : ℝ)) ∨
       (t0 = 1 ∧
        (∀ j : Fin K, shiftedCluster1 hK M rTilde j = r1 + Δr 1 (ρ₁ j) - (s1 : ℝ) * M) ∧
        (∀ j : Fin K, cluster2 hK M rTilde j = r0 + Δr 0 (ρ₀ j) - (s0 : ℝ) * M) ∧
        omegaBar hK M rTilde 0 = r1 - (s1 : ℝ) * M + (∑ k : Fin K, Δr 1 k) / (K : ℝ) ∧
        omegaBar hK M rTilde 1 = r0 - (s0 : ℝ) * M + (∑ k : Fin K, Δr 0 k) / (K : ℝ))) := by
  have hchoice_eq0 : ∀ (l : Fin 2) (a : ℝ) (Δa : Fin K → ℝ) (ρ : Equiv.Perm (Fin K)) (sc : ℤ)
      (k : Fin K), realMod (rTilde l k) M = realMod (a + Δa k) M →
      (∀ j, cluster1 hK M rTilde j = a + Δa (ρ j) - (sc : ℝ) * M) →
      clusterChoice hK M rTilde l k = 0 := by
    intro l a Δa ρ sc k hma hc1
    rw [clusterChoice_def]; dsimp only; split_ifs with h
    · rfl
    · exfalso; apply h; refine ⟨ρ.symm k, ?_⟩; rw [circDist_realMod_eq_zero_iff hM]
      have h1 : circDist M (rTilde l k) (a + Δa k) = 0 := by
        rw [← circDist_realMod_eq_zero_iff hM, hma, circDist_realMod_eq_zero_iff hM,
          circDist_eq_zero_iff hM]
        exact ⟨0, by simp⟩
      have h2 : circDist M (a + Δa k) (cluster1 hK M rTilde (ρ.symm k)) = 0 := by
        rw [hc1, Equiv.apply_symm_apply, circDist_eq_zero_iff hM]; exact ⟨sc, by ring⟩
      exact circDist_eq_zero_trans hM h1 h2
  have hchoice_eq1 : ∀ (l : Fin 2) (a b : ℝ) (Δa Δb : Fin K → ℝ) (ρ : Equiv.Perm (Fin K))
      (sc : ℤ) (k : Fin K), (∀ k', |Δa k'| ≤ τ) → |Δb k| ≤ τ → M / 4 ≤ |circDist M a b| →
      realMod (rTilde l k) M = realMod (b + Δb k) M →
      (∀ j, cluster1 hK M rTilde j = a + Δa (ρ j) - (sc : ℝ) * M) →
      clusterChoice hK M rTilde l k = 1 := by
    intro l a b Δa Δb ρ sc k hΔa hΔbk hM4' hmb hc1
    rw [clusterChoice_def]; dsimp only; split_ifs with h
    · exfalso; rcases h with ⟨j, hj⟩; rw [circDist_realMod_eq_zero_iff hM] at hj
      have h1 : circDist M (b + Δb k) (rTilde l k) = 0 := by
        rw [circDist_eq_zero_symm hM, ← circDist_realMod_eq_zero_iff hM, hmb,
          circDist_realMod_eq_zero_iff hM, circDist_eq_zero_iff hM]
        exact ⟨0, by simp⟩
      have h2 : circDist M (cluster1 hK M rTilde j) (a + Δa (ρ j)) = 0 := by
        rw [hc1 j, circDist_eq_zero_iff hM]; exact ⟨-sc, by push_cast; ring⟩
      have h3 := circDist_eq_zero_trans hM (circDist_eq_zero_trans hM h1 hj) h2
      rw [circDist_eq_zero_symm hM] at h3
      exact circDist_ne_zero_of_M4 hM (hΔa (ρ j)) hΔbk hτ hM4' h3
    · rfl
  rcases le_total r0 r1 with h01 | h10
  · have hdist := dist_bounds_of_M4_le_abs_circDist hM hr0 hr1 h01 hcase2
    rcases case2_ordered_decomp hK hM hr0 hr1 hdist (Δr 0) (Δr 1) (hΔ 0) (hΔ 1) hτ
        (Equiv.refl _) (fun i ↦ by
          rw [flatCommonRem_def]
          by_cases hi : i.val < K
          · have h2 : (Equiv.refl (Fin (2 * K)) i).val < K := hi
            simp only [hi, dite_true, h2]; simpa using h_mod 0 ⟨i.val, hi⟩
          · have h2 : ¬ (Equiv.refl (Fin (2 * K)) i).val < K := hi
            simp only [hi, dite_false, h2]; simpa using h_mod 1 ⟨i.val - K, by omega⟩) with
      ⟨_, _, _, _, matchA, s0, s1, s1_c, ρ₀, ρ₁, hs0l, hs0h, hs1l, hs1h, hcomb, hmT, hmF⟩
    cases matchA
    · rcases hmF rfl with ⟨hsh, hc2, hc1⟩
      have hM4' : M / 4 ≤ |circDist M r1 r0| := by rwa [abs_circDist_symm hM]
      refine ⟨1, s0, s1, ρ₀, ρ₁, hs0l, hs0h, hs1l, hs1h, hcomb, fun k ↦
        ⟨hchoice_eq1 0 r1 r0 (Δr 1) (Δr 0) ρ₁ s1_c k (hΔ 1) (hΔ 0 k) hM4'
            (by simpa using h_mod 0 k) hc1,
          hchoice_eq0 1 r1 (Δr 1) ρ₁ s1_c k (by simpa using h_mod 1 k) hc1⟩,
        Or.inr ⟨rfl, hsh, hc2,
          by rw [omegaBar_zero]; exact avg_perm_shift hK M r1 s1 (Δr 1) ρ₁ _ hsh,
          by rw [omegaBar_one]; exact avg_perm_shift hK M r0 s0 (Δr 0) ρ₀ _ hc2⟩⟩
    · rcases hmT rfl with ⟨hsh, hc2, hc1⟩
      refine ⟨0, s0, s1, ρ₀, ρ₁, hs0l, hs0h, hs1l, hs1h, hcomb, fun k ↦
        ⟨hchoice_eq0 0 r0 (Δr 0) ρ₀ s1_c k (by simpa using h_mod 0 k) hc1,
          hchoice_eq1 1 r0 r1 (Δr 0) (Δr 1) ρ₀ s1_c k (hΔ 0) (hΔ 1 k) hcase2
            (by simpa using h_mod 1 k) hc1⟩,
        Or.inl ⟨rfl, hsh, hc2,
          by rw [omegaBar_zero]; exact avg_perm_shift hK M r0 s0 (Δr 0) ρ₀ _ hsh,
          by rw [omegaBar_one]; exact avg_perm_shift hK M r1 s1 (Δr 1) ρ₁ _ hc2⟩⟩
  · have hM4' : M / 4 ≤ |circDist M r1 r0| := by rwa [abs_circDist_symm hM]
    have hdist := dist_bounds_of_M4_le_abs_circDist hM hr1 hr0 h10 hM4'
    rcases case2_ordered_decomp hK hM hr1 hr0 hdist (Δr 1) (Δr 0) (hΔ 1) (hΔ 0) hτ
        (swapHalves K) (fun i ↦ by
          rw [flatCommonRem_def]
          by_cases hi : i.val < K
          · have h2 : ¬ (swapHalves K i).val < K := by rw [swapHalves_lt hi]; dsimp; omega
            simp only [hi, dite_true, h2, dite_false]
            have heq : (⟨(swapHalves K i).val - K, by omega⟩ : Fin K) = ⟨i.val, hi⟩ :=
              Fin.ext (by dsimp; rw [swapHalves_lt hi]; dsimp; omega)
            rw [heq]; simpa using h_mod 0 ⟨i.val, hi⟩
          · have h2 : (swapHalves K i).val < K := by rw [swapHalves_not_lt hi]; dsimp; omega
            simp only [hi, dite_false, h2, dite_true]
            have heq : (⟨(swapHalves K i).val, h2⟩ : Fin K) = ⟨i.val - K, by omega⟩ :=
              Fin.ext (by dsimp; rw [swapHalves_not_lt hi])
            rw [heq]; simpa using h_mod 1 ⟨i.val - K, by omega⟩) with
      ⟨_, _, _, _, matchA, s1, s0, s1_c, ρ₁, ρ₀, hs1l, hs1h, hs0l, hs0h, hcomb, hmT, hmF⟩
    cases matchA
    · rcases hmF rfl with ⟨hsh, hc2, hc1⟩
      refine ⟨0, s0, s1, ρ₀, ρ₁, hs0l, hs0h, hs1l, hs1h, hcomb, fun k ↦
        ⟨hchoice_eq0 0 r0 (Δr 0) ρ₀ s1_c k (by simpa using h_mod 0 k) hc1,
          hchoice_eq1 1 r0 r1 (Δr 0) (Δr 1) ρ₀ s1_c k (hΔ 0) (hΔ 1 k) hcase2
            (by simpa using h_mod 1 k) hc1⟩,
        Or.inl ⟨rfl, hsh, hc2,
          by rw [omegaBar_zero]; exact avg_perm_shift hK M r0 s0 (Δr 0) ρ₀ _ hsh,
          by rw [omegaBar_one]; exact avg_perm_shift hK M r1 s1 (Δr 1) ρ₁ _ hc2⟩⟩
    · rcases hmT rfl with ⟨hsh, hc2, hc1⟩
      refine ⟨1, s0, s1, ρ₀, ρ₁, hs0l, hs0h, hs1l, hs1h, hcomb, fun k ↦
        ⟨hchoice_eq1 0 r1 r0 (Δr 1) (Δr 0) ρ₁ s1_c k (hΔ 1) (hΔ 0 k) hM4'
            (by simpa using h_mod 0 k) hc1,
          hchoice_eq0 1 r1 (Δr 1) ρ₁ s1_c k (by simpa using h_mod 1 k) hc1⟩,
        Or.inr ⟨rfl, hsh, hc2,
          by rw [omegaBar_zero]; exact avg_perm_shift hK M r1 s1 (Δr 1) ρ₁ _ hsh,
          by rw [omegaBar_one]; exact avg_perm_shift hK M r0 s0 (Δr 0) ρ₀ _ hc2⟩⟩

/-! ### Corollary 2: Cluster Membership and Disjointness -/

/-- Corollary 2: when $M / 4 \le |d_M(r^c_1, r^c_2)|$, every pair of erroneous
remainders $\tilde r^c_{1,k}, \tilde r^c_{2,k}$ lies at circular distance zero from distinct
clusters $\Omega_1, \Omega_2$. -/
theorem omega_m4_membership {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8)
    (hcase2 : M / 4 ≤ |circDist M r0 r1|) (k : Fin K) :
    (∃ k₁ k₂ : Fin K,
      circDist M (realMod (rTilde 0 k) M) (cluster1 hK M rTilde k₁) = 0 ∧
      circDist M (realMod (rTilde 1 k) M) (cluster2 hK M rTilde k₂) = 0) ∨
    (∃ k₁ k₂ : Fin K,
      circDist M (realMod (rTilde 1 k) M) (cluster1 hK M rTilde k₁) = 0 ∧
      circDist M (realMod (rTilde 0 k) M) (cluster2 hK M rTilde k₂) = 0) := by
  rcases case2_cluster_decomposition hK hM hr0 hr1 h_mod hΔ hτ hcase2 with
    ⟨t0, s0, s1, ρ₀, ρ₁, _, _, _, _, _, _, hcase⟩
  have hmatch : ∀ (l : Fin 2) (r : ℝ) (s : ℤ) (ρ : Equiv.Perm (Fin K)) (f : Fin K → ℝ),
      realMod (rTilde l k) M = realMod (r + Δr l k) M →
      (∀ j, f j = r + Δr l (ρ j) - (s : ℝ) * M) →
      circDist M (realMod (rTilde l k) M) (f (ρ.symm k)) = 0 := by
    intro l r s ρ f hml hf
    rw [circDist_realMod_eq_zero_iff hM]
    have h1 : circDist M (rTilde l k) (r + Δr l k) = 0 := by
      rw [← circDist_realMod_eq_zero_iff hM, hml, circDist_realMod_eq_zero_iff hM,
        circDist_eq_zero_iff hM]
      exact ⟨0, by simp⟩
    have h2 : circDist M (r + Δr l k) (f (ρ.symm k)) = 0 := by
      rw [hf, Equiv.apply_symm_apply, circDist_eq_zero_iff hM]; exact ⟨s, by ring⟩
    exact circDist_eq_zero_trans hM h1 h2
  rcases hcase with ⟨_, hsh, hc2, _⟩ | ⟨_, hsh, hc2, _⟩
  · left; refine ⟨ρ₀.symm k, ρ₁.symm k, ?_, ?_⟩
    · exact circDist_eq_zero_trans hM
        (hmatch 0 r0 s0 ρ₀ _ (by simpa using h_mod 0 k) hsh)
        ((circDist_eq_zero_symm hM).mpr (circDist_cluster1_shiftedCluster1 hK hM rTilde _))
    · exact hmatch 1 r1 s1 ρ₁ _ (by simpa using h_mod 1 k) hc2
  · right; refine ⟨ρ₁.symm k, ρ₀.symm k, ?_, ?_⟩
    · exact circDist_eq_zero_trans hM
        (hmatch 1 r1 s1 ρ₁ _ (by simpa using h_mod 1 k) hsh)
        ((circDist_eq_zero_symm hM).mpr (circDist_cluster1_shiftedCluster1 hK hM rTilde _))
    · exact hmatch 0 r0 s0 ρ₀ _ (by simpa using h_mod 0 k) hc2

/-- Specialization of `omega_m4_membership` to $\tau = \max_{l,k} |\Delta r_{l,k}|$. -/
theorem omega_m4_membership_maxErr {K : ℕ} (hK : 0 < K) {M r0 r1 : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hτ : maxErr hK Δr < M / 8)
    (hcase2 : M / 4 ≤ |circDist M r0 r1|) (k : Fin K) :
    (∃ k₁ k₂ : Fin K,
      circDist M (realMod (rTilde 0 k) M) (cluster1 hK M rTilde k₁) = 0 ∧
      circDist M (realMod (rTilde 1 k) M) (cluster2 hK M rTilde k₂) = 0) ∨
    (∃ k₁ k₂ : Fin K,
      circDist M (realMod (rTilde 1 k) M) (cluster1 hK M rTilde k₁) = 0 ∧
      circDist M (realMod (rTilde 0 k) M) (cluster2 hK M rTilde k₂) = 0) :=
  omega_m4_membership hK hM hr0 hr1 h_mod (abs_le_maxErr hK Δr) hτ hcase2 k

/-- Strict circular disjointness of $\Omega_1$ and $\Omega_2$ when
$M / 4 \le |d_M(r^c_1, r^c_2)|$. -/
theorem omega_m4_disjoint {K : ℕ} (hK : 0 < K) {M r0 r1 τ : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hΔ : ∀ l k, |Δr l k| ≤ τ) (hτ : τ < M / 8)
    (hcase2 : M / 4 ≤ |circDist M r0 r1|) (i j : Fin K) :
    circDist M (cluster1 hK M rTilde i) (cluster2 hK M rTilde j) ≠ 0 := by
  intro h0
  rcases case2_cluster_decomposition hK hM hr0 hr1 h_mod hΔ hτ hcase2 with
    ⟨_, s0, s1, ρ₀, ρ₁, _, _, _, _, _, _, hcase⟩
  have hsh0 := circDist_eq_zero_trans hM
    ((circDist_eq_zero_symm hM).mpr (circDist_cluster1_shiftedCluster1 hK hM rTilde i)) h0
  rcases hcase with ⟨_, hsh, hc2, _⟩ | ⟨_, hsh, hc2, _⟩
  · rw [hsh i, hc2 j, circDist_sub_intCast_right_iff hM s1,
      show r0 + Δr 0 (ρ₀ i) - (s0 : ℝ) * M = r0 + Δr 0 (ρ₀ i) + ((-s0 : ℤ) : ℝ) * M by
        push_cast; ring,
      circDist_add_intCast_left_iff hM (-s0)] at hsh0
    exact circDist_ne_zero_of_M4 hM (hΔ 0 (ρ₀ i)) (hΔ 1 (ρ₁ j)) hτ hcase2 hsh0
  · have hcase2' : M / 4 ≤ |circDist M r1 r0| := by rwa [abs_circDist_symm hM]
    rw [hsh i, hc2 j, circDist_sub_intCast_right_iff hM s0,
      show r1 + Δr 1 (ρ₁ i) - (s1 : ℝ) * M = r1 + Δr 1 (ρ₁ i) + ((-s1 : ℤ) : ℝ) * M by
        push_cast; ring,
      circDist_add_intCast_left_iff hM (-s1)] at hsh0
    exact circDist_ne_zero_of_M4 hM (hΔ 1 (ρ₁ i)) (hΔ 0 (ρ₀ j)) hτ hcase2' hsh0

/-- Specialization of `omega_m4_disjoint` to $\tau = \max_{l,k} |\Delta r_{l,k}|$. -/
theorem omega_m4_disjoint_maxErr {K : ℕ} (hK : 0 < K) {M r0 r1 : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r0 ∧ r0 < M) (hr1 : 0 ≤ r1 ∧ r1 < M)
    {rTilde : Fin 2 → Fin K → ℝ} {Δr : Fin 2 → Fin K → ℝ}
    (h_mod : ∀ l k, realMod (rTilde l k) M =
      realMod ((if l = 0 then r0 else r1) + Δr l k) M)
    (hτ : maxErr hK Δr < M / 8)
    (hcase2 : M / 4 ≤ |circDist M r0 r1|) (i j : Fin K) :
    circDist M (cluster1 hK M rTilde i) (cluster2 hK M rTilde j) ≠ 0 :=
  omega_m4_disjoint hK hM hr0 hr1 h_mod (abs_le_maxErr hK Δr) hτ hcase2 i j

/-! ### Examples 3 and 4 -/

/-- Erroneous remainder matrix $\tilde r_{l,k}$ from Examples 3, 4, and 5
(`GCRT_one_cloumn.tex`, Section 4). -/
@[expose] def ex3RTilde : Fin 2 → Fin 3 → ℝ :=
  ![![209, 92, 397], ![108, 399, 507]]

/-- Definitional equality for `ex3RTilde`. -/
theorem ex3RTilde_def :
    ex3RTilde = ![![209, 92, 397], ![108, 399, 507]] := rfl

private lemma realMod_100 {x r : ℝ} (q : ℤ) (hx : x - (q : ℝ) * 100 = r)
    (hr0 : 0 ≤ r) (hr1 : r < 100) : realMod x 100 = r := by
  rw [realMod_def]
  have hfl : ⌊x / 100⌋ = q := by
    rw [Int.floor_eq_iff, le_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    constructor <;> linarith
  rw [hfl, ← hx]

private lemma circDist_100_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a ∧ a < 100)
    (hb : 0 ≤ b ∧ b < 100) : circDist 100 a b = 0 ↔ a = b :=
  ⟨fun h ↦ eq_of_circDist_eq_zero_of_abs_lt (by norm_num) h
      (abs_lt.mpr ⟨by linarith, by linarith⟩),
    fun h ↦ by subst h; rw [circDist_eq_zero_iff (by norm_num)]; exact ⟨0, by simp⟩⟩

/-- Sorted common remainders in Example 3: `(7, 8, 9, 92, 97, 99)`. -/
theorem ex3_sortedCommonRem :
    sortedCommonRem 100 ex3RTilde = ![7, 8, 9, 92, 97, 99] := by
  have hflat : flatCommonRem 100 ex3RTilde = ![9, 92, 97, 8, 99, 7] := by
    ext i; fin_cases i <;> simp only [flatCommonRem_def, ex3RTilde]
    · exact realMod_100 2 (by norm_num) (by norm_num) (by norm_num)
    · exact realMod_100 0 (by norm_num) (by norm_num) (by norm_num)
    · exact realMod_100 3 (by norm_num) (by norm_num) (by norm_num)
    · exact realMod_100 1 (by norm_num) (by norm_num) (by norm_num)
    · exact realMod_100 3 (by norm_num) (by norm_num) (by norm_num)
    · exact realMod_100 5 (by norm_num) (by norm_num) (by norm_num)
  let σ : Equiv.Perm (Fin 6) :=
    { toFun := ![5, 3, 0, 1, 2, 4]
      invFun := ![2, 3, 4, 1, 5, 0]
      left_inv := by intro x; fin_cases x <;> rfl
      right_inv := by intro x; fin_cases x <;> rfl }
  have hcomp : flatCommonRem 100 ex3RTilde ∘ ⇑σ = ![7, 8, 9, 92, 97, 99] := by
    ext i; fin_cases i <;> simp [hflat, σ]
  have hmono : Monotone (flatCommonRem 100 ex3RTilde ∘ ⇑σ) := by
    rw [hcomp]; intro a b hab; fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  rw [sortedCommonRem_def, ← Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono, hcomp]

/-- Splitting index in Example 3: `⟨2, _⟩` (1-based $k_0 = 3$). -/
theorem ex3_splitIndex :
    splitIndex (by decide : 0 < 3) 100 ex3RTilde = ⟨2, by decide⟩ := by
  rw [splitIndex_def]; dsimp only; split_ifs with h
  · have hsp : 100 / 2 < pairedGap 100 ![7, 8, 9, 92, 97, 99] (Classical.choose h) := by
      simpa [ex3_sortedCommonRem] using Classical.choose_spec h
    rw [pairedGap_def] at hsp
    generalize hc : Classical.choose h = c at hsp ⊢
    fin_cases c
    · simp [gapD_def] at hsp; norm_num at hsp
    · simp [gapD_def] at hsp; norm_num at hsp
    · rfl
  · exact absurd ⟨⟨2, by decide⟩, by
      rw [ex3_sortedCommonRem, pairedGap_def, gapD_def, gapD_def]; norm_num⟩ h

/-- First cluster $\Omega_1 = (92, 97, 99)$ in Example 3. -/
theorem ex3_cluster1 :
    cluster1 (by decide : 0 < 3) 100 ex3RTilde = ![92, 97, 99] := by
  ext j; simp only [cluster1_def, ex3_splitIndex, ex3_sortedCommonRem]; fin_cases j <;> rfl

/-- Second cluster $\Omega_2 = (7, 8, 9)$ in Example 3. -/
theorem ex3_cluster2 :
    cluster2 (by decide : 0 < 3) 100 ex3RTilde = ![7, 8, 9] := by
  ext j; simp only [cluster2_def, ex3_splitIndex, ex3_sortedCommonRem]; fin_cases j <;> simp

/-- Shifted first cluster $\omega' = (-8, -3, -1)$ in Example 4. -/
theorem ex4_shiftedCluster1 :
    shiftedCluster1 (by decide : 0 < 3) 100 ex3RTilde = ![-8, -3, -1] := by
  ext j; rw [shiftedCluster1_def, ex3_cluster1, ex3_cluster2]; dsimp only
  split_ifs with h
  · exfalso; norm_num at h
  · fin_cases j <;> norm_num

/-- First cluster average $\overline\omega_1 = -4$ in Example 4. -/
theorem ex4_omegaBar_zero :
    omegaBar (by decide : 0 < 3) 100 ex3RTilde 0 = -4 := by
  rw [omegaBar_zero, ex4_shiftedCluster1, Fin.sum_univ_three]
  dsimp [Matrix.vecCons]; norm_num

/-- Second cluster average $\overline\omega_2 = 8$ in Example 4. -/
theorem ex4_omegaBar_one :
    omegaBar (by decide : 0 < 3) 100 ex3RTilde 1 = 8 := by
  rw [omegaBar_one, ex3_cluster2, Fin.sum_univ_three]
  dsimp [Matrix.vecCons]; norm_num

/-- Estimated quotient integers $\hat q_{l,k}$ in Example 4: `[[2, 1, 4], [1, 4, 5]]`. -/
theorem ex4_estQuotient (l : Fin 2) (k : Fin 3) :
    estQuotient (by decide : 0 < 3) 100 ex3RTilde l k =
      (![![2, 1, 4], ![1, 4, 5]] : Fin 2 → Fin 3 → ℤ) l k := by
  have hrm : ∀ l' k', realMod (ex3RTilde l' k') 100 =
      (![![9, 92, 97], ![8, 99, 7]] : Fin 2 → Fin 3 → ℝ) l' k' := by
    intro l' k'; rw [ex3RTilde_def]
    fin_cases l' <;> fin_cases k'
    · exact realMod_100 2 (by norm_num) (by norm_num) (by norm_num)
    · exact realMod_100 0 (by norm_num) (by norm_num) (by norm_num)
    · exact realMod_100 3 (by norm_num) (by norm_num) (by norm_num)
    · exact realMod_100 1 (by norm_num) (by norm_num) (by norm_num)
    · exact realMod_100 3 (by norm_num) (by norm_num) (by norm_num)
    · exact realMod_100 5 (by norm_num) (by norm_num) (by norm_num)
  have hc1_b : ∀ j : Fin 3, 0 ≤ (![92, 97, 99] : Fin 3 → ℝ) j ∧
      (![92, 97, 99] : Fin 3 → ℝ) j < 100 := fun j ↦ by fin_cases j <;> norm_num
  have hchoice : ∀ l' k', clusterChoice (by decide : 0 < 3) 100 ex3RTilde l' k' =
      (![![1, 0, 0], ![1, 0, 1]] : Fin 2 → Fin 3 → Fin 2) l' k' := by
    intro l' k'; rw [clusterChoice_def, ex3_cluster1, hrm l' k']; dsimp only
    fin_cases l' <;> fin_cases k'
    · split_ifs with h
      · exfalso; rcases h with ⟨j, hj⟩
        rw [circDist_100_eq_zero_iff (by norm_num) (hc1_b j)] at hj
        fin_cases j <;> norm_num at hj
      · rfl
    · split_ifs with h
      · rfl
      · exfalso
        exact h ⟨0, by rw [circDist_100_eq_zero_iff (by norm_num) (hc1_b 0)]; norm_num⟩
    · split_ifs with h
      · rfl
      · exfalso
        exact h ⟨1, by rw [circDist_100_eq_zero_iff (by norm_num) (hc1_b 1)]; norm_num⟩
    · split_ifs with h
      · exfalso; rcases h with ⟨j, hj⟩
        rw [circDist_100_eq_zero_iff (by norm_num) (hc1_b j)] at hj
        fin_cases j <;> norm_num at hj
      · rfl
    · split_ifs with h
      · rfl
      · exfalso
        exact h ⟨2, by rw [circDist_100_eq_zero_iff (by norm_num) (hc1_b 2)]; norm_num⟩
    · split_ifs with h
      · exfalso; rcases h with ⟨j, hj⟩
        rw [circDist_100_eq_zero_iff (by norm_num) (hc1_b j)] at hj
        fin_cases j <;> norm_num at hj
      · rfl
  rw [estQuotient_def, hchoice l k, ex3RTilde_def]
  fin_cases l <;> fin_cases k
  · change round ((209 - omegaBar _ 100 ex3RTilde 1) / 100) = 2
    rw [ex4_omegaBar_one, round_eq_iff]; norm_num
  · change round ((92 - omegaBar _ 100 ex3RTilde 0) / 100) = 1
    rw [ex4_omegaBar_zero, round_eq_iff]; norm_num
  · change round ((397 - omegaBar _ 100 ex3RTilde 0) / 100) = 4
    rw [ex4_omegaBar_zero, round_eq_iff]; norm_num
  · change round ((108 - omegaBar _ 100 ex3RTilde 1) / 100) = 1
    rw [ex4_omegaBar_one, round_eq_iff]; norm_num
  · change round ((399 - omegaBar _ 100 ex3RTilde 0) / 100) = 4
    rw [ex4_omegaBar_zero, round_eq_iff]; norm_num
  · change round ((507 - omegaBar _ 100 ex3RTilde 1) / 100) = 5
    rw [ex4_omegaBar_one, round_eq_iff]; norm_num

/-- Estimated quotient residue sets $R_k(\hat Q_1, \hat Q_2)$ in Example 4:
`{1, 2}`, `{1, 4}`, `{4, 5}`. -/
theorem ex4_estQuotientResidueSets :
    estQuotientResidueSets (by decide : 0 < 3) example1Moduli ex3RTilde =
      ![{1, 2}, {1, 4}, {4, 5}] := by
  funext k
  rw [estQuotientResidueSets_def, example1Moduli_M, Nat.cast_ofNat, ex4_estQuotient 0 k,
    ex4_estQuotient 1 k, example1Moduli_m]
  fin_cases k <;> decide

/-- Generalized CRT reconstruction in Example 4 produces $\{\hat Q_1, \hat Q_2\} = \{11, 19\}$. -/
theorem ex4_reconstructCoprimePair :
    reconstructCoprimePair example1Moduli.m
      (estQuotientResidueSets (by decide : 0 < 3) example1Moduli ex3RTilde) = (11, 19) := by
  rw [ex4_estQuotientResidueSets]
  exact reconstructCoprimePair_unique (by decide : 2 ≤ 3) example1Moduli.m_strictMono
    example1Moduli.m_gt_one example1Moduli.m_pairwise_coprime (by decide)
    (by decide) (by rw [example1Moduli_m, example1_coprimeDynamicRange]; decide)
    fun k ↦ by
      fin_cases k <;>
        (simp only [example1Moduli_m, residuePair_def, residueSet_def]; decide)

end

end Papers.arxiv_1510_03277
