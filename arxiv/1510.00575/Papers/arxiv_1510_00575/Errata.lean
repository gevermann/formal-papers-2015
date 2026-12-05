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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Discrepancy Counterexamples and Sharp Repairs

This module formalizes compiling Lean counterexamples on genuine carriers for the four
compiled-source mathematical discrepancies in *Construction of Directed Assortative Configuration
Graphs* (`arXiv:1510.00575v2` by Philippe Deprez and Mario V. Wüthrich, `Final.tex`), together
with their sharp repaired statements:

1. **Discrepancy 1 (`Final.tex`, Section 5, proof of Lemma 5.1,
   lines 1326–1330 and 1382–1386)**: taking the minimum in the denominator of the upper bounds
   for $\mathbb{E}[S_N \mid A_N]$ and $\mathbb{E}[M_N \mid A_N]$ over all $j \in [J]_1$ rather
   than over the positive-marginal support $\{j \in [J]_1 : p_j^- > 0\}$ causes the minimum to be
   $\le 0$ (and eventually $0$) whenever $J \ge 2$ and some $j \in [J]_1$ has $p_j^- = 0$,
   collapsing $\max\{1, \min_{j \in [J]_1} \{p_j^- N' - p_j^- N^\delta / 2\}\}$ to $1$ and making
   the stated upper bound $N K$ diverge to $+\infty$ as $N \to \infty$
   (`erratum1_all_j_min_eq_zero_and_unbounded`). Restricting the minimum to
   `erratum1Support P` yields a denominator eventually $\ge c N$ with $c > 0$ and a uniform upper
   bound $C > 0$ for all large $N$ (`erratum1_support_min_eventually_pos_and_bounded`); in
   `ErasedGraph.lean`, Step 2 artificial edges arriving at added $(1, 0)$ nodes when $p_1^- = 0$
   are bounded separately via `card_edges_outside_erratum1Support_le`.
2. **Discrepancy 2 (`Final.tex`, Appendix A, line 1849)**: the buffer formula
   $N = N' + 2(1 + z)\lceil N^\delta \rceil + K^2$ has no solution $N' \in \mathbb{N}$ when
   $2(1 + z)\lceil N^\delta \rceil \notin \mathbb{Z}$, for instance when $z = 1/3$, $\delta = 3/4$,
   and $N = 1$ (`erratum2_non_integer_sample_size_counterexample`). Replacing the buffer by the
   repaired integer expression $2\lceil N^\delta \rceil + 4\lceil z \lceil N^\delta \rceil \rceil
   + K^2$ yields an exact natural-number decomposition for all sufficiently large $N$
   (`erratum2_integer_sample_size_repaired`).
3. **Discrepancy 3 (`Final.tex`, Appendix A, line 1936)**: on the acceptance
   event $A_N$, the total number of nodes added in Steps 2 and 3 can exceed
   $K^2 + 2\lceil N^\delta \rceil + 2 z \lceil N^\delta \rceil$ because $e_{k'}^r - n_{k'}^r \le
   2 p_{k'}^r \lceil N^\delta \rceil$ is multiplied by $(1 + 1) = 2$ in line 1934, giving up to
   $4 z \lceil N^\delta \rceil$ rather than $2 z \lceil N^\delta \rceil$
   (`erratum3_node_budget_counterexample`). The sharp upper bound is
   $K^2 + 2\lceil N^\delta \rceil + 4 z \lceil N^\delta \rceil \le N - N'$
   (`erratum3_node_budget_repaired`).
4. **Discrepancy 4 (`Final.tex`, Appendix A, line 1947)**: on the acceptance
   event $A_N$, the total number of edges added in Steps 2 and 3 can similarly exceed
   $K^2 + z K \lceil N^\delta \rceil$ by up to $z K \lceil N^\delta \rceil$
   (`erratum4_edge_budget_counterexample`), and both the node bound (line 1936) and edge bound
   (line 1947) fail simultaneously on a positive-probability Step 1 realization with exact edge
   sample count $M = \lceil z N'' \rceil$ (`erratum3_4_exact_step1_sample_counterexample`). The
   sharp edge bound is $K^2 + 2 z K \lceil N^\delta \rceil$ (`erratum4_edge_budget_repaired`).

## Main declarations

- `erratum1Support`, `erratum1SupportMin`
- `erratum1_all_j_min_eq_zero_and_unbounded`, `erratum1_support_min_eventually_pos_and_bounded`
- `erratum2_non_integer_sample_size_counterexample`, `erratum2_integer_sample_size_repaired`
- `erratumVarRightProb`, `erratumVarNPrime`, `ErratumVarValidSize`, `erratumVarNDoublePrime`,
  `erratumVarRemOut`, `erratumVarStep3BufferCount`, `SatisfiesAppendixAConsistency`,
  `ErratumVarIsAccepted`
- `erratum3_node_budget_counterexample`, `erratum3_node_budget_repaired`
- `erratum4_edge_budget_counterexample`, `erratum3_4_exact_step1_sample_counterexample`,
  `erratum4_edge_budget_repaired`

## Source correspondence

- `Final.tex`:
  - Section 5, proof of Lemma 5.1 (lines 1326–1330 & 1382–1386):
    `erratum1_all_j_min_eq_zero_and_unbounded` and
    `erratum1_support_min_eventually_pos_and_bounded`.
  - Appendix A (line 1849):
    `erratum2_non_integer_sample_size_counterexample` and `erratum2_integer_sample_size_repaired`.
  - Appendix A (line 1936):
    `erratum3_node_budget_counterexample`, `erratum3_4_exact_step1_sample_counterexample`, and
    `erratum3_node_budget_repaired`.
  - Appendix A (line 1947):
    `erratum4_edge_budget_counterexample`, `erratum3_4_exact_step1_sample_counterexample`, and
    `erratum4_edge_budget_repaired`.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1510_00575

section AsymptoticHelpers

private lemma tendsto_rpow_sub_one_zero {δ : ℝ} (hδ : δ < 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (δ - 1)) atTop (𝓝 0) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 - δ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hpos
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - δ))) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  simpa [neg_sub] using h2

private lemma eventually_rpow_le_mul {δ ε : ℝ} (hδ : δ < 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ δ ≤ ε * (N : ℝ) := by
  have ht := (tendsto_rpow_sub_one_zero hδ).eventually (Iic_mem_nhds hε)
  filter_upwards [ht, eventually_ge_atTop 1] with N hle hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : (N : ℝ) ^ δ = (N : ℝ) ^ (δ - 1) * (N : ℝ) := by
    calc
      (N : ℝ) ^ δ = (N : ℝ) ^ ((δ - 1) + 1) := by ring_nf
      _ = (N : ℝ) ^ (δ - 1) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hNpos (δ - 1) 1
      _ = (N : ℝ) ^ (δ - 1) * (N : ℝ) := by rw [Real.rpow_one]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hle (le_of_lt hNpos)

private lemma eventually_NPrime_sub_half_rpow_ge (J K : ℕ) {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ N : ℕ in atTop,
      ValidGraphSize J K δ N ∧
        (1 / 2 : ℝ) * (N : ℝ) ≤ (NPrime J K δ N : ℝ) - (N : ℝ) ^ δ / 2 := by
  have hrpow := eventually_rpow_le_mul hδ (show (0 : ℝ) < 1 / 12 by norm_num)
  have hconst : ∀ᶠ N : ℕ in atTop,
      ((max (J ^ 2) (K ^ 2) : ℕ) : ℝ) + 3 ≤ (1 / 4 : ℝ) * (N : ℝ) := by
    have hnat : ∀ᶠ N : ℕ in atTop, 4 * (max (J ^ 2) (K ^ 2) + 3) ≤ N :=
      eventually_ge_atTop _
    filter_upwards [hnat] with N hN
    have hR : (4 * (max (J ^ 2) (K ^ 2) + 3) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  filter_upwards [hrpow, hconst, eventually_ge_atTop 1] with N hr hC hN1
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hrpow_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ δ := Real.rpow_nonneg hNnonneg δ
  have hceil : (Nat.ceil ((N : ℝ) ^ δ) : ℝ) < (N : ℝ) ^ δ + 1 :=
    Nat.ceil_lt_add_one hrpow_nonneg
  have hbound :
      2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) + ((max (J ^ 2) (K ^ 2) : ℕ) : ℝ) + (N : ℝ) ^ δ / 2 <
        (1 / 2 : ℝ) * (N : ℝ) := by
    linarith
  have hvalid : ValidGraphSize J K δ N := by
    rw [validGraphSize_iff, ← Nat.cast_lt (α := ℝ)]
    push_cast at hbound ⊢
    linarith
  refine ⟨hvalid, ?_⟩
  have hsub : (NPrime J K δ N : ℝ) =
      (N : ℝ) - (2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) + ((max (J ^ 2) (K ^ 2) : ℕ) : ℝ)) := by
    rw [NPrime_def, Nat.cast_sub (le_of_lt hvalid)]
    push_cast
    ring
  linarith

end AsymptoticHelpers

section Erratum1Lemma51

/-- Positive-marginal in-degree support $\{j \in \mathrm{Fin}\,J : p_{j+1}^- > 0\}$ used in the
repaired denominator of Lemma 5.1. -/
noncomputable def erratum1Support {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) : Finset (Fin J) := by
  classical
  exact Finset.univ.filter fun j : Fin J ↦ 0 < inMarginalP P j.succ

/-- Membership characterization for `erratum1Support`. -/
@[simp, grind =]
theorem mem_erratum1Support_iff {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {j : Fin J} :
    j ∈ erratum1Support P ↔ 0 < inMarginalP P j.succ := by
  classical
  simp [erratum1Support]

/-- Consistency implies `erratum1Support P` is nonempty. -/
theorem erratum1Support_nonempty {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hCons : IsConsistentDegreeDist P Q) :
    (erratum1Support P).Nonempty := by
  obtain ⟨j, hj⟩ := hCons.exists_inMarginalP_succ_pos
  exact ⟨j, mem_erratum1Support_iff.mpr hj⟩

/-- Minimum of $p_{j+1}^- N' - p_{j+1}^- N^\delta / 2$ restricted to the positive-marginal
support `erratum1Support P`. -/
noncomputable def erratum1SupportMin {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ)
    (hne : (erratum1Support P).Nonempty) : ℝ :=
  (erratum1Support P).inf' hne fun j ↦
    inMarginalP P j.succ * (NPrime J K δ N : ℝ) - inMarginalP P j.succ * (N : ℝ) ^ δ / 2

/-- Unfolding formula for `erratum1SupportMin`. -/
lemma erratum1SupportMin_def {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ)
    (hne : (erratum1Support P).Nonempty) :
    erratum1SupportMin P δ N hne =
      (erratum1Support P).inf' hne fun j ↦
        inMarginalP P j.succ * (NPrime J K δ N : ℝ) - inMarginalP P j.succ * (N : ℝ) ^ δ / 2 :=
  rfl

/-- **Erratum 1 counterexample (`Final.tex`, Section 5, Lemma 5.1, lines 1326–1330 & 1382–1386)**:
For $J = 2, K = 1$ and the consistent pair $(P, Q)$ with $P(2, 1) = P(0, 1) = 1/2$ and
$Q = \delta_{(1, 2)}$, we have $p_1^- = 0$, $p_2^- = 1/2$, and $z = 1$. Taking the minimum over
all $j \in [2]_1$ yields $\min_{j \in [2]_1} \{p_j^- N' - p_j^- N^\delta / 2\} \le 0$ for every
$N \in \mathbb{N}$ (and equal to $0$ for all large $N$ when $\delta < 1$), so
$\max\{1, \min_{j \in [2]_1} \{p_j^- N' - p_j^- N^\delta / 2\}\} = 1$ and the stated upper bound
$N K / \max\{1, \min_{j \in [2]_1} \{\cdots\}\} = N$ tends to $+\infty$ as $N \to \infty$. -/
theorem erratum1_all_j_min_eq_zero_and_unbounded :
    ∃ (P : PMF (Fin 3 × Fin 2)) (Q : PMF (Fin 1 × Fin 2)),
      IsConsistentDegreeDist P Q ∧
      inMarginalP P 1 = 0 ∧
      inMarginalP P 2 = 1 / 2 ∧
      meanOutDegree P = 1 ∧
      ∀ {δ : ℝ}, δ < 1 →
        (∀ N : ℕ,
          Finset.inf' Finset.univ Finset.univ_nonempty (fun j : Fin 2 ↦
            inMarginalP P j.succ * (NPrime 2 1 δ N : ℝ) -
              inMarginalP P j.succ * (N : ℝ) ^ δ / 2) ≤ 0) ∧
        (∀ᶠ N : ℕ in atTop,
          Finset.inf' Finset.univ Finset.univ_nonempty (fun j : Fin 2 ↦
            inMarginalP P j.succ * (NPrime 2 1 δ N : ℝ) -
              inMarginalP P j.succ * (N : ℝ) ^ δ / 2) = 0) ∧
        Tendsto (fun N : ℕ ↦
          (N : ℝ) * (1 : ℝ) / max 1 (Finset.inf' Finset.univ Finset.univ_nonempty (fun j : Fin 2 ↦
            inMarginalP P j.succ * (NPrime 2 1 δ N : ℝ) -
              inMarginalP P j.succ * (N : ℝ) ^ δ / 2))) atTop atTop ∧
        Tendsto (fun N : ℕ ↦ (N : ℝ) * 1 / max 1 0) atTop atTop := by
  let p : Fin 3 × Fin 2 → ℝ := fun x ↦ if x = (2, 1) ∨ x = (0, 1) then 1 / 2 else 0
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp [p]; split_ifs <;> norm_num
    · norm_num [p, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  let P : PMF (Fin 3 × Fin 2) := hp.toPMF
  let Q : PMF (Fin 1 × Fin 2) := PMF.pure (0, 1)
  have hp1 : inMarginalP P 1 = 0 := by
    rw [inMarginalP_eq_sum, Fin.sum_univ_two]
    simp only [hp.toReal_toPMF_apply, P, p]
    norm_num
  have hp2 : inMarginalP P 2 = 1 / 2 := by
    rw [inMarginalP_eq_sum, Fin.sum_univ_two]
    simp only [hp.toReal_toPMF_apply, P, p]
    norm_num
  have hout1 : outMarginalP P 1 = 1 := by
    rw [outMarginalP_eq_sum, Fin.sum_univ_three]
    simp only [hp.toReal_toPMF_apply, P, p]
    norm_num
  have hz : meanOutDegree P = 1 := by
    rw [meanOutDegree_def, Fin.sum_univ_two, hout1]; norm_num
  have hCons : IsConsistentDegreeDist P Q := by
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · fin_cases k; dsimp only
      have hk0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
      rw [hk0, outMarginalQ_eq_sum, Fin.succ_zero_eq_one, hout1, hz]; simp [Q, Fin.sum_univ_two]
    · fin_cases j
      · dsimp only
        have hj0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        rw [hj0, inMarginalQ_eq_sum, Fin.succ_zero_eq_one, hp1, hz]; simp [Q]
      · dsimp only
        have hsucc : (⟨1, by omega⟩ : Fin 2).succ = 2 := rfl
        rw [inMarginalQ_eq_sum, hsucc, hp2, hz]; norm_num [Q]
  refine ⟨P, Q, hCons, hp1, hp2, hz, fun {δ} hδ ↦ ?_⟩
  have hle0 : ∀ N : ℕ,
      Finset.inf' Finset.univ Finset.univ_nonempty (fun j : Fin 2 ↦
        inMarginalP P j.succ * (NPrime 2 1 δ N : ℝ) -
          inMarginalP P j.succ * (N : ℝ) ^ δ / 2) ≤ 0 := fun N ↦ by
    have h0 := Finset.inf'_le (fun j : Fin 2 ↦
      inMarginalP P j.succ * (NPrime 2 1 δ N : ℝ) - inMarginalP P j.succ * (N : ℝ) ^ δ / 2)
      (Finset.mem_univ (0 : Fin 2))
    simp [hp1] at h0 ⊢
  have hev0 : ∀ᶠ N : ℕ in atTop,
      Finset.inf' Finset.univ Finset.univ_nonempty (fun j : Fin 2 ↦
        inMarginalP P j.succ * (NPrime 2 1 δ N : ℝ) -
          inMarginalP P j.succ * (N : ℝ) ^ δ / 2) = 0 := by
    filter_upwards [eventually_NPrime_sub_half_rpow_ge 2 1 hδ] with N ⟨_, hN⟩
    refine le_antisymm (hle0 N) ?_
    rw [Finset.le_inf'_iff]
    intro j _
    fin_cases j
    · simp [hp1]
    · have hsucc : (⟨1, by omega⟩ : Fin 2).succ = 2 := rfl
      rw [hsucc, hp2]
      have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
  have htend0 : Tendsto (fun N : ℕ ↦ (N : ℝ) * 1 / max 1 0) atTop atTop := by
    have hsimp : (fun N : ℕ ↦ (N : ℝ) * 1 / max (1 : ℝ) 0) = fun N : ℕ ↦ (N : ℝ) := by
      ext N; norm_num
    rw [hsimp]
    exact tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun N : ℕ ↦
      (N : ℝ) * (1 : ℝ) / max 1 (Finset.inf' Finset.univ Finset.univ_nonempty (fun j : Fin 2 ↦
        inMarginalP P j.succ * (NPrime 2 1 δ N : ℝ) -
          inMarginalP P j.succ * (N : ℝ) ^ δ / 2))) atTop atTop := by
    have hfun : (fun N : ℕ ↦
        (N : ℝ) * (1 : ℝ) / max 1 (Finset.inf' Finset.univ Finset.univ_nonempty (fun j : Fin 2 ↦
          inMarginalP P j.succ * (NPrime 2 1 δ N : ℝ) -
            inMarginalP P j.succ * (N : ℝ) ^ δ / 2))) = fun N : ℕ ↦ (N : ℝ) := by
      ext N
      have hmax : max (1 : ℝ) (Finset.inf' Finset.univ Finset.univ_nonempty (fun j : Fin 2 ↦
          inMarginalP P j.succ * (NPrime 2 1 δ N : ℝ) -
            inMarginalP P j.succ * (N : ℝ) ^ δ / 2)) = 1 :=
        max_eq_left (by linarith [hle0 N])
      rw [hmax]; ring
    rw [hfun]
    exact tendsto_natCast_atTop_atTop
  exact ⟨hle0, hev0, htend, htend0⟩

/-- **Erratum 1 sharp repair (`Final.tex`, Section 5, Lemma 5.1)**:
For any consistent pair `(P, Q)` and any $\delta < 1$, restricting the minimum to the nonempty
positive-marginal support `erratum1Support P` yields `erratum1SupportMin P δ N hne ≥ c * N` for a
constant $c > 0$ and all large $N$, so the repaired upper bound
$N K / \max\{1, \mathrm{erratum1SupportMin}\}$ is eventually bounded above by a constant $C > 0$. -/
theorem erratum1_support_min_eventually_pos_and_bounded {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hCons : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ < 1) :
    let hne := erratum1Support_nonempty hCons
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      (∀ᶠ N : ℕ in atTop, c * (N : ℝ) ≤ erratum1SupportMin P δ N hne) ∧
      (∀ᶠ N : ℕ in atTop, (N : ℝ) * (K : ℝ) / max 1 (erratum1SupportMin P δ N hne) ≤ C) := by
  intro hne
  set pMin : ℝ := (erratum1Support P).inf' hne fun j ↦ inMarginalP P j.succ
  have hpMin_pos : 0 < pMin := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    exact mem_erratum1Support_iff.mp hj
  refine ⟨pMin / 2, (K : ℝ) / (pMin / 2) + 1, by positivity, by positivity, ?_, ?_⟩
  · filter_upwards [eventually_NPrime_sub_half_rpow_ge J K hδ] with N ⟨_, hN⟩
    rw [erratum1SupportMin, Finset.le_inf'_iff]
    intro j hj
    have hpj : pMin ≤ inMarginalP P j.succ := Finset.inf'_le _ hj
    have hdiff_nonneg : 0 ≤ (NPrime J K δ N : ℝ) - (N : ℝ) ^ δ / 2 := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    calc
      (pMin / 2) * (N : ℝ) = pMin * ((1 / 2 : ℝ) * (N : ℝ)) := by ring
      _ ≤ pMin * ((NPrime J K δ N : ℝ) - (N : ℝ) ^ δ / 2) :=
          mul_le_mul_of_nonneg_left hN (le_of_lt hpMin_pos)
      _ ≤ inMarginalP P j.succ * ((NPrime J K δ N : ℝ) - (N : ℝ) ^ δ / 2) :=
          mul_le_mul_of_nonneg_right hpj hdiff_nonneg
      _ = inMarginalP P j.succ * (NPrime J K δ N : ℝ) -
            inMarginalP P j.succ * (N : ℝ) ^ δ / 2 := by ring
  · filter_upwards [eventually_NPrime_sub_half_rpow_ge J K hδ, eventually_ge_atTop 1] with
      N ⟨_, hN⟩ hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsupp : (pMin / 2) * (N : ℝ) ≤ erratum1SupportMin P δ N hne := by
      rw [erratum1SupportMin, Finset.le_inf'_iff]
      intro j hj
      have hpj : pMin ≤ inMarginalP P j.succ := Finset.inf'_le _ hj
      have hdiff_nonneg : 0 ≤ (NPrime J K δ N : ℝ) - (N : ℝ) ^ δ / 2 := by linarith
      calc
        (pMin / 2) * (N : ℝ) = pMin * ((1 / 2 : ℝ) * (N : ℝ)) := by ring
        _ ≤ pMin * ((NPrime J K δ N : ℝ) - (N : ℝ) ^ δ / 2) :=
            mul_le_mul_of_nonneg_left hN (le_of_lt hpMin_pos)
        _ ≤ inMarginalP P j.succ * ((NPrime J K δ N : ℝ) - (N : ℝ) ^ δ / 2) :=
            mul_le_mul_of_nonneg_right hpj hdiff_nonneg
        _ = inMarginalP P j.succ * (NPrime J K δ N : ℝ) -
              inMarginalP P j.succ * (N : ℝ) ^ δ / 2 := by ring
    have hcN_pos : 0 < (pMin / 2) * (N : ℝ) := by positivity
    have hden : (pMin / 2) * (N : ℝ) ≤ max 1 (erratum1SupportMin P δ N hne) :=
      hsupp.trans (le_max_right _ _)
    calc
      (N : ℝ) * (K : ℝ) / max 1 (erratum1SupportMin P δ N hne)
          ≤ (N : ℝ) * (K : ℝ) / ((pMin / 2) * (N : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hcN_pos hden
      _ = (K : ℝ) / (pMin / 2) := by
            have hneN : (N : ℝ) ≠ 0 := ne_of_gt hNpos
            field_simp [hneN]
      _ ≤ (K : ℝ) / (pMin / 2) + 1 := by linarith

end Erratum1Lemma51

section AppendixAHelpers

/-- Right node-degree weighted probability $p_{k'}^r = \sum_{j=1}^J j p_{j, k'}$ from
Appendix A of `Final.tex`. -/
noncomputable def erratumVarRightProb {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (k' : Fin (K + 1)) : ℝ :=
  ∑ j : Fin J, ((j.val + 1 : ℝ) * (P (j.succ, k')).toReal)

/-- Appendix A consistency `(A.1)` for out-out edge-type distribution $Q$ on
$\{1, \ldots, K\} \times \{0, \ldots, K\}$. -/
def SatisfiesAppendixAConsistency {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin (K + 1))) : Prop :=
  (∀ k : Fin K,
    (Q.map Prod.fst k).toReal =
      ((k.val + 1 : ℝ) * outMarginalP P k.succ) / meanOutDegree P) ∧
  (∀ k' : Fin (K + 1),
    (Q.map Prod.snd k').toReal = erratumVarRightProb P k' / meanOutDegree P)

/-- Characterization of `SatisfiesAppendixAConsistency`. -/
@[simp, grind =]
theorem satisfiesAppendixAConsistency_iff {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))} :
    SatisfiesAppendixAConsistency P Q ↔
      (∀ k : Fin K,
        (Q.map Prod.fst k).toReal =
          ((k.val + 1 : ℝ) * outMarginalP P k.succ) / meanOutDegree P) ∧
      (∀ k' : Fin (K + 1),
        (Q.map Prod.snd k').toReal = erratumVarRightProb P k' / meanOutDegree P) :=
  Iff.rfl

/-- Repaired integer sample size
$N' = N - (2\lceil N^\delta \rceil + 4\lceil z \lceil N^\delta \rceil \rceil + K^2)$ for
Appendix A. -/
noncomputable def erratumVarNPrime {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) : ℕ :=
  N - (2 * Nat.ceil ((N : ℝ) ^ δ) +
    4 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) + K ^ 2)

/-- Validity condition ensuring $N' \ge 1$ in Appendix A's integer buffer decomposition. -/
def ErratumVarValidSize {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) : Prop :=
  2 * Nat.ceil ((N : ℝ) ^ δ) +
    4 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) + K ^ 2 < N

/-- Characterization of `ErratumVarValidSize`. -/
@[simp, grind =]
theorem erratumVarValidSize_iff {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N : ℕ} :
    ErratumVarValidSize P δ N ↔
      2 * Nat.ceil ((N : ℝ) ^ δ) +
        4 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) + K ^ 2 < N :=
  Iff.rfl

/-- Augmented sample size $N'' = N' + \lceil N^\delta \rceil$ for Appendix A Step 1 edge
generation. -/
noncomputable def erratumVarNDoublePrime {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) : ℕ :=
  erratumVarNPrime P δ N + Nat.ceil ((N : ℝ) ^ δ)

/-- Appendix A Step 1 count $n_{k+1}^l$ of sampled vertices having out-degree $k + 1$. -/
def erratumVarNLeft {J K N' : ℕ}
    (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun v ↦ (nodeChoices v).2 = k.succ).card

/-- Appendix A Step 1 node requirement $e_{k+1}^l$. -/
def erratumVarELeft {K M : ℕ}
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) (k : Fin K) : ℕ :=
  ((Finset.univ.filter fun e ↦ (edgeChoices e).1 = k).card + k.val) / (k.val + 1)

/-- Appendix A Step 2 left remainder
$r_{k+1}^l = (k + 1) e_{k+1}^l - \sum_e 1_{\{k_e = k + 1\}}$. -/
def erratumVarRemOut {K M : ℕ}
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) (k : Fin K) : ℕ :=
  (k.val + 1) * erratumVarELeft edgeChoices k -
    (Finset.univ.filter fun e ↦ (edgeChoices e).1 = k).card

/-- Appendix A Step 1 count $n_{k'}^r = \sum_{j=1}^J j \sum_{v=1}^{N'} 1_{\{j_v=j, k_v=k'\}}$
of total in-stubs among sampled vertices having out-degree $k'$. -/
def erratumVarNRight {J K N' : ℕ}
    (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1)) (k' : Fin (K + 1)) : ℕ :=
  ∑ j : Fin J, (j.val + 1) *
    (Finset.univ.filter fun v ↦ (nodeChoices v).1 = j.succ ∧ (nodeChoices v).2 = k').card

/-- Appendix A Step 1 target-stub count $e_{k'}^r = \sum_{e=1}^M 1_{\{k'_e = k'\}}$. -/
def erratumVarERight {K M : ℕ}
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) (k' : Fin (K + 1)) : ℕ :=
  (Finset.univ.filter fun e ↦ (edgeChoices e).2 = k').card

/-- Total number of buffer nodes added in Steps 2 and 3 of Appendix A (`Final.tex`, lines
1932–1934). -/
def erratumVarStep3BufferCount {J K N' M : ℕ}
    (nodeChoices : Fin N' → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) : ℕ :=
  (∑ k : Fin K,
      (erratumVarRemOut edgeChoices k +
        (erratumVarELeft edgeChoices k - erratumVarNLeft nodeChoices k))) +
    (∑ k' : Fin (K + 1), 2 * (erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k'))

/-- Appendix A Step 1 acceptance event $A_N$. -/
def ErratumVarIsAccepted {J K : ℕ} (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) {M : ℕ}
    (nodeChoices : Fin (erratumVarNPrime P δ N) → Fin (J + 1) × Fin (K + 1))
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) : Prop :=
  (∀ k : Fin K,
    |(erratumVarNLeft nodeChoices k : ℝ) -
        outMarginalP P k.succ * (erratumVarNPrime P δ N : ℝ)| ≤
      outMarginalP P k.succ * (N : ℝ) ^ δ / 2 ∧
    |(erratumVarELeft edgeChoices k : ℝ) -
        outMarginalP P k.succ * (erratumVarNDoublePrime P δ N : ℝ)| ≤
      outMarginalP P k.succ * (N : ℝ) ^ δ / 2) ∧
  (∀ k' : Fin (K + 1),
    |(erratumVarNRight nodeChoices k' : ℝ) -
        erratumVarRightProb P k' * (erratumVarNPrime P δ N : ℝ)| ≤
      erratumVarRightProb P k' * (N : ℝ) ^ δ / 2 ∧
    |(erratumVarERight edgeChoices k' : ℝ) -
        erratumVarRightProb P k' * (erratumVarNDoublePrime P δ N : ℝ)| ≤
      erratumVarRightProb P k' * (N : ℝ) ^ δ / 2)

/-- Characterization of `ErratumVarIsAccepted`. -/
@[simp, grind =]
theorem erratumVarIsAccepted_iff {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (erratumVarNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)} :
    ErratumVarIsAccepted P δ N nodeChoices edgeChoices ↔
      (∀ k : Fin K,
        |(erratumVarNLeft nodeChoices k : ℝ) -
            outMarginalP P k.succ * (erratumVarNPrime P δ N : ℝ)| ≤
          outMarginalP P k.succ * (N : ℝ) ^ δ / 2 ∧
        |(erratumVarELeft edgeChoices k : ℝ) -
            outMarginalP P k.succ * (erratumVarNDoublePrime P δ N : ℝ)| ≤
          outMarginalP P k.succ * (N : ℝ) ^ δ / 2) ∧
      (∀ k' : Fin (K + 1),
        |(erratumVarNRight nodeChoices k' : ℝ) -
            erratumVarRightProb P k' * (erratumVarNPrime P δ N : ℝ)| ≤
          erratumVarRightProb P k' * (N : ℝ) ^ δ / 2 ∧
        |(erratumVarERight edgeChoices k' : ℝ) -
            erratumVarRightProb P k' * (erratumVarNDoublePrime P δ N : ℝ)| ≤
          erratumVarRightProb P k' * (N : ℝ) ^ δ / 2) :=
  Iff.rfl

end AppendixAHelpers

section Erratum2AppendixASampleSize

/-- **Erratum 2 counterexample (`Final.tex`, Appendix A, line 1849)**:
For $J = 1, K = 1$ and the consistent pair $(P, Q)$ with $P(1, 1) = 1/3$, $P(0, 0) = 2/3$, and
$Q = \delta_{(1, 1)}$, we have $z = 1/3$. At $\delta = 3/4$ and $N = 1$,
$2(1 + z)\lceil N^\delta \rceil + K^2 = 11/3 \notin \mathbb{Z}$, so there is no $N' \in \mathbb{N}$
satisfying $N = N' + 2(1 + z)\lceil N^\delta \rceil + K^2$. -/
theorem erratum2_non_integer_sample_size_counterexample :
    ∃ (P : PMF (Fin 2 × Fin 2)) (Q : PMF (Fin 1 × Fin 1)),
      IsConsistentDegreeDist P Q ∧
      meanOutDegree P = 1 / 3 ∧
      ∀ N' : ℕ,
        (1 : ℝ) ≠ (N' : ℝ) +
          2 * (1 + meanOutDegree P) * (Nat.ceil ((1 : ℝ) ^ (3 / 4 : ℝ)) : ℝ) + 1 ^ 2 := by
  let p : Fin 2 × Fin 2 → ℝ := fun x ↦
    if x = (1, 1) then 1 / 3 else if x = (0, 0) then 2 / 3 else 0
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp [p]; split_ifs <;> norm_num
    · norm_num [p, Fintype.sum_prod_type, Fin.sum_univ_two]
  let P : PMF (Fin 2 × Fin 2) := hp.toPMF
  let Q : PMF (Fin 1 × Fin 1) := PMF.pure (0, 0)
  have hout1 : outMarginalP P 1 = 1 / 3 := by
    rw [outMarginalP_eq_sum, Fin.sum_univ_two]
    simp only [hp.toReal_toPMF_apply, P, p]
    norm_num
  have hin1 : inMarginalP P 1 = 1 / 3 := by
    rw [inMarginalP_eq_sum, Fin.sum_univ_two]
    simp only [hp.toReal_toPMF_apply, P, p]
    norm_num
  have hz : meanOutDegree P = 1 / 3 := by
    rw [meanOutDegree_def, Fin.sum_univ_two, hout1]; norm_num
  have hCons : IsConsistentDegreeDist P Q := by
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · fin_cases k; dsimp only
      have hk0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
      rw [hk0, outMarginalQ_eq_sum, Fin.succ_zero_eq_one, hout1, hz]; norm_num [Q]
    · fin_cases j; dsimp only
      have hj0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
      rw [hj0, inMarginalQ_eq_sum, Fin.succ_zero_eq_one, hin1, hz]; norm_num [Q]
  refine ⟨P, Q, hCons, hz, fun N' hEq ↦ ?_⟩
  rw [hz, Real.one_rpow, Nat.ceil_one, Nat.cast_one] at hEq
  have hN' : (0 : ℝ) ≤ (N' : ℝ) := Nat.cast_nonneg N'
  linarith

/-- **Erratum 2 sharp repair (`Final.tex`, Appendix A, line 1849)**:
For every node-type distribution $P$ and every $\delta < 1$, the repaired integer buffer
decomposition
$N = N' + 2\lceil N^\delta \rceil + 4\lceil z \lceil N^\delta \rceil \rceil + K^2$ holds with
$N' = \mathrm{erratumVarNPrime} \ge 1$ for all sufficiently large $N \in \mathbb{N}$. -/
theorem erratum2_integer_sample_size_repaired {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ N : ℕ in atTop,
      ErratumVarValidSize P δ N ∧
        ∃ N' : ℕ, 0 < N' ∧
          N = N' + 2 * Nat.ceil ((N : ℝ) ^ δ) +
            4 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) + K ^ 2 := by
  have hz : 0 ≤ meanOutDegree P := meanOutDegree_nonneg P
  have hrpow := eventually_rpow_le_mul hδ
    (show (0 : ℝ) < 1 / (4 * (1 + 2 * meanOutDegree P)) by positivity)
  let M₀ : ℕ := Nat.ceil (2 * (4 * meanOutDegree P + 6 + (K : ℝ) ^ 2))
  filter_upwards [hrpow, eventually_ge_atTop (max 1 M₀)] with N hr hN
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hrpow_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ δ := Real.rpow_nonneg hNnonneg δ
  have hceil1 : (Nat.ceil ((N : ℝ) ^ δ) : ℝ) < (N : ℝ) ^ δ + 1 :=
    Nat.ceil_lt_add_one hrpow_nonneg
  have hceil2 : (Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) : ℝ) <
      meanOutDegree P * ((N : ℝ) ^ δ + 1) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).trans_le (by nlinarith)
  have hmul : (2 + 4 * meanOutDegree P) * (N : ℝ) ^ δ ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    calc
      (2 + 4 * meanOutDegree P) * (N : ℝ) ^ δ
          ≤ (2 + 4 * meanOutDegree P) *
              ((1 / (4 * (1 + 2 * meanOutDegree P))) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (1 / 2 : ℝ) * (N : ℝ) := by
            have hne : 1 + 2 * meanOutDegree P ≠ 0 := by positivity
            field_simp [hne]; ring
  have hM : 4 * meanOutDegree P + 6 + (K : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    have hleM : (M₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right 1 M₀).trans hN
    linarith [Nat.le_ceil (2 * (4 * meanOutDegree P + 6 + (K : ℝ) ^ 2))]
  have hvalid : ErratumVarValidSize P δ N := by
    rw [erratumVarValidSize_iff, ← Nat.cast_lt (α := ℝ)]; push_cast; linarith
  refine ⟨hvalid, erratumVarNPrime P δ N, ?_, ?_⟩
  · rw [erratumVarNPrime]; rw [erratumVarValidSize_iff] at hvalid; omega
  · rw [erratumVarNPrime]; rw [erratumVarValidSize_iff] at hvalid; omega

end Erratum2AppendixASampleSize

section Errata3And4AppendixABudgets

private lemma sum_erratumVarRemOut_le {K M : ℕ}
    (edgeChoices : Fin M → Fin K × Fin (K + 1)) :
    ∑ k : Fin K, erratumVarRemOut edgeChoices k ≤ K ^ 2 := by
  have hle : ∀ k : Fin K, erratumVarRemOut edgeChoices k ≤ k.val := fun k ↦ by
    have hdm := Nat.div_add_mod
      ((Finset.univ.filter fun e ↦ (edgeChoices e).1 = k).card + k.val) (k.val + 1)
    rw [erratumVarRemOut, erratumVarELeft]; omega
  calc
    ∑ k : Fin K, erratumVarRemOut edgeChoices k ≤ ∑ _k : Fin K, K :=
      Finset.sum_le_sum fun k _ ↦ (hle k).trans k.isLt.le
    _ = K ^ 2 := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, sq]

private lemma sum_erratumVarRightProb_eq {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
    (hCons : SatisfiesAppendixAConsistency P Q) :
    ∑ k' : Fin (K + 1), erratumVarRightProb P k' = meanOutDegree P := by
  have hz_pos : 0 < meanOutDegree P := by
    rcases lt_or_eq_of_le (meanOutDegree_nonneg P) with hp | hz0
    · exact hp
    · have hsum0 : ∑ k : Fin K, (Q.map Prod.fst k).toReal = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hCons.1 k, ← hz0, div_zero]
      linarith [(Q.map Prod.fst).sum_toReal_eq_one]
  have hq_sum : ∑ k' : Fin (K + 1), (Q.map Prod.snd k').toReal =
      (∑ k' : Fin (K + 1), erratumVarRightProb P k') / meanOutDegree P := by
    simp_rw [hCons.2, div_eq_mul_inv, ← Finset.sum_mul]
  rw [(Q.map Prod.snd).sum_toReal_eq_one, eq_div_iff (ne_of_gt hz_pos), one_mul] at hq_sum
  exact hq_sum.symm

private lemma erratum_right_gap_le {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (erratumVarNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)}
    (hAcc : ErratumVarIsAccepted P δ N nodeChoices edgeChoices) (k' : Fin (K + 1)) :
    ((erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k' : ℕ) : ℝ) ≤
      2 * erratumVarRightProb P k' * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  have hp : 0 ≤ erratumVarRightProb P k' :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hpr : erratumVarRightProb P k' * (N : ℝ) ^ δ ≤
      erratumVarRightProb P k' * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.le_ceil _) hp
  have ha_ub := (abs_sub_le_iff.mp (hAcc.2 k').1).1
  have ha_lb := (abs_sub_le_iff.mp (hAcc.2 k').1).2
  have hb_ub := (abs_sub_le_iff.mp (hAcc.2 k').2).1
  have hb_lb := (abs_sub_le_iff.mp (hAcc.2 k').2).2
  have hnd : (erratumVarNDoublePrime P δ N : ℝ) =
      (erratumVarNPrime P δ N : ℝ) + (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
    rw [erratumVarNDoublePrime, Nat.cast_add]
  rw [hnd, mul_add] at hb_ub hb_lb
  have hle : (erratumVarNRight nodeChoices k' : ℝ) ≤
      (erratumVarERight edgeChoices k' : ℝ) := by linarith
  rw [Nat.cast_sub (Nat.cast_le.mp hle)]; linarith

private lemma erratum_left_gap_le {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (erratumVarNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)}
    (hAcc : ErratumVarIsAccepted P δ N nodeChoices edgeChoices) (k : Fin K) :
    ((erratumVarELeft edgeChoices k - erratumVarNLeft nodeChoices k : ℕ) : ℝ) ≤
      2 * outMarginalP P k.succ * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  have hp : 0 ≤ outMarginalP P k.succ := outMarginalP_nonneg P k.succ
  have hpr : outMarginalP P k.succ * (N : ℝ) ^ δ ≤
      outMarginalP P k.succ * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.le_ceil _) hp
  have ha_ub := (abs_sub_le_iff.mp (hAcc.1 k).1).1
  have ha_lb := (abs_sub_le_iff.mp (hAcc.1 k).1).2
  have hb_ub := (abs_sub_le_iff.mp (hAcc.1 k).2).1
  have hb_lb := (abs_sub_le_iff.mp (hAcc.1 k).2).2
  have hnd : (erratumVarNDoublePrime P δ N : ℝ) =
      (erratumVarNPrime P δ N : ℝ) + (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
    rw [erratumVarNDoublePrime, Nat.cast_add]
  rw [hnd, mul_add] at hb_ub hb_lb
  have hle : (erratumVarNLeft nodeChoices k : ℝ) ≤
      (erratumVarELeft edgeChoices k : ℝ) := by linarith
  rw [Nat.cast_sub (Nat.cast_le.mp hle)]; linarith

/-- **Erratum 3 counterexample (`Final.tex`, Appendix A, line 1936)**:
For $J = 1, K = 1$, $P = \delta_{(1, 1)}$ ($z = 1$), $Q = \delta_{(1, 1)}$ satisfying `(A.1)`,
$\delta = 3/4$, and $N = 10000$, we have $\lceil N^\delta \rceil = 1000$, $N' = 3999$, and
$N'' = 4999$. There exists an accepted Step 1 configuration `(nc, ec)` in $A_N$ with
$n_1^l = 3999$, $e_1^l = 5499$, $n_1^r = 3499$, and $e_1^r = 5499$, so the Step 2–3 added-node
count is $(5499 - 3999) + 2(5499 - 3499) = 5500 > 4001 =
K^2 + 2\lceil N^\delta \rceil + 2 z \lceil N^\delta \rceil$. -/
theorem erratum3_node_budget_counterexample :
    let P : PMF (Fin 2 × Fin 2) := PMF.pure (1, 1)
    let Q : PMF (Fin 1 × Fin 2) := PMF.pure (0, 1)
    SatisfiesAppendixAConsistency P Q ∧
      ErratumVarValidSize P (3 / 4) 10000 ∧
      erratumVarNPrime P (3 / 4) 10000 = 3999 ∧
      ∃ (M : ℕ) (nc : Fin (erratumVarNPrime P (3 / 4) 10000) → Fin 2 × Fin 2)
        (ec : Fin M → Fin 1 × Fin 2),
        ErratumVarIsAccepted P (3 / 4) 10000 nc ec ∧
        erratumVarStep3BufferCount nc ec = 5500 ∧
        ((1 : ℝ) ^ 2 + 2 * (Nat.ceil ((10000 : ℝ) ^ (3 / 4 : ℝ)) : ℝ) +
          2 * meanOutDegree P * (Nat.ceil ((10000 : ℝ) ^ (3 / 4 : ℝ)) : ℝ)) <
          (erratumVarStep3BufferCount nc ec : ℝ) := by
  intro P Q
  have hout1 : outMarginalP P 1 = 1 := by
    rw [outMarginalP_eq_sum]; simp [P, Fin.sum_univ_two]
  have hz : meanOutDegree P = 1 := by
    rw [meanOutDegree_def, Fin.sum_univ_two, hout1]; norm_num
  have hvr0 : erratumVarRightProb P 0 = 0 := by simp [erratumVarRightProb, P]
  have hvr1 : erratumVarRightProb P 1 = 1 := by simp [erratumVarRightProb, P]
  have hCons : SatisfiesAppendixAConsistency P Q := by
    refine ⟨fun k ↦ ?_, fun k' ↦ ?_⟩
    · fin_cases k; dsimp only
      have hk0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
      rw [hk0, Q.map_fst_apply_fintype, Fin.succ_zero_eq_one, hout1, hz]; simp [Q]
    · fin_cases k'
      · dsimp only
        have hk0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        rw [hk0, Q.map_snd_apply_fintype, hvr0, hz]; simp [Q]
      · dsimp only
        have hk1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
        rw [hk1, Q.map_snd_apply_fintype, hvr1, hz]; simp [Q]
  have hrpow : ((10000 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 1000 := by
    rw [show ((10000 : ℕ) : ℝ) = (10 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  have hceil1 : Nat.ceil (((10000 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) = 1000 := by rw [hrpow]; norm_num
  have hvalid : ErratumVarValidSize P (3 / 4) 10000 := by
    rw [erratumVarValidSize_iff, hceil1, hz]; norm_num
  have hN' : erratumVarNPrime P (3 / 4) 10000 = 3999 := by
    rw [erratumVarNPrime, hceil1, hz]; norm_num
  have hN'' : erratumVarNDoublePrime P (3 / 4) 10000 = 4999 := by
    rw [erratumVarNDoublePrime, hN', hceil1]
  let nc : Fin (erratumVarNPrime P (3 / 4) 10000) → Fin 2 × Fin 2 :=
    fun v ↦ if v.val < 3499 then (1, 1) else (0, 1)
  let ec : Fin 5499 → Fin 1 × Fin 2 := fun _ ↦ (0, 1)
  have hNLeft : erratumVarNLeft nc 0 = 3999 := by
    have hall : (Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 10000) ↦
        (nc v).2 = (0 : Fin 1).succ) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      dsimp [nc]; split_ifs <;> simp
    rw [erratumVarNLeft, hall, Finset.card_fin, hN']
  have hNRight0 : erratumVarNRight nc 0 = 0 := by
    have hempty : (Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 10000) ↦
        (nc v).1 = (1 : Fin 2) ∧ (nc v).2 = 0) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; dsimp [nc]; split_ifs <;> simp
    rw [erratumVarNRight, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, one_mul, Fin.succ_zero_eq_one, hempty, Finset.card_empty]
  have hNRight1 : erratumVarNRight nc 1 = 3499 := by
    have hfilt : (Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 10000) ↦
        (nc v).1 = (1 : Fin 2) ∧ (nc v).2 = 1) =
        Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 10000) ↦ v.val < 3499 := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [nc]; split_ifs with hv <;> simp [hv]
    have hcard : (Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 10000) ↦
        v.val < 3499).card = 3499 := by
      refine (Finset.card_bij (s := Finset.univ)
        (fun (i : Fin 3499) _ ↦ (⟨i.val, by omega⟩ : Fin (erratumVarNPrime P (3 / 4) 10000)))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun v hv ↦ ⟨⟨v.val, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _,
          Fin.ext rfl⟩)).symm.trans (Finset.card_fin 3499)
    rw [erratumVarNRight, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, one_mul, Fin.succ_zero_eq_one, hfilt, hcard]
  have hELeft : erratumVarELeft ec 0 = 5499 := by simp [erratumVarELeft, ec]
  have hRem0 : erratumVarRemOut ec 0 = 0 := by simp [erratumVarRemOut, hELeft, ec]
  have hERight0 : erratumVarERight ec 0 = 0 := by simp [erratumVarERight, ec]
  have hERight1 : erratumVarERight ec 1 = 5499 := by simp [erratumVarERight, ec]
  have hAcc : ErratumVarIsAccepted P (3 / 4) 10000 nc ec := by
    refine ⟨fun k ↦ ?_, fun k' ↦ ?_⟩
    · fin_cases k; dsimp only
      have hk0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
      rw [hk0, Fin.succ_zero_eq_one]
      exact ⟨by rw [hNLeft, hout1, hN', hrpow]; norm_num,
        by rw [hELeft, hout1, hN'', hrpow]; norm_num⟩
    · fin_cases k'
      · dsimp only; have hk0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl; rw [hk0]
        exact ⟨by rw [hNRight0, hvr0]; norm_num, by rw [hERight0, hvr0]; norm_num⟩
      · dsimp only; have hk1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl; rw [hk1]
        exact ⟨by rw [hNRight1, hvr1, hN', hrpow]; norm_num,
          by rw [hERight1, hvr1, hN'', hrpow]; norm_num⟩
  have hBuf : erratumVarStep3BufferCount nc ec = 5500 := by
    rw [erratumVarStep3BufferCount, Fin.sum_univ_one, Fin.sum_univ_two,
      hRem0, hELeft, hNLeft, hERight0, hNRight0, hERight1, hNRight1]; norm_num
  have hceil1' : Nat.ceil ((10000 : ℝ) ^ (3 / 4 : ℝ)) = 1000 := by simpa using hceil1
  refine ⟨hCons, hvalid, hN', 5499, nc, ec, hAcc, hBuf, ?_⟩
  rw [hz, hceil1', hBuf]; norm_num

/-- **Erratum 3 sharp repair (`Final.tex`, Appendix A, line 1936)**:
On the acceptance event $A_N$ under `(A.1)` and `ErratumVarValidSize`, the Step 2–3 added-node
count satisfies
$\sum_{k=1}^K (r_k^l + e_k^l - n_k^l) + \sum_{k'=0}^K 2(e_{k'}^r - n_{k'}^r)
\le K^2 + 2\lceil N^\delta \rceil + 4 z \lceil N^\delta \rceil \le N - N'$. -/
theorem erratum3_node_budget_repaired {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
    (hCons : SatisfiesAppendixAConsistency P Q) {δ : ℝ} {N M : ℕ}
    (hN : ErratumVarValidSize P δ N)
    {nodeChoices : Fin (erratumVarNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)}
    (hAcc : ErratumVarIsAccepted P δ N nodeChoices edgeChoices) :
    (erratumVarStep3BufferCount nodeChoices edgeChoices : ℝ) ≤
      (K : ℝ) ^ 2 + 2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) +
        4 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) ∧
    erratumVarStep3BufferCount nodeChoices edgeChoices ≤ N - erratumVarNPrime P δ N := by
  have hrem : ((∑ k : Fin K, erratumVarRemOut edgeChoices k : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
    exact_mod_cast sum_erratumVarRemOut_le edgeChoices
  have hpsum : ∑ k : Fin K, outMarginalP P k.succ ≤ 1 := by
    have := sum_outMarginalP P; rw [Fin.sum_univ_succ] at this
    linarith [outMarginalP_nonneg P 0]
  have hleft : ((∑ k : Fin K,
      (erratumVarELeft edgeChoices k - erratumVarNLeft nodeChoices k) : ℕ) : ℝ) ≤
      2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
    push_cast
    calc ∑ k : Fin K,
          ((erratumVarELeft edgeChoices k - erratumVarNLeft nodeChoices k : ℕ) : ℝ)
        ≤ ∑ k : Fin K, 2 * outMarginalP P k.succ * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ erratum_left_gap_le hAcc k
      _ = 2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) * ∑ k : Fin K, outMarginalP P k.succ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hpsum (by positivity)
      _ = 2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := mul_one _
  have hright : ((∑ k' : Fin (K + 1),
      (erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k') : ℕ) : ℝ) ≤
      2 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
    push_cast
    calc ∑ k' : Fin (K + 1),
          ((erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k' : ℕ) : ℝ)
        ≤ ∑ k' : Fin (K + 1),
          2 * erratumVarRightProb P k' * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) :=
          Finset.sum_le_sum fun k' _ ↦ erratum_right_gap_le hAcc k'
      _ = 2 * (∑ k' : Fin (K + 1), erratumVarRightProb P k') *
            (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
          simp_rw [mul_assoc]; rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
          rw [sum_erratumVarRightProb_eq hCons]
  have hreal : (erratumVarStep3BufferCount nodeChoices edgeChoices : ℝ) ≤
      (K : ℝ) ^ 2 + 2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) +
        4 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
    rw [erratumVarStep3BufferCount]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    push_cast at hrem hleft hright ⊢; linarith
  refine ⟨hreal, ?_⟩
  have hsub : N - erratumVarNPrime P δ N =
      2 * Nat.ceil ((N : ℝ) ^ δ) +
        4 * Nat.ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) + K ^ 2 := by
    rw [erratumVarNPrime]; rw [erratumVarValidSize_iff] at hN; omega
  rw [hsub, ← Nat.cast_le (α := ℝ)]
  have hceil := Nat.le_ceil (meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ))
  push_cast; linarith

/-- **Erratum 4 counterexample (`Final.tex`, Appendix A, line 1947)**:
For $J = 1, K = 1$, $P = \delta_{(1, 1)}$ ($z = 1$), $Q = \delta_{(1, 1)}$ satisfying `(A.1)`,
$\delta = 3/4$, and $N = 10000$ ($N' = 3999$, $N'' = 4999$), there exists an accepted Step 1
configuration `(nc, ec)` in $A_N$ with $e_1^r - n_1^r = 2000$, so the Step 2–3 added-edge count
is $2000 > 1001 = K^2 + z K \lceil N^\delta \rceil$. -/
theorem erratum4_edge_budget_counterexample :
    let P : PMF (Fin 2 × Fin 2) := PMF.pure (1, 1)
    let Q : PMF (Fin 1 × Fin 2) := PMF.pure (0, 1)
    SatisfiesAppendixAConsistency P Q ∧
      ErratumVarValidSize P (3 / 4) 10000 ∧
      erratumVarNPrime P (3 / 4) 10000 = 3999 ∧
      ∃ (M : ℕ) (nc : Fin (erratumVarNPrime P (3 / 4) 10000) → Fin 2 × Fin 2)
        (ec : Fin M → Fin 1 × Fin 2),
        ErratumVarIsAccepted P (3 / 4) 10000 nc ec ∧
        erratumVarERight ec 1 - erratumVarNRight nc 1 = 2000 ∧
        ((1 : ℝ) ^ 2 + meanOutDegree P * (1 : ℝ) *
          (Nat.ceil ((10000 : ℝ) ^ (3 / 4 : ℝ)) : ℝ)) <
          (((∑ k : Fin 1, k.val) +
            (∑ k' : Fin 2,
              k'.val * (erratumVarERight ec k' - erratumVarNRight nc k')) : ℕ) : ℝ) := by
  intro P Q
  have hout1 : outMarginalP P 1 = 1 := by
    rw [outMarginalP_eq_sum]; simp [P, Fin.sum_univ_two]
  have hz : meanOutDegree P = 1 := by
    rw [meanOutDegree_def, Fin.sum_univ_two, hout1]; norm_num
  have hvr0 : erratumVarRightProb P 0 = 0 := by simp [erratumVarRightProb, P]
  have hvr1 : erratumVarRightProb P 1 = 1 := by simp [erratumVarRightProb, P]
  have hCons : SatisfiesAppendixAConsistency P Q := by
    refine ⟨fun k ↦ ?_, fun k' ↦ ?_⟩
    · fin_cases k; dsimp only
      have hk0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
      rw [hk0, Q.map_fst_apply_fintype, Fin.succ_zero_eq_one, hout1, hz]; simp [Q]
    · fin_cases k'
      · dsimp only
        have hk0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        rw [hk0, Q.map_snd_apply_fintype, hvr0, hz]; simp [Q]
      · dsimp only
        have hk1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
        rw [hk1, Q.map_snd_apply_fintype, hvr1, hz]; simp [Q]
  have hrpow : ((10000 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 1000 := by
    rw [show ((10000 : ℕ) : ℝ) = (10 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  have hceil1 : Nat.ceil (((10000 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) = 1000 := by rw [hrpow]; norm_num
  have hvalid : ErratumVarValidSize P (3 / 4) 10000 := by
    rw [erratumVarValidSize_iff, hceil1, hz]; norm_num
  have hN' : erratumVarNPrime P (3 / 4) 10000 = 3999 := by
    rw [erratumVarNPrime, hceil1, hz]; norm_num
  have hN'' : erratumVarNDoublePrime P (3 / 4) 10000 = 4999 := by
    rw [erratumVarNDoublePrime, hN', hceil1]
  let nc : Fin (erratumVarNPrime P (3 / 4) 10000) → Fin 2 × Fin 2 :=
    fun v ↦ if v.val < 3499 then (1, 1) else (0, 1)
  let ec : Fin 5499 → Fin 1 × Fin 2 := fun _ ↦ (0, 1)
  have hNLeft : erratumVarNLeft nc 0 = 3999 := by
    have hall : (Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 10000) ↦
        (nc v).2 = (0 : Fin 1).succ) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      dsimp [nc]; split_ifs <;> simp
    rw [erratumVarNLeft, hall, Finset.card_fin, hN']
  have hNRight0 : erratumVarNRight nc 0 = 0 := by
    have hempty : (Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 10000) ↦
        (nc v).1 = (1 : Fin 2) ∧ (nc v).2 = 0) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; dsimp [nc]; split_ifs <;> simp
    rw [erratumVarNRight, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, one_mul, Fin.succ_zero_eq_one, hempty, Finset.card_empty]
  have hNRight1 : erratumVarNRight nc 1 = 3499 := by
    have hfilt : (Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 10000) ↦
        (nc v).1 = (1 : Fin 2) ∧ (nc v).2 = 1) =
        Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 10000) ↦ v.val < 3499 := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [nc]; split_ifs with hv <;> simp [hv]
    have hcard : (Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 10000) ↦
        v.val < 3499).card = 3499 := by
      refine (Finset.card_bij (s := Finset.univ)
        (fun (i : Fin 3499) _ ↦ (⟨i.val, by omega⟩ : Fin (erratumVarNPrime P (3 / 4) 10000)))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun v hv ↦ ⟨⟨v.val, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _,
          Fin.ext rfl⟩)).symm.trans (Finset.card_fin 3499)
    rw [erratumVarNRight, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, one_mul, Fin.succ_zero_eq_one, hfilt, hcard]
  have hELeft : erratumVarELeft ec 0 = 5499 := by simp [erratumVarELeft, ec]
  have hERight0 : erratumVarERight ec 0 = 0 := by simp [erratumVarERight, ec]
  have hERight1 : erratumVarERight ec 1 = 5499 := by simp [erratumVarERight, ec]
  have hAcc : ErratumVarIsAccepted P (3 / 4) 10000 nc ec := by
    refine ⟨fun k ↦ ?_, fun k' ↦ ?_⟩
    · fin_cases k; dsimp only
      have hk0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
      rw [hk0, Fin.succ_zero_eq_one]
      exact ⟨by rw [hNLeft, hout1, hN', hrpow]; norm_num,
        by rw [hELeft, hout1, hN'', hrpow]; norm_num⟩
    · fin_cases k'
      · dsimp only; have hk0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl; rw [hk0]
        exact ⟨by rw [hNRight0, hvr0]; norm_num, by rw [hERight0, hvr0]; norm_num⟩
      · dsimp only; have hk1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl; rw [hk1]
        exact ⟨by rw [hNRight1, hvr1, hN', hrpow]; norm_num,
          by rw [hERight1, hvr1, hN'', hrpow]; norm_num⟩
  have hceil1' : Nat.ceil ((10000 : ℝ) ^ (3 / 4 : ℝ)) = 1000 := by simpa using hceil1
  refine ⟨hCons, hvalid, hN', 5499, nc, ec, hAcc, ?_, ?_⟩
  · rw [hERight1, hNRight1]
  · rw [hz, hceil1', Fin.sum_univ_one, Fin.sum_univ_two, hNRight0, hNRight1, hERight0, hERight1]
    norm_num

/-- **Simultaneous positive-probability Step 1 counterexample (`Final.tex`, lines 1857, 1936,
1947)**:
For $J = 4, K = 2$, $P(4, 2) = P(0, 2) = 1/2$ ($z = 2$), $Q = \delta_{(2, 2)}$ satisfying `(A.1)`,
$\delta = 3/4 \in (1/2, 1)$, and $N = 160000$ ($N' = 79996$, $N'' = 87996$, exact Step 1 edge
sample count $M = \lceil z N'' \rceil = 175992$), there exists an accepted Step 1 realization
`(nc, ec)` in $A_N$ supported on `(P, Q)` (`P (nc v) ≠ 0`, `Q (ec e) ≠ 0`) for which both the
stated Step 2–3 node bound (`56000 > 48004`) and stated Step 2–3 edge bound (`48001 > 32004`)
fail simultaneously. -/
theorem erratum3_4_exact_step1_sample_counterexample :
    ∃ (P : PMF (Fin 5 × Fin 3)) (Q : PMF (Fin 2 × Fin 3)),
      SatisfiesAppendixAConsistency P Q ∧
      ErratumVarValidSize P (3 / 4) 160000 ∧
      ∃ (nc : Fin (erratumVarNPrime P (3 / 4) 160000) → Fin 5 × Fin 3)
        (ec : Fin (Nat.ceil (meanOutDegree P *
          (erratumVarNDoublePrime P (3 / 4) 160000 : ℝ))) → Fin 2 × Fin 3),
        ErratumVarIsAccepted P (3 / 4) 160000 nc ec ∧
        ((∀ v, P (nc v) ≠ 0) ∧ (∀ e, Q (ec e) ≠ 0)) ∧
        ((2 : ℝ) ^ 2 + 2 * (Nat.ceil ((160000 : ℝ) ^ (3 / 4 : ℝ)) : ℝ) +
          2 * meanOutDegree P * (Nat.ceil ((160000 : ℝ) ^ (3 / 4 : ℝ)) : ℝ)) <
          (erratumVarStep3BufferCount nc ec : ℝ) ∧
        ((2 : ℝ) ^ 2 + meanOutDegree P * (2 : ℝ) *
          (Nat.ceil ((160000 : ℝ) ^ (3 / 4 : ℝ)) : ℝ)) <
          (((∑ k : Fin 2, k.val) +
            (∑ k' : Fin 3,
              k'.val * (erratumVarERight ec k' - erratumVarNRight nc k')) : ℕ) : ℝ) := by
  let p : Fin 5 × Fin 3 → ℝ := fun x ↦ if x = (4, 2) ∨ x = (0, 2) then 1 / 2 else 0
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ by dsimp [p]; split_ifs <;> norm_num, ?_⟩
    simp [p, Fintype.sum_prod_type, Fin.sum_univ_succ]; norm_num
  let P : PMF (Fin 5 × Fin 3) := hp.toPMF
  let Q : PMF (Fin 2 × Fin 3) := PMF.pure (1, 2)
  have hout1 : outMarginalP P 1 = 0 := by
    rw [outMarginalP_eq_sum]
    simp only [hp.toReal_toPMF_apply, P, p, Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num
  have hout2 : outMarginalP P 2 = 1 := by
    rw [outMarginalP_eq_sum]
    simp only [hp.toReal_toPMF_apply, P, p, Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num
  have hz : meanOutDegree P = 2 := by
    rw [meanOutDegree_def, Fin.sum_univ_three, hout1, hout2]; norm_num
  have hvr0 : erratumVarRightProb P 0 = 0 := by
    rw [erratumVarRightProb]
    simp only [hp.toReal_toPMF_apply, P, p, Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num
  have hvr1 : erratumVarRightProb P 1 = 0 := by
    rw [erratumVarRightProb]
    simp only [hp.toReal_toPMF_apply, P, p, Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num
  have hvr2 : erratumVarRightProb P 2 = 2 := by
    rw [erratumVarRightProb]
    simp only [hp.toReal_toPMF_apply, P, p, Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num
  have hCons : SatisfiesAppendixAConsistency P Q := by
    refine ⟨fun k ↦ ?_, fun k' ↦ ?_⟩
    · fin_cases k
      · dsimp only; have hk : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        rw [hk, Q.map_fst_apply_fintype, Fin.succ_zero_eq_one, hout1, hz]; simp [Q]
      · dsimp only; have hk : (⟨1, by omega⟩ : Fin 2).succ = 2 := rfl
        rw [Q.map_fst_apply_fintype, hk, hout2, hz]
        have hk1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl; rw [hk1]; norm_num [Q, Fin.sum_univ_three]
    · fin_cases k'
      · dsimp only; have hk : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
        rw [hk, Q.map_snd_apply_fintype, hvr0, hz]; simp [Q]
      · dsimp only; have hk : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
        rw [hk, Q.map_snd_apply_fintype, hvr1, hz]; simp [Q]
      · dsimp only; have hk : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
        rw [hk, Q.map_snd_apply_fintype, hvr2, hz]; norm_num [Q, Fin.sum_univ_two]
  have hrpow : ((160000 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 8000 := by
    rw [show ((160000 : ℕ) : ℝ) = (20 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20)]; norm_num
  have hceil1 : Nat.ceil (((160000 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) = 8000 := by rw [hrpow]; norm_num
  have hvalid : ErratumVarValidSize P (3 / 4) 160000 := by
    rw [erratumVarValidSize_iff, hceil1, hz]; norm_num
  have hN' : erratumVarNPrime P (3 / 4) 160000 = 79996 := by
    rw [erratumVarNPrime, hceil1, hz]; norm_num
  have hN'' : erratumVarNDoublePrime P (3 / 4) 160000 = 87996 := by
    rw [erratumVarNDoublePrime, hN', hceil1]
  have hM : Nat.ceil (meanOutDegree P *
      (erratumVarNDoublePrime P (3 / 4) 160000 : ℝ)) = 175992 := by
    rw [hz, hN'']; norm_num
  let nc : Fin (erratumVarNPrime P (3 / 4) 160000) → Fin 5 × Fin 3 :=
    fun v ↦ if v.val < 37998 then (4, 2) else (0, 2)
  let ec : Fin (Nat.ceil (meanOutDegree P *
      (erratumVarNDoublePrime P (3 / 4) 160000 : ℝ))) → Fin 2 × Fin 3 := fun _ ↦ (1, 2)
  have hNL0 : erratumVarNLeft nc 0 = 0 := by
    rw [erratumVarNLeft, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _; dsimp [nc]; split_ifs <;> decide
  have hNL1 : erratumVarNLeft nc 1 = 79996 := by
    have hall : (Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 160000) ↦
        (nc v).2 = (1 : Fin 2).succ) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      dsimp [nc]; split_ifs <;> decide
    rw [erratumVarNLeft, hall, Finset.card_fin, hN']
  have hNR0 : erratumVarNRight nc 0 = 0 := by
    rw [erratumVarNRight]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    suffices (Finset.univ.filter fun v ↦ (nc v).1 = j.succ ∧ (nc v).2 = 0).card = 0 by simp [this]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _; dsimp [nc]; split_ifs <;> simp
  have hNR1 : erratumVarNRight nc 1 = 0 := by
    rw [erratumVarNRight]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    suffices (Finset.univ.filter fun v ↦ (nc v).1 = j.succ ∧ (nc v).2 = 1).card = 0 by simp [this]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _; dsimp [nc]; split_ifs <;> simp
  have hNR2 : erratumVarNRight nc 2 = 151992 := by
    have hcard : (Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 160000) ↦
        v.val < 37998).card = 37998 := by
      refine (Finset.card_bij (s := Finset.univ)
        (fun (i : Fin 37998) _ ↦ (⟨i.val, by omega⟩ : Fin (erratumVarNPrime P (3 / 4) 160000)))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun v hv ↦ ⟨⟨v.val, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _,
          Fin.ext rfl⟩)).symm.trans (Finset.card_fin 37998)
    have hj_ne : ∀ j : Fin 4, j ≠ 3 →
        (Finset.univ.filter fun v ↦ (nc v).1 = j.succ ∧ (nc v).2 = 2).card = 0 := fun j hj ↦ by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; dsimp [nc]; split_ifs <;> fin_cases j <;> simp_all
    have hj3 : (Finset.univ.filter fun v ↦
        (nc v).1 = (3 : Fin 4).succ ∧ (nc v).2 = 2) =
        Finset.univ.filter fun v : Fin (erratumVarNPrime P (3 / 4) 160000) ↦ v.val < 37998 := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [nc]; split_ifs with hv <;> simp [hv]
    rw [erratumVarNRight, Finset.sum_eq_single (3 : Fin 4)]
    · rw [hj3, hcard]; norm_num
    · intro j _ hj; rw [hj_ne j hj, mul_zero]
    · simp
  have hEL0 : erratumVarELeft ec 0 = 0 := by simp [erratumVarELeft, ec]
  have hEL1 : erratumVarELeft ec 1 = 87996 := by
    simp [erratumVarELeft, ec, hM]
  have hRem0 : erratumVarRemOut ec 0 = 0 := by simp [erratumVarRemOut, hEL0, ec]
  have hRem1 : erratumVarRemOut ec 1 = 0 := by simp [erratumVarRemOut, hEL1, ec, hM]
  have hER0 : erratumVarERight ec 0 = 0 := by simp [erratumVarERight, ec]
  have hER1 : erratumVarERight ec 1 = 0 := by simp [erratumVarERight, ec]
  have hER2 : erratumVarERight ec 2 = 175992 := by simp [erratumVarERight, ec, hM]
  have hAcc : ErratumVarIsAccepted P (3 / 4) 160000 nc ec := by
    refine ⟨fun k ↦ ?_, fun k' ↦ ?_⟩
    · fin_cases k
      · dsimp only; have hk : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        rw [hk, Fin.succ_zero_eq_one, hNL0, hEL0, hout1]; norm_num
      · dsimp only; have hk1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
        have hk2 : (⟨1, by omega⟩ : Fin 2).succ = 2 := rfl
        rw [hk2, hk1, hNL1, hEL1, hout2, hN', hN'', hrpow]; norm_num
    · fin_cases k'
      · dsimp only; have hk : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
        rw [hk, hNR0, hER0, hvr0]; norm_num
      · dsimp only; have hk : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
        rw [hk, hNR1, hER1, hvr1]; norm_num
      · dsimp only; have hk : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
        rw [hk, hNR2, hER2, hvr2, hN', hN'', hrpow]; norm_num
  have hsuppP : ∀ v, P (nc v) ≠ 0 := fun v h0 ↦ by
    have htr : (P (nc v)).toReal = 0 := by rw [h0]; rfl
    rw [hp.toReal_toPMF_apply] at htr
    by_cases hv : v.val < 37998 <;> simp only [nc, p, hv, ↓reduceIte, true_or, or_true] at htr <;>
      norm_num at htr
  have hsuppQ : ∀ e, Q (ec e) ≠ 0 := fun _ ↦ by simp [Q, ec]
  have hBuf : erratumVarStep3BufferCount nc ec = 56000 := by
    rw [erratumVarStep3BufferCount, Fin.sum_univ_two, Fin.sum_univ_three,
      hRem0, hRem1, hEL0, hNL0, hEL1, hNL1, hER0, hNR0, hER1, hNR1, hER2, hNR2]; norm_num
  have hceil1' : Nat.ceil ((160000 : ℝ) ^ (3 / 4 : ℝ)) = 8000 := by simpa using hceil1
  refine ⟨P, Q, hCons, hvalid, nc, ec, hAcc, ⟨hsuppP, hsuppQ⟩, ?_, ?_⟩
  · rw [hBuf, hz, hceil1']; norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_three, hER0, hNR0, hER1, hNR1, hER2, hNR2,
      hz, hceil1']; norm_num

/-- **Erratum 4 sharp repair (`Final.tex`, Appendix A, line 1947)**:
On the acceptance event $A_N$ under `(A.1)`, the total Step 2–3 added edges satisfy
$\sum_{k=1}^K (k - 1) + \sum_{k'=0}^K k'(e_{k'}^r - n_{k'}^r)
\le K^2 + 2 z K \lceil N^\delta \rceil$. -/
theorem erratum4_edge_budget_repaired {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin (K + 1))}
    (hCons : SatisfiesAppendixAConsistency P Q) {δ : ℝ} {N M : ℕ}
    {nodeChoices : Fin (erratumVarNPrime P δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin (K + 1)}
    (hAcc : ErratumVarIsAccepted P δ N nodeChoices edgeChoices) :
    (((∑ k : Fin K, k.val) +
      (∑ k' : Fin (K + 1), k'.val *
        (erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k')) : ℕ) : ℝ) ≤
      (K : ℝ) ^ 2 + 2 * meanOutDegree P * (K : ℝ) * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
  have hk_sum : ∑ k : Fin K, k.val ≤ K ^ 2 := by
    calc ∑ k : Fin K, k.val ≤ ∑ _k : Fin K, K := Finset.sum_le_sum fun k _ ↦ k.isLt.le
      _ = K ^ 2 := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, sq]
  have hk_real : ((∑ k : Fin K, k.val : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hk_sum
  have hsum_nat :
      ∑ k' : Fin (K + 1),
        k'.val * (erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k') ≤
      K * ∑ k' : Fin (K + 1),
        (erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k') := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k' _ ↦ Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp k'.isLt)
  have hsum_real :
      ((∑ k' : Fin (K + 1), k'.val *
        (erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k') : ℕ) : ℝ) ≤
        (K : ℝ) * (2 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ)) := by
    have h1 : ((∑ k' : Fin (K + 1), k'.val *
        (erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k') : ℕ) : ℝ) ≤
        (K : ℝ) * ((∑ k' : Fin (K + 1),
          (erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k') : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have h2 : ((∑ k' : Fin (K + 1),
        (erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k') : ℕ) : ℝ) ≤
        2 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
      push_cast
      calc ∑ k' : Fin (K + 1),
            ((erratumVarERight edgeChoices k' - erratumVarNRight nodeChoices k' : ℕ) : ℝ)
          ≤ ∑ k' : Fin (K + 1),
            2 * erratumVarRightProb P k' * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) :=
            Finset.sum_le_sum fun k' _ ↦ erratum_right_gap_le hAcc k'
        _ = 2 * (∑ k' : Fin (K + 1), erratumVarRightProb P k') *
              (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
            simp_rw [mul_assoc]; rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = 2 * meanOutDegree P * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) := by
            rw [sum_erratumVarRightProb_eq hCons]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K))
  push_cast at hk_real hsum_real ⊢; linarith

end Errata3And4AppendixABudgets

end Papers.arxiv_1510_00575
