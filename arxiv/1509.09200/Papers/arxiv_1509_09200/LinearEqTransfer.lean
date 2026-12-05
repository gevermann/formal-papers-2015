module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Prendiville,
"Four variants of the Fourier-analytic transference principle",
arXiv:1509.09200 (v1), https://arxiv.org/abs/1509.09200.
Original paper copyright (c) 2015 Sean Prendiville, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_1509_09200.Fourier
public import PaperLib.Combinatorics.Additive.BloomTranslation

import PaperLib.Combinatorics.HypergraphRegularity.LinearRemoval
import Mathlib.Analysis.MeanInequalities

/-!
# Weighted-to-Indicator Linear Equation Transfers

Formalizes Section 1 (`\label{L2 suffices}`, Lemma 1.2) and Section 4 (`\label{Lp suffices}`,
Lemma 4.1) of Sean Prendiville's *Four variants of the Fourier-analytic transference principle*
(`arXiv:1509.09200v1`), strictly inside `namespace Papers.arxiv_1509_09200`:

1. **Deterministic level-set and weighted-to-indicator transfers (standard Lean axioms)**:
   `l2_heavy_subset_extraction`, `lk_heavy_subset_extraction`,
   `lk_heavy_subset_extraction_of_one_le`, and the erratum counterexample
   `not_lk_heavy_subset_literal_formula`.
2. **Unconditional Bloom-based transfer theorems**:
   `l2_suffices_bloom_formula`, `l2_suffices_bloom`, `lk_suffices_bloom_formula`,
   `lk_suffices_bloom_of_one_le`, and `lk_suffices_bloom`, derived directly from
   `Finset.bloom_translation_invariant_equation` (`5 ≤ s`, nonzero coefficients).
3. **Small-variable unconditional cases (standard Lean axioms)**:
   `l2_suffices_one`, `lk_suffices_one`, `l2_suffices_two`, and `lk_suffices_two`, proved via
   diagonal lower bounds (`Finset.card_le_linEqSolCount_of_sum_eq_zero`).
4. **Full-generality unconditional transfers for all `s` and `c` (standard Lean axioms)**:
   `varnavides_linEq_intervalIcc`, `lk_suffices_of_pos`, `lk_suffices`, `l2_suffices_of_pos`,
   and `l2_suffices`, covering every zero-sum equation `∑ i, c i = 0` (including `s = 3, 4` and
   zero entries `c i = 0`) and arbitrary `C : ℝ` via `Matrix.abelian_linear_removal_diag`.

## Main declarations

- `Papers.arxiv_1509_09200.l2_heavy_subset_extraction`,
  `Papers.arxiv_1509_09200.lk_heavy_subset_extraction`,
  `Papers.arxiv_1509_09200.lk_heavy_subset_extraction_of_one_le`,
  `Papers.arxiv_1509_09200.not_lk_heavy_subset_literal_formula`
- `Papers.arxiv_1509_09200.l2_suffices_bloom_formula`,
  `Papers.arxiv_1509_09200.l2_suffices_bloom`,
  `Papers.arxiv_1509_09200.lk_suffices_bloom_formula`,
  `Papers.arxiv_1509_09200.lk_suffices_bloom_of_one_le`,
  `Papers.arxiv_1509_09200.lk_suffices_bloom`
- `Papers.arxiv_1509_09200.l2_suffices_one`,
  `Papers.arxiv_1509_09200.lk_suffices_one`,
  `Papers.arxiv_1509_09200.l2_suffices_two`,
  `Papers.arxiv_1509_09200.lk_suffices_two`
- `Papers.arxiv_1509_09200.varnavides_linEq_intervalIcc`,
  `Papers.arxiv_1509_09200.lk_suffices_of_pos`,
  `Papers.arxiv_1509_09200.lk_suffices`,
  `Papers.arxiv_1509_09200.l2_suffices_of_pos`,
  `Papers.arxiv_1509_09200.l2_suffices`

## Source correspondence

`BoundedApproximation.tex` (`arXiv:1509.09200v1`):
- Section 1.2 (`\label{bloom dependence}`, eq. (1.3), lines 87–90) and Lemma 1.2
  (`\label{L2 suffices}`, eqs. (1.10)–(1.13), lines 147–193):
  `l2_heavy_subset_extraction`, `l2_suffices_bloom_formula`, `l2_suffices_bloom`,
  `l2_suffices_one`, `l2_suffices_two`, `l2_suffices_of_pos`, `l2_suffices`
- Section 4, Lemma 4.1 (`\label{Lp suffices}`, eq. (4.2) `\label{cp dependence}`, lines
  478–508): `lk_heavy_subset_extraction`, `lk_heavy_subset_extraction_of_one_le`,
  `not_lk_heavy_subset_literal_formula`, `lk_suffices_bloom_formula`,
  `lk_suffices_bloom_of_one_le`, `lk_suffices_bloom`, `lk_suffices_one`, `lk_suffices_two`,
  `lk_suffices_of_pos`, `lk_suffices`
-/

public section

namespace Papers.arxiv_1509_09200

open Finset
open scoped BigOperators

/-! ### Deterministic Level-Set and Weighted-to-Indicator Transfers -/

/-- Level-set $L^k$-to-indicator extraction on `[N]` (sharp exponent on `C`): if `0 ≤ g` is
supported on `Int.intervalIcc N` with `∑' n, g n ^ k ≤ C * N` (`2 ≤ k`) and `δ * N ≤ ∑' n, g n`,
then `B = {n ∈ [N] | δ / 2 ≤ g n}` satisfies
`(δ / 2) ^ (1 + 1 / (k - 1)) * C ^ (-(1 / (k - 1))) * N ≤ #B` and
`(δ / 2) ^ s * linEqSolCount c B ≤ linEqWeightedSum c [N] g`. -/
theorem lk_heavy_subset_extraction {N k s : ℕ} (hk : 2 ≤ k) (c : Fin s → ℤ)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) {g : ℤ → ℝ}
    (hg_nn : ∀ n, 0 ≤ g n) (hg_supp : ∀ n, n ∉ Int.intervalIcc N → g n = 0)
    (hg_lk : ∑' n : ℤ, g n ^ k ≤ C * (N : ℝ))
    (hg_l1 : δ * (N : ℝ) ≤ ∑' n : ℤ, g n) :
    let B := (Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n
    (δ / 2) ^ (1 + 1 / ((k : ℝ) - 1)) * C ^ (-(1 / ((k : ℝ) - 1))) * (N : ℝ) ≤ (#B : ℝ) ∧
      (δ / 2) ^ s * (Finset.linEqSolCount c B : ℝ) ≤
        Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  intro B
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simp only [Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hk_pos : 0 < k := by omega
      have h_l1_eq : ∑' n : ℤ, g n = ∑ n ∈ Int.intervalIcc N, g n :=
        tsum_eq_sum fun n hn ↦ hg_supp n hn
      have h_lk_eq : ∑' n : ℤ, g n ^ k = ∑ n ∈ Int.intervalIcc N, g n ^ k :=
        tsum_eq_sum fun n hn ↦ by rw [hg_supp n hn, zero_pow hk_pos.ne']
      have hB_sub : B ⊆ Int.intervalIcc N := Finset.filter_subset _ _
      have hsplit : ∑ n ∈ Int.intervalIcc N, g n =
          ∑ n ∈ B, g n + ∑ n ∈ Int.intervalIcc N \ B, g n := by
        rw [← Finset.sum_sdiff hB_sub, add_comm]
      have hlow : ∑ n ∈ Int.intervalIcc N \ B, g n ≤ (δ / 2) * (N : ℝ) := by
        calc ∑ n ∈ Int.intervalIcc N \ B, g n
            ≤ ∑ _n ∈ Int.intervalIcc N \ B, (δ / 2) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              obtain ⟨hnI, hnB⟩ := Finset.mem_sdiff.mp hn
              simp only [B, Finset.mem_filter, hnI, true_and, not_le] at hnB
              exact hnB.le
          _ = (δ / 2) * (#(Int.intervalIcc N \ B) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ (δ / 2) * (#(Int.intervalIcc N) : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (by positivity)
          _ = (δ / 2) * (N : ℝ) := by rw [Int.card_intervalIcc]
      have hB_sum : (δ / 2) * (N : ℝ) ≤ ∑ n ∈ B, g n := by linarith
      let p : ℝ := (k : ℝ)
      let q : ℝ := p / (p - 1)
      have hk1 : (1 : ℝ) < p := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        dsimp [p]
        linarith
      have hp1 : 1 < p := hk1
      have hp_pos : 0 < p := zero_lt_one.trans hp1
      have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp1
      have hq_pos : 0 < q := div_pos hp_pos hp_sub_pos
      have hpq : Real.HolderConjugate p q :=
        (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
      have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := B) (f := g)
        (g := fun _ ↦ (1 : ℝ)) hpq (fun n _ ↦ hg_nn n) (fun _ _ ↦ zero_le_one)
      have hsum_lk_B : ∑ n ∈ B, g n ^ p ≤ C * (N : ℝ) := by
        have hp_nat : ∑ n ∈ B, g n ^ p = ∑ n ∈ B, g n ^ k := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simpa only [p] using Real.rpow_natCast (g n) k
        rw [hp_nat]
        calc ∑ n ∈ B, g n ^ k
            ≤ ∑ n ∈ Int.intervalIcc N, g n ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun n _ _ ↦ pow_nonneg (hg_nn n) k
          _ ≤ C * (N : ℝ) := by rwa [← h_lk_eq]
      have hholder' : (δ / 2) * (N : ℝ) ≤ (C * (N : ℝ)) ^ (1 / p) * (#B : ℝ) ^ (1 / q) := by
        have h1 : ∑ n ∈ B, g n * 1 = ∑ n ∈ B, g n := by simp
        have h2 : ∑ _n ∈ B, (1 : ℝ) ^ q = (#B : ℝ) := by
          simp [Real.one_rpow]
        have h3 : (∑ n ∈ B, g n ^ p) ^ (1 / p) ≤ (C * (N : ℝ)) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hg_nn n) p)
            hsum_lk_B (by positivity)
        rw [h1, h2] at hholder
        calc (δ / 2) * (N : ℝ) ≤ ∑ n ∈ B, g n := hB_sum
          _ ≤ (∑ n ∈ B, g n ^ p) ^ (1 / p) * (#B : ℝ) ^ (1 / q) := hholder
          _ ≤ (C * (N : ℝ)) ^ (1 / p) * (#B : ℝ) ^ (1 / q) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hCN_nn : 0 ≤ C * (N : ℝ) := mul_nonneg hC.le hNposR.le
      have hpow_q : ((δ / 2) * (N : ℝ)) ^ q ≤
          ((C * (N : ℝ)) ^ (1 / p) * (#B : ℝ) ^ (1 / q)) ^ q :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) hNposR.le) hholder' hq_pos.le
      let e : ℝ := 1 / (p - 1)
      have hq_eq : q = 1 + e := by
        dsimp [q, e]
        field_simp [hp_sub_pos.ne']
        ring
      have hpq_eq : (1 / p) * q = e := by
        dsimp [q, e]
        field_simp [hp_pos.ne', hp_sub_pos.ne']
      have hrhs : ((C * (N : ℝ)) ^ (1 / p) * (#B : ℝ) ^ (1 / q)) ^ q =
          (C ^ e * (#B : ℝ)) * (N : ℝ) ^ e := by
        rw [Real.mul_rpow (Real.rpow_nonneg hCN_nn _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          ← Real.rpow_mul hCN_nn, ← Real.rpow_mul (Nat.cast_nonneg _), hpq_eq,
          one_div_mul_cancel hq_pos.ne', Real.rpow_one, Real.mul_rpow hC.le hNposR.le]
        ring
      have hlhs : ((δ / 2) * (N : ℝ)) ^ q =
          ((δ / 2) ^ (1 + e) * (N : ℝ)) * (N : ℝ) ^ e := by
        rw [hq_eq, Real.mul_rpow (by positivity) hNposR.le, Real.rpow_add hNposR, Real.rpow_one]
        ring
      rw [hlhs, hrhs] at hpow_q
      have hcancel : (δ / 2) ^ (1 + e) * (N : ℝ) ≤ C ^ e * (#B : ℝ) :=
        le_of_mul_le_mul_right hpow_q (Real.rpow_pos_of_pos hNposR e)
      have hmul_C : C ^ (-e) * ((δ / 2) ^ (1 + e) * (N : ℝ)) ≤ C ^ (-e) * (C ^ e * (#B : ℝ)) :=
        mul_le_mul_of_nonneg_left hcancel (Real.rpow_nonneg hC.le _)
      have hC_inv : C ^ (-e) * C ^ e = 1 := by
        rw [← Real.rpow_add hC, neg_add_cancel, Real.rpow_zero]
      have hC_eq : C ^ (-e) * (C ^ e * (#B : ℝ)) = (#B : ℝ) := by
        rw [← mul_assoc, hC_inv, one_mul]
      rw [hC_eq] at hmul_C
      simpa only [e, p, mul_assoc, mul_left_comm] using hmul_C
  · exact Finset.mul_pow_linEqSolCount_le_linEqWeightedSum (by positivity)
      (Finset.filter_subset _ _) (fun n _ ↦ hg_nn n)
      (fun n hn ↦ (Finset.mem_filter.mp hn).2)

/-- Level-set $L^2$-to-indicator extraction on `[N]`: if `0 ≤ g` is supported on
`Int.intervalIcc N` with `∑' n, g n ^ 2 ≤ C * N` and `δ * N ≤ ∑' n, g n`, then
`B = {n ∈ [N] | δ / 2 ≤ g n}` satisfies `(δ ^ 2 / (4 * C)) * N ≤ #B` and
`(δ / 2) ^ s * linEqSolCount c B ≤ linEqWeightedSum c [N] g`. -/
theorem l2_heavy_subset_extraction {N s : ℕ} (c : Fin s → ℤ) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) {g : ℤ → ℝ}
    (hg_nn : ∀ n, 0 ≤ g n) (hg_supp : ∀ n, n ∉ Int.intervalIcc N → g n = 0)
    (hg_l2 : ∑' n : ℤ, g n ^ 2 ≤ C * (N : ℝ))
    (hg_l1 : δ * (N : ℝ) ≤ ∑' n : ℤ, g n) :
    let B := (Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n
    (δ ^ 2 / (4 * C)) * (N : ℝ) ≤ (#B : ℝ) ∧
      (δ / 2) ^ s * (Finset.linEqSolCount c B : ℝ) ≤
        Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  have h := lk_heavy_subset_extraction (k := 2) le_rfl c hδ hC hg_nn hg_supp hg_l2 hg_l1
  simp only [Nat.cast_ofNat] at h
  have hcoef : (δ / 2) ^ (1 + 1 / ((2 : ℝ) - 1)) * C ^ (-(1 / ((2 : ℝ) - 1))) =
      δ ^ 2 / (4 * C) := by
    have h1 : (1 + 1 / ((2 : ℝ) - 1)) = 2 := by norm_num
    have h2 : -(1 / ((2 : ℝ) - 1)) = -1 := by norm_num
    rw [h1, h2, Real.rpow_two, Real.rpow_neg_one]
    ring
  rwa [hcoef] at h

/-- When `1 ≤ C`, the literal power-`1 + 1/(k - 1)` density bound follows from the sharp bound
in `lk_heavy_subset_extraction` since `C ^ (-(1 + 1 / (k - 1))) ≤ C ^ (-(1 / (k - 1)))`. -/
theorem lk_heavy_subset_extraction_of_one_le {N k s : ℕ} (hk : 2 ≤ k)
    (c : Fin s → ℤ) {δ C : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) {g : ℤ → ℝ}
    (hg_nn : ∀ n, 0 ≤ g n) (hg_supp : ∀ n, n ∉ Int.intervalIcc N → g n = 0)
    (hg_lk : ∑' n : ℤ, g n ^ k ≤ C * (N : ℝ))
    (hg_l1 : δ * (N : ℝ) ≤ ∑' n : ℤ, g n) :
    let B := (Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n
    ((δ / (2 * C)) ^ (1 + 1 / ((k : ℝ) - 1))) * (N : ℝ) ≤ (#B : ℝ) ∧
      (δ / 2) ^ s * (Finset.linEqSolCount c B : ℝ) ≤
        Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨hcard, hsol⟩ := lk_heavy_subset_extraction hk c hδ hC_pos hg_nn hg_supp hg_lk hg_l1
  refine ⟨?_, hsol⟩
  have hpow_le : (δ / (2 * C)) ^ (1 + 1 / ((k : ℝ) - 1)) ≤
      (δ / 2) ^ (1 + 1 / ((k : ℝ) - 1)) * C ^ (-(1 / ((k : ℝ) - 1))) := by
    rw [show δ / (2 * C) = (δ / 2) * C⁻¹ by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one C,
      ← Real.rpow_mul hC_pos.le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hC ?_) (by positivity)
    linarith
  exact (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans hcard

/-- Counterexample refuting the literal lower bound `|B| ≥ (δ / (2C))^(1 + 1/(k-1)) N` when
`0 < C < δ / 2`: for `N = 1`, `k = 2`, `δ = 1 / 4`, `C = 1 / 16`, and `g = (1 / 4) • 1_{[1]}`,
all hypotheses hold while `#B = 1 < 4 = ((δ / (2C)) ^ (1 + 1/(2 - 1))) * 1`. -/
theorem not_lk_heavy_subset_literal_formula :
    let g : ℤ → ℝ := (1 / 4 : ℝ) • Int.intervalIndicator 1
    (∀ n, 0 ≤ g n) ∧
      (∀ n, n ∉ Int.intervalIcc 1 → g n = 0) ∧
      (∑' n : ℤ, g n ^ 2 ≤ (1 / 16 : ℝ) * (1 : ℕ)) ∧
      ((1 / 4 : ℝ) * (1 : ℕ) ≤ ∑' n : ℤ, g n) ∧
      #((Int.intervalIcc 1).filter fun n ↦ (1 / 4 : ℝ) / 2 ≤ g n) = 1 ∧
      (((1 / 4 : ℝ) / (2 * (1 / 16))) ^ (1 + 1 / ((2 : ℝ) - 1))) * (1 : ℕ) = 4 ∧
      (#((Int.intervalIcc 1).filter fun n ↦ (1 / 4 : ℝ) / 2 ≤ g n) : ℝ) <
        (((1 / 4 : ℝ) / (2 * (1 / 16))) ^ (1 + 1 / ((2 : ℝ) - 1))) * (1 : ℕ) := by
  intro g
  have hnn : ∀ n, 0 ≤ g n := fun n ↦
    mul_nonneg (by norm_num) (Int.intervalIndicator_nonneg 1 n)
  have hsupp : ∀ n, n ∉ Int.intervalIcc 1 → g n = 0 := fun n hn ↦ by
    simp [g, Int.intervalIndicator_of_notMem hn]
  have hI1 : Int.intervalIcc 1 = {1} := by
    rw [Int.intervalIcc_def]
    decide
  have hg1 : g 1 = 1 / 4 := by
    have hmem : (1 : ℤ) ∈ Int.intervalIcc 1 := by simp [hI1]
    dsimp [g]
    rw [Int.intervalIndicator_of_mem hmem, mul_one]
  have hl2 : ∑' n : ℤ, g n ^ 2 ≤ (1 / 16 : ℝ) * (1 : ℕ) := by
    rw [tsum_eq_sum (s := Int.intervalIcc 1) fun n hn ↦ by rw [hsupp n hn]; norm_num,
      hI1, Finset.sum_singleton, hg1]
    norm_num
  have hl1 : (1 / 4 : ℝ) * (1 : ℕ) ≤ ∑' n : ℤ, g n := by
    rw [tsum_eq_sum (s := Int.intervalIcc 1) fun n hn ↦ hsupp n hn,
      hI1, Finset.sum_singleton, hg1]
    norm_num
  have hB : #((Int.intervalIcc 1).filter fun n ↦ (1 / 4 : ℝ) / 2 ≤ g n) = 1 := by
    rw [hI1, Finset.filter_singleton]
    split_ifs with hlt
    · exact Finset.card_singleton 1
    · exfalso; apply hlt; rw [hg1]; norm_num
  have hrhs : (((1 / 4 : ℝ) / (2 * (1 / 16))) ^ (1 + 1 / ((2 : ℝ) - 1))) * (1 : ℕ) = 4 := by
    have hbase : (1 / 4 : ℝ) / (2 * (1 / 16)) = 2 := by norm_num
    have hexp : 1 + 1 / ((2 : ℝ) - 1) = 2 := by norm_num
    rw [hbase, hexp, Real.rpow_two]
    norm_num
  refine ⟨hnn, hsupp, hl2, hl1, hB, hrhs, ?_⟩
  rw [hB, hrhs]
  norm_num

/-! ### Unconditional Bloom-Based Transfer Theorems (`5 ≤ s`) -/

private lemma bloom_shifted {s : ℕ} (hs : 5 ≤ s) (c : Fin s → ℤ)
    (hc_ne : ∀ i, c i ≠ 0) (hc_sum : ∑ i, c i = 0) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < (s : ℝ) - 2) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (N : ℕ) (δ : ℝ), 0 < δ → ∀ A ⊆ Int.intervalIcc N,
        δ * (N : ℝ) ≤ (#A : ℝ) →
          Real.exp (-C_B * δ ^ (-(1 / ((s : ℝ) - 2 - ε)))) * (N : ℝ) ^ (s - 1) ≤
            (Finset.linEqSolCount c A : ℝ) := by
  have hs2_eps_pos : (0 : ℝ) < (s : ℝ) - 2 - ε := sub_pos.mpr hε_lt
  let ε' : ℝ := 1 / ((s : ℝ) - 2 - ε) - 1 / ((s : ℝ) - 2)
  have hε'_pos : 0 < ε' := sub_pos.mpr (one_div_lt_one_div_of_lt hs2_eps_pos (by linarith))
  have hexp_eq : 1 / ((s : ℝ) - 2) + ε' = 1 / ((s : ℝ) - 2 - ε) := by
    dsimp [ε']
    ring
  obtain ⟨C_B, hC_B, hbloom⟩ :=
    Finset.bloom_translation_invariant_equation hs c hc_ne hc_sum hε'_pos
  refine ⟨C_B, hC_B, fun N δ hδ A hA hcard ↦ ?_⟩
  have hres := hbloom N δ hδ A (hA.trans_eq (Int.intervalIcc_def N)) hcard
  rwa [hexp_eq] at hres

private lemma mul_linEqSolCount_combine {s : ℕ} {c : Fin s → ℤ} {B S : Finset ℤ} {g : ℤ → ℝ}
    {α β : ℝ} (hα : 0 ≤ α) (h1 : β ≤ (Finset.linEqSolCount c B : ℝ))
    (h2 : α * (Finset.linEqSolCount c B : ℝ) ≤ Finset.linEqWeightedSum c S g) :
    α * β ≤ Finset.linEqWeightedSum c S g :=
  (mul_le_mul_of_nonneg_left h1 hα).trans h2

/-- Explicit Bloom-constant $L^2$ transfer theorem (`5 ≤ s`): combines
`l2_heavy_subset_extraction` with `Finset.bloom_translation_invariant_equation` using the
shifted parameter `ε' = 1 / (s - 2 - ε) - 1 / (s - 2) > 0` for `0 < ε < s - 2`. Works for
all `N : ℕ` (including `N = 0`, where `0 ^ (s - 1) = 0`), while `1 ≤ N` with `#B ≤ N` forces
`δ ^ 2 / (4 * C) ≤ 1`. -/
theorem l2_suffices_bloom_formula {s : ℕ} (hs : 5 ≤ s) (c : Fin s → ℤ)
    (hc_ne : ∀ i, c i ≠ 0) (hc_sum : ∑ i, c i = 0) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < (s : ℝ) - 2) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (N : ℕ) (δ C : ℝ), 0 < δ → 0 < C →
        ∀ g : ℤ → ℝ, (∀ n, 0 ≤ g n) →
          (∀ n, n ∉ Int.intervalIcc N → g n = 0) →
          (∑' n : ℤ, g n ^ 2 ≤ C * (N : ℝ)) →
          (δ * (N : ℝ) ≤ ∑' n : ℤ, g n) →
            (δ / 2) ^ s *
                Real.exp (-C_B * (δ ^ 2 / (4 * C)) ^ (-(1 / ((s : ℝ) - 2 - ε)))) *
                (N : ℝ) ^ (s - 1) ≤
              Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  obtain ⟨C_B, hC_B, hbloom⟩ := bloom_shifted hs c hc_ne hc_sum hε hε_lt
  refine ⟨C_B, hC_B, fun N δ C hδ hC g hg_nn hg_supp hg_l2 hg_l1 ↦ ?_⟩
  obtain ⟨hcard, hsol⟩ := l2_heavy_subset_extraction c hδ hC hg_nn hg_supp hg_l2 hg_l1
  have hbloom_B := hbloom N (δ ^ 2 / (4 * C)) (by positivity) _ (Finset.filter_subset _ _) hcard
  rw [mul_assoc]
  exact mul_linEqSolCount_combine (by positivity) hbloom_B hsol

/-- Existential $L^2$-boundedness transfer theorem (`5 ≤ s`), instantiating `ε = 1 / 2` in
`l2_suffices_bloom_formula`. -/
theorem l2_suffices_bloom {s : ℕ} (hs : 5 ≤ s) (c : Fin s → ℤ)
    (hc_ne : ∀ i, c i ≠ 0) (hc_sum : ∑ i, c i = 0) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) :
    ∃ c_val : ℝ, 0 < c_val ∧
      ∀ (N : ℕ) (g : ℤ → ℝ), (∀ n, 0 ≤ g n) →
        (∀ n, n ∉ Int.intervalIcc N → g n = 0) →
        (∑' n : ℤ, g n ^ 2 ≤ C * (N : ℝ)) →
        (δ * (N : ℝ) ≤ ∑' n : ℤ, g n) →
          c_val * (N : ℝ) ^ (s - 1) ≤
            Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  have hε_lt : (1 / 2 : ℝ) < (s : ℝ) - 2 := by
    have hs5 : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  obtain ⟨C_B, _, hbloom⟩ :=
    l2_suffices_bloom_formula hs c hc_ne hc_sum (by norm_num : (0 : ℝ) < 1 / 2) hε_lt
  refine ⟨(δ / 2) ^ s *
      Real.exp (-C_B * (δ ^ 2 / (4 * C)) ^ (-(1 / ((s : ℝ) - 2 - 1 / 2)))),
    by positivity, fun N g hg_nn hg_supp hg_l2 hg_l1 ↦
      hbloom N δ C hδ hC g hg_nn hg_supp hg_l2 hg_l1⟩

/-- Explicit Bloom-constant $L^k$ transfer theorem (`5 ≤ s`, `2 ≤ k`) using the sharp density
`δ₀ = (δ / 2) ^ (1 + 1 / (k - 1)) * C ^ (-(1 / (k - 1)))` unconditionally for all `0 < C`. -/
theorem lk_suffices_bloom_formula {s : ℕ} (hs : 5 ≤ s) (c : Fin s → ℤ)
    (hc_ne : ∀ i, c i ≠ 0) (hc_sum : ∑ i, c i = 0) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < (s : ℝ) - 2) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (k N : ℕ), 2 ≤ k → ∀ (δ C : ℝ), 0 < δ → 0 < C →
        ∀ g : ℤ → ℝ, (∀ n, 0 ≤ g n) →
          (∀ n, n ∉ Int.intervalIcc N → g n = 0) →
          (∑' n : ℤ, g n ^ k ≤ C * (N : ℝ)) →
          (δ * (N : ℝ) ≤ ∑' n : ℤ, g n) →
            let δ₀ := (δ / 2) ^ (1 + 1 / ((k : ℝ) - 1)) * C ^ (-(1 / ((k : ℝ) - 1)))
            (δ / 2) ^ s * Real.exp (-C_B * δ₀ ^ (-(1 / ((s : ℝ) - 2 - ε)))) *
                (N : ℝ) ^ (s - 1) ≤
              Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  obtain ⟨C_B, hC_B, hbloom⟩ := bloom_shifted hs c hc_ne hc_sum hε hε_lt
  refine ⟨C_B, hC_B, fun k N hk δ C hδ hC g hg_nn hg_supp hg_lk hg_l1 ↦ ?_⟩
  dsimp only
  let δ₀ := (δ / 2) ^ (1 + 1 / ((k : ℝ) - 1)) * C ^ (-(1 / ((k : ℝ) - 1)))
  have hδ₀_pos : 0 < δ₀ := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hC _)
  obtain ⟨hcard, hsol⟩ := lk_heavy_subset_extraction hk c hδ hC hg_nn hg_supp hg_lk hg_l1
  have hbloom_B := hbloom N δ₀ hδ₀_pos _ (Finset.filter_subset _ _) hcard
  rw [mul_assoc]
  exact mul_linEqSolCount_combine (by positivity) hbloom_B hsol

/-- Explicit Bloom-constant $L^k$ transfer theorem under `1 ≤ C`, matching the literal formula
with `(δ / (2 * C)) ^ (1 + 1 / (k - 1))`. -/
theorem lk_suffices_bloom_of_one_le {s : ℕ} (hs : 5 ≤ s) (c : Fin s → ℤ)
    (hc_ne : ∀ i, c i ≠ 0) (hc_sum : ∑ i, c i = 0) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < (s : ℝ) - 2) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (k N : ℕ), 2 ≤ k → ∀ (δ C : ℝ), 0 < δ → 1 ≤ C →
        ∀ g : ℤ → ℝ, (∀ n, 0 ≤ g n) →
          (∀ n, n ∉ Int.intervalIcc N → g n = 0) →
          (∑' n : ℤ, g n ^ k ≤ C * (N : ℝ)) →
          (δ * (N : ℝ) ≤ ∑' n : ℤ, g n) →
            let δ₁ := (δ / (2 * C)) ^ (1 + 1 / ((k : ℝ) - 1))
            (δ / 2) ^ s * Real.exp (-C_B * δ₁ ^ (-(1 / ((s : ℝ) - 2 - ε)))) *
                (N : ℝ) ^ (s - 1) ≤
              Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  obtain ⟨C_B, hC_B, hbloom⟩ := bloom_shifted hs c hc_ne hc_sum hε hε_lt
  refine ⟨C_B, hC_B, fun k N hk δ C hδ hC g hg_nn hg_supp hg_lk hg_l1 ↦ ?_⟩
  dsimp only
  let δ₁ := (δ / (2 * C)) ^ (1 + 1 / ((k : ℝ) - 1))
  have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos
    (div_pos hδ (mul_pos two_pos (lt_of_lt_of_le zero_lt_one hC))) _
  obtain ⟨hcard, hsol⟩ :=
    lk_heavy_subset_extraction_of_one_le hk c hδ hC hg_nn hg_supp hg_lk hg_l1
  have hbloom_B := hbloom N δ₁ hδ₁_pos _ (Finset.filter_subset _ _) hcard
  rw [mul_assoc]
  exact mul_linEqSolCount_combine (by positivity) hbloom_B hsol

/-- Existential $L^k$-boundedness transfer theorem (`5 ≤ s`, `2 ≤ k`) unconditionally for all
`0 < C`, instantiating `ε = 1 / 2` in `lk_suffices_bloom_formula`. -/
theorem lk_suffices_bloom {s k : ℕ} (hs : 5 ≤ s) (hk : 2 ≤ k) (c : Fin s → ℤ)
    (hc_ne : ∀ i, c i ≠ 0) (hc_sum : ∑ i, c i = 0) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) :
    ∃ c_val : ℝ, 0 < c_val ∧
      ∀ (N : ℕ) (g : ℤ → ℝ), (∀ n, 0 ≤ g n) →
        (∀ n, n ∉ Int.intervalIcc N → g n = 0) →
        (∑' n : ℤ, g n ^ k ≤ C * (N : ℝ)) →
        (δ * (N : ℝ) ≤ ∑' n : ℤ, g n) →
          c_val * (N : ℝ) ^ (s - 1) ≤
            Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  have hε_lt : (1 / 2 : ℝ) < (s : ℝ) - 2 := by
    have hs5 : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  obtain ⟨C_B, _, hbloom⟩ :=
    lk_suffices_bloom_formula hs c hc_ne hc_sum (by norm_num : (0 : ℝ) < 1 / 2) hε_lt
  let δ₀ := (δ / 2) ^ (1 + 1 / ((k : ℝ) - 1)) * C ^ (-(1 / ((k : ℝ) - 1)))
  refine ⟨(δ / 2) ^ s * Real.exp (-C_B * δ₀ ^ (-(1 / ((s : ℝ) - 2 - 1 / 2)))),
    by positivity, fun N g hg_nn hg_supp hg_lk hg_l1 ↦
      hbloom k N hk δ C hδ hC g hg_nn hg_supp hg_lk hg_l1⟩

/-! ### Unconditional Small-Variable Cases (`s = 1` and `s = 2`) -/

private lemma small_s_one_transfer {c : Fin 1 → ℤ} (hc_sum : ∑ i, c i = 0)
    {N : ℕ} (hN : 1 ≤ N) {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : 0 ≤ δ₀) {g : ℤ → ℝ}
    (hcard : δ₀ * (N : ℝ) ≤ (#((Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n) : ℝ))
    (hsol : (δ / 2) ^ 1 *
        (Finset.linEqSolCount c ((Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n) : ℝ) ≤
      Finset.linEqWeightedSum c (Int.intervalIcc N) g) :
    (δ / 2) * δ₀ * (N : ℝ) ^ (1 - 1) ≤ Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  have hdiag : (#((Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n) : ℝ) ≤
      (Finset.linEqSolCount c ((Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_linEqSolCount_of_sum_eq_zero one_pos c hc_sum _)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdens :
      δ₀ ≤ (Finset.linEqSolCount c ((Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n) : ℝ) :=
    (le_mul_of_one_le_right hδ₀ hN1).trans (hcard.trans hdiag)
  rw [show (δ / 2) * δ₀ * (N : ℝ) ^ (1 - 1) = (δ / 2) ^ 1 * δ₀ by simp]
  exact mul_linEqSolCount_combine (by positivity) hdens hsol

private lemma small_s_two_transfer {c : Fin 2 → ℤ} (hc_sum : ∑ i, c i = 0)
    {N : ℕ} {δ δ₀ : ℝ} (hδ : 0 < δ) {g : ℤ → ℝ}
    (hcard : δ₀ * (N : ℝ) ≤ (#((Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n) : ℝ))
    (hsol : (δ / 2) ^ 2 *
        (Finset.linEqSolCount c ((Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n) : ℝ) ≤
      Finset.linEqWeightedSum c (Int.intervalIcc N) g) :
    (δ / 2) ^ 2 * δ₀ * (N : ℝ) ^ (2 - 1) ≤ Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  have hdiag : (#((Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n) : ℝ) ≤
      (Finset.linEqSolCount c ((Int.intervalIcc N).filter fun n ↦ δ / 2 ≤ g n) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_linEqSolCount_of_sum_eq_zero (by omega : 0 < 2) c hc_sum _)
  rw [show (δ / 2) ^ 2 * δ₀ * (N : ℝ) ^ (2 - 1) = (δ / 2) ^ 2 * (δ₀ * (N : ℝ)) by
    simp [mul_assoc]]
  exact mul_linEqSolCount_combine (by positivity) (hcard.trans hdiag) hsol

/-- Unconditional $L^2$ transfer for a one-variable zero-sum equation (`c 0 = 0`) at scale
`1 ≤ N`, proved via `Finset.card_le_linEqSolCount_of_sum_eq_zero` under standard Lean axioms. -/
theorem l2_suffices_one (c : Fin 1 → ℤ) (hc_sum : ∑ i, c i = 0)
    {N : ℕ} (hN : 1 ≤ N) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    {g : ℤ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    (hg_supp : ∀ n, n ∉ Int.intervalIcc N → g n = 0)
    (hg_l2 : ∑' n : ℤ, g n ^ 2 ≤ C * (N : ℝ))
    (hg_l1 : δ * (N : ℝ) ≤ ∑' n : ℤ, g n) :
    (δ / 2) * (δ ^ 2 / (4 * C)) * (N : ℝ) ^ (1 - 1) ≤
      Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  obtain ⟨hcard, hsol⟩ := l2_heavy_subset_extraction c hδ hC hg_nn hg_supp hg_l2 hg_l1
  exact small_s_one_transfer hc_sum hN hδ (by positivity) hcard hsol

/-- Unconditional $L^k$ transfer (`2 ≤ k`) for a one-variable zero-sum equation (`c 0 = 0`) at
scale `1 ≤ N`, proved under standard Lean axioms. -/
theorem lk_suffices_one {k : ℕ} (hk : 2 ≤ k) (c : Fin 1 → ℤ)
    (hc_sum : ∑ i, c i = 0) {N : ℕ} (hN : 1 ≤ N) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) {g : ℤ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    (hg_supp : ∀ n, n ∉ Int.intervalIcc N → g n = 0)
    (hg_lk : ∑' n : ℤ, g n ^ k ≤ C * (N : ℝ))
    (hg_l1 : δ * (N : ℝ) ≤ ∑' n : ℤ, g n) :
    (δ / 2) * ((δ / 2) ^ (1 + 1 / ((k : ℝ) - 1)) * C ^ (-(1 / ((k : ℝ) - 1)))) *
        (N : ℝ) ^ (1 - 1) ≤
      Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  obtain ⟨hcard, hsol⟩ := lk_heavy_subset_extraction hk c hδ hC hg_nn hg_supp hg_lk hg_l1
  have hδ₀ : 0 ≤ (δ / 2) ^ (1 + 1 / ((k : ℝ) - 1)) * C ^ (-(1 / ((k : ℝ) - 1))) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hC.le _)
  exact small_s_one_transfer hc_sum hN hδ hδ₀ hcard hsol

/-- Unconditional $L^2$ transfer for a two-variable zero-sum equation (`c 0 + c 1 = 0`), valid
for all `N : ℕ` via `Finset.card_le_linEqSolCount_of_sum_eq_zero` under standard Lean axioms. -/
theorem l2_suffices_two (c : Fin 2 → ℤ) (hc_sum : ∑ i, c i = 0)
    {N : ℕ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    {g : ℤ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    (hg_supp : ∀ n, n ∉ Int.intervalIcc N → g n = 0)
    (hg_l2 : ∑' n : ℤ, g n ^ 2 ≤ C * (N : ℝ))
    (hg_l1 : δ * (N : ℝ) ≤ ∑' n : ℤ, g n) :
    (δ / 2) ^ 2 * (δ ^ 2 / (4 * C)) * (N : ℝ) ^ (2 - 1) ≤
      Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  obtain ⟨hcard, hsol⟩ := l2_heavy_subset_extraction c hδ hC hg_nn hg_supp hg_l2 hg_l1
  exact small_s_two_transfer hc_sum hδ hcard hsol

/-- Unconditional $L^k$ transfer (`2 ≤ k`) for a two-variable zero-sum equation (`c 0 + c 1 = 0`),
valid for all `N : ℕ` under standard Lean axioms. -/
theorem lk_suffices_two {k : ℕ} (hk : 2 ≤ k) (c : Fin 2 → ℤ)
    (hc_sum : ∑ i, c i = 0) {N : ℕ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) {g : ℤ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    (hg_supp : ∀ n, n ∉ Int.intervalIcc N → g n = 0)
    (hg_lk : ∑' n : ℤ, g n ^ k ≤ C * (N : ℝ))
    (hg_l1 : δ * (N : ℝ) ≤ ∑' n : ℤ, g n) :
    (δ / 2) ^ 2 *
        ((δ / 2) ^ (1 + 1 / ((k : ℝ) - 1)) * C ^ (-(1 / ((k : ℝ) - 1)))) *
        (N : ℝ) ^ (2 - 1) ≤
      Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  obtain ⟨hcard, hsol⟩ := lk_heavy_subset_extraction hk c hδ hC hg_nn hg_supp hg_lk hg_l1
  exact small_s_two_transfer hc_sum hδ hcard hsol

/-! ### Full-Generality Unconditional Transfers (Arbitrary `s` and Zero Coefficients) -/

/-- Unconditional Varnavides-type counting lower bound for any zero-sum linear equation
`∑ i, c i * x i = 0` (`s : ℕ`, `∑ i, c i = 0`, including `s = 3, 4` and zero entries `c i = 0`)
in dense subsets `A ⊆ Int.intervalIcc N` (`1 ≤ N`), proved under standard Lean axioms via
`Matrix.abelian_linear_removal_diag` over `ZMod M`. -/
theorem varnavides_linEq_intervalIcc {s : ℕ} (c : Fin s → ℤ)
    (hc_sum : ∑ i, c i = 0) {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ A ⊆ Int.intervalIcc N, η * (N : ℝ) ≤ (#A : ℝ) →
        γ * (N : ℝ) ^ (s - 1) ≤ (Finset.linEqSolCount c A : ℝ) := by
  by_cases hc_zero : ∀ j : Fin s, c j = 0
  · refine ⟨η ^ s, pow_pos hη s, fun N hN A _ hA_card ↦ ?_⟩
    have hcount : Finset.linEqSolCount c A = (#A) ^ s := by
      rw [Finset.linEqSolCount_def, Finset.filter_true_of_mem]
      · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · intro x _; simp [hc_zero]
    rw [hcount, Nat.cast_pow]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc η ^ s * (N : ℝ) ^ (s - 1)
        ≤ η ^ s * (N : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (Nat.sub_le s 1)) (pow_nonneg hη.le s)
      _ = (η * (N : ℝ)) ^ s := by rw [mul_pow]
      _ ≤ (#A : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hA_card s
  · push Not at hc_zero
    obtain ⟨j₀, hj₀⟩ := hc_zero
    let A_mat : Matrix (Fin 1) (Fin s) ℤ := Matrix.of fun _ j ↦ c j
    let g : ℕ := A_mat.minorGcd.natAbs
    let S_abs : ℕ := ∑ j : Fin s, (c j).natAbs
    let L : ℕ := g * (S_abs + 1) + 1
    have hg_pos : 1 ≤ g := by
      let e₀ : Fin 1 ↪ Fin s := ⟨fun _ ↦ j₀, fun a b _ ↦ Subsingleton.elim a b⟩
      have hdet : (A_mat.submatrix id e₀).det = c j₀ := by
        rw [Matrix.det_unique]; rfl
      have hne : A_mat.minorGcd ≠ 0 := fun hz ↦
        hj₀ (hdet.symm.trans (Matrix.minorGcd_eq_zero_iff.mp hz e₀))
      exact Int.natAbs_pos.mpr hne
    have hS_pos : 1 ≤ S_abs := Nat.succ_le_of_lt (lt_of_lt_of_le (Int.natAbs_pos.mpr hj₀)
      (Finset.single_le_sum (f := fun j : Fin s ↦ (c j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)))
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    obtain ⟨δ_rem, hδ_rem_pos, hrem⟩ :=
      Matrix.abelian_linear_removal_diag.{0} A_mat (ε := η / (2 * (L : ℝ))) (by positivity)
    refine ⟨δ_rem, hδ_rem_pos, fun N hN A hA_sub hA_card ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    let M : ℕ := g * (S_abs * N + 1) + 1
    have hM_gt_N : N < M := by
      have h1 : S_abs * N + 1 ≤ g * (S_abs * N + 1) := Nat.le_mul_of_pos_left _ hg_pos
      have h2 : N ≤ S_abs * N := Nat.le_mul_of_pos_left N hS_pos
      dsimp [M]; omega
    have hM_gt_SN : S_abs * N < M := by
      have h1 : S_abs * N + 1 ≤ g * (S_abs * N + 1) := Nat.le_mul_of_pos_left _ hg_pos
      dsimp [M]; omega
    have hM_le_LN : M ≤ L * N := by
      dsimp [M, L]
      nlinarith
    have : NeZero M := ⟨by omega⟩
    have hcop_Mg : Nat.Coprime M g := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
      have hd1 : Nat.gcd M g ∣ M := Nat.gcd_dvd_left M g
      have hd2 : Nat.gcd M g ∣ g := Nat.gcd_dvd_right M g
      have hd_prod : Nat.gcd M g ∣ g * (S_abs * N + 1) := dvd_mul_of_dvd_left hd2 _
      simpa [show M - g * (S_abs * N + 1) = 1 from by dsimp [M]; omega] using
        Nat.dvd_sub hd1 hd_prod
    have hcop_ZMod : Nat.Coprime (Fintype.card (ZMod M)) A_mat.minorGcd.natAbs := by
      simpa only [ZMod.card M] using hcop_Mg
    let Y : Finset (ZMod M) := A.image ((↑) : ℤ → ZMod M)
    have hinjOn : Set.InjOn ((↑) : ℤ → ZMod M) (A : Set ℤ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 := Int.mem_intervalIcc.mp (hA_sub hx₁)
      have h2 := Int.mem_intervalIcc.mp (hA_sub hx₂)
      have hzero : ((x₁ - x₂ : ℤ) : ZMod M) = 0 := by simp [heq]
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x₁ - x₂) M).mp hzero
      have hM_int : (N : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr hM_gt_N
      have hq0 : q = 0 := by
        rcases lt_trichotomy q 0 with hqn | rfl | hqp
        · have : q ≤ -1 := by omega
          nlinarith
        · rfl
        · have : 1 ≤ q := by omega
          nlinarith
      subst hq0; simp only [mul_zero] at hq; omega
    have hY_card : #Y = #A := Finset.card_image_of_injOn hinjOn
    let Y_sols : Finset (Fin s → ZMod M) :=
      (Fintype.piFinset fun _ : Fin s ↦ Y).filter fun y ↦ ∀ i : Fin 1, ∑ j, A_mat i j • y j = 0
    have hval_mem : ∀ z : ZMod M, z ∈ Y → ((z.val : ℤ) ∈ A ∧ ((z.val : ℤ) : ZMod M) = z) := by
      intro z hz
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hz
      have haI := Int.mem_intervalIcc.mp (hA_sub haA)
      have ha_nat_lt : a.toNat < M := by omega
      have ha_eq : (a.toNat : ℤ) = a := by omega
      have hcast : (a : ZMod M) = (a.toNat : ZMod M) := by rw [← ha_eq]; norm_cast
      have hval : ((a : ZMod M).val : ℤ) = a := by
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_nat_lt, ha_eq]
      rw [hval]
      exact ⟨haA, rfl⟩
    have hsol_Y_le : #Y_sols ≤ Finset.linEqSolCount c A := by
      rw [Finset.linEqSolCount_def]
      refine Finset.card_le_card_of_injOn (fun (y : Fin s → ZMod M) j ↦ ((y j).val : ℤ))
        ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Y_sols, Finset.mem_filter, Fintype.mem_piFinset] at hy
        simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
        have hxA : ∀ j : Fin s, ((y j).val : ℤ) ∈ A := fun j ↦ (hval_mem (y j) (hy.1 j)).1
        refine ⟨hxA, ?_⟩
        have hmod : (((∑ j : Fin s, c j * ((y j).val : ℤ)) : ℤ) : ZMod M) = 0 := by
          have h0 := hy.2 0
          push_cast
          simpa [A_mat, zsmul_eq_mul, ZMod.natCast_zmod_val] using h0
        obtain ⟨q, hq⟩ :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ j : Fin s, c j * ((y j).val : ℤ)) M).mp hmod
        have hsum_abs : |∑ j : Fin s, c j * ((y j).val : ℤ)| ≤ (S_abs * N : ℤ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j : Fin s, |c j * ((y j).val : ℤ)|
              = ∑ j : Fin s, |c j| * |((y j).val : ℤ)| := by simp_rw [abs_mul]
            _ ≤ ∑ j : Fin s, ((c j).natAbs : ℤ) * (N : ℤ) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hjI := Int.mem_intervalIcc.mp (hA_sub (hxA j))
                have hjabs : |((y j).val : ℤ)| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
                have hcj : |c j| = ((c j).natAbs : ℤ) := Int.abs_eq_natAbs _
                rw [hcj]
                exact mul_le_mul_of_nonneg_left hjabs (Int.natCast_nonneg _)
            _ = (S_abs * N : ℤ) := by
                rw [← Finset.sum_mul]; dsimp [S_abs]; push_cast; rfl
        have hSN_lt_M : (S_abs * N : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr hM_gt_SN
        have hbd : -(M : ℤ) < (M : ℤ) * q ∧ (M : ℤ) * q < (M : ℤ) := by
          rw [← hq]; exact abs_lt.mp (lt_of_le_of_lt hsum_abs hSN_lt_M)
        have hq0 : q = 0 := by
          rcases lt_trichotomy q 0 with hqn | rfl | hqp
          · have : q ≤ -1 := by omega
            nlinarith
          · rfl
          · have : 1 ≤ q := by omega
            nlinarith
        rw [hq, hq0, mul_zero]
      · intro y₁ _ y₂ _ heq
        ext j
        exact ZMod.val_injective M (Int.ofNat.inj (congrFun heq j))
    have hN_le_M : (N : ℝ) ≤ (Fintype.card (ZMod M) : ℝ) := by
      rw [ZMod.card M]
      exact_mod_cast hM_gt_N.le
    have hsol_Y : (#Y_sols : ℝ) ≤ δ_rem * (Fintype.card (ZMod M) : ℝ) ^ (s - 1) := by
      have h1 : (#Y_sols : ℝ) ≤ (Finset.linEqSolCount c A : ℝ) := Nat.cast_le.mpr hsol_Y_le
      have hpow_le : (N : ℝ) ^ (s - 1) ≤ (Fintype.card (ZMod M) : ℝ) ^ (s - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_M (s - 1)
      exact h1.trans (hlt.le.trans (mul_le_mul_of_nonneg_left hpow_le hδ_rem_pos.le))
    obtain ⟨Y', hY'_sub, hY'_diff, hY'_no⟩ := hrem hcop_ZMod Y hsol_Y
    have hM_le_LN_R : (Fintype.card (ZMod M) : ℝ) ≤ (L : ℝ) * (N : ℝ) := by
      rw [ZMod.card M]
      exact_mod_cast hM_le_LN
    have hY_dens : (η / (L : ℝ)) * (Fintype.card (ZMod M) : ℝ) ≤ (#Y : ℝ) := by
      rw [hY_card]
      calc (η / (L : ℝ)) * (Fintype.card (ZMod M) : ℝ)
          ≤ (η / (L : ℝ)) * ((L : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hM_le_LN_R (by positivity)
        _ = η * (N : ℝ) := by field_simp [hL_pos.ne']
        _ ≤ (#A : ℝ) := hA_card
    have hY'_card_R : (η / (2 * (L : ℝ))) * (Fintype.card (ZMod M) : ℝ) ≤ (#Y' : ℝ) := by
      have hcast : (#(Y \ Y') : ℝ) = (#Y : ℝ) - (#Y' : ℝ) := by
        rw [Finset.card_sdiff_of_subset hY'_sub, Nat.cast_sub (Finset.card_le_card hY'_sub)]
      have hhalf : η / (2 * (L : ℝ)) * (Fintype.card (ZMod M) : ℝ) +
          η / (2 * (L : ℝ)) * (Fintype.card (ZMod M) : ℝ) =
          η / (L : ℝ) * (Fintype.card (ZMod M) : ℝ) := by ring
      linarith
    have hM_pos_R : (0 : ℝ) < (Fintype.card (ZMod M) : ℝ) := by
      rw [ZMod.card M]; positivity
    have hY'_pos : 0 < #Y' := by
      exact_mod_cast lt_of_lt_of_le (mul_pos (by positivity) hM_pos_R) hY'_card_R
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hY'_pos
    obtain ⟨i, hi⟩ := hY'_no (fun _ ↦ y₀) (Fintype.mem_piFinset.mpr fun _ ↦ hy₀)
    apply hi
    have hsum_zero : ∑ j : Fin s, A_mat i j • y₀ = 0 := by
      have hcol : (∑ j : Fin s, A_mat i j • y₀) = (∑ j : Fin s, c j) • y₀ := by
        rw [Finset.sum_smul]
        rfl
      rw [hcol, hc_sum, zero_zsmul]
    exact hsum_zero

/-- Full-generality $L^k$-boundedness linear-equation transfer (`s : ℕ`, `2 ≤ k`, `1 ≤ N`) for
arbitrary zero-sum equations `∑ i, c i = 0` (including `s = 1, 2, 3, 4` and zero entries
`c i = 0`) and arbitrary constant `C : ℝ`, proved under standard Lean axioms via
`varnavides_linEq_intervalIcc`. -/
theorem lk_suffices_of_pos {s k : ℕ} (hk : 2 ≤ k) (c : Fin s → ℤ)
    (hc_sum : ∑ i, c i = 0) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ c_val : ℝ, 0 < c_val ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (g : ℤ → ℝ), (∀ n, 0 ≤ g n) →
        (∀ n, n ∉ Int.intervalIcc N → g n = 0) →
        (∑' n : ℤ, g n ^ k ≤ C * (N : ℝ)) →
        (δ * (N : ℝ) ≤ ∑' n : ℤ, g n) →
          c_val * (N : ℝ) ^ (s - 1) ≤
            Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  by_cases hC : 0 < C
  · let η : ℝ := (δ / 2) ^ (1 + 1 / ((k : ℝ) - 1)) * C ^ (-(1 / ((k : ℝ) - 1)))
    have hη : 0 < η := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hC _)
    obtain ⟨γ, hγ, hvar⟩ := varnavides_linEq_intervalIcc c hc_sum hη
    refine ⟨(δ / 2) ^ s * γ, by positivity, fun N hN g hg_nn hg_supp hg_lk hg_l1 ↦ ?_⟩
    obtain ⟨hcard, hsol⟩ := lk_heavy_subset_extraction hk c hδ hC hg_nn hg_supp hg_lk hg_l1
    have hcnt := hvar N hN _ (Finset.filter_subset _ _) hcard
    rw [mul_assoc]
    exact mul_linEqSolCount_combine (by positivity) hcnt hsol
  · refine ⟨1, zero_lt_one, fun N hN g hg_nn hg_supp hg_lk hg_l1 ↦ False.elim ?_⟩
    have hC_le : C ≤ 0 := not_lt.mp hC
    have hk_pos : 0 < k := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h_lk_eq : ∑' n : ℤ, g n ^ k = ∑ n ∈ Int.intervalIcc N, g n ^ k :=
      tsum_eq_sum fun n hn ↦ by rw [hg_supp n hn, zero_pow hk_pos.ne']
    have h_sum_nn : 0 ≤ ∑ n ∈ Int.intervalIcc N, g n ^ k :=
      Finset.sum_nonneg fun n _ ↦ pow_nonneg (hg_nn n) k
    have h_sum_le : ∑ n ∈ Int.intervalIcc N, g n ^ k ≤ 0 :=
      (h_lk_eq.symm.trans_le hg_lk).trans (mul_nonpos_of_nonpos_of_nonneg hC_le hN_pos.le)
    have h_sum_zero : ∑ n ∈ Int.intervalIcc N, g n ^ k = 0 := le_antisymm h_sum_le h_sum_nn
    have hg_zero : ∀ n, g n = 0 := fun n ↦ by
      by_cases hn : n ∈ Int.intervalIcc N
      · have hpow_zero : g n ^ k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ pow_nonneg (hg_nn m) k).mp h_sum_zero n hn
        exact eq_zero_of_pow_eq_zero hpow_zero
      · exact hg_supp n hn
    have h_l1_zero : ∑' n : ℤ, g n = 0 := by simp [hg_zero]
    linarith [mul_pos hδ hN_pos]

/-- Full-generality $L^k$-boundedness linear-equation transfer (`2 ≤ s`, `2 ≤ k`, all `N : ℕ`) for
arbitrary zero-sum equations `∑ i, c i = 0` (including `s = 3, 4` and zero entries `c i = 0`) and
arbitrary constant `C : ℝ`, proved under standard Lean axioms via `varnavides_linEq_intervalIcc`.
-/
theorem lk_suffices {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k) (c : Fin s → ℤ)
    (hc_sum : ∑ i, c i = 0) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ c_val : ℝ, 0 < c_val ∧
      ∀ (N : ℕ) (g : ℤ → ℝ), (∀ n, 0 ≤ g n) →
        (∀ n, n ∉ Int.intervalIcc N → g n = 0) →
        (∑' n : ℤ, g n ^ k ≤ C * (N : ℝ)) →
        (δ * (N : ℝ) ≤ ∑' n : ℤ, g n) →
          c_val * (N : ℝ) ^ (s - 1) ≤
            Finset.linEqWeightedSum c (Int.intervalIcc N) g := by
  obtain ⟨c_val, hc_pos, hpos⟩ := lk_suffices_of_pos hk c hc_sum hδ C
  refine ⟨c_val, hc_pos, fun N g hg_nn hg_supp hg_lk hg_l1 ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hs1 : s - 1 ≠ 0 := by omega
    rw [Nat.cast_zero, zero_pow hs1, mul_zero, Int.intervalIcc_zero, Finset.linEqWeightedSum_def,
      Finset.linEqProdSum_def]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    split_ifs
    · exact Finset.prod_nonneg fun i _ ↦ hg_nn (x i)
    · exact le_rfl
  · exact hpos N hN_pos g hg_nn hg_supp hg_lk hg_l1

/-- Full-generality $L^2$-boundedness linear-equation transfer (`s : ℕ`, `1 ≤ N`) for arbitrary
zero-sum equations `∑ i, c i = 0` (including `s = 1, 2, 3, 4` and zero entries `c i = 0`) and
arbitrary constant `C : ℝ`, proved under standard Lean axioms via `varnavides_linEq_intervalIcc`.
-/
theorem l2_suffices_of_pos {s : ℕ} (c : Fin s → ℤ)
    (hc_sum : ∑ i, c i = 0) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ c_val : ℝ, 0 < c_val ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (g : ℤ → ℝ), (∀ n, 0 ≤ g n) →
        (∀ n, n ∉ Int.intervalIcc N → g n = 0) →
        (∑' n : ℤ, g n ^ 2 ≤ C * (N : ℝ)) →
        (δ * (N : ℝ) ≤ ∑' n : ℤ, g n) →
          c_val * (N : ℝ) ^ (s - 1) ≤
            Finset.linEqWeightedSum c (Int.intervalIcc N) g :=
  lk_suffices_of_pos (le_refl 2) c hc_sum hδ C

/-- Full-generality $L^2$-boundedness linear-equation transfer (`2 ≤ s`, all `N : ℕ`) for arbitrary
zero-sum equations `∑ i, c i = 0` (including `s = 3, 4` and zero entries `c i = 0`) and arbitrary
constant `C : ℝ`, proved under standard Lean axioms via `varnavides_linEq_intervalIcc`. -/
theorem l2_suffices {s : ℕ} (hs : 2 ≤ s) (c : Fin s → ℤ)
    (hc_sum : ∑ i, c i = 0) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ c_val : ℝ, 0 < c_val ∧
      ∀ (N : ℕ) (g : ℤ → ℝ), (∀ n, 0 ≤ g n) →
        (∀ n, n ∉ Int.intervalIcc N → g n = 0) →
        (∑' n : ℤ, g n ^ 2 ≤ C * (N : ℝ)) →
        (δ * (N : ℝ) ≤ ∑' n : ℤ, g n) →
          c_val * (N : ℝ) ^ (s - 1) ≤
            Finset.linEqWeightedSum c (Int.intervalIcc N) g :=
  lk_suffices hs (le_refl 2) c hc_sum hδ C

end Papers.arxiv_1509_09200
