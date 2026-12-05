/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Oded Regev, "The List-Decoding
   Size of Fourier-Sparse Boolean Functions", lipics-ccc-2015-58, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.58. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2015_58.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.lipics_ccc_2015_58.Prelims
import Papers.lipics_ccc_2015_58.ListDecoding
import PaperLib.Computability.QueryComplexity.DecisionTreeRank
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Learning Fourier-Sparse Boolean Functions for Haviv–Regev (CCC 2015)

Formalization of Section 3.1 (and Corollary 1.2) of Ishay Haviv and Oded Regev,
*The List-Decoding Size of Fourier-Sparse Boolean Functions*, LIPIcs CCC 2015, pp. 58–71
(`doi:10.4230/LIPIcs.CCC.2015.58`).

## Main results

* `Papers.«lipics-ccc-2015-58».thm_3_5_learning_elimination_explicit`,
  `Papers.«lipics-ccc-2015-58».thm_3_5_learning_elimination`: Theorem 3.5, with
  `q ≥ 2000 · n · k · log₂ k` uniform independent random samples from a `k`-Fourier-sparse
  function `f`, all other `k`-Fourier-sparse Boolean functions `g ≠ f` are eliminated except
  with probability at most `2 ^ (-94 · n · log₂ k)`.
* `Papers.«lipics-ccc-2015-58».cor_3_6_learning_upper_bound_explicit`,
  `Papers.«lipics-ccc-2015-58».cor_3_6_learning_upper_bound`,
  `Papers.«lipics-ccc-2015-58».cor_1_2_learning_sample_complexity`: Corollary 3.6 and
  Corollary 1.2, exact learning of `k`-Fourier-sparse Boolean functions from `O(n · k · log k)`
  uniform random samples.
* `Papers.«lipics-ccc-2015-58».isConst_of_isFourierSparse_one`,
  `Papers.«lipics-ccc-2015-58».thm_3_7_counterexample_k_one`: Case-1 counterexample showing that
  Theorem 3.7 fails at `k = 1` (every `1`-Fourier-sparse Boolean function is constant, hence
  learnable with `1` sample).
* `Papers.«lipics-ccc-2015-58».thm_3_7_learning_lower_bound_explicit`,
  `Papers.«lipics-ccc-2015-58».thm_3_7_learning_lower_bound`: Theorem 3.7 (sharp repair for
  `2 ≤ k ≤ 2 ^ n`), any sample learner with success probability at least `2 / 3` requires at
  least `(1 / 12) · k · (n - log₂ k)` samples.
-/

public section

namespace Papers.lipics_ccc_2015_58

open Finset
open Cslib Cslib.BitString
open PaperLib.BooleanFunction

/-! ### Elementary logarithm and counting helpers -/

private theorem log_two_pos : (0 : ℝ) < Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
  linarith

private theorem log_two_le_three_fourths_lr : Real.log 2 ≤ (3 / 4 : ℝ) := by
  have hpow : (2 : ℝ) ≤ (9 / 8 : ℝ) ^ 6 := by norm_num
  have h1 : Real.log 2 ≤ Real.log ((9 / 8 : ℝ) ^ 6) :=
    Real.log_le_log (by norm_num) hpow
  have h2 : Real.log ((9 / 8 : ℝ) ^ 6) = 6 * Real.log (9 / 8 : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have h3 : Real.log (9 / 8 : ℝ) ≤ (9 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

private theorem logb_two_ge_one_lr {k : ℕ} (hk : 2 ≤ k) : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr hk2

private theorem natLog_add_two_le_pow (m : ℕ) (hm : 1 ≤ m) : m + 2 ≤ 2 ^ (2 * m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h1 | hgt
    · cases h1
      norm_num
    · have ihm := ih (by omega)
      have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [mul_add, mul_one, pow_add]
        ring
      omega

private theorem natLog_le_logb {k : ℕ} (hk : 1 ≤ k) : (Nat.log 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 k : ℝ) ≤ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact (Real.le_logb_iff_rpow_le (by norm_num) hkpos).mpr hpow

/-! ### Theorem 3.5: Elimination of wrong sparse Boolean functions -/

private theorem bucket_bounds {n k : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse k f) {g : (Fin n → Bool) → Bool} (hg : g ∈ sparseBooleanFns n k)
    (hne : boolToRealFn g ≠ f) :
    let d := funcDist f (boolToRealFn g)
    let m := Nat.log 2 d
    let ℓ := if m = n then 1 else n - m
    ℓ ∈ Finset.Icc 1 (min n (Nat.log 2 k + 2)) ∧
      2 ^ (n - ℓ) ≤ d ∧ d ≤ 2 ^ (n - ℓ + 1) := by
  intro d m ℓ
  have hne' : f ≠ boolToRealFn g := hne.symm
  have hd_pos : 1 ≤ d := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    exact hne' (funcDist_eq_zero_iff.mp h0)
  have hd_le : d ≤ 2 ^ n := by
    have h1 : d ≤ (Finset.univ : Finset (Fin n → Bool)).card := by
      classical
      dsimp only [d]
      rw [funcDist_eq_card]
      exact Finset.card_filter_le _ _
    simpa [Fintype.card_bool] using h1
  have hm_pow_le : 2 ^ m ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hd_lt_pow : d < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hm_le_n : m ≤ n := by
    by_contra hlt
    push Not at hlt
    have hpow : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hlt
    have h2n : 2 ^ n < 2 ^ (n + 1) := by
      rw [pow_succ]
      omega
    omega
  have hg_sp : IsFourierSparse k (boolToRealFn g) := mem_sparseBooleanFns.mp hg
  have hdist_mul := claim_2_2_dist_mul_ge hf hg_sp hne'
  have hℓ_ge : 1 ≤ ℓ := by
    dsimp only [ℓ]
    split_ifs with hmn
    · exact le_rfl
    · omega
  have hℓ_le_n : ℓ ≤ n := by
    dsimp only [ℓ]
    split_ifs with hmn
    · omega
    · omega
  have hℓ_le_log : ℓ ≤ Nat.log 2 k + 2 := by
    dsimp only [ℓ]
    split_ifs with hmn
    · omega
    · by_cases hnm : n - m < 2
      · omega
      · have h2n_lt : 2 ^ n < 2 ^ (m + 1) * (2 * k) := by
          calc 2 ^ n ≤ d * (2 * k) := hdist_mul
            _ < 2 ^ (m + 1) * (2 * k) := by
                have hk_pos : 0 < 2 * k := by
                  by_contra hk0
                  have h0 : 2 * k = 0 := by omega
                  rw [h0, mul_zero] at hdist_mul
                  have := Nat.two_pow_pos n
                  omega
                exact Nat.mul_lt_mul_of_pos_right hd_lt_pow hk_pos
        have hsplit : 2 ^ n = 2 ^ (m + 2) * 2 ^ (n - m - 2) := by
          rw [← pow_add]
          congr 1
          omega
        have hmul_eq : 2 ^ (m + 1) * (2 * k) = 2 ^ (m + 2) * k := by
          rw [pow_succ]
          ring
        rw [hsplit, hmul_eq] at h2n_lt
        have hpow_lt : 2 ^ (n - m - 2) < k := Nat.lt_of_mul_lt_mul_left h2n_lt
        have hlog : n - m - 2 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) hpow_lt.le
        omega
  have hlow : 2 ^ (n - ℓ) ≤ d := by
    dsimp only [ℓ]
    split_ifs with hmn
    · have hdeq : d = 2 ^ n := by
        have : 2 ^ n ≤ d := hmn ▸ hm_pow_le
        omega
      rw [hdeq]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1)
    · have hsub : n - (n - m) = m := by omega
      rw [hsub]
      exact hm_pow_le
  have hhigh : d ≤ 2 ^ (n - ℓ + 1) := by
    dsimp only [ℓ]
    split_ifs with hmn
    · have hn1 : n - 1 + 1 = n := by omega
      rw [hn1]
      exact hd_le
    · have hsub : n - (n - m) = m := by omega
      rw [hsub]
      omega
  exact ⟨Finset.mem_Icc.mpr ⟨hℓ_ge, le_min hℓ_le_n hℓ_le_log⟩, hlow, hhigh⟩

private theorem single_fn_agree_prob_le {n q ℓ : ℕ} (hℓn : ℓ ≤ n)
    {f : (Fin n → Bool) → ℝ} {g : (Fin n → Bool) → Bool}
    (hd_low : 2 ^ (n - ℓ) ≤ funcDist f (boolToRealFn g)) :
    (((Finset.univ : Finset (Fin q → Fin n → Bool)).filter fun xs ↦
        ∀ i : Fin q, boolToRealFn g (xs i) = f (xs i)).card : ℝ) / ((2 : ℝ) ^ n) ^ q ≤
      (2 : ℝ) ^ (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ) := by
  classical
  let agree : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x ↦ boolToRealFn g x = f x
  let disagree : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x ↦ f x ≠ boolToRealFn g x
  have hpart : agree.card + disagree.card = 2 ^ n := by
    have hdisj : Disjoint agree disagree := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact h2 h1.symm
    have hunion : agree ∪ disagree = Finset.univ := by
      ext x
      simp only [agree, disagree, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact eq_or_ne (boolToRealFn g x) (f x) |>.imp id Ne.symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hagree_le : agree.card ≤ 2 ^ n - 2 ^ (n - ℓ) := by
    have hd_eq : disagree.card = funcDist f (boolToRealFn g) := (funcDist_eq_card _ _).symm
    omega
  have hxs_card :
      ((Finset.univ : Finset (Fin q → Fin n → Bool)).filter fun xs ↦
          ∀ i : Fin q, boolToRealFn g (xs i) = f (xs i)).card = agree.card ^ q := by
    have heq :
        ((Finset.univ : Finset (Fin q → Fin n → Bool)).filter fun xs ↦
            ∀ i : Fin q, boolToRealFn g (xs i) = f (xs i)) =
          Fintype.piFinset fun _ : Fin q ↦ agree := by
      ext xs
      simp [agree, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]
    simp
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hsub_le : (2 : ℝ) ^ (n - ℓ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n ℓ)
  have hfrac_le : (agree.card : ℝ) / (2 : ℝ) ^ n ≤ 1 - 1 / (2 : ℝ) ^ ℓ := by
    have h1 : (agree.card : ℝ) ≤ (2 : ℝ) ^ n - (2 : ℝ) ^ (n - ℓ) := by
      have hle_nat : 2 ^ (n - ℓ) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n ℓ)
      have hcast : ((2 ^ n - 2 ^ (n - ℓ) : ℕ) : ℝ) = (2 : ℝ) ^ n - (2 : ℝ) ^ (n - ℓ) := by
        rw [Nat.cast_sub hle_nat]
        push_cast
        rfl
      exact (Nat.cast_le.mpr hagree_le).trans_eq hcast
    have hratio : (2 : ℝ) ^ (n - ℓ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ ℓ := by
      have hmul : (2 : ℝ) ^ (n - ℓ) * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hℓn]
      rw [div_eq_div_iff h2n_pos.ne' h2l_pos.ne', one_mul, hmul]
    calc (agree.card : ℝ) / (2 : ℝ) ^ n
        ≤ ((2 : ℝ) ^ n - (2 : ℝ) ^ (n - ℓ)) / (2 : ℝ) ^ n := by gcongr
      _ = 1 - (2 : ℝ) ^ (n - ℓ) / (2 : ℝ) ^ n := by
          rw [sub_div, div_self h2n_pos.ne']
      _ = 1 - 1 / (2 : ℝ) ^ ℓ := by rw [hratio]
  have hbase_nn : 0 ≤ (agree.card : ℝ) / (2 : ℝ) ^ n := by positivity
  have hexp_bound : 1 - 1 / (2 : ℝ) ^ ℓ ≤ Real.exp (-(1 / (2 : ℝ) ^ ℓ)) := by
    linarith [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ ℓ))]
  have hpow_le : ((agree.card : ℝ) / (2 : ℝ) ^ n) ^ q ≤
      Real.exp (-((q : ℝ) / (2 : ℝ) ^ ℓ)) := by
    calc ((agree.card : ℝ) / (2 : ℝ) ^ n) ^ q
        ≤ (Real.exp (-(1 / (2 : ℝ) ^ ℓ))) ^ q :=
          pow_le_pow_left₀ hbase_nn (hfrac_le.trans hexp_bound) q
      _ = Real.exp ((q : ℝ) * (-(1 / (2 : ℝ) ^ ℓ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((q : ℝ) / (2 : ℝ) ^ ℓ)) := by ring_nf
  have hrpow_eq : Real.exp (-((q : ℝ) / (2 : ℝ) ^ ℓ)) =
      (2 : ℝ) ^ (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hlog2_ne : Real.log 2 ≠ 0 := log_two_pos.ne'
    field_simp
  rw [hxs_card, Nat.cast_pow, ← div_pow]
  exact hpow_le.trans_eq hrpow_eq

/-- **Theorem 3.5 (explicit constants `C = 2000`, `c = 94`)**: for `1 ≤ n`, `2 ≤ k`, any
`k`-Fourier-sparse function `f : 𝔽₂ⁿ → ℝ`, and `q ≥ 2000 · n · k · log₂ k`, the probability over
`q` uniform independent samples that some `k`-Fourier-sparse Boolean function `g ≠ f` agrees with
`f` on all `q` samples is at most `2 ^ (-94 · n · log₂ k)`. -/
theorem thm_3_5_learning_elimination_explicit {n k q : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k)
    {f : (Fin n → Bool) → ℝ} (hf : IsFourierSparse k f)
    (hq : (2000 : ℝ) * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) ≤ (q : ℝ)) :
    (((Finset.univ : Finset (Fin q → Fin n → Bool)).filter fun xs ↦
        ∃ g ∈ sparseBooleanFns n k,
          boolToRealFn g ≠ f ∧ ∀ i : Fin q, boolToRealFn g (xs i) = f (xs i)).card : ℝ) /
      ((2 : ℝ) ^ n) ^ q ≤
      (2 : ℝ) ^ (-(94 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ)) := by
  classical
  let L := Finset.Icc 1 (min n (Nat.log 2 k + 2))
  let bucket : ℕ → Finset ((Fin n → Bool) → Bool) := fun ℓ ↦
    (listDecodingBall k (2 ^ (n - ℓ + 1)) f).filter fun g ↦
      boolToRealFn g ≠ f ∧ 2 ^ (n - ℓ) ≤ funcDist f (boolToRealFn g)
  let bad : Finset (Fin q → Fin n → Bool) :=
    Finset.univ.filter fun xs ↦
      ∃ g ∈ sparseBooleanFns n k,
        boolToRealFn g ≠ f ∧ ∀ i : Fin q, boolToRealFn g (xs i) = f (xs i)
  let badFor (g : (Fin n → Bool) → Bool) : Finset (Fin q → Fin n → Bool) :=
    Finset.univ.filter fun xs ↦ ∀ i : Fin q, boolToRealFn g (xs i) = f (xs i)
  have hbad_sub : bad ⊆ L.biUnion fun ℓ ↦ (bucket ℓ).biUnion badFor := by
    intro xs hxs
    rw [Finset.mem_filter] at hxs
    obtain ⟨g, hg, hne, hagree⟩ := hxs.2
    let m := Nat.log 2 (funcDist f (boolToRealFn g))
    let ℓ := if m = n then 1 else n - m
    obtain ⟨hℓL, hlow, hhigh⟩ := bucket_bounds hn hf hg hne
    rw [Finset.mem_biUnion]
    refine ⟨ℓ, hℓL, Finset.mem_biUnion.mpr ⟨g, ?_, ?_⟩⟩
    · rw [Finset.mem_filter, mem_listDecodingBall]
      exact ⟨⟨mem_sparseBooleanFns.mp hg, hhigh⟩, hne, hlow⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ xs, hagree⟩
  have h2nq_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ q := by positivity
  have hprob_le : (bad.card : ℝ) / ((2 : ℝ) ^ n) ^ q ≤
      ∑ ℓ ∈ L, ∑ g ∈ bucket ℓ, ((badFor g).card : ℝ) / ((2 : ℝ) ^ n) ^ q := by
    have hcard_le : bad.card ≤ ∑ ℓ ∈ L, ∑ g ∈ bucket ℓ, (badFor g).card := by
      calc bad.card
          ≤ (L.biUnion fun ℓ ↦ (bucket ℓ).biUnion badFor).card := Finset.card_le_card hbad_sub
        _ ≤ ∑ ℓ ∈ L, ((bucket ℓ).biUnion badFor).card := Finset.card_biUnion_le
        _ ≤ ∑ ℓ ∈ L, ∑ g ∈ bucket ℓ, (badFor g).card :=
            Finset.sum_le_sum fun ℓ _ ↦ Finset.card_biUnion_le
    have hcast : (bad.card : ℝ) ≤ ∑ ℓ ∈ L, ∑ g ∈ bucket ℓ, ((badFor g).card : ℝ) := by
      exact_mod_cast hcard_le
    rw [div_le_iff₀ h2nq_pos]
    calc (bad.card : ℝ)
        ≤ ∑ ℓ ∈ L, ∑ g ∈ bucket ℓ, ((badFor g).card : ℝ) := hcast
      _ = ∑ ℓ ∈ L, ∑ g ∈ bucket ℓ, (((badFor g).card : ℝ) / ((2 : ℝ) ^ n) ^ q) *
            ((2 : ℝ) ^ n) ^ q := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
          rw [div_mul_cancel₀ _ h2nq_pos.ne']
      _ = (∑ ℓ ∈ L, ∑ g ∈ bucket ℓ, ((badFor g).card : ℝ) / ((2 : ℝ) ^ n) ^ q) *
            ((2 : ℝ) ^ n) ^ q := by
          simp_rw [← Finset.sum_mul]
  have hlogb_ge : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := logb_two_ge_one_lr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hbucket_bound : ∀ ℓ ∈ L,
      ∑ g ∈ bucket ℓ, ((badFor g).card : ℝ) / ((2 : ℝ) ^ n) ^ q ≤
        (2 : ℝ) ^ (-(96 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ)) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have hℓn : ℓ ≤ n := hℓ.2.trans (min_le_left _ _)
    have hℓlog : ℓ ≤ Nat.log 2 k + 2 := hℓ.2.trans (min_le_right _ _)
    have h2l_le : (2 : ℝ) ^ ℓ ≤ 4 * (k : ℝ) := by
      have h1 : 2 ^ ℓ ≤ 2 ^ (Nat.log 2 k + 2) := Nat.pow_le_pow_right (by norm_num) hℓlog
      have h2 : 2 ^ (Nat.log 2 k + 2) = 4 * 2 ^ Nat.log 2 k := by
        rw [pow_add]
        ring
      have h3 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
      have hnat : 2 ^ ℓ ≤ 4 * k := h1.trans (h2.le.trans (Nat.mul_le_mul_left 4 h3))
      exact_mod_cast hnat
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hterm : ∀ g ∈ bucket ℓ,
        ((badFor g).card : ℝ) / ((2 : ℝ) ^ n) ^ q ≤
          (2 : ℝ) ^ (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      exact single_fn_agree_prob_le hℓn hg.2.2
    have hsum_le :
        ∑ g ∈ bucket ℓ, ((badFor g).card : ℝ) / ((2 : ℝ) ^ n) ^ q ≤
          ((bucket ℓ).card : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ) := by
      calc ∑ g ∈ bucket ℓ, ((badFor g).card : ℝ) / ((2 : ℝ) ^ n) ^ q
          ≤ ∑ _g ∈ bucket ℓ, (2 : ℝ) ^ (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ) :=
            Finset.sum_le_sum hterm
        _ = ((bucket ℓ).card : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ) := by
            simp
    have hcard_ball : ((bucket ℓ).card : ℝ) ≤
        (2 : ℝ) ^ (1616 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ ℓ) := by
      have hsub : bucket ℓ ⊆ listDecodingBall k (2 ^ (n - ℓ + 1)) f := Finset.filter_subset _ _
      have hc1 : ((bucket ℓ).card : ℝ) ≤
          ((listDecodingBall k (2 ^ (n - ℓ + 1)) f).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hc2 := thm_1_1_list_decoding_explicit (d := 2 ^ (n - ℓ + 1)) f hn hk
      have hpow_eq : ((2 ^ (n - ℓ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n = 2 / (2 : ℝ) ^ ℓ := by
        have hmul : (2 : ℝ) ^ (n - ℓ + 1) * (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ n := by
          rw [← pow_add, show n - ℓ + 1 + ℓ = n + 1 by omega, pow_succ']
        have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
        push_cast
        rw [div_eq_div_iff h2n_ne h2l_pos.ne', hmul]
      have hexp_eq :
          808 * (n : ℝ) * ((2 ^ (n - ℓ + 1) : ℕ) : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) /
              (2 : ℝ) ^ n =
            1616 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ ℓ := by
        calc 808 * (n : ℝ) * ((2 ^ (n - ℓ + 1) : ℕ) : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) /
                (2 : ℝ) ^ n
            = 808 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) *
                (((2 ^ (n - ℓ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by ring
          _ = 808 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) * (2 / (2 : ℝ) ^ ℓ) := by
              rw [hpow_eq]
          _ = 1616 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ ℓ := by ring
      rw [hexp_eq] at hc2
      exact hc1.trans hc2
    have hprod_le :
        ((bucket ℓ).card : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ) ≤
          (2 : ℝ) ^ ((1616 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) - (q : ℝ) / Real.log 2) /
            (2 : ℝ) ^ ℓ) := by
      have hrpow_pos : 0 ≤ (2 : ℝ) ^ (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ) := by positivity
      calc ((bucket ℓ).card : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ)
          ≤ (2 : ℝ) ^ (1616 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ ℓ) *
              (2 : ℝ) ^ (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ) :=
            mul_le_mul_of_nonneg_right hcard_ball hrpow_pos
        _ = (2 : ℝ) ^ (1616 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ ℓ +
              (-((q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ)) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ = (2 : ℝ) ^ ((1616 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) -
              (q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ) := by
            congr 1
            ring
    have hq_div : (2000 : ℝ) * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) ≤ (q : ℝ) / Real.log 2 := by
      have hlog1 : Real.log 2 ≤ 1 := by linarith [log_two_le_three_fourths_lr]
      have h1 : (q : ℝ) ≤ (q : ℝ) / Real.log 2 :=
        le_div_iff₀ log_two_pos |>.mpr (mul_le_of_le_one_right (Nat.cast_nonneg q) hlog1)
      linarith
    have hexp_le :
        (1616 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) - (q : ℝ) / Real.log 2) / (2 : ℝ) ^ ℓ ≤
          -(96 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ) := by
      have hnum : 1616 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) - (q : ℝ) / Real.log 2 ≤
          -384 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) := by linarith
      have h1 : (1616 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) - (q : ℝ) / Real.log 2) /
            (2 : ℝ) ^ ℓ ≤
          (-384 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ)) / (2 : ℝ) ^ ℓ :=
        div_le_div_of_nonneg_right hnum h2l_pos.le
      have h2 : (-384 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ)) / (2 : ℝ) ^ ℓ ≤
          (-384 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ)) / (4 * (k : ℝ)) := by
        rw [div_le_div_iff₀ h2l_pos (by positivity)]
        have hpos_prod : 0 ≤ 384 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) := by positivity
        nlinarith
      have h3 : (-384 * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ)) / (4 * (k : ℝ)) =
          -(96 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ) := by
        field_simp [hk_pos.ne']
        ring
      linarith
    exact (hsum_le.trans hprod_le).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
  have hL_card : (L.card : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (k : ℝ)) := by
    have hL_le : L.card ≤ Nat.log 2 k + 2 := by
      rw [Nat.card_Icc]
      have hmin : min n (Nat.log 2 k + 2) ≤ Nat.log 2 k + 2 := min_le_right _ _
      omega
    have hm1 : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) hk
    have hpow_nat : Nat.log 2 k + 2 ≤ 2 ^ (2 * Nat.log 2 k) := natLog_add_two_le_pow _ hm1
    have hcast : (L.card : ℝ) ≤ (2 : ℝ) ^ ((2 * Nat.log 2 k : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hL_le.trans hpow_nat
    have hexp : ((2 * Nat.log 2 k : ℕ) : ℝ) ≤ 2 * (n : ℝ) * Real.logb 2 (k : ℝ) := by
      push_cast
      have hnl := natLog_le_logb (by omega : 1 ≤ k)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2m : (Nat.log 2 k : ℝ) ≤ (n : ℝ) * Real.logb 2 (k : ℝ) := by nlinarith
      linarith
    exact hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  calc (bad.card : ℝ) / ((2 : ℝ) ^ n) ^ q
      ≤ ∑ ℓ ∈ L, ∑ g ∈ bucket ℓ, ((badFor g).card : ℝ) / ((2 : ℝ) ^ n) ^ q := hprob_le
    _ ≤ ∑ _ℓ ∈ L, (2 : ℝ) ^ (-(96 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ)) :=
        Finset.sum_le_sum hbucket_bound
    _ = (L.card : ℝ) * (2 : ℝ) ^ (-(96 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ)) := by simp
    _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (k : ℝ)) *
          (2 : ℝ) ^ (-(96 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hL_card (by positivity)
    _ = (2 : ℝ) ^ (-(94 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring

/-- **Theorem 3.5**: existential universal-constant form matching Haviv–Regev (CCC 2015),
Theorem 3.5. -/
theorem thm_3_5_learning_elimination :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {n k : ℕ}, 1 ≤ n → 1 < k → k ≤ 2 ^ n →
    ∀ {q : ℕ}, C * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) ≤ (q : ℝ) →
    ∀ {f : (Fin n → Bool) → ℝ}, IsFourierSparse k f →
      (((Finset.univ : Finset (Fin q → Fin n → Bool)).filter fun xs ↦
          ∃ g ∈ sparseBooleanFns n k,
            boolToRealFn g ≠ f ∧ ∀ i : Fin q, boolToRealFn g (xs i) = f (xs i)).card : ℝ) /
        ((2 : ℝ) ^ n) ^ q ≤
        (2 : ℝ) ^ (-c * (n : ℝ) * Real.logb 2 (k : ℝ)) :=
  ⟨2000, 94, by norm_num, by norm_num, fun hn hk _ _ hq _ hf ↦
    thm_3_5_learning_elimination_explicit hn hk hf hq⟩

/-! ### Corollary 3.6 and Corollary 1.2: Learning upper bound -/

/-- Deterministic sample-based learning algorithm that outputs an arbitrary `k`-Fourier-sparse
Boolean function consistent with all `q` observed samples `(xs, ys)` if one exists. -/
noncomputable def eliminationLearner (n k q : ℕ) : SampleLearner n q Unit where
  coins := PMF.pure ()
  predict _ xs ys :=
    if h : ∃ g ∈ sparseBooleanFns n k, ∀ i : Fin q, boolToRealFn g (xs i) = ys i
    then Classical.choose h
    else fun _ ↦ false

private theorem eliminationLearner_successProb_ge {n k q : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hq : (2000 : ℝ) * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) ≤ (q : ℝ))
    (g : (Fin n → Bool) → Bool) (hg : IsFourierSparse k (boolToRealFn g)) :
    1 - (2 : ℝ) ^ (-(94 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ)) ≤
      (eliminationLearner n k q).successProb g := by
  classical
  let A := eliminationLearner n k q
  let bad : Finset (Fin q → Fin n → Bool) :=
    Finset.univ.filter fun xs ↦
      ∃ g' ∈ sparseBooleanFns n k,
        boolToRealFn g' ≠ boolToRealFn g ∧
        ∀ i : Fin q, boolToRealFn g' (xs i) = boolToRealFn g (xs i)
  let good : Finset (Fin q → Fin n → Bool) :=
    Finset.univ.filter fun xs ↦
      A.predict () xs (fun i ↦ boolToRealFn g (xs i)) = g
  have hcompl_sub : Finset.univ \ bad ⊆ good := by
    intro xs hxs
    rw [Finset.mem_sdiff, Finset.mem_filter] at hxs
    have hnot : ¬ (∃ g' ∈ sparseBooleanFns n k,
        boolToRealFn g' ≠ boolToRealFn g ∧
        ∀ i : Fin q, boolToRealFn g' (xs i) = boolToRealFn g (xs i)) := fun h ↦
      hxs.2 ⟨Finset.mem_univ xs, h⟩
    have hex : ∃ g' ∈ sparseBooleanFns n k,
        ∀ i : Fin q, boolToRealFn g' (xs i) = boolToRealFn g (xs i) :=
      ⟨g, mem_sparseBooleanFns.mpr hg, fun _ ↦ rfl⟩
    have hpred : A.predict () xs (fun i ↦ boolToRealFn g (xs i)) = Classical.choose hex := by
      simp only [A, eliminationLearner, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have hreal_eq : boolToRealFn (Classical.choose hex) = boolToRealFn g := by
      by_contra hne
      exact hnot ⟨Classical.choose hex, hspec.1, hne, hspec.2⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ xs, hpred.trans (boolToRealFn_injective hreal_eq)⟩
  have hcard_ge : 2 ^ (n * q) - bad.card ≤ good.card := by
    have h1 : (Finset.univ \ bad).card ≤ good.card := Finset.card_le_card hcompl_sub
    have h2 : (Finset.univ : Finset (Fin q → Fin n → Bool)).card = 2 ^ (n * q) := by
      simp [Fintype.card_bool, pow_mul]
    have h3 : (Finset.univ \ bad).card = 2 ^ (n * q) - bad.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, h2]
    omega
  have h2nq_eq : ((2 ^ (n * q) : ℕ) : ℝ) = ((2 : ℝ) ^ n) ^ q := by
    push_cast
    rw [← pow_mul]
  have h2nq_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ q := by positivity
  have hprob_eq : A.successProb g = (good.card : ℝ) / ((2 : ℝ) ^ n) ^ q := by
    rw [A.successProb_eq_sum g]
    simp [A, eliminationLearner, good]
  have hbad_le := thm_3_5_learning_elimination_explicit hn hk hg hq
  have hgood_real : ((2 : ℝ) ^ n) ^ q - (bad.card : ℝ) ≤ (good.card : ℝ) := by
    have hbad_le_tot : bad.card ≤ 2 ^ (n * q) := by
      have htot : (Finset.univ : Finset (Fin q → Fin n → Bool)).card = 2 ^ (n * q) := by
        simp [Fintype.card_bool, pow_mul]
      exact (Finset.card_le_univ bad).trans_eq htot
    have hcast : ((2 ^ (n * q) - bad.card : ℕ) : ℝ) = ((2 : ℝ) ^ n) ^ q - (bad.card : ℝ) := by
      rw [Nat.cast_sub hbad_le_tot, h2nq_eq]
    exact hcast ▸ (Nat.cast_le.mpr hcard_ge)
  rw [hprob_eq, le_div_iff₀ h2nq_pos]
  have hbad_mul : (bad.card : ℝ) ≤
      (2 : ℝ) ^ (-(94 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ)) * ((2 : ℝ) ^ n) ^ q :=
    (div_le_iff₀ h2nq_pos).mp hbad_le
  linarith

/-- **Corollary 3.6 (explicit constants)**: for `1 ≤ n`, `2 ≤ k`, and
`q = Nat.ceil (2000 · n · k · log₂ k)`, `eliminationLearner n k q` learns every `k`-Fourier-sparse
Boolean function with probability at least `1 - 2 ^ (-94 · n · log₂ k)`. -/
theorem cor_3_6_learning_upper_bound_explicit {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    let q := Nat.ceil ((2000 : ℝ) * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ))
    (q : ℝ) ≤ (2001 : ℝ) * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) ∧
    ∀ g : (Fin n → Bool) → Bool, IsFourierSparse k (boolToRealFn g) →
      1 - (2 : ℝ) ^ (-(94 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ)) ≤
        (eliminationLearner n k q).successProb g := by
  intro q
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := logb_two_ge_one_lr hk
  have hnk : (2 : ℝ) ≤ (n : ℝ) * (k : ℝ) := by nlinarith
  have hunit : (1 : ℝ) ≤ (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) := by nlinarith
  have hq_le : (q : ℝ) ≤ (2001 : ℝ) * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) := by
    have hceil : (q : ℝ) < (2000 : ℝ) * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  exact ⟨hq_le, fun g hg ↦
    eliminationLearner_successProb_ge hn hk (Nat.le_ceil _) g hg⟩

/-- **Corollary 3.6**: for all `1 ≤ n` and `1 ≤ k ≤ 2 ^ n`, `k`-Fourier-sparse Boolean functions
can be learned from `O(n · k · log k)` uniform random samples with success probability
`1 - 2 ^ (-Ω(n · log k))`. -/
theorem cor_3_6_learning_upper_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k → k ≤ 2 ^ n →
      ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) ∧
      ∃ (R : Type) (_ : Fintype R) (A : SampleLearner n q R),
        ∀ g : (Fin n → Bool) → Bool, IsFourierSparse k (boolToRealFn g) →
          1 - (2 : ℝ) ^ (-c * (n : ℝ) * Real.logb 2 (k : ℝ)) ≤ A.successProb g := by
  refine ⟨2001, 94, by norm_num, by norm_num, fun n k hn hk _ ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨0, by simp, Unit, inferInstance, eliminationLearner n 1 0, fun g _ ↦ ?_⟩
    simp only [Nat.cast_one, Real.logb_one, mul_zero, Real.rpow_zero, sub_self]
    rw [SampleLearner.successProb_eq_sum]
    exact Finset.sum_nonneg fun r _ ↦
      div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (by positivity)
  · obtain ⟨hq_le, hsucc⟩ := cor_3_6_learning_upper_bound_explicit hn hk2
    exact ⟨_, hq_le, Unit, inferInstance, eliminationLearner n k _, hsucc⟩

/-- **Corollary 1.2**: `O(n · k · log k)` uniform and independent random samples suffice to learn
the class of `k`-Fourier-sparse Boolean functions on `n` variables with constant success
probability `2 / 3` (for `1 ≤ n` and `2 ≤ k ≤ 2 ^ n`). -/
theorem cor_1_2_learning_sample_complexity :
    ∃ C : ℝ, 0 < C ∧
    ∀ (n k : ℕ), 1 ≤ n → 2 ≤ k → k ≤ 2 ^ n →
      ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) ∧
      ∃ (R : Type) (_ : Fintype R) (A : SampleLearner n q R),
        ∀ g : (Fin n → Bool) → Bool, IsFourierSparse k (boolToRealFn g) →
          (2 / 3 : ℝ) ≤ A.successProb g := by
  refine ⟨2001, by norm_num, fun n k hn hk _ ↦ ?_⟩
  obtain ⟨hq_le, hsucc⟩ := cor_3_6_learning_upper_bound_explicit hn hk
  refine ⟨_, hq_le, Unit, inferInstance, eliminationLearner n k _, fun g hg ↦ ?_⟩
  have h1 := hsucc g hg
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := logb_two_ge_one_lr hk
  have hexp : -(94 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ) ≤ (-3 : ℝ) := by nlinarith
  have hpow : (2 : ℝ) ^ (-(94 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ)) ≤ (1 / 3 : ℝ) := by
    calc (2 : ℝ) ^ (-(94 : ℝ) * (n : ℝ) * Real.logb 2 (k : ℝ))
        ≤ (2 : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 / 8 := by
          rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          norm_num
      _ ≤ 1 / 3 := by norm_num
  linarith

/-! ### Theorem 3.7: Case-1 counterexample at `k = 1` and sharp lower bound for `2 ≤ k` -/

/-- Every `1`-Fourier-sparse Boolean function `g : 𝔽₂ⁿ → {0, 1}` is constant. -/
theorem isConst_of_isFourierSparse_one {n : ℕ} {g : (Fin n → Bool) → Bool}
    (hg : IsFourierSparse 1 (boolToRealFn g)) : ∃ b : Bool, g = fun _ ↦ b := by
  let f : (Fin n → Bool) → ℝ := boolToRealFn g
  have hsp : (fourierSupport f).card ≤ 1 := isFourierSparse_iff.mp hg
  have hzero : ∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff f S = 0 := by
    by_cases h0 : ∅ ∈ fourierSupport f
    · intro S hSne
      by_contra hS
      have hSm : S ∈ fourierSupport f := mem_fourierSupport.mpr hS
      exact hSne (Finset.card_le_one.mp hsp S hSm ∅ h0)
    · have hc0 : fourierCoeff f ∅ = 0 := by
        rw [mem_fourierSupport, not_not] at h0
        exact h0
      have hsq : ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 = fourierCoeff f ∅ := by
        rw [← expect_sq_eq_sum_fourierCoeff_sq, fourierCoeff_empty]
        congr 1
        ext x
        dsimp only [f]
        rw [boolToRealFn_apply]
        cases g x <;> norm_num
      rw [hc0] at hsq
      intro S _
      have hle : fourierCoeff f S ^ 2 ≤ 0 := by
        rw [← hsq]
        exact Finset.single_le_sum (fun T _ ↦ sq_nonneg (fourierCoeff f T)) (Finset.mem_univ S)
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hconst : ∀ x : Fin n → Bool, f x = f (fun _ ↦ false) := by
    have hval : ∀ x : Fin n → Bool, f x = fourierCoeff f ∅ := fun x ↦ by
      rw [← sum_fourierCoeff_mul_chi f x]
      calc ∑ S : Finset (Fin n), fourierCoeff f S * chi ℝ S x
          = fourierCoeff f ∅ * chi ℝ ∅ x := by
            refine Finset.sum_eq_single ∅ (fun S _ hSne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
            simp [hzero S hSne]
        _ = fourierCoeff f ∅ := by simp [chi_empty]
    intro x
    rw [hval x, hval (fun _ ↦ false)]
  refine ⟨g (fun _ ↦ false), funext fun x ↦ ?_⟩
  have hx := hconst x
  dsimp only [f] at hx
  rw [boolToRealFn_apply, boolToRealFn_apply] at hx
  cases hgx : g x <;> cases hg0 : g (fun _ ↦ false) <;> simp [hgx, hg0] at hx ⊢

/-- **Case-1 counterexample to Theorem 3.7 at `k = 1`**: for every `c > 0` and `p ≤ 1`, there
exists `n ≥ 1` and a `1`-sample learner achieving success probability at least `p` on all
`1`-Fourier-sparse Boolean functions while `1 < c · (1 · (n - log₂ 1))`. -/
theorem thm_3_7_counterexample_k_one :
    ∀ (c p : ℝ), 0 < c → p ≤ 1 →
      ∃ (n : ℕ) (A : SampleLearner n 1 Unit),
        1 ≤ n ∧
        (∀ g : (Fin n → Bool) → Bool,
          IsFourierSparse 1 (boolToRealFn g) → p ≤ A.successProb g) ∧
        (1 : ℝ) < c * ((1 : ℝ) * ((n : ℝ) - Real.logb 2 (1 : ℝ))) := by
  intro c p hc hp
  let n : ℕ := max 1 (Nat.floor (1 / c) + 1)
  let A : SampleLearner n 1 Unit :=
    { coins := PMF.pure ()
      predict := fun _ _ ys _ ↦ decide (ys 0 = 1) }
  refine ⟨n, A, le_max_left _ _, fun g hg ↦ ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := isConst_of_isFourierSparse_one hg
    have hprob : A.successProb (fun _ ↦ b) = 1 := by
      rw [A.successProb_eq_sum]
      simp only [Fintype.sum_unique]
      have hfilt :
          (Finset.univ.filter fun xs : Fin 1 → Fin n → Bool ↦
            A.predict () xs (fun i ↦ boolToRealFn (fun _ ↦ b) (xs i)) = fun _ ↦ b) =
            Finset.univ := by
        ext xs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        funext _
        simp only [A, boolToRealFn_apply]
        cases b <;> simp
      change (A.coins ()).toReal * _ / _ = 1
      rw [hfilt, Finset.card_univ, Fintype.card_fun]
      simp [A, Fintype.card_bool]
    linarith
  · have hlt : 1 / c < (n : ℝ) := by
      have h1 : 1 / c < (Nat.floor (1 / c) + 1 : ℕ) := by
        have := Nat.lt_floor_add_one (1 / c)
        exact_mod_cast this
      have h2 : ((Nat.floor (1 / c) + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hmul : 1 < c * (n : ℝ) := (div_lt_iff₀ hc).mp hlt |>.trans_eq (mul_comm _ _)
    simpa using hmul

private noncomputable def flatIndicatorBool {n : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (x : Fin n → Bool) : Bool :=
  by classical exact decide (bitStringZModEquiv x ∈ V)

private theorem boolToRealFn_flatIndicatorBool {n : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    boolToRealFn (flatIndicatorBool V) = affineIndicator V := by
  classical
  funext x
  rw [boolToRealFn_apply, affineIndicator_apply]
  dsimp only [flatIndicatorBool]
  by_cases hx : bitStringZModEquiv x ∈ V <;> simp [hx]

private theorem flatIndicatorBool_injective {n : ℕ} :
    Function.Injective (flatIndicatorBool (n := n)) := by
  classical
  intro V₁ V₂ h
  ext v
  have hx := congrFun h (bitStringZModEquiv.symm v)
  simp only [flatIndicatorBool, Equiv.apply_symm_apply, decide_eq_decide] at hx
  exact hx

private theorem card_subsets_le_sum_choose (q T : ℕ) :
    ((Finset.univ : Finset (Finset (Fin q))).filter fun S ↦ S.card ≤ T).card ≤
      ∑ j ∈ Finset.range (min T q + 1), q.choose j := by
  have hsub :
      ((Finset.univ : Finset (Finset (Fin q))).filter fun S ↦ S.card ≤ T) ⊆
        (Finset.range (min T q + 1)).biUnion fun j ↦
          (Finset.univ : Finset (Fin q)).powersetCard j := by
    intro S hS
    rw [Finset.mem_filter] at hS
    have hSq : S.card ≤ q := by simpa using S.card_le_univ
    rw [Finset.mem_biUnion]
    refine ⟨S.card, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ S, rfl⟩
  calc ((Finset.univ : Finset (Finset (Fin q))).filter fun S ↦ S.card ≤ T).card
      ≤ ((Finset.range (min T q + 1)).biUnion fun j ↦
          (Finset.univ : Finset (Fin q)).powersetCard j).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (min T q + 1),
          ((Finset.univ : Finset (Fin q)).powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (min T q + 1), q.choose j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp

private theorem exists_good_sample_flat_set {n k q m : ℕ} {R : Type*} [Fintype R]
    (hm : m ≤ n) (hmk : 2 ^ m ≤ k) (A : SampleLearner n q R)
    (hA : ∀ g : (Fin n → Bool) → Bool, IsFourierSparse k (boolToRealFn g) →
      (2 / 3 : ℝ) ≤ A.successProb g) :
    ∃ (r₀ : R) (xs₀ : Fin q → Fin n → Bool),
      by classical
         exact (2 / 3 : ℝ) *
             ((AffineSubspace.flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)).card : ℝ) ≤
           (((AffineSubspace.flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)).filter fun V ↦
             A.predict r₀ xs₀ (fun i ↦ boolToRealFn (flatIndicatorBool V) (xs₀ i)) =
               flatIndicatorBool V).card : ℝ) := by
  classical
  let ℱ := AffineSubspace.flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)
  have havg : (2 / 3 : ℝ) * (ℱ.card : ℝ) ≤
      ∑ V ∈ ℱ, A.successProb (flatIndicatorBool V) := by
    calc (2 / 3 : ℝ) * (ℱ.card : ℝ)
        = ∑ _V ∈ ℱ, (2 / 3 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ V ∈ ℱ, A.successProb (flatIndicatorBool V) := by
          refine Finset.sum_le_sum fun V hV ↦ hA _ ?_
          have hflat := AffineSubspace.mem_flatFinset.mp hV
          rw [boolToRealFn_flatIndicatorBool]
          have hcodim : n - Module.finrank (ZMod 2) V.direction = m := by
            rw [hflat.finrank_direction]
            omega
          exact (claim_2_4_affineIndicator_fourierSparse V hflat.nonempty hcodim).mono hmk
  let goodAt (r : R) (xs : Fin q → Fin n → Bool) :=
    ℱ.filter fun V ↦
      A.predict r xs (fun i ↦ boolToRealFn (flatIndicatorBool V) (xs i)) = flatIndicatorBool V
  have h2nq_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ q := by positivity
  let w (r : R) (_xs : Fin q → Fin n → Bool) : ℝ := (A.coins r).toReal / ((2 : ℝ) ^ n) ^ q
  have hw_sum : ∑ r : R, ∑ xs : Fin q → Fin n → Bool, w r xs = 1 := by
    have hsum_coins : ∑ r : R, (A.coins r).toReal = 1 := by
      have h1 : ∑ r : R, A.coins r = 1 := by simpa [tsum_fintype] using A.coins.tsum_coe
      have hne : ∀ r ∈ (Finset.univ : Finset R), A.coins r ≠ ⊤ := fun r _ ↦ A.coins.apply_ne_top r
      rw [← ENNReal.toReal_sum hne, h1, ENNReal.toReal_one]
    have hcard_xs : (Finset.univ : Finset (Fin q → Fin n → Bool)).card = 2 ^ (n * q) := by
      simp [Fintype.card_bool, pow_mul]
    calc ∑ r : R, ∑ _xs : Fin q → Fin n → Bool, (A.coins r).toReal / ((2 : ℝ) ^ n) ^ q
        = ∑ r : R, ((2 : ℝ) ^ n) ^ q * ((A.coins r).toReal / ((2 : ℝ) ^ n) ^ q) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_const, hcard_xs, nsmul_eq_mul]
          push_cast
          rw [← pow_mul]
      _ = ∑ r : R, (A.coins r).toReal := by
          refine Finset.sum_congr rfl fun r _ ↦ mul_div_cancel₀ _ h2nq_pos.ne'
      _ = 1 := hsum_coins
  have hfubini :
      ∑ V ∈ ℱ, A.successProb (flatIndicatorBool V) =
        ∑ r : R, ∑ xs : Fin q → Fin n → Bool, w r xs * ((goodAt r xs).card : ℝ) := by
    have hexp : ∀ V ∈ ℱ, A.successProb (flatIndicatorBool V) =
        ∑ r : R, ∑ xs : Fin q → Fin n → Bool,
          if V ∈ goodAt r xs then w r xs else 0 := by
      intro V hV
      rw [A.successProb_eq_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun xs _ ↦ ?_
      by_cases hpred :
          A.predict r xs (fun i ↦ boolToRealFn (flatIndicatorBool V) (xs i)) =
            flatIndicatorBool V
      · have hmem : V ∈ goodAt r xs := Finset.mem_filter.mpr ⟨hV, hpred⟩
        simp [hpred, hmem, w]
      · have hnot : V ∉ goodAt r xs := fun hm ↦ hpred (Finset.mem_filter.mp hm).2
        simp [hpred, hnot]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    have hsum_V : ∑ V ∈ ℱ, (if V ∈ goodAt r xs then w r xs else 0) =
        ((goodAt r xs).card : ℝ) * w r xs := by
      rw [← Finset.sum_filter]
      have hfilt : ℱ.filter (· ∈ goodAt r xs) = goodAt r xs := by
        ext V
        simp only [Finset.mem_filter, goodAt]
        tauto
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_V, mul_comm]
  by_contra hall
  push Not at hall
  have hne0 : ∃ r₀ : R, (A.coins r₀).toReal ≠ 0 := by
    by_contra hz
    push Not at hz
    have hs0 : ∑ r : R, ∑ xs : Fin q → Fin n → Bool, w r xs = 0 :=
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun xs _ ↦ by simp [w, hz r]
    linarith [hw_sum]
  obtain ⟨r₀, hr₀⟩ := hne0
  have hw_pos : 0 < w r₀ (fun _ _ ↦ false) :=
    div_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr₀)) h2nq_pos
  have hw_nn : ∀ r xs, 0 ≤ w r xs := fun r _ ↦ div_nonneg ENNReal.toReal_nonneg h2nq_pos.le
  have hlt :
      ∑ r : R, ∑ xs : Fin q → Fin n → Bool, w r xs * ((goodAt r xs).card : ℝ) <
        ∑ r : R, ∑ xs : Fin q → Fin n → Bool, w r xs * ((2 / 3 : ℝ) * (ℱ.card : ℝ)) := by
    refine Finset.sum_lt_sum (fun r _ ↦ Finset.sum_le_sum fun xs _ ↦
      mul_le_mul_of_nonneg_left (le_of_lt (hall r xs)) (hw_nn r xs)) ?_
    refine ⟨r₀, Finset.mem_univ _, Finset.sum_lt_sum (fun xs _ ↦
      mul_le_mul_of_nonneg_left (le_of_lt (hall r₀ xs)) (hw_nn r₀ xs)) ?_⟩
    exact ⟨fun _ _ ↦ false, Finset.mem_univ _,
      mul_lt_mul_of_pos_left (hall r₀ (fun _ _ ↦ false)) hw_pos⟩
  have hconst :
      ∑ r : R, ∑ xs : Fin q → Fin n → Bool, w r xs * ((2 / 3 : ℝ) * (ℱ.card : ℝ)) =
        (2 / 3 : ℝ) * (ℱ.card : ℝ) := by
    simp_rw [← Finset.sum_mul, hw_sum, one_mul]
  linarith

private theorem card_many_ones_le {n q m : ℕ} (hm : m ≤ n) (xs₀ : Fin q → Fin n → Bool) :
    by classical
       exact (((AffineSubspace.flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)).filter fun V ↦
         6 * (q : ℝ) / (2 : ℝ) ^ m <
           ((Finset.univ.filter fun i : Fin q ↦
             bitStringZModEquiv (xs₀ i) ∈ V).card : ℝ)).card : ℝ) ≤
         (1 / 6 : ℝ) *
           ((AffineSubspace.flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)).card : ℝ) := by
  classical
  let ℱ := AffineSubspace.flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)
  let ones (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
    (Finset.univ.filter fun i : Fin q ↦ bitStringZModEquiv (xs₀ i) ∈ V).card
  have hℱ_card : ℱ.card = 2 ^ m * qBinom 2 n (n - m) := by
    have hc := AffineSubspace.card_flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)
    rw [Module.finrank_fin_fun, ZMod.card 2, show n - (n - m) = m by omega] at hc
    exact hc
  have hsum_ones : ∑ V ∈ ℱ, (ones V : ℝ) = (q : ℝ) * (ℱ.card : ℝ) / (2 : ℝ) ^ m := by
    have hnat : ∑ V ∈ ℱ, ones V = q * qBinom 2 n (n - m) := by
      calc ∑ V ∈ ℱ, ones V
          = ∑ V ∈ ℱ, ∑ i : Fin q, if bitStringZModEquiv (xs₀ i) ∈ V then 1 else 0 := by
            refine Finset.sum_congr rfl fun V _ ↦ ?_
            simp [ones]
        _ = ∑ i : Fin q, ∑ V ∈ ℱ, if bitStringZModEquiv (xs₀ i) ∈ V then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ i : Fin q, (ℱ.filter fun V ↦ bitStringZModEquiv (xs₀ i) ∈ V).card := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
        _ = ∑ _i : Fin q, qBinom 2 n (n - m) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hc := AffineSubspace.card_filter_mem_flatFinset (F := ZMod 2)
              (V := Fin n → ZMod 2) (bitStringZModEquiv (xs₀ i)) (n - m)
            rw [Module.finrank_fin_fun, ZMod.card 2] at hc
            exact hc
        _ = q * qBinom 2 n (n - m) := by simp
    have hcast : ∑ V ∈ ℱ, (ones V : ℝ) = (q : ℝ) * ((qBinom 2 n (n - m) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, hnat, Nat.cast_mul]
    have hℱ_real : (ℱ.card : ℝ) = (2 : ℝ) ^ m * ((qBinom 2 n (n - m) : ℕ) : ℝ) := by
      rw [hℱ_card]
      push_cast
      rfl
    rw [hcast, hℱ_real]
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  let Treal : ℝ := 6 * (q : ℝ) / (2 : ℝ) ^ m
  let many := ℱ.filter fun V ↦ Treal < (ones V : ℝ)
  change (many.card : ℝ) ≤ (1 / 6 : ℝ) * (ℱ.card : ℝ)
  rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq_pos
  · have hempty : many = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro V _
      simp [Treal, ones]
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hT_pos : 0 < Treal := by dsimp [Treal]; positivity
    have h1 : Treal * (many.card : ℝ) ≤ ∑ V ∈ many, (ones V : ℝ) := by
      calc Treal * (many.card : ℝ)
          = ∑ _V ∈ many, Treal := by simp [mul_comm]
        _ ≤ ∑ V ∈ many, (ones V : ℝ) :=
            Finset.sum_le_sum fun V hV ↦ le_of_lt (Finset.mem_filter.mp hV).2
    have h2 : ∑ V ∈ many, (ones V : ℝ) ≤ ∑ V ∈ ℱ, (ones V : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ Nat.cast_nonneg _
    have hmul_le : Treal * (many.card : ℝ) ≤ Treal * ((1 / 6 : ℝ) * (ℱ.card : ℝ)) := by
      have hrhs : Treal * ((1 / 6 : ℝ) * (ℱ.card : ℝ)) =
          (q : ℝ) * (ℱ.card : ℝ) / (2 : ℝ) ^ m := by
        dsimp [Treal]
        ring
      linarith
    exact le_of_mul_le_mul_left hmul_le hT_pos

private theorem card_final_le_sum_choose {n q m : ℕ} {R : Type*} [Fintype R]
    (A : SampleLearner n q R) (r₀ : R) (xs₀ : Fin q → Fin n → Bool) :
    by classical
       exact (((AffineSubspace.flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)).filter fun V ↦
         A.predict r₀ xs₀ (fun i ↦ boolToRealFn (flatIndicatorBool V) (xs₀ i)) =
           flatIndicatorBool V ∧
         ((Finset.univ.filter fun i : Fin q ↦
           bitStringZModEquiv (xs₀ i) ∈ V).card : ℝ) ≤ 6 * (q : ℝ) / (2 : ℝ) ^ m).card : ℝ) ≤
         ∑ j ∈ Finset.range (min (Nat.floor (6 * (q : ℝ) / (2 : ℝ) ^ m)) q + 1),
           (q.choose j : ℝ) := by
  classical
  let ℱ := AffineSubspace.flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)
  let ones (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
    (Finset.univ.filter fun i : Fin q ↦ bitStringZModEquiv (xs₀ i) ∈ V).card
  let Treal : ℝ := 6 * (q : ℝ) / (2 : ℝ) ^ m
  let T := Nat.floor Treal
  let final := ℱ.filter fun V ↦
    A.predict r₀ xs₀ (fun i ↦ boolToRealFn (flatIndicatorBool V) (xs₀ i)) =
      flatIndicatorBool V ∧ (ones V : ℝ) ≤ Treal
  let sig (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : Finset (Fin q) :=
    Finset.univ.filter fun i : Fin q ↦ bitStringZModEquiv (xs₀ i) ∈ V
  have hfinal_inj : Set.InjOn sig (final : Set _) := by
    intro V₁ hV₁ V₂ hV₂ heq
    have hV₁g := (Finset.mem_filter.mp hV₁).2.1
    have hV₂g := (Finset.mem_filter.mp hV₂).2.1
    have hobs :
        (fun i : Fin q ↦ boolToRealFn (flatIndicatorBool V₁) (xs₀ i)) =
          (fun i : Fin q ↦ boolToRealFn (flatIndicatorBool V₂) (xs₀ i)) := by
      funext i
      have hi : (i ∈ sig V₁) ↔ (i ∈ sig V₂) := by rw [heq]
      simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [boolToRealFn_apply, flatIndicatorBool, decide_eq_true_eq, hi]
    rw [hobs] at hV₁g
    exact flatIndicatorBool_injective (hV₁g.symm.trans hV₂g)
  have hfinal_sub : final.image sig ⊆
      (Finset.univ : Finset (Finset (Fin q))).filter fun S ↦ S.card ≤ T := by
    intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨V, hV, rfl⟩ := hS
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Nat.le_floor (Finset.mem_filter.mp hV).2.2⟩
  have hnat : final.card ≤ ∑ j ∈ Finset.range (min T q + 1), q.choose j := by
    calc final.card
        = (final.image sig).card := (Finset.card_image_of_injOn hfinal_inj).symm
      _ ≤ ((Finset.univ : Finset (Finset (Fin q))).filter fun S ↦ S.card ≤ T).card :=
          Finset.card_le_card hfinal_sub
      _ ≤ ∑ j ∈ Finset.range (min T q + 1), q.choose j := card_subsets_le_sum_choose q T
  change (final.card : ℝ) ≤ ∑ j ∈ Finset.range (min T q + 1), (q.choose j : ℝ)
  exact_mod_cast hnat

private theorem lower_bound_of_m_ge_three {n k q m : ℕ} (hm3 : 2 < m) (hmn : m < n)
    (hm_pow : 2 ^ m ≤ k) (hk_lt : k < 2 ^ (m + 1)) (hkn : k ≤ 2 ^ n)
    (hpow_sum : (2 : ℝ) ^ (m * (n - m)) ≤
      ∑ j ∈ Finset.range (min (Nat.floor (6 * (q : ℝ) / (2 : ℝ) ^ m)) q + 1),
        (q.choose j : ℝ)) :
    (1 / 12 : ℝ) * (k : ℝ) * ((n : ℝ) - Real.logb 2 (k : ℝ)) ≤ (q : ℝ) := by
  let Treal : ℝ := 6 * (q : ℝ) / (2 : ℝ) ^ m
  let T := Nat.floor Treal
  have hpow_sum' : (2 : ℝ) ^ (m * (n - m)) ≤ ∑ j ∈ Finset.range (min T q + 1), (q.choose j : ℝ) :=
    hpow_sum
  have hT_pos : 1 ≤ T := by
    by_contra hT0
    have hTeq0 : T = 0 := by omega
    have hsum1 :
        ∑ j ∈ Finset.range (min T q + 1), (q.choose j : ℝ) = 1 := by
      simp [hTeq0]
    have h8 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (m * (n - m)) := by
      have hmn_ge : 3 ≤ m * (n - m) := by nlinarith [show 1 ≤ n - m by omega]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hmn_ge
    linarith
  have h2m_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : 8 ≤ 2 ^ m := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm3
    exact_mod_cast hnat
  have hT_lt_q : T < q := by
    have hT_le_real : (T : ℝ) ≤ Treal := Nat.floor_le (by dsimp [Treal]; positivity)
    have hq_gt : (T : ℝ) < (q : ℝ) := by
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
      dsimp [Treal] at hT_le_real
      have h8T : 8 * (T : ℝ) ≤ 6 * (q : ℝ) := by
        have h1 : (2 : ℝ) ^ m * (T : ℝ) ≤ 6 * (q : ℝ) := by
          rw [mul_comm]
          exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hT_le_real
        nlinarith
      linarith
    exact_mod_cast hq_gt
  have hmin_eq : min T q = T := min_eq_left hT_lt_q.le
  change (2 : ℝ) ^ (m * (n - m)) ≤ ∑ j ∈ Finset.range (min T q + 1), (q.choose j : ℝ) at hpow_sum
  rw [hmin_eq] at hpow_sum
  have hbinom := PaperLib.DecisionTree.sum_choose_le_exp_mul_div_pow hT_pos hT_lt_q.le
  have hTreal_lt : Treal < (T : ℝ) + 1 := Nat.lt_floor_add_one Treal
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hTreal_le2T : Treal ≤ 2 * (T : ℝ) := by linarith
  have hq_le_mul : (q : ℝ) ≤ (T : ℝ) * (2 : ℝ) ^ m / 3 := by
    have h1 : 6 * (q : ℝ) = Treal * (2 : ℝ) ^ m := by
      dsimp [Treal]
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
  have hbase_le : Real.exp 1 * (q : ℝ) / (T : ℝ) ≤ (2 : ℝ) ^ m := by
    have hT_pos_r : (0 : ℝ) < (T : ℝ) := by positivity
    have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 1 * (q : ℝ) / (T : ℝ)
        ≤ Real.exp 1 * ((T : ℝ) * (2 : ℝ) ^ m / 3) / (T : ℝ) := by gcongr
      _ = (Real.exp 1 / 3) * (2 : ℝ) ^ m := by field_simp
      _ ≤ 1 * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 : ℝ) ^ m := one_mul _
  have hpow_le_Treal :
      (Real.exp 1 * (q : ℝ) / (T : ℝ)) ^ T ≤ (2 : ℝ) ^ (6 * (m : ℝ) * (q : ℝ) / (2 : ℝ) ^ m) := by
    have hbase_nn : 0 ≤ Real.exp 1 * (q : ℝ) / (T : ℝ) := by positivity
    have h1 : (Real.exp 1 * (q : ℝ) / (T : ℝ)) ^ T ≤ ((2 : ℝ) ^ m) ^ T :=
      pow_le_pow_left₀ hbase_nn hbase_le T
    have h2 : ((2 : ℝ) ^ m) ^ T = (2 : ℝ) ^ ((m * T : ℕ) : ℝ) := by
      rw [← pow_mul, Real.rpow_natCast]
    have hexp_le : ((m * T : ℕ) : ℝ) ≤ 6 * (m : ℝ) * (q : ℝ) / (2 : ℝ) ^ m := by
      push_cast
      have hT_le_real : (T : ℝ) ≤ Treal := Nat.floor_le (by dsimp [Treal]; positivity)
      have hmul : (m : ℝ) * (T : ℝ) ≤ (m : ℝ) * Treal :=
        mul_le_mul_of_nonneg_left hT_le_real (Nat.cast_nonneg m)
      have heq : (m : ℝ) * Treal = 6 * (m : ℝ) * (q : ℝ) / (2 : ℝ) ^ m := by
        dsimp [Treal]
        ring
      linarith
    exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le))
  have hpow_chain :
      (2 : ℝ) ^ (((m * (n - m) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (6 * (m : ℝ) * (q : ℝ) / (2 : ℝ) ^ m) := by
    rw [Real.rpow_natCast]
    exact hpow_sum.trans (hbinom.trans hpow_le_Treal)
  have hexp_cmp : ((m * (n - m) : ℕ) : ℝ) ≤ 6 * (m : ℝ) * (q : ℝ) / (2 : ℝ) ^ m :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_chain
  have hcast_mn : ((m * (n - m) : ℕ) : ℝ) = (m : ℝ) * ((n : ℝ) - (m : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hmn.le]
  rw [hcast_mn] at hexp_cmp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hq_ge : (1 / 6 : ℝ) * (2 : ℝ) ^ m * ((n : ℝ) - (m : ℝ)) ≤ (q : ℝ) := by
    rw [le_div_iff₀ h2m_pos] at hexp_cmp
    have h1 : (m : ℝ) * ((1 / 6 : ℝ) * (2 : ℝ) ^ m * ((n : ℝ) - (m : ℝ))) ≤ (m : ℝ) * (q : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left h1 hm_pos
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have hk_nat : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos m) hm_pow
    exact_mod_cast hk_nat
  have hk_le_pow : (k : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
    have : k ≤ 2 * 2 ^ m := by rw [pow_succ'] at hk_lt; omega
    exact_mod_cast this
  have hm_le_logb : (m : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    have h2m : (2 : ℝ) ^ (m : ℝ) ≤ (k : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hm_pow
    exact (Real.le_logb_iff_rpow_le (by norm_num) hkpos).mpr h2m
  have hlogb_le_n : Real.logb 2 (k : ℝ) ≤ (n : ℝ) := by
    have hknr : (k : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hkn
    exact (Real.logb_le_iff_le_rpow (by norm_num) hkpos).mpr hknr
  have hnm_ge : 0 ≤ (n : ℝ) - Real.logb 2 (k : ℝ) := by linarith
  have hk_diff : (1 / 12 : ℝ) * (k : ℝ) ≤ (1 / 6 : ℝ) * (2 : ℝ) ^ m := by linarith
  have hlog_diff : (n : ℝ) - Real.logb 2 (k : ℝ) ≤ (n : ℝ) - (m : ℝ) := by linarith
  exact (mul_le_mul hk_diff hlog_diff hnm_ge (by positivity)).trans hq_ge

/-- **Theorem 3.7 (explicit constant `c = 1 / 12`)**: for `2 ≤ k ≤ 2 ^ n`, any sample learner
making `q` uniform independent queries that learns every `k`-Fourier-sparse Boolean function with
success probability at least `2 / 3` satisfies `q ≥ (1 / 12) · k · (n - log₂ k)`. -/
theorem thm_3_7_learning_lower_bound_explicit {n k q : ℕ} {R : Type*} [Fintype R]
    (hk : 2 ≤ k) (hkn : k ≤ 2 ^ n)
    (A : SampleLearner n q R)
    (hA : ∀ g : (Fin n → Bool) → Bool, IsFourierSparse k (boolToRealFn g) →
      (2 / 3 : ℝ) ≤ A.successProb g) :
    (1 / 12 : ℝ) * (k : ℝ) * ((n : ℝ) - Real.logb 2 (k : ℝ)) ≤ (q : ℝ) := by
  classical
  let m := Nat.log 2 k
  have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by norm_num) hk
  have hm_pow : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hk_lt_pow : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hmn : m ≤ n := by
    by_contra hlt
    push Not at hlt
    have h1 : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hlt
    have h2 : 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; omega
    omega
  rcases eq_or_lt_of_le hmn with rfl | hm_lt
  · have hk_ge : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hm_pow
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog : (m : ℝ) ≤ Real.logb 2 (k : ℝ) :=
      (Real.le_logb_iff_rpow_le (by norm_num) hkpos).mpr (by simpa [Real.rpow_natCast] using hk_ge)
    have hnonpos : (1 / 12 : ℝ) * (k : ℝ) * ((m : ℝ) - Real.logb 2 (k : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact hnonpos.trans (Nat.cast_nonneg q)
  · let ℱ : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
      AffineSubspace.flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)
    have hℱ_card : ℱ.card = 2 ^ m * qBinom 2 n (n - m) := by
      have hc := AffineSubspace.card_flatFinset (ZMod 2) (Fin n → ZMod 2) (n - m)
      rw [Module.finrank_fin_fun, ZMod.card 2, show n - (n - m) = m by omega] at hc
      exact hc
    have hℱ_lower : (2 : ℝ) ^ (m + m * (n - m)) ≤ (ℱ.card : ℝ) := by
      have hqb := natCast_pow_mul_sub_le_qBinom (q := 2) (by norm_num) (Nat.sub_le n m)
      rw [show n - (n - m) = m by omega, mul_comm (n - m) m] at hqb
      have hpow : (2 : ℝ) ^ (m + m * (n - m)) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m * (n - m)) := by
        rw [pow_add]
      have hcast : (ℱ.card : ℝ) = (2 : ℝ) ^ m * ((qBinom 2 n (n - m) : ℕ) : ℝ) := by
        rw [hℱ_card]
        push_cast
        rfl
      rw [hpow, hcast]
      exact mul_le_mul_of_nonneg_left hqb (by positivity)
    obtain ⟨r₀, xs₀, hgood_card⟩ := exists_good_sample_flat_set hmn hm_pow A hA
    let ones (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
      (Finset.univ.filter fun i : Fin q ↦ bitStringZModEquiv (xs₀ i) ∈ V).card
    let Treal : ℝ := 6 * (q : ℝ) / (2 : ℝ) ^ m
    let many := ℱ.filter fun V ↦ Treal < (ones V : ℝ)
    let goodAt := ℱ.filter fun V ↦
      A.predict r₀ xs₀ (fun i ↦ boolToRealFn (flatIndicatorBool V) (xs₀ i)) = flatIndicatorBool V
    let final := ℱ.filter fun V ↦
      A.predict r₀ xs₀ (fun i ↦ boolToRealFn (flatIndicatorBool V) (xs₀ i)) =
        flatIndicatorBool V ∧ (ones V : ℝ) ≤ Treal
    have hmany_card : (many.card : ℝ) ≤ (1 / 6 : ℝ) * (ℱ.card : ℝ) :=
      card_many_ones_le hmn xs₀
    have hfinal_card : (1 / 2 : ℝ) * (ℱ.card : ℝ) ≤ (final.card : ℝ) := by
      have hsplit : goodAt.card ≤ final.card + many.card := by
        have hsub : goodAt ⊆ final ∪ many := by
          intro V hV
          rw [Finset.mem_filter] at hV
          rw [Finset.mem_union]
          by_cases hle : (ones V : ℝ) ≤ Treal
          · exact Or.inl (Finset.mem_filter.mpr ⟨hV.1, hV.2, hle⟩)
          · push Not at hle
            exact Or.inr (Finset.mem_filter.mpr ⟨hV.1, hle⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcast : (goodAt.card : ℝ) ≤ (final.card : ℝ) + (many.card : ℝ) := by
        exact_mod_cast hsplit
      linarith
    have htwo_pow_lower : (2 : ℝ) ^ (m * (n - m)) ≤ (final.card : ℝ) := by
      have hm_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
        have hnat : 2 ≤ 2 ^ m := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
        exact_mod_cast hnat
      have hpow_mul : (2 : ℝ) ^ (m * (n - m)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m + m * (n - m)) := by
        rw [pow_add]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (m * (n - m)) by positivity]
      exact hpow_mul.trans ((mul_le_mul_of_nonneg_left hℱ_lower (by norm_num)).trans hfinal_card)
    have hfinal_le_sum := card_final_le_sum_choose (m := m) A r₀ xs₀
    have hpow_sum :
        (2 : ℝ) ^ (m * (n - m)) ≤
          ∑ j ∈ Finset.range (min (Nat.floor Treal) q + 1), (q.choose j : ℝ) :=
      htwo_pow_lower.trans hfinal_le_sum
    rcases le_or_gt m 2 with hm2 | hm3
    · have hsum_le_2q :
          ∑ j ∈ Finset.range (min (Nat.floor Treal) q + 1), (q.choose j : ℝ) ≤ (2 : ℝ) ^ q := by
        have h1 : ∑ j ∈ Finset.range (min (Nat.floor Treal) q + 1), q.choose j ≤
            ∑ j ∈ Finset.range (q + 1), q.choose j :=
          Finset.sum_le_sum_of_subset
            (Finset.range_mono (Nat.add_le_add_right (min_le_right _ q) 1))
        exact_mod_cast h1.trans_eq (Nat.sum_range_choose q)
      have hmn_le_q : m * (n - m) ≤ q := by
        have hnat : 2 ^ (m * (n - m)) ≤ 2 ^ q := by
          exact_mod_cast hpow_sum.trans hsum_le_2q
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hnat
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlogb_le_n : Real.logb 2 (k : ℝ) ≤ (n : ℝ) := by
        have hknr : (k : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast hkn
        exact (Real.logb_le_iff_le_rpow (by norm_num) hkpos).mpr hknr
      rcases (by omega : m = 1 ∨ m = 2) with hm_eq | hm_eq
      · have hk_le_4 : (k : ℝ) ≤ 4 := by
          exact_mod_cast (by rw [hm_eq] at hk_lt_pow; omega : k ≤ 4)
        have h1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
          have h2k : (2 : ℝ) ^ (1 : ℝ) ≤ (k : ℝ) := by
            norm_num
            exact_mod_cast (by rw [hm_eq] at hm_pow; omega : 2 ≤ k)
          exact (Real.le_logb_iff_rpow_le (by norm_num) hkpos).mpr h2k
        have h2 : (n : ℝ) - 1 ≤ (q : ℝ) := by
          have hnat : n - 1 ≤ q := by rw [hm_eq] at hmn_le_q; omega
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          exact hcast ▸ (Nat.cast_le.mpr hnat)
        have hnm_ge : 0 ≤ (n : ℝ) - Real.logb 2 (k : ℝ) := by linarith
        nlinarith
      · have hk_le_8 : (k : ℝ) ≤ 8 := by
          exact_mod_cast (by rw [hm_eq] at hk_lt_pow; omega : k ≤ 8)
        have h1 : (2 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
          have h4k : (2 : ℝ) ^ (2 : ℝ) ≤ (k : ℝ) := by
            norm_num
            exact_mod_cast (by rw [hm_eq] at hm_pow; omega : 4 ≤ k)
          exact (Real.le_logb_iff_rpow_le (by norm_num) hkpos).mpr h4k
        have h2 : 2 * ((n : ℝ) - 2) ≤ (q : ℝ) := by
          have hnat : 2 * (n - 2) ≤ q := by rw [hm_eq] at hmn_le_q; exact hmn_le_q
          have hcast : ((2 * (n - 2) : ℕ) : ℝ) = 2 * ((n : ℝ) - 2) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n)]
            norm_num
          exact hcast ▸ (Nat.cast_le.mpr hnat)
        have hnm_ge : 0 ≤ (n : ℝ) - Real.logb 2 (k : ℝ) := by linarith
        nlinarith
    · exact lower_bound_of_m_ge_three hm3 hm_lt hm_pow hk_lt_pow hkn hpow_sum

/-- **Theorem 3.7**: universe-polymorphic lower bound `Ω(k · (n - log₂ k))` for learning
`k`-Fourier-sparse Boolean functions (`2 ≤ k ≤ 2 ^ n`) with constant success probability. -/
theorem thm_3_7_learning_lower_bound.{u} :
    ∃ c : ℝ, 0 < c ∧ ∀ {n k q : ℕ} {R : Type u} [Fintype R]
      (A : SampleLearner n q R), 2 ≤ k → k ≤ 2 ^ n →
      (∀ g : (Fin n → Bool) → Bool, IsFourierSparse k (boolToRealFn g) →
        (2 / 3 : ℝ) ≤ A.successProb g) →
      c * (k : ℝ) * ((n : ℝ) - Real.logb 2 (k : ℝ)) ≤ (q : ℝ) :=
  ⟨1 / 12, by norm_num, fun A hk hkn hA ↦
    thm_3_7_learning_lower_bound_explicit hk hkn A hA⟩

end Papers.lipics_ccc_2015_58
