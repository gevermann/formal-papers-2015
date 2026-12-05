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
public import Papers.lipics_ccc_2015_58.Prelims
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import CslibFrontier.Probability.PMF.Event
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 List-Decoding Bounds for Haviv–Regev (CCC 2015)

Formalization of Section 3 (and the Section 1.1 tightness lower bound) of Ishay Haviv and Oded
Regev, *The List-Decoding Size of Fourier-Sparse Boolean Functions*, LIPIcs CCC 2015, pp. 58–71
(`doi:10.4230/LIPIcs.CCC.2015.58`).

## Main results

* `Papers.«lipics-ccc-2015-58».lemma_3_1_spectral_approx_explicit`,
  `Papers.«lipics-ccc-2015-58».lemma_3_1_spectral_approx`: Lemma 3.1 (Bruck–Smolensky), every
  `f : 𝔽₂ⁿ → ℝ` is approximated within `ε` on all but a `δ`-fraction of inputs by an average of
  `m ≤ 8 · ‖f̂‖₁² · log(1 / δ) / ε²` signed characters weighted by `‖f̂‖₁ / m`.
* `Papers.«lipics-ccc-2015-58».spectralNorm_sq_le_of_signZero`: Cauchy–Schwarz and Parseval
  bound `‖f̂‖₁² ≤ d · k / 2 ^ n` for `k`-Fourier-sparse `{-1, 0, 1}`-valued functions of
  support size at most `d`.
* `Papers.«lipics-ccc-2015-58».cor_3_2_sparse_signZero_approx_explicit`,
  `Papers.«lipics-ccc-2015-58».cor_3_2_sparse_signZero_approx`: Corollary 3.2, `1 / 2`-approximation
  for `k`-Fourier-sparse `{-1, 0, 1}`-valued functions of support size at most `d`.
* `Papers.«lipics-ccc-2015-58».cor_3_3_sparse_signZero_count_explicit`,
  `Papers.«lipics-ccc-2015-58».cor_3_3_sparse_signZero_count`: Corollary 3.3, upper bound
  `2 ^ (O(n · d · k · log₂ k / 2 ^ n))` on the number of `k`-Fourier-sparse `{-1, 0, 1}`-valued
  functions with `|supp(f)| ≤ d`.
* `Papers.«lipics-ccc-2015-58».cor_3_4_list_decoding_sparse_explicit`,
  `Papers.«lipics-ccc-2015-58».cor_3_4_list_decoding_sparse`: Corollary 3.4, list-decoding bound
  for `k`-Fourier-sparse Boolean centers.
* `Papers.«lipics-ccc-2015-58».thm_1_1_list_decoding_explicit`,
  `Papers.«lipics-ccc-2015-58».thm_1_1_list_decoding`: Theorem 1.1 (main theorem), list-decoding
  bound `2 ^ (808 · n · d · k · log₂ k / 2 ^ n)` for arbitrary centers `f : 𝔽₂ⁿ → ℝ`.
* `Papers.«lipics-ccc-2015-58».listDecodingBall_subspace_lower_bound`,
  `Papers.«lipics-ccc-2015-58».thm_1_1_tightness_lower_bound`: Section 1.1 tightness lower bound
  via linear subspaces of codimension `c` (`qBinom 2 n (n - c)` and
  `2 ^ (0.1 · n · d · k · log₂ k / 2 ^ n)`).
-/

public section

namespace Papers.lipics_ccc_2015_58

open Finset
open Cslib Cslib.BitString
open PaperLib.BooleanFunction

/-! ### Elementary real and logarithm bounds -/

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
  linarith

private theorem log_two_le_three_fourths : Real.log 2 ≤ (3 / 4 : ℝ) := by
  have hpow : (2 : ℝ) ≤ (9 / 8 : ℝ) ^ 6 := by norm_num
  have h1 : Real.log 2 ≤ Real.log ((9 / 8 : ℝ) ^ 6) :=
    Real.log_le_log (by norm_num) hpow
  have h2 : Real.log ((9 / 8 : ℝ) ^ 6) = 6 * Real.log (9 / 8 : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have h3 : Real.log (9 / 8 : ℝ) ≤ (9 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

private theorem log_inv_ge_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by
  have h2le : (2 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hlog : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h2le
  linarith [half_le_log_two]

private theorem logb_two_ge_one {k : ℕ} (hk : 2 ≤ k) : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr hk2

private theorem log_five_mul_le {k : ℕ} (hk : 2 ≤ k) :
    Real.log (5 * (k : ℝ)) ≤ 3 * Real.logb 2 (k : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h5 : (5 : ℝ) ≤ (k : ℝ) ^ 3 := by
    have h8 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (k : ℝ) ^ 3 := by gcongr
    linarith
  have h5k : (5 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (5 : ℝ) * (k : ℝ)
        ≤ (k : ℝ) ^ 3 * (k : ℝ) := mul_le_mul_of_nonneg_right h5 hk_pos.le
      _ = (k : ℝ) ^ 4 := by ring
  have h1 : Real.log (5 * (k : ℝ)) ≤ Real.log ((k : ℝ) ^ 4) :=
    Real.log_le_log (by positivity) h5k
  have h2 : Real.log ((k : ℝ) ^ 4) = 4 * Real.log (k : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have hlog_eq : Real.log (k : ℝ) = Real.log 2 * Real.logb 2 (k : ℝ) := by
    rw [Real.logb]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (by linarith [half_le_log_two])
    field_simp
  have hlogb_nonneg : 0 ≤ Real.logb 2 (k : ℝ) := by linarith [logb_two_ge_one hk]
  have h3 : 4 * Real.log (k : ℝ) ≤ 3 * Real.logb 2 (k : ℝ) := by
    rw [hlog_eq]
    nlinarith [log_two_le_three_fourths]
  linarith

/-! ### Lemma 3.1: Bruck–Smolensky approximation by equal-magnitude characters -/

private theorem abs_chi_eq_one {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |chi ℝ S x| = 1 := by
  rw [chi_eq_signVal_parityOn]
  cases parityOn S x <;> simp [signVal]

private theorem two_pow_card_bool_fun (n : ℕ) :
    (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
  simp [Fintype.card_bool]

/-- Fixed-sample-size form of Lemma 3.1: any sample count `m` satisfying the Chernoff–Hoeffding
threshold `4 · ‖f̂‖₁² · log(1 / δ) / ε² ≤ m` yields an `m`-term equal-magnitude character
approximation within `ε` on all but at most `δ · 2 ^ n` inputs. -/
theorem spectral_approx_of_le {n m : ℕ} (f : (Fin n → Bool) → ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hm : 4 * spectralNorm f ^ 2 * Real.log (1 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    ∃ (S : Fin m → Finset (Fin n)) (a : Fin m → ℝ),
      (∀ j, a j = 1 ∨ a j = -1) ∧
      (((Finset.univ : Finset (Fin n → Bool)).filter fun x ↦
          ε ≤ |f x - (spectralNorm f / (m : ℝ)) * ∑ j : Fin m, a j * chi ℝ (S j) x|).card : ℝ)
        ≤ δ * (2 : ℝ) ^ n := by
  by_cases hsn : spectralNorm f = 0
  · refine ⟨fun _ ↦ ∅, fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
    have hf0 : ∀ x, f x = 0 := fun x ↦ by
      have hle := abs_le_sum_abs_fourierCoeff f x
      change |f x| ≤ spectralNorm f at hle
      rw [hsn] at hle
      exact abs_nonpos_iff.mp hle
    have hempty : (Finset.univ.filter fun x : Fin n → Bool ↦
        ε ≤ |f x - (spectralNorm f / (m : ℝ)) * ∑ j : Fin m, (1 : ℝ) * chi ℝ ∅ x|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rw [hf0 x, hsn, zero_div, zero_mul, sub_zero, abs_zero]
      exact not_le_of_gt hε
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hsn_pos : 0 < spectralNorm f :=
      lt_of_le_of_ne (spectralNorm_nonneg f) (Ne.symm hsn)
    let D : PMF (Finset (Fin n)) :=
      PMF.ofFintype (fun S ↦ ENNReal.ofReal (|fourierCoeff f S| / spectralNorm f)) (by
        have hnn : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
            0 ≤ |fourierCoeff f S| / spectralNorm f := fun S _ ↦ by positivity
        rw [← ENNReal.ofReal_sum_of_nonneg hnn]
        have hsum : ∑ S : Finset (Fin n), |fourierCoeff f S| / spectralNorm f = 1 := by
          rw [← Finset.sum_div]
          exact div_self hsn
        rw [hsum, ENNReal.ofReal_one])
    let sgnCoeff : Finset (Fin n) → ℝ := fun S ↦ if 0 ≤ fourierCoeff f S then 1 else -1
    have hsgn : ∀ S, sgnCoeff S = 1 ∨ sgnCoeff S = -1 := fun S ↦ by
      dsimp only [sgnCoeff]
      split_ifs <;> simp
    have hmul_sgn : ∀ S, |fourierCoeff f S| * sgnCoeff S = fourierCoeff f S := fun S ↦ by
      dsimp only [sgnCoeff]
      split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · push Not at h
        rw [abs_of_neg h]
        ring
    let X : (Fin n → Bool) → Finset (Fin n) → ℝ := fun x S ↦
      spectralNorm f * sgnCoeff S * chi ℝ S x
    have hX_bound : ∀ x S, |X x S| ≤ spectralNorm f := fun x S ↦ by
      dsimp only [X]
      rw [abs_mul, abs_mul, abs_of_pos hsn_pos, abs_chi_eq_one]
      have hs : |sgnCoeff S| = 1 := by
        rcases hsgn S with h1 | h1 <;> simp [h1]
      rw [hs, mul_one, mul_one]
    have hX_mean : ∀ x, ∑ S : Finset (Fin n), (D S).toReal * X x S = f x := fun x ↦ by
      have hterm : ∀ S : Finset (Fin n),
          (D S).toReal * X x S = fourierCoeff f S * chi ℝ S x := fun S ↦ by
        have hD : (D S).toReal = |fourierCoeff f S| / spectralNorm f := by
          change (ENNReal.ofReal (|fourierCoeff f S| / spectralNorm f)).toReal = _
          exact ENNReal.toReal_ofReal (by positivity)
        rw [hD]
        dsimp only [X]
        calc (|fourierCoeff f S| / spectralNorm f) * (spectralNorm f * sgnCoeff S * chi ℝ S x)
            = (|fourierCoeff f S| * sgnCoeff S) * chi ℝ S x *
                (spectralNorm f / spectralNorm f) := by ring
          _ = fourierCoeff f S * chi ℝ S x * 1 := by rw [hmul_sgn S, div_self hsn]
          _ = fourierCoeff f S * chi ℝ S x := by ring
      simp_rw [hterm]
      exact sum_fourierCoeff_mul_chi f x
    let q := Cslib.Probability.PMF.pi fun _ : Fin m ↦ D
    let bad : (Fin n → Bool) → Set (Fin m → Finset (Fin n)) := fun x ↦
      {ω | ε ≤ |f x - (spectralNorm f / (m : ℝ)) * ∑ j : Fin m, sgnCoeff (ω j) * chi ℝ (ω j) x|}
    have hbad_prob : ∀ x, (q.toOuterMeasure (bad x)).toReal ≤ δ := fun x ↦ by
      have hch := thm_2_5_chernoff_hoeffding_pmf D (X x) (spectralNorm_nonneg f)
        (hX_bound x) hε hδ0 hδ1 hm
      rw [hX_mean x] at hch
      have havg : ∀ ω : Fin m → Finset (Fin n),
          (∑ j : Fin m, X x (ω j)) / (m : ℝ) =
            (spectralNorm f / (m : ℝ)) * ∑ j : Fin m, sgnCoeff (ω j) * chi ℝ (ω j) x := by
        intro ω
        dsimp only [X]
        simp_rw [mul_assoc (spectralNorm f)]
        rw [← Finset.mul_sum]
        ring
      have hgood_compl : (bad x)ᶜ =
          {ω | |f x - (∑ j : Fin m, X x (ω j)) / (m : ℝ)| < ε} := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, bad, havg ω, not_le]
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl q (bad x)
      rw [hgood_compl] at hadd
      linarith
    have hbad_sum : ∀ x,
        (q.toOuterMeasure (bad x)).toReal =
          ∑ ω : Fin m → Finset (Fin n), if ω ∈ bad x then (q ω).toReal else 0 := fun x ↦ by
      rw [PMF.toOuterMeasure_apply_fintype]
      have hne : ∀ ω ∈ (Finset.univ : Finset (Fin m → Finset (Fin n))),
          (bad x).indicator (⇑q) ω ≠ ⊤ := fun ω _ ↦ by
        by_cases hmem : ω ∈ bad x
        · rw [Set.indicator_of_mem hmem]
          exact q.apply_ne_top ω
        · rw [Set.indicator_of_notMem hmem]
          simp
      rw [ENNReal.toReal_sum hne]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hmem : ω ∈ bad x
      · rw [Set.indicator_of_mem hmem]
        simp [hmem]
      · rw [Set.indicator_of_notMem hmem]
        simp [hmem]
    let badCount : (Fin m → Finset (Fin n)) → ℕ := fun ω ↦
      (Finset.univ.filter fun x : Fin n → Bool ↦ ω ∈ bad x).card
    have hFubini :
        ∑ ω : Fin m → Finset (Fin n), (q ω).toReal * (badCount ω : ℝ) ≤ δ * (2 : ℝ) ^ n := by
      have h1 :
          ∑ ω : Fin m → Finset (Fin n), (q ω).toReal * (badCount ω : ℝ) =
            ∑ x : Fin n → Bool, (q.toOuterMeasure (bad x)).toReal := by
        have hrow : ∀ ω : Fin m → Finset (Fin n),
            (q ω).toReal * (badCount ω : ℝ) =
              ∑ x : Fin n → Bool, if ω ∈ bad x then (q ω).toReal else 0 := by
          intro ω
          dsimp only [badCount]
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> ring
        simp_rw [hrow, hbad_sum]
        exact Finset.sum_comm
      rw [h1]
      calc ∑ x : Fin n → Bool, (q.toOuterMeasure (bad x)).toReal
          ≤ ∑ _x : Fin n → Bool, δ := Finset.sum_le_sum fun x _ ↦ hbad_prob x
        _ = (Fintype.card (Fin n → Bool) : ℝ) * δ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = δ * (2 : ℝ) ^ n := by rw [two_pow_card_bool_fun, mul_comm]
    have hq_sum : ∑ ω : Fin m → Finset (Fin n), (q ω).toReal = 1 := by
      have hne : ∀ ω ∈ (Finset.univ : Finset (Fin m → Finset (Fin n))), q ω ≠ ⊤ :=
        fun ω _ ↦ q.apply_ne_top ω
      rw [← ENNReal.toReal_sum hne]
      have hts : ∑ ω : Fin m → Finset (Fin n), q ω = 1 := by
        simpa [tsum_fintype] using q.tsum_coe
      rw [hts, ENNReal.toReal_one]
    have hexists : ∃ ω : Fin m → Finset (Fin n), (badCount ω : ℝ) ≤ δ * (2 : ℝ) ^ n := by
      by_contra hall
      push Not at hall
      have hlt :
          ∑ ω : Fin m → Finset (Fin n), (q ω).toReal * (δ * (2 : ℝ) ^ n) <
            ∑ ω : Fin m → Finset (Fin n), (q ω).toReal * (badCount ω : ℝ) := by
        have hpos_ex : ∃ ω₀ ∈ (Finset.univ : Finset (Fin m → Finset (Fin n))),
            (q ω₀).toReal * (δ * (2 : ℝ) ^ n) < (q ω₀).toReal * (badCount ω₀ : ℝ) := by
          have hne_zero : ∃ ω₀, (q ω₀).toReal ≠ 0 := by
            by_contra hz
            push Not at hz
            have hs0 : ∑ ω : Fin m → Finset (Fin n), (q ω).toReal = 0 :=
              Finset.sum_eq_zero fun ω _ ↦ hz ω
            linarith [hq_sum]
          obtain ⟨ω₀, hω₀⟩ := hne_zero
          have hqpos : 0 < (q ω₀).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hω₀)
          exact ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hall ω₀) hqpos⟩
        exact Finset.sum_lt_sum
          (fun ω _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hall ω)) ENNReal.toReal_nonneg)
          hpos_ex
      have hconst :
          ∑ ω : Fin m → Finset (Fin n), (q ω).toReal * (δ * (2 : ℝ) ^ n) = δ * (2 : ℝ) ^ n := by
        rw [← Finset.sum_mul, hq_sum, one_mul]
      linarith
    obtain ⟨ω, hω⟩ := hexists
    exact ⟨ω, fun j ↦ sgnCoeff (ω j), fun j ↦ hsgn (ω j), hω⟩

/-- **Lemma 3.1 (explicit constant `C = 8`)**: for every `f : 𝔽₂ⁿ → ℝ`, `ε > 0`, and
`δ ∈ (0, 1/2]`, there exist `m ≤ 8 · ‖f̂‖₁² · log(1 / δ) / ε²`, subsets `S_1, …, S_m ⊆ [n]`,
and signs `a_1, …, a_m ∈ {±1}` such that `|(‖f̂‖₁ / m) ∑ a_j χ_{S_j}(x) - f(x)| < ε` for all
but at most `δ · 2 ^ n` inputs. -/
theorem lemma_3_1_spectral_approx_explicit {n : ℕ} (f : (Fin n → Bool) → ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ (m : ℕ) (S : Fin m → Finset (Fin n)) (a : Fin m → ℝ),
      (m : ℝ) ≤ 8 * spectralNorm f ^ 2 * Real.log (1 / δ) / ε ^ 2 ∧
      (∀ j, a j = 1 ∨ a j = -1) ∧
      (((Finset.univ : Finset (Fin n → Bool)).filter fun x ↦
          ε ≤ |f x - (spectralNorm f / (m : ℝ)) * ∑ j : Fin m, a j * chi ℝ (S j) x|).card : ℝ)
        ≤ δ * (2 : ℝ) ^ n := by
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := log_inv_ge_half hδ0 hδ1
  by_cases hsmall : spectralNorm f < ε
  · refine ⟨0, Fin.elim0, Fin.elim0, ?_, fun j ↦ Fin.elim0 j, ?_⟩
    · simp only [Nat.cast_zero]
      have hsn_nn : 0 ≤ spectralNorm f := spectralNorm_nonneg f
      positivity
    · have hempty : (Finset.univ.filter fun x : Fin n → Bool ↦
          ε ≤ |f x - (spectralNorm f / ((0 : ℕ) : ℝ)) *
            ∑ j : Fin 0, (Fin.elim0 j : ℝ) * chi ℝ (Fin.elim0 j) x|) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _
        simp only [Nat.cast_zero, div_zero, zero_mul, sub_zero]
        have hfx : |f x| ≤ spectralNorm f := abs_le_sum_abs_fourierCoeff f x
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  · push Not at hsmall
    set target : ℝ := 4 * spectralNorm f ^ 2 * Real.log (1 / δ) / ε ^ 2
    have htarget_ge : 2 ≤ target := by
      have h1 : 1 ≤ spectralNorm f / ε := (one_le_div hε).mpr hsmall
      have h2 : 1 ≤ (spectralNorm f / ε) ^ 2 := by nlinarith
      have h3 : target = 4 * (spectralNorm f / ε) ^ 2 * Real.log (1 / δ) := by
        dsimp only [target]
        ring
      rw [h3]
      nlinarith
    set m : ℕ := Nat.ceil target
    have hm_ge : target ≤ (m : ℝ) := Nat.le_ceil target
    have hm_le : (m : ℝ) ≤ 8 * spectralNorm f ^ 2 * Real.log (1 / δ) / ε ^ 2 := by
      have hceil : (m : ℝ) < target + 1 := Nat.ceil_lt_add_one (by linarith)
      have h8 : 8 * spectralNorm f ^ 2 * Real.log (1 / δ) / ε ^ 2 = 2 * target := by
        dsimp only [target]
        ring
      linarith
    obtain ⟨S, a, ha, hbad⟩ := spectral_approx_of_le f hε hδ0 hδ1 hm_ge
    exact ⟨m, S, a, hm_le, ha, hbad⟩

/-- **Lemma 3.1**: existential universal-constant version matching Haviv–Regev (CCC 2015),
Lemma 3.1. -/
theorem lemma_3_1_spectral_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (f : (Fin n → Bool) → ℝ) {ε δ : ℝ},
      0 < ε → 0 < δ → δ ≤ 1 / 2 →
      ∃ (m : ℕ) (S : Fin m → Finset (Fin n)) (a : Fin m → ℝ),
        (m : ℝ) ≤ C * spectralNorm f ^ 2 * Real.log (1 / δ) / ε ^ 2 ∧
        (∀ j, a j = 1 ∨ a j = -1) ∧
        (((Finset.univ : Finset (Fin n → Bool)).filter fun x ↦
            ε ≤ |f x - (spectralNorm f / (m : ℝ)) * ∑ j : Fin m, a j * chi ℝ (S j) x|).card : ℝ)
          ≤ δ * (2 : ℝ) ^ n :=
  ⟨8, by norm_num, fun f _ _ hε hδ0 hδ1 ↦ lemma_3_1_spectral_approx_explicit f hε hδ0 hδ1⟩

/-! ### Cauchy–Schwarz + Parseval spectral norm bound and Corollary 3.2 -/

private theorem spectralNorm_eq_sum {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    spectralNorm f = ∑ S : Finset (Fin n), |fourierCoeff f S| := rfl

/-- For a `k`-Fourier-sparse `{-1, 0, 1}`-valued function `f : 𝔽₂ⁿ → ℝ` with `|supp(f)| ≤ d`,
its squared spectral norm satisfies `‖f̂‖₁² ≤ d · k / 2 ^ n`. -/
theorem spectralNorm_sq_le_of_signZero {n k d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf_val : IsSignZeroValued f) (hf_sp : IsFourierSparse k f)
    (hf_supp : (funcSupport f).card ≤ d) :
    spectralNorm f ^ 2 ≤ (d : ℝ) * (k : ℝ) / (2 : ℝ) ^ n := by
  have hsn_supp : spectralNorm f = ∑ S ∈ fourierSupport f, |fourierCoeff f S| := by
    rw [spectralNorm_eq_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
    rw [mem_fourierSupport, not_not] at hS
    simp [hS]
  have hcs :
      spectralNorm f ^ 2 ≤
        (∑ S ∈ fourierSupport f, fourierCoeff f S ^ 2) * ((fourierSupport f).card : ℝ) := by
    rw [hsn_supp]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (fourierSupport f)
      (fun S ↦ |fourierCoeff f S|) (fun _ ↦ (1 : ℝ))
    simpa [sq_abs] using h
  have hsum_sq :
      ∑ S ∈ fourierSupport f, fourierCoeff f S ^ 2 =
        ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
    rw [mem_fourierSupport, not_not] at hS
    simp [hS]
  have hparseval :
      ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 = (∑ x : Fin n → Bool, f x ^ 2) / (2 : ℝ) ^ n := by
    rw [← expect_sq_eq_sum_fourierCoeff_sq, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
    push_cast
    rfl
  have hfx_sq : ∑ x : Fin n → Bool, f x ^ 2 ≤ (d : ℝ) := by
    have hsub : ∑ x : Fin n → Bool, f x ^ 2 = ∑ x ∈ funcSupport f, f x ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rw [mem_funcSupport, not_not] at hx
      simp [hx]
    rw [hsub]
    calc ∑ x ∈ funcSupport f, f x ^ 2
        ≤ ∑ _x ∈ funcSupport f, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rcases isSignZeroValued_iff.mp hf_val x with h | h | h <;> simp [h]
      _ = ((funcSupport f).card : ℝ) := by simp
      _ ≤ (d : ℝ) := by exact_mod_cast hf_supp
  have hk_le : ((fourierSupport f).card : ℝ) ≤ (k : ℝ) := by
    have hsp : (fourierSupport f).card ≤ k := isFourierSparse_iff.mp hf_sp
    exact_mod_cast hsp
  have hpars_le : ∑ S ∈ fourierSupport f, fourierCoeff f S ^ 2 ≤ (d : ℝ) / (2 : ℝ) ^ n := by
    rw [hsum_sq, hparseval]
    exact div_le_div_of_nonneg_right hfx_sq (by positivity)
  have hpars_nn : 0 ≤ ∑ S ∈ fourierSupport f, fourierCoeff f S ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc spectralNorm f ^ 2
      ≤ (∑ S ∈ fourierSupport f, fourierCoeff f S ^ 2) * ((fourierSupport f).card : ℝ) := hcs
    _ ≤ ((d : ℝ) / (2 : ℝ) ^ n) * (k : ℝ) :=
        mul_le_mul hpars_le hk_le (Nat.cast_nonneg _) (by positivity)
    _ = (d : ℝ) * (k : ℝ) / (2 : ℝ) ^ n := by ring

/-- **Corollary 3.2 (explicit constant `C = 32`)**: `1 / 2`-approximation of `k`-Fourier-sparse
`{-1, 0, 1}`-valued functions with `|supp(f)| ≤ d` by at most `32 · d · k · log(1 / δ) / 2 ^ n`
equal-magnitude characters. -/
theorem cor_3_2_sparse_signZero_approx_explicit {n k d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf_val : IsSignZeroValued f) (hf_sp : IsFourierSparse k f)
    (hf_supp : (funcSupport f).card ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ (m : ℕ) (S : Fin m → Finset (Fin n)) (a : Fin m → ℝ),
      (m : ℝ) ≤ 32 * (d : ℝ) * (k : ℝ) * Real.log (1 / δ) / (2 : ℝ) ^ n ∧
      (∀ j, a j = 1 ∨ a j = -1) ∧
      (((Finset.univ : Finset (Fin n → Bool)).filter fun x ↦
          (1 / 2 : ℝ) ≤
            |f x - (spectralNorm f / (m : ℝ)) * ∑ j : Fin m, a j * chi ℝ (S j) x|).card : ℝ)
        ≤ δ * (2 : ℝ) ^ n := by
  obtain ⟨m, S, a, hm, ha, hbad⟩ :=
    lemma_3_1_spectral_approx_explicit f (by norm_num : (0 : ℝ) < 1 / 2) hδ0 hδ1
  refine ⟨m, S, a, ?_, ha, hbad⟩
  have hsn := spectralNorm_sq_le_of_signZero hf_val hf_sp hf_supp
  have hlog_nn : 0 ≤ Real.log (1 / δ) := by linarith [log_inv_ge_half hδ0 hδ1]
  have hm' : (m : ℝ) ≤ 32 * spectralNorm f ^ 2 * Real.log (1 / δ) := by
    have heq : 8 * spectralNorm f ^ 2 * Real.log (1 / δ) / (1 / 2 : ℝ) ^ 2 =
        32 * spectralNorm f ^ 2 * Real.log (1 / δ) := by ring
    linarith [hm]
  calc (m : ℝ)
      ≤ 32 * spectralNorm f ^ 2 * Real.log (1 / δ) := hm'
    _ ≤ 32 * ((d : ℝ) * (k : ℝ) / (2 : ℝ) ^ n) * Real.log (1 / δ) := by
        gcongr
    _ = 32 * (d : ℝ) * (k : ℝ) * Real.log (1 / δ) / (2 : ℝ) ^ n := by ring

/-- **Corollary 3.2**: existential universal-constant version matching Haviv–Regev (CCC 2015),
Corollary 3.2. -/
theorem cor_3_2_sparse_signZero_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k d : ℕ} {f : (Fin n → Bool) → ℝ},
      IsSignZeroValued f → IsFourierSparse k f → (funcSupport f).card ≤ d →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∃ (m : ℕ) (S : Fin m → Finset (Fin n)) (a : Fin m → ℝ),
        (m : ℝ) ≤ C * (d : ℝ) * (k : ℝ) * Real.log (1 / δ) / (2 : ℝ) ^ n ∧
        (∀ j, a j = 1 ∨ a j = -1) ∧
        (((Finset.univ : Finset (Fin n → Bool)).filter fun x ↦
            (1 / 2 : ℝ) ≤
              |f x - (spectralNorm f / (m : ℝ)) * ∑ j : Fin m, a j * chi ℝ (S j) x|).card : ℝ)
          ≤ δ * (2 : ℝ) ^ n :=
  ⟨32, by norm_num, fun hf_val hf_sp hf_supp _ hδ0 hδ1 ↦
    cor_3_2_sparse_signZero_approx_explicit hf_val hf_sp hf_supp hδ0 hδ1⟩

/-! ### Corollary 3.3: Counting sparse `{-1, 0, 1}`-valued functions -/

private theorem exists_int_mul_two_pow_fourierCoeff {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf_val : IsSignZeroValued f) (S : Finset (Fin n)) :
    ∃ z : ℤ, z.natAbs ≤ 2 ^ n ∧ |fourierCoeff f S| = ((z.natAbs : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  have hterm : ∀ x : Fin n → Bool,
      ∃ z : ℤ, z.natAbs ≤ 1 ∧ (z : ℝ) = f x * chi ℝ S x := fun x ↦ by
    rw [chi_eq_signVal_parityOn]
    rcases isSignZeroValued_iff.mp hf_val x with h | h | h <;> cases parityOn S x
    · exact ⟨-1, by decide, by simp [h, signVal]⟩
    · exact ⟨1, by decide, by simp [h, signVal]⟩
    · exact ⟨0, by decide, by simp [h, signVal]⟩
    · exact ⟨0, by decide, by simp [h, signVal]⟩
    · exact ⟨1, by decide, by simp [h, signVal]⟩
    · exact ⟨-1, by decide, by simp [h, signVal]⟩
  choose z hz_abs hz_eq using hterm
  refine ⟨∑ x : Fin n → Bool, z x, ?_, ?_⟩
  · calc (∑ x : Fin n → Bool, z x).natAbs
        ≤ ∑ x : Fin n → Bool, (z x).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _x : Fin n → Bool, 1 := Finset.sum_le_sum fun x _ ↦ hz_abs x
      _ = Fintype.card (Fin n → Bool) := by simp
      _ = 2 ^ n := by simp [Fintype.card_bool]
  · have hfc : fourierCoeff f S = ((∑ x : Fin n → Bool, z x : ℤ) : ℝ) / (2 : ℝ) ^ n := by
      simp only [fourierCoeff, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      push_cast
      simp_rw [hz_eq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [hfc, abs_div, abs_of_pos hpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private theorem exists_nat_spectralNorm_eq {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf_val : IsSignZeroValued f) :
    ∃ N : ℕ, N ≤ 2 ^ (2 * n) ∧ spectralNorm f = (N : ℝ) / (2 : ℝ) ^ n := by
  have hS : ∀ S : Finset (Fin n),
      ∃ m : ℕ, m ≤ 2 ^ n ∧ |fourierCoeff f S| = (m : ℝ) / (2 : ℝ) ^ n := fun S ↦ by
    obtain ⟨z, hz_le, hz_eq⟩ := exists_int_mul_two_pow_fourierCoeff hf_val S
    exact ⟨z.natAbs, hz_le, hz_eq⟩
  choose m hm_le hm_eq using hS
  refine ⟨∑ S : Finset (Fin n), m S, ?_, ?_⟩
  · calc ∑ S : Finset (Fin n), m S
        ≤ ∑ _S : Finset (Fin n), 2 ^ n := Finset.sum_le_sum fun S _ ↦ hm_le S
      _ = Fintype.card (Finset (Fin n)) * 2 ^ n := by simp
      _ = 2 ^ n * 2 ^ n := by rw [Fintype.card_finset, Fintype.card_fin]
      _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
  · rw [spectralNorm_eq_sum]
    simp only [hm_eq, ← Finset.sum_div, Nat.cast_sum]

private noncomputable def roundSignZero (v : ℝ) : ℝ :=
  if v < -1 / 2 then -1 else if v < 1 / 2 then 0 else 1

private theorem roundSignZero_eq_of_abs_sub_lt {y v : ℝ}
    (hy : y = -1 ∨ y = 0 ∨ y = 1) (hv : |y - v| < 1 / 2) :
    roundSignZero v = y := by
  rw [abs_lt] at hv
  dsimp only [roundSignZero]
  rcases hy with rfl | rfl | rfl <;> split_ifs <;> linarith

/-- **Corollary 3.3 (explicit constant `C = 101`)**: for `n ≥ 1`, `k ≥ 2`, and `d : ℕ`, the
number of `k`-Fourier-sparse `{-1, 0, 1}`-valued functions on `𝔽₂ⁿ` with support size at most `d`
is at most `2 ^ (101 · n · d · k · log₂ k / 2 ^ n)`. -/
theorem cor_3_3_sparse_signZero_count_explicit {n k d : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ((sparseSignZeroBall n k d).card : ℝ) ≤
      (2 : ℝ) ^ (101 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) := by
  have hlogb_ge : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := logb_two_ge_one hk
  by_cases hdk : d * k < 2 ^ n
  · have hcard : (sparseSignZeroBall n k d).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro g₁ hg₁ g₂ hg₂
      have hf_zero : ∀ g ∈ sparseSignZeroBall n k d, ternToRealFn g = 0 := by
        intro g hg
        rw [mem_sparseSignZeroBall] at hg
        by_contra hne
        have hup := prop_2_1_uncertainty_principle hne
        have hsp : fourierSparsity (ternToRealFn g) ≤ k := isFourierSparse_iff.mp hg.1
        have hle : (funcSupport (ternToRealFn g)).card * fourierSparsity (ternToRealFn g) ≤
            d * k := Nat.mul_le_mul hg.2 hsp
        omega
      exact ternToRealFn_injective ((hf_zero g₁ hg₁).trans (hf_zero g₂ hg₂).symm)
    have hexp_nn :
        0 ≤ 101 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n := by
      positivity
    calc ((sparseSignZeroBall n k d).card : ℝ)
        ≤ 1 := by exact_mod_cast hcard
      _ = (2 : ℝ) ^ (0 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (101 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_nn
  · push Not at hdk
    set δ : ℝ := 1 / (5 * (k : ℝ))
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 2 := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    set target : ℝ := 16 * (d : ℝ) * (k : ℝ) * Real.log (5 * (k : ℝ)) / (2 : ℝ) ^ n
    set M : ℕ := Nat.ceil target
    let Enc := (Fin M → Finset (Fin n)) × (Fin M → Bool) × Fin (2 ^ (2 * n) + 1)
    let decode : Enc → (Fin n → Bool) → ℝ := fun ⟨S, a, N⟩ x ↦
      roundSignZero ((((N.1 : ℝ) / (2 : ℝ) ^ n) / (M : ℝ)) *
        ∑ j : Fin M, (if a j then (1 : ℝ) else -1) * chi ℝ (S j) x)
    have hex_enc : ∀ g ∈ sparseSignZeroBall n k d, ∃ e : Enc,
        (funcDist (ternToRealFn g) (decode e) : ℝ) ≤ δ * (2 : ℝ) ^ n := by
      intro g hg
      rw [mem_sparseSignZeroBall] at hg
      have hval : IsSignZeroValued (ternToRealFn g) := isSignZeroValued_ternToRealFn g
      have hsn_sq := spectralNorm_sq_le_of_signZero hval hg.1 hg.2
      have hlog_eq : Real.log (1 / δ) = Real.log (5 * (k : ℝ)) := by
        dsimp only [δ]
        rw [one_div_one_div]
      have hlog_nn : 0 ≤ Real.log (5 * (k : ℝ)) := by
        apply Real.log_nonneg
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hM_ge :
          4 * spectralNorm (ternToRealFn g) ^ 2 * Real.log (1 / δ) / (1 / 2 : ℝ) ^ 2 ≤
            (M : ℝ) := by
        have h1 :
            4 * spectralNorm (ternToRealFn g) ^ 2 * Real.log (1 / δ) / (1 / 2 : ℝ) ^ 2 =
              16 * spectralNorm (ternToRealFn g) ^ 2 * Real.log (5 * (k : ℝ)) := by
          rw [hlog_eq]
          ring
        have h2 : 16 * spectralNorm (ternToRealFn g) ^ 2 * Real.log (5 * (k : ℝ)) ≤ target := by
          dsimp only [target]
          calc 16 * spectralNorm (ternToRealFn g) ^ 2 * Real.log (5 * (k : ℝ))
              ≤ 16 * ((d : ℝ) * (k : ℝ) / (2 : ℝ) ^ n) * Real.log (5 * (k : ℝ)) := by
                gcongr
            _ = 16 * (d : ℝ) * (k : ℝ) * Real.log (5 * (k : ℝ)) / (2 : ℝ) ^ n := by ring
        exact h1.le.trans (h2.trans (Nat.le_ceil target))
      obtain ⟨S, a, ha, hbad⟩ := spectral_approx_of_le (ternToRealFn g)
        (by norm_num : (0 : ℝ) < 1 / 2) hδ0 hδ1 hM_ge
      obtain ⟨N, hN_le, hN_eq⟩ := exists_nat_spectralNorm_eq hval
      let aBool : Fin M → Bool := fun j ↦ decide (a j = 1)
      let Nfin : Fin (2 ^ (2 * n) + 1) := ⟨N, Nat.lt_succ_of_le hN_le⟩
      refine ⟨(S, aBool, Nfin), ?_⟩
      have ha_eq : ∀ j : Fin M, (if aBool j then (1 : ℝ) else -1) = a j := fun j ↦ by
        rcases ha j with h | h
        · simp [aBool, h]
        · have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [aBool, h, hne]
      have hsub :
          (Finset.univ.filter fun x : Fin n → Bool ↦
            ternToRealFn g x ≠ decode (S, aBool, Nfin) x) ⊆
          Finset.univ.filter fun x : Fin n → Bool ↦
            (1 / 2 : ℝ) ≤ |ternToRealFn g x - (spectralNorm (ternToRealFn g) / (M : ℝ)) *
              ∑ j : Fin M, a j * chi ℝ (S j) x| := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_contra hlt
        push Not at hlt
        apply hx
        symm
        dsimp only [decode]
        simp_rw [ha_eq]
        change roundSignZero ((N : ℝ) / (2 : ℝ) ^ n / (M : ℝ) *
          ∑ j : Fin M, a j * chi ℝ (S j) x) = ternToRealFn g x
        rw [← hN_eq]
        exact roundSignZero_eq_of_abs_sub_lt (isSignZeroValued_iff.mp hval x) hlt
      have hdist_le :
          (funcDist (ternToRealFn g) (decode (S, aBool, Nfin)) : ℝ) ≤
            (((Finset.univ.filter fun x : Fin n → Bool ↦
              (1 / 2 : ℝ) ≤ |ternToRealFn g x - (spectralNorm (ternToRealFn g) / (M : ℝ)) *
                ∑ j : Fin M, a j * chi ℝ (S j) x|).card : ℕ) : ℝ) := by
        rw [funcDist_eq_card]
        exact_mod_cast Finset.card_le_card hsub
      exact hdist_le.trans hbad
    choose enc henc using fun g (hg : g ∈ sparseSignZeroBall n k d) ↦ hex_enc g hg
    have hinj : ∀ g₁ (hg₁ : g₁ ∈ sparseSignZeroBall n k d)
        g₂ (hg₂ : g₂ ∈ sparseSignZeroBall n k d), enc g₁ hg₁ = enc g₂ hg₂ → g₁ = g₂ := by
      intro g₁ hg₁ g₂ hg₂ heq
      by_contra hne
      have hf_ne : ternToRealFn g₁ ≠ ternToRealFn g₂ := fun h ↦ hne (ternToRealFn_injective h)
      have hsp₁ : IsFourierSparse k (ternToRealFn g₁) := (mem_sparseSignZeroBall.mp hg₁).1
      have hsp₂ : IsFourierSparse k (ternToRealFn g₂) := (mem_sparseSignZeroBall.mp hg₂).1
      have hdist_ge := claim_2_2_dist_ge hsp₁ hsp₂ hf_ne
      have htri :
          (funcDist (ternToRealFn g₁) (ternToRealFn g₂) : ℝ) ≤
            (funcDist (ternToRealFn g₁) (decode (enc g₁ hg₁)) : ℝ) +
            (funcDist (decode (enc g₁ hg₁)) (ternToRealFn g₂) : ℝ) := by
        exact_mod_cast funcDist_triangle (ternToRealFn g₁) (decode (enc g₁ hg₁)) (ternToRealFn g₂)
      have hd₁ := henc g₁ hg₁
      have hd₂ := henc g₂ hg₂
      rw [← heq] at hd₂
      rw [funcDist_symm (decode (enc g₁ hg₁)) (ternToRealFn g₂)] at htri
      have hle_sum : (funcDist (ternToRealFn g₁) (ternToRealFn g₂) : ℝ) ≤ 2 * (δ * (2 : ℝ) ^ n) :=
        by linarith
      have hlt : 2 * (δ * (2 : ℝ) ^ n) < (2 : ℝ) ^ n / (2 * (k : ℝ)) := by
        dsimp only [δ]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hnum : (2 : ℝ) / 5 < 1 / 2 := by norm_num
        calc 2 * (1 / (5 * (k : ℝ)) * (2 : ℝ) ^ n)
            = (2 / 5 : ℝ) * ((2 : ℝ) ^ n / (k : ℝ)) := by ring
          _ < (1 / 2 : ℝ) * ((2 : ℝ) ^ n / (k : ℝ)) :=
              mul_lt_mul_of_pos_right hnum (div_pos h2n_pos hk_pos)
          _ = (2 : ℝ) ^ n / (2 * (k : ℝ)) := by ring
      linarith
    have hcard_le : (sparseSignZeroBall n k d).card ≤ Fintype.card Enc := by
      let f_inj : {g // g ∈ sparseSignZeroBall n k d} → Enc := fun ⟨g, hg⟩ ↦ enc g hg
      have hf_inj : Function.Injective f_inj := by
        rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ h
        exact Subtype.ext (hinj g₁ hg₁ g₂ hg₂ h)
      have h1 := Fintype.card_le_of_injective f_inj hf_inj
      simpa [Fintype.card_coe] using h1
    have hcard_enc : Fintype.card Enc ≤ 2 ^ (2 * n * M + 3 * n) := by
      have hfin : 2 ^ (2 * n) + 1 ≤ 2 ^ (2 * n + 1) := by
        have hpos : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
        rw [pow_succ']
        omega
      have hcard_eq : Fintype.card Enc = (2 ^ n) ^ M * 2 ^ M * (2 ^ (2 * n) + 1) := by
        dsimp only [Enc]
        simp [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool, mul_assoc]
      have hmul_le :
          (2 ^ n) ^ M * 2 ^ M * (2 ^ (2 * n) + 1) ≤ 2 ^ (n * M) * 2 ^ M * 2 ^ (2 * n + 1) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ hfin
      have hpow_eq : 2 ^ (n * M) * 2 ^ M * 2 ^ (2 * n + 1) = 2 ^ (n * M + M + 2 * n + 1) := by
        rw [← pow_add, ← pow_add]
        ring_nf
      have hexp_le : n * M + M + 2 * n + 1 ≤ 2 * n * M + 3 * n := by
        have hM_le : M ≤ n * M := Nat.le_mul_of_pos_left M hn
        nlinarith
      exact (hcard_eq.le.trans hmul_le).trans
        (hpow_eq.le.trans (Nat.pow_le_pow_right (by norm_num) hexp_le))
    have hcard_pow : (sparseSignZeroBall n k d).card ≤ 2 ^ (2 * n * M + 3 * n) :=
      hcard_le.trans hcard_enc
    have hdk_real : (2 : ℝ) ^ n ≤ (d : ℝ) * (k : ℝ) := by exact_mod_cast hdk
    have hunit_ge : (1 : ℝ) ≤ (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n := by
      have h1 : (2 : ℝ) ^ n ≤ (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) :=
        calc (2 : ℝ) ^ n ≤ (d : ℝ) * (k : ℝ) := hdk_real
          _ = (d : ℝ) * (k : ℝ) * 1 := by ring
          _ ≤ (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) :=
              mul_le_mul_of_nonneg_left hlogb_ge (by positivity)
      exact (one_le_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr h1
    have hM_bound :
        (M : ℝ) ≤ 49 * ((d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) := by
      have htarget_nn : 0 ≤ target := by
        dsimp only [target]
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hlog5 : 0 ≤ Real.log (5 * (k : ℝ)) := Real.log_nonneg (by linarith)
        positivity
      have hceil : (M : ℝ) < target + 1 := Nat.ceil_lt_add_one htarget_nn
      have hlog5 := log_five_mul_le hk
      have htarget_le :
          target ≤ 48 * ((d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) := by
        dsimp only [target]
        calc 16 * (d : ℝ) * (k : ℝ) * Real.log (5 * (k : ℝ)) / (2 : ℝ) ^ n
            ≤ 16 * (d : ℝ) * (k : ℝ) * (3 * Real.logb 2 (k : ℝ)) / (2 : ℝ) ^ n := by
              gcongr
          _ = 48 * ((d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) := by ring
      linarith
    have hexp_bound :
        ((2 * n * M + 3 * n : ℕ) : ℝ) ≤
          101 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n := by
      push_cast
      calc 2 * (n : ℝ) * (M : ℝ) + 3 * (n : ℝ)
          ≤ 2 * (n : ℝ) * (49 * ((d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n)) +
              3 * (n : ℝ) * ((d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) := by
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith [hM_bound, hunit_ge]
        _ = 101 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n := by ring
    calc ((sparseSignZeroBall n k d).card : ℝ)
        ≤ ((2 ^ (2 * n * M + 3 * n) : ℕ) : ℝ) := by exact_mod_cast hcard_pow
      _ = (2 : ℝ) ^ ((2 * n * M + 3 * n : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (101 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_bound

/-- **Corollary 3.3**: existential universal-constant version matching Haviv–Regev (CCC 2015),
Corollary 3.3. -/
theorem cor_3_3_sparse_signZero_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k d : ℕ}, 1 ≤ n → 2 ≤ k →
      ((sparseSignZeroBall n k d).card : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) :=
  ⟨101, by norm_num, fun hn hk ↦ cor_3_3_sparse_signZero_count_explicit hn hk⟩

/-! ### Corollary 3.4 and Theorem 1.1: List-decoding size of Fourier-sparse Boolean functions -/

/-- **Corollary 3.4 (explicit constant `C = 404`)**: for `n ≥ 1`, `k ≥ 2`, `d : ℕ`, and every
`k`-Fourier-sparse Boolean function `f : 𝔽₂ⁿ → ℝ`, the list-decoding ball of radius `d` around
`f` has size at most `2 ^ (404 · n · d · k · log₂ k / 2 ^ n)`. -/
theorem cor_3_4_list_decoding_sparse_explicit {n k d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hf_bool : IsBooleanValued f) (hf_sp : IsFourierSparse k f) :
    ((listDecodingBall k d f).card : ℝ) ≤
      (2 : ℝ) ^ (404 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) := by
  have hmap : ∀ g ∈ listDecodingBall k d f,
      ∃ h ∈ sparseSignZeroBall n (2 * k) d, ternToRealFn h = fun x ↦ f x - boolToRealFn g x := by
    intro g hg
    rw [mem_listDecodingBall] at hg
    have hval : IsSignZeroValued (fun x ↦ f x - boolToRealFn g x) :=
      isSignZeroValued_sub_of_isBooleanValued hf_bool (isBooleanValued_boolToRealFn g)
    obtain ⟨h, hh⟩ := exists_ternToRealFn_of_isSignZeroValued hval
    refine ⟨h, ?_, hh⟩
    rw [mem_sparseSignZeroBall, hh]
    refine ⟨?_, ?_⟩
    · rw [isFourierSparse_iff] at hf_sp ⊢
      have hg_sp : fourierSparsity (boolToRealFn g) ≤ k := isFourierSparse_iff.mp hg.1
      exact (fourierSparsity_sub_le f (boolToRealFn g)).trans (by omega)
    · rw [← funcDist_eq_card_funcSupport_sub]
      exact hg.2
  choose mapFun hmap_mem hmap_eq using
    fun g (hg : g ∈ listDecodingBall k d f) ↦ hmap g hg
  have hinj : ∀ g₁ (hg₁ : g₁ ∈ listDecodingBall k d f)
      g₂ (hg₂ : g₂ ∈ listDecodingBall k d f),
      mapFun g₁ hg₁ = mapFun g₂ hg₂ → g₁ = g₂ := by
    intro g₁ hg₁ g₂ hg₂ heq
    have h1 := hmap_eq g₁ hg₁
    have h2 := hmap_eq g₂ hg₂
    rw [heq] at h1
    have hdiff : (fun x ↦ f x - boolToRealFn g₁ x) = (fun x ↦ f x - boolToRealFn g₂ x) :=
      h1.symm.trans h2
    have hg_eq : boolToRealFn g₁ = boolToRealFn g₂ := by
      funext x
      have hx := congrFun hdiff x
      linarith
    exact boolToRealFn_injective hg_eq
  have hcard_le : (listDecodingBall k d f).card ≤ (sparseSignZeroBall n (2 * k) d).card := by
    let ι₁ := {g // g ∈ listDecodingBall k d f}
    let ι₂ := {h // h ∈ sparseSignZeroBall n (2 * k) d}
    let emb : ι₁ → ι₂ := fun ⟨g, hg⟩ ↦ ⟨mapFun g hg, hmap_mem g hg⟩
    have hemb : Function.Injective emb := by
      rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ h
      have h' : mapFun g₁ hg₁ = mapFun g₂ hg₂ := congrArg Subtype.val h
      exact Subtype.ext (hinj g₁ hg₁ g₂ hg₂ h')
    have h1 := Fintype.card_le_of_injective emb hemb
    simpa [ι₁, ι₂, Fintype.card_coe] using h1
  have hcs33 := cor_3_3_sparse_signZero_count_explicit (d := d) hn (by omega : 2 ≤ 2 * k)
  have hlog_2k : Real.logb 2 (2 * (k : ℝ)) ≤ 2 * Real.logb 2 (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [Real.logb_mul (by norm_num) hk_pos.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    linarith [logb_two_ge_one hk]
  have hexp_le :
      101 * (n : ℝ) * (d : ℝ) * ((2 * k : ℕ) : ℝ) * Real.logb 2 ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ n ≤
        404 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n := by
    push_cast
    calc 101 * (n : ℝ) * (d : ℝ) * (2 * (k : ℝ)) * Real.logb 2 (2 * (k : ℝ)) / (2 : ℝ) ^ n
        ≤ 101 * (n : ℝ) * (d : ℝ) * (2 * (k : ℝ)) * (2 * Real.logb 2 (k : ℝ)) / (2 : ℝ) ^ n := by
          gcongr
      _ = 404 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n := by ring
  calc ((listDecodingBall k d f).card : ℝ)
      ≤ ((sparseSignZeroBall n (2 * k) d).card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ (2 : ℝ) ^ (101 * (n : ℝ) * (d : ℝ) * ((2 * k : ℕ) : ℝ) *
          Real.logb 2 ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ n) := hcs33
    _ ≤ (2 : ℝ) ^ (404 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

/-- **Corollary 3.4**: existential universal-constant version matching Haviv–Regev (CCC 2015),
Corollary 3.4. -/
theorem cor_3_4_list_decoding_sparse :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k d : ℕ} {f : (Fin n → Bool) → ℝ},
      1 ≤ n → 2 ≤ k → IsBooleanValued f → IsFourierSparse k f →
      ((listDecodingBall k d f).card : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) :=
  ⟨404, by norm_num, fun hn hk hf_bool hf_sp ↦
    cor_3_4_list_decoding_sparse_explicit hn hk hf_bool hf_sp⟩

/-- **Theorem 1.1 (Main Theorem, explicit constant `C = 808`)**: for `n ≥ 1`, `k ≥ 2`, `d : ℕ`,
and an arbitrary function `f : 𝔽₂ⁿ → ℝ`, the number of `k`-Fourier-sparse Boolean functions
within Hamming distance `d` of `f` is at most `2 ^ (808 · n · d · k · log₂ k / 2 ^ n)`. -/
theorem thm_1_1_list_decoding_explicit {n k d : ℕ} (f : (Fin n → Bool) → ℝ)
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ((listDecodingBall k d f).card : ℝ) ≤
      (2 : ℝ) ^ (808 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) := by
  by_cases hempty : (listDecodingBall k d f).Nonempty
  · obtain ⟨g₀, hg₀⟩ := hempty
    have hg₀_mem := mem_listDecodingBall.mp hg₀
    have hsub : listDecodingBall k d f ⊆ listDecodingBall k (2 * d) (boolToRealFn g₀) := by
      intro g hg
      have hg_mem := mem_listDecodingBall.mp hg
      rw [mem_listDecodingBall]
      refine ⟨hg_mem.1, ?_⟩
      have htri := funcDist_triangle (boolToRealFn g₀) f (boolToRealFn g)
      rw [funcDist_symm (boolToRealFn g₀) f] at htri
      omega
    have hcard_le : (listDecodingBall k d f).card ≤
      (listDecodingBall k (2 * d) (boolToRealFn g₀)).card :=
      Finset.card_le_card hsub
    have h34 := cor_3_4_list_decoding_sparse_explicit (d := 2 * d) hn hk
      (isBooleanValued_boolToRealFn g₀) hg₀_mem.1
    have heq :
        404 * (n : ℝ) * ((2 * d : ℕ) : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n =
          808 * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n := by
      push_cast
      ring
    rw [heq] at h34
    exact (Nat.cast_le.mpr hcard_le).trans h34
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Theorem 1.1 (Main Theorem)**: existential universal-constant version matching Haviv–Regev
(CCC 2015), Theorem 1.1. -/
theorem thm_1_1_list_decoding :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k d : ℕ} (f : (Fin n → Bool) → ℝ),
      1 ≤ n → 2 ≤ k →
      ((listDecodingBall k d f).card : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ) * (d : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) / (2 : ℝ) ^ n) :=
  ⟨808, by norm_num, fun f hn hk ↦ thm_1_1_list_decoding_explicit f hn hk⟩

/-! ### Section 1.1: Tightness lower bound via subspaces of codimension `c` -/

private noncomputable def subspaceIndicatorBool {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (x : Fin n → Bool) : Bool :=
  by classical exact decide (bitStringZModEquiv x ∈ W)

private theorem boolToRealFn_subspaceIndicatorBool {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    boolToRealFn (subspaceIndicatorBool W) = affineIndicator W.toAffineSubspace := by
  classical
  funext x
  rw [boolToRealFn_apply, affineIndicator_apply, Submodule.mem_toAffineSubspace]
  dsimp only [subspaceIndicatorBool]
  by_cases hx : bitStringZModEquiv x ∈ W <;> simp [hx]

private theorem subspaceIndicatorBool_injective {n : ℕ} :
    Function.Injective (subspaceIndicatorBool (n := n)) := by
  classical
  intro W₁ W₂ h
  ext v
  have hx := congrFun h (bitStringZModEquiv.symm v)
  simp only [subspaceIndicatorBool, Equiv.apply_symm_apply, decide_eq_decide] at hx
  exact hx

private theorem funcDist_zero_subspaceIndicatorBool {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    funcDist 0 (boolToRealFn (subspaceIndicatorBool W)) = 2 ^ Module.finrank (ZMod 2) W := by
  classical
  rw [funcDist_eq_card]
  have hfilter :
      (Finset.univ.filter fun x : Fin n → Bool ↦
        (0 : (Fin n → Bool) → ℝ) x ≠ boolToRealFn (subspaceIndicatorBool W) x) =
      Finset.univ.filter fun x : Fin n → Bool ↦ bitStringZModEquiv x ∈ W := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, boolToRealFn_apply]
    dsimp only [subspaceIndicatorBool]
    by_cases hx : bitStringZModEquiv x ∈ W <;> simp [hx]
  rw [hfilter]
  have hcard_eq :
      (Finset.univ.filter fun x : Fin n → Bool ↦ bitStringZModEquiv x ∈ W).card =
        Fintype.card W := by
    refine Finset.card_bij (fun x hx ↦ ⟨bitStringZModEquiv x, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro x₁ _ x₂ _ h
      exact bitStringZModEquiv.injective (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩ _
      exact ⟨bitStringZModEquiv.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩,
        Subtype.ext (bitStringZModEquiv.apply_symm_apply v)⟩
  rw [hcard_eq]
  have hb := Module.card_fintype (Module.finBasis (ZMod 2) W)
  simpa [Fintype.card_fin, ZMod.card] using hb

/-- **Section 1.1 Tightness (`qBinom` form)**: for `c ≤ n`, every linear subspace
`W ≤ (Fin n → ZMod 2)` of codimension `c` (dimension `n - c`) yields a `2 ^ c`-Fourier-sparse
Boolean function of Hamming weight `2 ^ (n - c)`, so at least `qBinom 2 n (n - c)` functions lie
in `listDecodingBall (2 ^ c) (2 ^ (n - c)) 0`. -/
theorem listDecodingBall_subspace_lower_bound {n c : ℕ} (hc : c ≤ n) :
    qBinom 2 n (n - c) ≤ (listDecodingBall (n := n) (2 ^ c) (2 ^ (n - c)) 0).card := by
  classical
  let subs : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    Finset.univ.filter fun W ↦ Module.finrank (ZMod 2) W = n - c
  have hmem : ∀ W ∈ subs,
      subspaceIndicatorBool W ∈ listDecodingBall (n := n) (2 ^ c) (2 ^ (n - c)) 0 := by
    intro W hW
    rw [Finset.mem_filter] at hW
    rw [mem_listDecodingBall, boolToRealFn_subspaceIndicatorBool]
    refine ⟨?_, ?_⟩
    · refine claim_2_4_affineIndicator_fourierSparse W.toAffineSubspace ?_ ?_
      · exact ⟨0, W.zero_mem⟩
      · rw [Submodule.toAffineSubspace_direction, hW.2]
        omega
    · rw [← boolToRealFn_subspaceIndicatorBool, funcDist_zero_subspaceIndicatorBool, hW.2]
  have hcard_le : subs.card ≤ (listDecodingBall (n := n) (2 ^ c) (2 ^ (n - c)) 0).card :=
    Finset.card_le_card_of_injOn subspaceIndicatorBool hmem
      fun _ _ _ _ h ↦ subspaceIndicatorBool_injective h
  have hq : subs.card = qBinom 2 n (n - c) := by
    have h := Submodule.card_finrank_eq (F := ZMod 2) (V := Fin n → ZMod 2) (n - c)
    simpa [subs, ZMod.card, Module.finrank_pi, Fintype.card_fin] using h
  rw [← hq]
  exact hcard_le

/-- **Section 1.1 Tightness (exponential asymptotic form)**: for `1 ≤ c` and `10 * c ≤ 9 * n`,
setting `k = 2 ^ c` and `d = 2 ^ (n - c) = 2 ^ n / k`, the list-decoding ball around `0` has size
at least `2 ^ ((n - c) * c) ≥ 2 ^ (0.1 · n · d · k · log₂ k / 2 ^ n)`. -/
theorem thm_1_1_tightness_lower_bound {n c : ℕ} (hc_pos : 1 ≤ c) (hc_le : 10 * c ≤ 9 * n) :
    (2 : ℝ) ^ ((1 / 10 : ℝ) * (n : ℝ) * ((2 ^ (n - c) : ℕ) : ℝ) * ((2 ^ c : ℕ) : ℝ) *
        Real.logb 2 ((2 ^ c : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤
      ((listDecodingBall (n := n) (2 ^ c) (2 ^ (n - c)) 0).card : ℝ) := by
  have hcn : c ≤ n := by omega
  have hqb_le : ((qBinom 2 n (n - c) : ℕ) : ℝ) ≤
      ((listDecodingBall (n := n) (2 ^ c) (2 ^ (n - c)) 0).card : ℝ) := by
    exact_mod_cast listDecodingBall_subspace_lower_bound hcn
  have hpow_le : (2 : ℝ) ^ ((n - c) * (n - (n - c))) ≤ ((qBinom 2 n (n - c) : ℕ) : ℝ) :=
    natCast_pow_mul_sub_le_qBinom (q := 2) (by norm_num) (Nat.sub_le n c)
  have hsub_eq : n - (n - c) = c := Nat.sub_sub_self hcn
  rw [hsub_eq] at hpow_le
  have hlow : (2 : ℝ) ^ (((n - c) * c : ℕ) : ℝ) ≤
      ((listDecodingBall (n := n) (2 ^ c) (2 ^ (n - c)) 0).card : ℝ) := by
    rw [Real.rpow_natCast]
    exact hpow_le.trans hqb_le
  have hexp_le :
      (1 / 10 : ℝ) * (n : ℝ) * ((2 ^ (n - c) : ℕ) : ℝ) * ((2 ^ c : ℕ) : ℝ) *
          Real.logb 2 ((2 ^ c : ℕ) : ℝ) / (2 : ℝ) ^ n ≤
        (((n - c) * c : ℕ) : ℝ) := by
    have hlogb : Real.logb 2 ((2 ^ c : ℕ) : ℝ) = (c : ℝ) := by
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    have hpow_mul : ((2 ^ (n - c) : ℕ) : ℝ) * ((2 ^ c : ℕ) : ℝ) = (2 : ℝ) ^ n := by
      push_cast
      rw [← pow_add, Nat.sub_add_cancel hcn]
    rw [hlogb]
    have hfrac :
        (1 / 10 : ℝ) * (n : ℝ) * ((2 ^ (n - c) : ℕ) : ℝ) * ((2 ^ c : ℕ) : ℝ) * (c : ℝ) /
            (2 : ℝ) ^ n =
          (1 / 10 : ℝ) * (n : ℝ) * (c : ℝ) := by
      calc (1 / 10 : ℝ) * (n : ℝ) * ((2 ^ (n - c) : ℕ) : ℝ) * ((2 ^ c : ℕ) : ℝ) * (c : ℝ) /
              (2 : ℝ) ^ n
          = (1 / 10 : ℝ) * (n : ℝ) * (((2 ^ (n - c) : ℕ) : ℝ) * ((2 ^ c : ℕ) : ℝ)) * (c : ℝ) /
              (2 : ℝ) ^ n := by ring
        _ = (1 / 10 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n * (c : ℝ) / (2 : ℝ) ^ n := by rw [hpow_mul]
        _ = (1 / 10 : ℝ) * (n : ℝ) * (c : ℝ) := by
            have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp
    rw [hfrac]
    have hnc : (((n - c) * c : ℕ) : ℝ) = ((n : ℝ) - (c : ℝ)) * (c : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hcn]
    rw [hnc]
    have h10c : 10 * (c : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast hc_le
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hc_pos : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    nlinarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans hlow

end Papers.lipics_ccc_2015_58
