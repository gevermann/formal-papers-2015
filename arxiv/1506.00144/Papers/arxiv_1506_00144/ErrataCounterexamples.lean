module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José de Jesús Hernández Serda, "On the
   classificaction of irrational numbers", arXiv:1506.00144 (v2),
   https://arxiv.org/abs/1506.00144v2. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_00144.Defs
public import Papers.arxiv_1506_00144.DiophantineSpeed
public import Papers.arxiv_1506_00144.EulerExample
public import Papers.arxiv_1506_00144.LyapunovBrjuno

import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Dynamics.Circle.ConvergentError
import PaperLib.Dynamics.Circle.Ostrowski
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Counterexamples to Compiled-Source Discrepancies in `arXiv:1506.00144v2`

This module formalizes genuine-carrier counterexamples to all six compiled-source mathematical
discrepancies in `arXiv:1506.00144v2` (*On the classification of irrational numbers*, by José de
Jesús Hernández Serda), plus retained `v1` sharpness witnesses
(`lowerLyapunovExp_goldenRatio_sub_one_eq` and
`exists_upperLyapunovExp_finite_not_bdd_by_const_mul_exp`, corresponding to Proposition 3 and its
proof which were removed in `v2`), verified completely under standard Lean axioms.

## Main declarations

- `exists_finite_upperLyapunovExp_not_mem_diophantineAll`: a sparse-spike irrational in `(0, 1)`
  with finite `upperLyapunovExp` and `upperDigitLyapunovExp` lying outside `DiophantineClassOf 1`
  and `diophantineAll`.
- `not_diophantineAll_of_upperLyapunovExp_lt_top`: negated-universal disproof of the first claim
  of `Theorem` (`\label{Lyapunov_Diophantine}`, `main.tex:154-158`, `arXiv:1506.00144v2`) under
  `α ∈ Icc (0 : ℝ) 1` and `Irrational α`.
- `exists_neg_limsup_log_dist_ne_upperLyapunovExp`: on the same sparse-spike irrational,
  `-limsup ((1 / n) * log |α - p_n / q_n|)` strictly disagrees with `upperLyapunovExp α`.
- `den_convergent_goldenRatio_sub_one`, `hasLyapunovExp_goldenRatio_sub_one`,
  `lowerLyapunovExp_goldenRatio_sub_one_eq`: exact Fibonacci convergent denominators and exact
  Lyapunov exponent `2 * log φ` for `φ - 1 ∈ (0, 1)` (retained `v1` sharpness witness for
  `v1` Proposition 3, removed in `v2`).
- `goldenRatio_den_lt_pow`, `tsum_inv_den_goldenRatio_gt`, `tsum_log_div_den_goldenRatio_gt`:
  strict reversal of `q_n ≥ φ^n` and of both explicit series upper bounds at `φ = (1 + √5) / 2`.
- `exp_one_explicit_threshold_counterexample`: counterexample to the explicit `n ≥ 2 / γ`
  threshold for Euler's constant `e` at `γ = 2, n = 1`.
- `boundedType_upperLyapunovExp_gt_log_bound`: counterexample to the bound `λ⁺(α) ≤ log(M + 1)`
  at `α = φ - 1` (`M = 1`).
- `exists_upperLyapunovExp_finite_not_bdd_by_const_mul_exp`: an irrational in `(0, 1)` with exact
  finite Lyapunov exponent `λ⁻(α) = λ⁺(α) = 2 log φ` whose convergent denominators are not bounded
  above by `B * exp (n * L / 2)` for any `B > 0` and `N : ℕ` (retained `v1` witness corresponding
  to the proof of `v1` Proposition 3, removed in `v2`).
- `exists_mem_diophantineClassOf_and_approximatedAtSpeed`: an irrational lying in
  `DiophantineClassOf 1` that is simultaneously approximated at speed `q ↦ q ^ (-(2 + 1))`.

## Source correspondence

- `main.tex:154-158, 160-169, 173`: `Theorem` first claim
  (`λ⁺ < ∞ → D(+)`) and proof step `κ⁺(α) = ∞`
  (`exists_finite_upperLyapunovExp_not_mem_diophantineAll`,
  `not_diophantineAll_of_upperLyapunovExp_lt_top`).
- `main.tex:143`: signed formula `λ⁺(α) = -limsup (1/n) log |α - p_n/q_n|`
  (`exists_neg_limsup_log_dist_ne_upperLyapunovExp`).
- `main.tex:128-131`: `q_n ≥ φ^n` and explicit series upper bounds for `∑ q_n⁻¹` and
  `∑ (log q_n) / q_n` (`goldenRatio_den_lt_pow`, `tsum_inv_den_goldenRatio_gt`,
  `tsum_log_div_den_goldenRatio_gt`).
- `main.tex:177`: explicit threshold `n ≥ 2 / γ` for `e`
  (`exp_one_explicit_threshold_counterexample`).
- `main.tex:170`: bounded-type upper bound `λ⁺(α) ≤ log(M + 1)`
  (`boundedType_upperLyapunovExp_gt_log_bound`).
- `main.tex:77`: fixed-`γ` mutual exclusivity claim in the proof of Proposition 1
  (`exists_mem_diophantineClassOf_and_approximatedAtSpeed`).
- Supplementary (`v1`, removed in `v2`): `lowerLyapunovExp_goldenRatio_sub_one_eq` and
  `exists_upperLyapunovExp_finite_not_bdd_by_const_mul_exp`.
-/

namespace Papers.arxiv_1506_00144

open Filter Set
open scoped Topology

public section

/-! ### Private Continued-Fraction Utilities -/

private lemma infEvalInt_zero_mem_Ioo {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    GenContFract.infEvalInt 0 a ∈ Ioo (0 : ℝ) 1 :=
  ⟨GenContFract.infEvalInt_zero_pos ha, GenContFract.infEvalInt_zero_lt_one ha⟩

private lemma partialQuotient_infEvalInt_zero {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (k : ℕ) :
    (GenContFract.infEvalInt 0 a).partialQuotient k = a (k + 1) := by
  have hα := GenContFract.irrational_infEvalInt 0 ha
  have hIco : GenContFract.infEvalInt 0 a ∈ Ico (0 : ℝ) 1 :=
    ⟨(GenContFract.infEvalInt_zero_pos ha).le, GenContFract.infEvalInt_zero_lt_one ha⟩
  rw [← PaperLib.Dynamics.cfPartQuotNat_succ_eq_partialQuotient hα k,
    ← GenContFract.cfDigit_eq_cfPartQuotNat hIco k,
    GenContFract.cfDigit_infEvalInt_zero ha (Nat.succ_pos k)]

private lemma den_convergent_infEvalInt_zero {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    ((GenContFract.infEvalInt 0 a).convergent n).den = GenContFract.cfDenSeq a n := by
  have hα := GenContFract.irrational_infEvalInt 0 ha
  have hIco : GenContFract.infEvalInt 0 a ∈ Ico (0 : ℝ) 1 :=
    ⟨(GenContFract.infEvalInt_zero_pos ha).le, GenContFract.infEvalInt_zero_lt_one ha⟩
  rw [Dynamics.den_convergent_eq_convDen hα n,
    ← GenContFract.cfDenSeq_cfDigit_eq_convDen hIco n]
  exact GenContFract.cfDenSeq_congr fun j hj _ ↦ GenContFract.cfDigit_infEvalInt_zero ha hj

private lemma cfDenSeq_le_prod_add_one {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    GenContFract.cfDenSeq a n ≤ ∏ j ∈ Finset.range n, (a (j + 1) + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [GenContFract.cfDenSeq_add_two, Finset.prod_range_succ,
        mul_comm (∏ j ∈ Finset.range (k + 1), (a (j + 1) + 1))]
      have hmono : GenContFract.cfDenSeq a k ≤ GenContFract.cfDenSeq a (k + 1) :=
        GenContFract.cfDenSeq_mono (fun j hj _ ↦ ha j hj) (Nat.le_succ k)
      have hstep : a (k + 2) * GenContFract.cfDenSeq a (k + 1) + GenContFract.cfDenSeq a k ≤
          (a (k + 2) + 1) * GenContFract.cfDenSeq a (k + 1) := by
        rw [add_mul, one_mul]
        exact Nat.add_le_add_left hmono _
      exact hstep.trans (Nat.mul_le_mul_left _ (ih (k + 1) (by omega)))

private lemma infinite_of_infinite_convergent {α : ℝ} (hα : Irrational α)
    {S : Set ℕ} (hS : S.Infinite) {T : Set ℚ}
    (hsub : ∀ n ∈ S, α.convergent n ∈ T) : T.Infinite := by
  intro hfin
  have hden_fin : (Rat.den '' T).Finite := hfin.image Rat.den
  obtain ⟨M, hM⟩ := hden_fin.bddAbove
  have htend := (Real.tendsto_den_convergent hα).eventually (eventually_ge_atTop (M + 1))
  rw [eventually_atTop] at htend
  obtain ⟨N, hN⟩ := htend
  obtain ⟨n, hnS, hNn⟩ := hS.exists_gt N
  have hle : (α.convergent n).den ≤ M := hM ⟨α.convergent n, hsub n hnS, rfl⟩
  have hge : M + 1 ≤ (α.convergent n).den := hN n hNn.le
  omega

/-! ### 1. Sparse-Spike Irrational: Finite `λ⁺` Outside `D(1)` and `λ⁻ < λ⁺` -/

private def spikeSeq (j : ℕ) : ℕ :=
  if ∃ m ∈ Finset.range j, 1 ≤ m ∧ j = 4 ^ m + 1 then 2 ^ (2 * (j - 1)) else 1

private def spikeExp (j : ℕ) : ℕ :=
  if ∃ m ∈ Finset.range j, 1 ≤ m ∧ j = 4 ^ m + 1 then 2 * (j - 1) else 0

private lemma one_le_spikeSeq (j : ℕ) : 1 ≤ spikeSeq j := by
  dsimp only [spikeSeq]
  split_ifs
  · exact Nat.one_le_pow _ _ (by norm_num)
  · exact le_rfl

private lemma lt_four_pow_self (m : ℕ) : m < 4 ^ m :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by norm_num) m)

private lemma spikeSeq_four_pow_add_one {m : ℕ} (hm : 1 ≤ m) :
    spikeSeq (4 ^ m + 1) = 2 ^ (2 * 4 ^ m) := by
  dsimp only [spikeSeq]
  have hcond : ∃ r ∈ Finset.range (4 ^ m + 1), 1 ≤ r ∧ 4 ^ m + 1 = 4 ^ r + 1 :=
    ⟨m, Finset.mem_range.mpr ((lt_four_pow_self m).trans (Nat.lt_succ_self _)), hm, rfl⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
  simp

private lemma spikeExp_succ_eq_zero_or (j : ℕ) :
    (∃ r, 1 ≤ r ∧ j = 4 ^ r) → spikeExp (j + 1) = 2 * j := by
  rintro ⟨r, hr, rfl⟩
  dsimp only [spikeExp]
  have hcond : ∃ m ∈ Finset.range (4 ^ r + 1), 1 ≤ m ∧ 4 ^ r + 1 = 4 ^ m + 1 :=
    ⟨r, Finset.mem_range.mpr ((lt_four_pow_self r).trans (Nat.lt_succ_self _)), hr, rfl⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
  simp

private lemma spikeExp_succ_eq_zero_of_not {j : ℕ} (h : ¬ ∃ r, 1 ≤ r ∧ j = 4 ^ r) :
    spikeExp (j + 1) = 0 := by
  dsimp only [spikeExp]
  refine ite_eq_right_iff.mpr fun hcond ↦ ?_
  obtain ⟨m, _, hm, heq⟩ := hcond
  exact (h ⟨m, hm, by omega⟩).elim

private lemma spikeSeq_add_one_le (j : ℕ) : spikeSeq j + 1 ≤ 2 * 2 ^ (spikeExp j) := by
  dsimp only [spikeSeq, spikeExp]
  split_ifs
  · have hpos : 1 ≤ 2 ^ (2 * (j - 1)) := Nat.one_le_pow _ _ (by norm_num)
    omega
  · norm_num

private lemma sum_two_mul_four_pow (m : ℕ) (hm : 1 ≤ m) :
    3 * (∑ r ∈ Finset.Ico 1 m, 2 * 4 ^ r) + 8 = 2 * 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ, mul_comm]
    omega

private lemma sum_spikeExp_range_four_pow (m : ℕ) :
    ∑ j ∈ Finset.range (4 ^ m), spikeExp (j + 1) = ∑ r ∈ Finset.Ico 1 m, 2 * 4 ^ r := by
  have himg : (Finset.Ico 1 m).image (fun r : ℕ ↦ 4 ^ r) ⊆ Finset.range (4 ^ m) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_Ico] at hr
    exact Finset.mem_range.mpr (Nat.pow_lt_pow_right (by norm_num) hr.2)
  rw [← Finset.sum_subset himg]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.pow_right_injective (by norm_num) hab)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    exact spikeExp_succ_eq_zero_or (4 ^ r) ⟨r, hr.1, rfl⟩
  · intro j hj hnot
    refine spikeExp_succ_eq_zero_of_not ?_
    rintro ⟨r, hr, rfl⟩
    apply hnot
    refine Finset.mem_image.mpr ⟨r, Finset.mem_Ico.mpr ⟨hr, ?_⟩, rfl⟩
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (Finset.mem_range.mp hj)

private lemma three_mul_sum_spikeExp_four_pow_le {m : ℕ} (hm : 1 ≤ m) :
    3 * (∑ j ∈ Finset.range (4 ^ m), spikeExp (j + 1)) ≤ 2 * 4 ^ m := by
  rw [sum_spikeExp_range_four_pow m]
  linarith [sum_two_mul_four_pow m hm]

private lemma three_mul_sum_spikeExp_le (n : ℕ) :
    3 * (∑ j ∈ Finset.range n, spikeExp (j + 1)) ≤ 8 * n := by
  by_cases hn : n ≤ 4
  · have hzero : ∑ j ∈ Finset.range n, spikeExp (j + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ spikeExp_succ_eq_zero_of_not ?_
      rintro ⟨r, hr, rfl⟩
      have h1 : 4 ≤ 4 ^ r := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      have h2 : 4 ^ r < n := Finset.mem_range.mp hj
      omega
    rw [hzero]
    omega
  · set m : ℕ := Nat.log 4 (n - 1)
    have h4le : 4 ^ m ≤ n - 1 := Nat.pow_log_le_self 4 (by omega)
    have hlt : n - 1 < 4 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - 1)
    have hsub : Finset.range n ⊆ Finset.range (4 ^ (m + 1)) :=
      Finset.range_mono (by omega)
    have hsum_le : ∑ j ∈ Finset.range n, spikeExp (j + 1) ≤
        ∑ j ∈ Finset.range (4 ^ (m + 1)), spikeExp (j + 1) :=
      Finset.sum_le_sum_of_subset hsub
    have h3 := three_mul_sum_spikeExp_four_pow_le (m := m + 1) (Nat.succ_pos m)
    have hpow : 2 * 4 ^ (m + 1) = 8 * 4 ^ m := by rw [pow_succ]; ring
    omega

private lemma cfDenSeq_spikeSeq_le_two_pow (n : ℕ) :
    GenContFract.cfDenSeq spikeSeq n ≤
      2 ^ (n + ∑ j ∈ Finset.range n, spikeExp (j + 1)) := by
  calc GenContFract.cfDenSeq spikeSeq n
      ≤ ∏ j ∈ Finset.range n, (spikeSeq (j + 1) + 1) :=
        cfDenSeq_le_prod_add_one (fun i _ ↦ one_le_spikeSeq i) n
    _ ≤ ∏ j ∈ Finset.range n, (2 * 2 ^ (spikeExp (j + 1))) :=
        Finset.prod_le_prod fun j _ ↦ spikeSeq_add_one_le (j + 1)
    _ = (∏ _j ∈ Finset.range n, (2 : ℕ)) *
          ∏ j ∈ Finset.range n, 2 ^ (spikeExp (j + 1)) := Finset.prod_mul_distrib
    _ = 2 ^ n * 2 ^ (∑ j ∈ Finset.range n, spikeExp (j + 1)) := by
        rw [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]
    _ = 2 ^ (n + ∑ j ∈ Finset.range n, spikeExp (j + 1)) := (pow_add _ _ _).symm

private lemma cfDenSeq_spikeSeq_cube_le_four_pow {m : ℕ} (hm : 1 ≤ m) :
    (GenContFract.cfDenSeq spikeSeq (4 ^ m)) ^ 3 ≤ 2 ^ (5 * 4 ^ m) := by
  have h1 := cfDenSeq_spikeSeq_le_two_pow (4 ^ m)
  have h2 := three_mul_sum_spikeExp_four_pow_le hm
  calc (GenContFract.cfDenSeq spikeSeq (4 ^ m)) ^ 3
      ≤ (2 ^ (4 ^ m + ∑ j ∈ Finset.range (4 ^ m), spikeExp (j + 1))) ^ 3 :=
        Nat.pow_le_pow_left h1 3
    _ = 2 ^ ((4 ^ m + ∑ j ∈ Finset.range (4 ^ m), spikeExp (j + 1)) * 3) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (5 * 4 ^ m) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma cfDenSeq_spikeSeq_cube_le (n : ℕ) :
    (GenContFract.cfDenSeq spikeSeq n) ^ 3 ≤ 2 ^ (11 * n) := by
  have h1 := cfDenSeq_spikeSeq_le_two_pow n
  have h2 := three_mul_sum_spikeExp_le n
  calc (GenContFract.cfDenSeq spikeSeq n) ^ 3
      ≤ (2 ^ (n + ∑ j ∈ Finset.range n, spikeExp (j + 1))) ^ 3 := Nat.pow_le_pow_left h1 3
    _ = 2 ^ ((n + ∑ j ∈ Finset.range n, spikeExp (j + 1)) * 3) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma cfDenSeq_spikeSeq_succ_ge {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (2 * 4 ^ m) * GenContFract.cfDenSeq spikeSeq (4 ^ m) ≤
      GenContFract.cfDenSeq spikeSeq (4 ^ m + 1) := by
  have hge2 : 2 ≤ 4 ^ m := by
    calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have heq : 4 ^ m + 1 = (4 ^ m - 1) + 2 := by omega
  rw [heq, GenContFract.cfDenSeq_add_two, show (4 ^ m - 1) + 1 = 4 ^ m by omega, ← heq,
    spikeSeq_four_pow_add_one hm]
  exact Nat.le_add_right _ _

private noncomputable def spikeIrrational : ℝ :=
  GenContFract.infEvalInt 0 spikeSeq

private lemma spikeIrrational_mem_Ioo : spikeIrrational ∈ Ioo (0 : ℝ) 1 :=
  infEvalInt_zero_mem_Ioo fun i _ ↦ one_le_spikeSeq i

private lemma spikeIrrational_irrational : Irrational spikeIrrational :=
  GenContFract.irrational_infEvalInt 0 fun i _ ↦ one_le_spikeSeq i

private lemma upperLyapunovExp_spikeIrrational_le :
    upperLyapunovExp spikeIrrational ≤ (((22 / 3 : ℝ) * Real.log 2 : ℝ) : EReal) := by
  have hIcc : spikeIrrational ∈ Icc (0 : ℝ) 1 :=
    ⟨spikeIrrational_mem_Ioo.1.le, spikeIrrational_mem_Ioo.2.le⟩
  rw [upperLyapunovExp_eq_limsup_two_mul_log_den hIcc spikeIrrational_irrational]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine EReal.coe_le_coe_iff.mpr ?_
  have hden_eq : (spikeIrrational.convergent n).den = GenContFract.cfDenSeq spikeSeq n :=
    den_convergent_infEvalInt_zero (fun i _ ↦ one_le_spikeSeq i) n
  have hcube : (((spikeIrrational.convergent n).den : ℝ)) ^ 3 ≤ (2 : ℝ) ^ (11 * n) := by
    rw [hden_eq]
    exact_mod_cast cfDenSeq_spikeSeq_cube_le n
  have hqpos : (0 : ℝ) < (spikeIrrational.convergent n).den :=
    Nat.cast_pos.mpr (spikeIrrational.convergent n).den_pos
  have hlog : 3 * Real.log ((spikeIrrational.convergent n).den : ℝ) ≤
      (11 * (n : ℝ)) * Real.log 2 := by
    have h1 := Real.log_le_log (pow_pos hqpos 3) hcube
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : (2 / (n : ℝ)) * (3 * Real.log ((spikeIrrational.convergent n).den : ℝ)) ≤
      (2 / (n : ℝ)) * ((11 * (n : ℝ)) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_two hnR.le)
  have hrearr : (2 / (n : ℝ)) * (3 * Real.log ((spikeIrrational.convergent n).den : ℝ)) =
      3 * ((2 / (n : ℝ)) * Real.log ((spikeIrrational.convergent n).den : ℝ)) := by ring
  have hcancel : (2 / (n : ℝ)) * ((11 * (n : ℝ)) * Real.log 2) = 22 * Real.log 2 := by
    field_simp [hnR.ne']
    ring
  rw [hrearr, hcancel, div_eq_mul_inv] at hstep
  linarith

/-- There exists an irrational number in `(0, 1)` with finite upper Lyapunov exponent and finite
upper digit Lyapunov exponent that belongs to neither `DiophantineClassOf 1` nor
`diophantineAll`. -/
theorem exists_finite_upperLyapunovExp_not_mem_diophantineAll :
    ∃ α ∈ Ioo (0 : ℝ) 1, Irrational α ∧ upperLyapunovExp α < ⊤ ∧
      upperDigitLyapunovExp α < ⊤ ∧ α ∉ DiophantineClassOf 1 ∧ α ∉ diophantineAll := by
  have hIoo := spikeIrrational_mem_Ioo
  have hIcc : spikeIrrational ∈ Icc (0 : ℝ) 1 := ⟨hIoo.1.le, hIoo.2.le⟩
  have hα := spikeIrrational_irrational
  have hfin : upperLyapunovExp spikeIrrational < ⊤ :=
    upperLyapunovExp_spikeIrrational_le.trans_lt (EReal.coe_lt_top _)
  have hdigit : upperDigitLyapunovExp spikeIrrational < ⊤ :=
    (upperDigitLyapunovExp_le_upperLyapunovExp hIcc hα).trans_lt hfin
  have hnot1 : spikeIrrational ∉ DiophantineClassOf 1 := by
    intro hmem
    obtain ⟨C, hC, hbound⟩ := (mem_diophantineClassOf_iff_exists_den_bound zero_le_one hα).mp hmem
    set m : ℕ := ⌈C ^ 3⌉₊ + 1
    have hm : 1 ≤ m := Nat.succ_pos _
    have hden0 : (spikeIrrational.convergent (4 ^ m)).den =
        GenContFract.cfDenSeq spikeSeq (4 ^ m) :=
      den_convergent_infEvalInt_zero (fun i _ ↦ one_le_spikeSeq i) (4 ^ m)
    have hden1 : (spikeIrrational.convergent (4 ^ m + 1)).den =
        GenContFract.cfDenSeq spikeSeq (4 ^ m + 1) :=
      den_convergent_infEvalInt_zero (fun i _ ↦ one_le_spikeSeq i) (4 ^ m + 1)
    set q0 : ℕ := GenContFract.cfDenSeq spikeSeq (4 ^ m)
    set q1 : ℕ := GenContFract.cfDenSeq spikeSeq (4 ^ m + 1)
    have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by
      exact_mod_cast GenContFract.cfDenSeq_pos (fun j _ _ ↦ one_le_spikeSeq j) (n := 4 ^ m)
    have hnat_lb : 2 ^ (4 ^ m) * (q0 ^ 2) ^ 3 ≤ q1 ^ 3 := by
      have h1 : 2 ^ (2 * 4 ^ m) * q0 ≤ q1 := cfDenSeq_spikeSeq_succ_ge hm
      have hcube : q0 ^ 3 ≤ 2 ^ (5 * 4 ^ m) := cfDenSeq_spikeSeq_cube_le_four_pow hm
      calc 2 ^ (4 ^ m) * (q0 ^ 2) ^ 3
          = 2 ^ (4 ^ m) * q0 ^ 3 * q0 ^ 3 := by ring
        _ ≤ 2 ^ (4 ^ m) * 2 ^ (5 * 4 ^ m) * q0 ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcube)
        _ = (2 ^ (2 * 4 ^ m)) ^ 3 * q0 ^ 3 := by
            rw [← pow_add, ← pow_mul]
            congr 1
            ring
        _ = (2 ^ (2 * 4 ^ m) * q0) ^ 3 := (mul_pow _ _ 3).symm
        _ ≤ q1 ^ 3 := Nat.pow_le_pow_left h1 3
    have hreal_lb : (2 : ℝ) ^ (4 ^ m) * ((q0 : ℝ) ^ 2) ^ 3 ≤ (q1 : ℝ) ^ 3 := by
      exact_mod_cast hnat_lb
    have hub : (q1 : ℝ) < C * (q0 : ℝ) ^ 2 := by
      have hb := hbound (4 ^ m)
      rw [hden0, hden1] at hb
      have hrpow : (q0 : ℝ) ^ (1 + 1 : ℝ) = (q0 : ℝ) ^ 2 := by
        rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [hrpow] at hb
    have hreal_ub : (q1 : ℝ) ^ 3 < C ^ 3 * ((q0 : ℝ) ^ 2) ^ 3 := by
      have h1 := pow_lt_pow_left₀ hub (Nat.cast_nonneg q1) (by norm_num : 3 ≠ 0)
      rwa [mul_pow] at h1
    have hpow_lt : (2 : ℝ) ^ (4 ^ m) < C ^ 3 :=
      lt_of_mul_lt_mul_right (hreal_lb.trans_lt hreal_ub) (by positivity)
    have hC_lt : C ^ 3 < (2 : ℝ) ^ (4 ^ m) := by
      have h1 : C ^ 3 ≤ (⌈C ^ 3⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈C ^ 3⌉₊ < 2 ^ (4 ^ m) := by
        have hm1 : ⌈C ^ 3⌉₊ < m := Nat.lt_succ_self _
        exact hm1.trans ((lt_four_pow_self m).trans Nat.lt_two_pow_self)
      exact h1.trans_lt (by exact_mod_cast h2)
    exact hpow_lt.not_gt hC_lt
  have hnotAll : spikeIrrational ∉ diophantineAll := fun hall ↦
    hnot1 (diophantineAll_subset_diophantineClassOf zero_lt_one hall)
  exact ⟨spikeIrrational, hIoo, hα, hfin, hdigit, hnot1, hnotAll⟩

/-- Explicit negation of the first claim of `Theorem` (`\label{Lyapunov_Diophantine}`,
`main.tex:154-158`, `arXiv:1506.00144v2`) under standing hypotheses `α ∈ Icc (0 : ℝ) 1` and
`Irrational α`. -/
theorem not_diophantineAll_of_upperLyapunovExp_lt_top :
    ¬ ∀ α ∈ Icc (0 : ℝ) 1, Irrational α → upperLyapunovExp α < ⊤ → α ∈ diophantineAll := by
  intro h
  obtain ⟨α, hIoo, hα, hfin, _, _, hnotAll⟩ := exists_finite_upperLyapunovExp_not_mem_diophantineAll
  exact hnotAll (h α ⟨hIoo.1.le, hIoo.2.le⟩ hα hfin)

/-- There exists an irrational number in `(0, 1)` for which
`-limsup ((1 / n) log |α - p_n / q_n|)` does not equal `upperLyapunovExp α` (since
`lowerLyapunovExp α < upperLyapunovExp α`). -/
theorem exists_neg_limsup_log_dist_ne_upperLyapunovExp :
    ∃ α ∈ Ioo (0 : ℝ) 1, Irrational α ∧
      -limsup (fun n : ℕ ↦
        ((((1 / (n : ℝ)) * Real.log |α - (α.convergent n : ℝ)|) : ℝ) : EReal)) atTop ≠
        upperLyapunovExp α := by
  have hIoo := spikeIrrational_mem_Ioo
  have hIcc : spikeIrrational ∈ Icc (0 : ℝ) 1 := ⟨hIoo.1.le, hIoo.2.le⟩
  have hα := spikeIrrational_irrational
  have hlow : lowerLyapunovExp spikeIrrational ≤ (((10 / 3 : ℝ) * Real.log 2 : ℝ) : EReal) := by
    rw [lowerLyapunovExp_eq_liminf_two_mul_log_den hIcc hα]
    refine Filter.liminf_le_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    set m : ℕ := N + 1
    have hm : 1 ≤ m := Nat.succ_pos N
    refine ⟨4 ^ m, (Nat.le_succ N).trans (lt_four_pow_self m).le, ?_⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    have hden_eq : (spikeIrrational.convergent (4 ^ m)).den =
        GenContFract.cfDenSeq spikeSeq (4 ^ m) :=
      den_convergent_infEvalInt_zero (fun i _ ↦ one_le_spikeSeq i) (4 ^ m)
    have hcube : (((spikeIrrational.convergent (4 ^ m)).den : ℝ)) ^ 3 ≤
        (2 : ℝ) ^ (5 * 4 ^ m) := by
      rw [hden_eq]
      exact_mod_cast cfDenSeq_spikeSeq_cube_le_four_pow hm
    have hqpos : (0 : ℝ) < (spikeIrrational.convergent (4 ^ m)).den :=
      Nat.cast_pos.mpr (spikeIrrational.convergent (4 ^ m)).den_pos
    have hlog : 3 * Real.log ((spikeIrrational.convergent (4 ^ m)).den : ℝ) ≤
        (5 * ((4 ^ m : ℕ) : ℝ)) * Real.log 2 := by
      have h1 := Real.log_le_log (pow_pos hqpos 3) hcube
      rw [Real.log_pow, Real.log_pow] at h1
      simpa [Nat.cast_mul] using h1
    have h4pos : (0 : ℝ) < ((4 ^ m : ℕ) : ℝ) := by positivity
    have hstep : (2 / ((4 ^ m : ℕ) : ℝ)) *
          (3 * Real.log ((spikeIrrational.convergent (4 ^ m)).den : ℝ)) ≤
        (2 / ((4 ^ m : ℕ) : ℝ)) * ((5 * ((4 ^ m : ℕ) : ℝ)) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_two h4pos.le)
    have hrearr : (2 / ((4 ^ m : ℕ) : ℝ)) *
          (3 * Real.log ((spikeIrrational.convergent (4 ^ m)).den : ℝ)) =
        3 * ((2 / ((4 ^ m : ℕ) : ℝ)) *
          Real.log ((spikeIrrational.convergent (4 ^ m)).den : ℝ)) := by ring
    have hcancel : (2 / ((4 ^ m : ℕ) : ℝ)) * ((5 * ((4 ^ m : ℕ) : ℝ)) * Real.log 2) =
        10 * Real.log 2 := by
      field_simp [h4pos.ne']
      ring
    rw [hrearr, hcancel, div_eq_mul_inv] at hstep
    linarith
  have hhigh : (((11 / 3 : ℝ) * Real.log 2 : ℝ) : EReal) ≤ upperLyapunovExp spikeIrrational := by
    rw [upperLyapunovExp_eq_limsup_two_mul_log_den hIcc hα]
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    set m : ℕ := N + 2
    have hm1 : 1 ≤ m := by omega
    have h4ge : 16 ≤ 4 ^ m := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨4 ^ m + 1, by
      have := lt_four_pow_self m
      omega, ?_⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    have hden_eq : (spikeIrrational.convergent (4 ^ m + 1)).den =
        GenContFract.cfDenSeq spikeSeq (4 ^ m + 1) :=
      den_convergent_infEvalInt_zero (fun i _ ↦ one_le_spikeSeq i) (4 ^ m + 1)
    have hlb_nat : 2 ^ (2 * 4 ^ m) ≤ (spikeIrrational.convergent (4 ^ m + 1)).den := by
      rw [hden_eq]
      have hq0 : 1 ≤ GenContFract.cfDenSeq spikeSeq (4 ^ m) :=
        GenContFract.one_le_cfDenSeq (fun j _ _ ↦ one_le_spikeSeq j)
      exact (Nat.le_mul_of_pos_right _ hq0).trans (cfDenSeq_spikeSeq_succ_ge hm1)
    have hlb_real : (2 : ℝ) ^ (2 * 4 ^ m) ≤
        ((spikeIrrational.convergent (4 ^ m + 1)).den : ℝ) := by
      exact_mod_cast hlb_nat
    have hlog : (2 * ((4 ^ m : ℕ) : ℝ)) * Real.log 2 ≤
        Real.log ((spikeIrrational.convergent (4 ^ m + 1)).den : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hlb_real
      rw [Real.log_pow] at h1
      simpa [Nat.cast_mul] using h1
    have hden_pos : (0 : ℝ) < ((4 ^ m + 1 : ℕ) : ℝ) := by positivity
    have hratio : (11 / 3 : ℝ) ≤ (2 / ((4 ^ m + 1 : ℕ) : ℝ)) * (2 * ((4 ^ m : ℕ) : ℝ)) := by
      have h4R : (16 : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by exact_mod_cast h4ge
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      push_cast at h4R ⊢
      linarith
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    calc (11 / 3 : ℝ) * Real.log 2
        ≤ ((2 / ((4 ^ m + 1 : ℕ) : ℝ)) * (2 * ((4 ^ m : ℕ) : ℝ))) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hratio hlog2
      _ = (2 / ((4 ^ m + 1 : ℕ) : ℝ)) * ((2 * ((4 ^ m : ℕ) : ℝ)) * Real.log 2) := by ring
      _ ≤ (2 / ((4 ^ m + 1 : ℕ) : ℝ)) *
            Real.log ((spikeIrrational.convergent (4 ^ m + 1)).den : ℝ) :=
          mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_two hden_pos.le)
  have hlt_mid : (((10 / 3 : ℝ) * Real.log 2 : ℝ) : EReal) <
      (((11 / 3 : ℝ) * Real.log 2 : ℝ) : EReal) := by
    exact EReal.coe_lt_coe_iff.mpr (by linarith [Real.log_pos one_lt_two])
  have hstrict : lowerLyapunovExp spikeIrrational < upperLyapunovExp spikeIrrational :=
    hlow.trans_lt (hlt_mid.trans_le hhigh)
  refine ⟨spikeIrrational, hIoo, hα, ?_⟩
  rw [← lowerLyapunovExp_eq_neg_limsup_log_dist hIcc hα]
  exact hstrict.ne

/-! ### 2. Golden Ratio: Exact Lyapunov Exponent, Reversed Growth, and Bounded-Type Bound -/

private lemma cfDenSeq_const_one (n : ℕ) :
    GenContFract.cfDenSeq (fun _ : ℕ ↦ 1) n = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [Nat.fib]
    · simp [Nat.fib]
    · rw [GenContFract.cfDenSeq_add_two, one_mul, ih (k + 1) (by omega), ih k (by omega)]
      conv_rhs => rw [show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two]
      rw [add_comm]

private lemma goldenRatio_sub_one_eq_infEvalInt :
    Real.goldenRatio - 1 = GenContFract.infEvalInt 0 (fun _ : ℕ ↦ 1) := by
  have h := GenContFract.golden_ratio_infEval_witness.1
  rw [h, Real.goldenRatio]
  ring

private lemma goldenRatio_sub_one_mem_Ioo : Real.goldenRatio - 1 ∈ Ioo (0 : ℝ) 1 := by
  rw [goldenRatio_sub_one_eq_infEvalInt]
  exact infEvalInt_zero_mem_Ioo fun _ _ ↦ le_rfl

private lemma goldenRatio_sub_one_irrational : Irrational (Real.goldenRatio - 1) := by
  rw [goldenRatio_sub_one_eq_infEvalInt]
  exact GenContFract.irrational_infEvalInt 0 fun _ _ ↦ le_rfl

private lemma gaussMap_goldenRatio_sub_one :
    GenContFract.gaussMap (Real.goldenRatio - 1) = Real.goldenRatio - 1 := by
  rw [goldenRatio_sub_one_eq_infEvalInt]
  exact GenContFract.gaussMap_infEvalInt_zero fun _ _ ↦ le_rfl

private lemma goldenRatio_sub_one_eq_inv : Real.goldenRatio - 1 = Real.goldenRatio⁻¹ := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  nlinarith

/-- The convergent denominators of `Real.goldenRatio - 1` are the shifted Fibonacci numbers
`Nat.fib (n + 1)`. -/
theorem den_convergent_goldenRatio_sub_one (n : ℕ) :
    ((Real.goldenRatio - 1).convergent n).den = Nat.fib (n + 1) := by
  rw [goldenRatio_sub_one_eq_infEvalInt, den_convergent_infEvalInt_zero (fun _ _ ↦ le_rfl) n,
    cfDenSeq_const_one n]

/-- `Real.goldenRatio - 1` is a fixed point of the Gauss map and has exact Lyapunov exponent
`2 * Real.log Real.goldenRatio`. -/
theorem hasLyapunovExp_goldenRatio_sub_one :
    HasLyapunovExp (Real.goldenRatio - 1) (2 * Real.log Real.goldenRatio) := by
  have hα := goldenRatio_sub_one_irrational
  have hpos : 0 < Real.goldenRatio - 1 := goldenRatio_sub_one_mem_Ioo.1
  have hderiv : Real.log |gaussDeriv (Real.goldenRatio - 1)| = 2 * Real.log Real.goldenRatio := by
    rw [log_abs_gaussDeriv_of_pos_irrational hpos hα, goldenRatio_sub_one_eq_inv, Real.log_inv]
    ring
  rw [hasLyapunovExp_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [birkhoffAverage, smul_eq_mul, birkhoffSum]
  have hsum : ∑ j ∈ Finset.range n,
      Real.log |gaussDeriv ((GenContFract.gaussMap : ℝ → ℝ)^[j] (Real.goldenRatio - 1))| =
      (n : ℝ) * (2 * Real.log Real.goldenRatio) := by
    have hcongr : ∀ j ∈ Finset.range n,
        Real.log |gaussDeriv ((GenContFract.gaussMap : ℝ → ℝ)^[j] (Real.goldenRatio - 1))| =
          2 * Real.log Real.goldenRatio := fun j _ ↦ by
      rw [Function.iterate_fixed gaussMap_goldenRatio_sub_one j, hderiv]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  field_simp [hnR]

/-- The lower Lyapunov exponent of `Real.goldenRatio - 1 ∈ (0, 1)` attains the universal lower
bound `2 * Real.log Real.goldenRatio` with equality. -/
theorem lowerLyapunovExp_goldenRatio_sub_one_eq :
    Irrational (Real.goldenRatio - 1) ∧ Real.goldenRatio - 1 ∈ Ioo (0 : ℝ) 1 ∧
      lowerLyapunovExp (Real.goldenRatio - 1) =
        ((2 * Real.log Real.goldenRatio : ℝ) : EReal) := by
  refine ⟨goldenRatio_sub_one_irrational, goldenRatio_sub_one_mem_Ioo, ?_⟩
  rw [lowerLyapunovExp_def]
  exact (EReal.tendsto_coe.mpr
    (hasLyapunovExp_iff.mp hasLyapunovExp_goldenRatio_sub_one)).liminf_eq

private lemma den_convergent_goldenRatio (n : ℕ) :
    (Real.goldenRatio.convergent n).den = Nat.fib (n + 1) := by
  have hfl : ⌊Real.goldenRatio⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨Real.one_lt_goldenRatio.le, Real.goldenRatio_lt_two⟩
  have hfr : Int.fract Real.goldenRatio = Real.goldenRatio - 1 := by
    rw [Int.fract, hfl, Int.cast_one]
  have hfr_sub : Int.fract (Real.goldenRatio - 1) = Real.goldenRatio - 1 :=
    Int.fract_eq_self.mpr ⟨goldenRatio_sub_one_mem_Ioo.1.le, goldenRatio_sub_one_mem_Ioo.2⟩
  rw [Dynamics.den_convergent_eq_convDen Real.goldenRatio_irrational n,
    Dynamics.convDen_eq_cfDen_gaussDigit, hfr, ← hfr_sub,
    ← Dynamics.convDen_eq_cfDen_gaussDigit,
    ← Dynamics.den_convergent_eq_convDen goldenRatio_sub_one_irrational n,
    den_convergent_goldenRatio_sub_one n]

/-- For every `n ≥ 1`, the convergent denominator `q_n` of `Real.goldenRatio` is strictly smaller
than `Real.goldenRatio ^ n`. -/
theorem goldenRatio_den_lt_pow {n : ℕ} (hn : 1 ≤ n) :
    ((Real.goldenRatio.convergent n).den : ℝ) < Real.goldenRatio ^ n := by
  rw [den_convergent_goldenRatio n]
  have hid := Real.fib_succ_sub_goldenConj_mul_fib n
  have hfib_pos : (0 : ℝ) < (Nat.fib n : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr hn)
  have hprod : Real.goldenConj * (Nat.fib n : ℝ) < 0 :=
    mul_neg_of_neg_of_pos Real.goldenConj_neg hfib_pos
  linarith

/-- The reciprocal convergent-denominator series of `Real.goldenRatio` strictly exceeds
`(3 + √5) / 2`. -/
theorem tsum_inv_den_goldenRatio_gt :
    (3 + √5) / 2 < ∑' n : ℕ, (1 : ℝ) / ((Real.goldenRatio.convergent n).den : ℝ) := by
  have hsum := summable_inv_den_convergent Real.goldenRatio_irrational
  have hle : ∑ n ∈ Finset.range 4, (1 : ℝ) / ((Real.goldenRatio.convergent n).den : ℝ) ≤
      ∑' n : ℕ, (1 : ℝ) / ((Real.goldenRatio.convergent n).den : ℝ) :=
    hsum.sum_le_tsum (Finset.range 4) fun n _ ↦ by positivity
  have hval : ∑ n ∈ Finset.range 4, (1 : ℝ) / ((Real.goldenRatio.convergent n).den : ℝ) =
      17 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      den_convergent_goldenRatio]
    norm_num [Nat.fib]
  have hsqrt : √5 < 8 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma log_div_lt_log_div_of_exp_one_le {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x < y) :
    Real.log y / y < Real.log x / x := by
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hypos : 0 < y := hxpos.trans hxy
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hdiv_gt : 1 < y / x := (one_lt_div hxpos).mpr hxy
  have hlog_div : Real.log (y / x) < y / x - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hypos hxpos) hdiv_gt.ne'
  rw [Real.log_div hypos.ne' hxpos.ne'] at hlog_div
  have hmul : y / x - 1 ≤ (y / x - 1) * Real.log x :=
    le_mul_of_one_le_right (sub_nonneg.mpr hdiv_gt.le) hlogx
  have hlt : Real.log y - Real.log x < (y / x - 1) * Real.log x := hlog_div.trans_le hmul
  rw [div_lt_div_iff₀ hypos hxpos]
  have hmul_x := mul_lt_mul_of_pos_right hlt hxpos
  have halg : (y / x - 1) * Real.log x * x = (y - x) * Real.log x := by
    field_simp [hxpos.ne']
  linarith

private lemma hasSum_tail_three_coe_mul_inv_goldenRatio :
    HasSum (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) * Real.goldenRatio⁻¹ ^ (n + 3))
      ((3 * √5 - 1) / 2) := by
  set r : ℝ := Real.goldenRatio⁻¹
  have hr_pos : 0 < r := inv_pos.mpr Real.goldenRatio_pos
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr_pos]
  have hfull : HasSum (fun m : ℕ ↦ (m : ℝ) * r ^ m) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hr_norm
  have hshift := (hasSum_nat_add_iff' 3).mpr hfull
  have hr_eq : r = (√5 - 1) / 2 := by
    dsimp only [r]
    rw [← goldenRatio_sub_one_eq_inv, Real.goldenRatio]
    ring
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1sub_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
  have hval : r / (1 - r) ^ 2 - ∑ i ∈ Finset.range 3, (i : ℝ) * r ^ i = (3 * √5 - 1) / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    have hdiv_eq : r / (1 - r) ^ 2 = 2 + √5 := by
      rw [div_eq_iff (pow_ne_zero 2 h1sub_ne), hr_eq]
      nlinarith [hsq5]
    rw [hdiv_eq, hr_eq]
    nlinarith [hsq5]
  simpa [hval] using hshift

/-- The shifted logarithmic denominator series `∑_{n ≥ 3} (log q_n) / q_n` for `Real.goldenRatio`
strictly exceeds `((3 * √5 - 1) / 2) * Real.log Real.goldenRatio`. -/
theorem tsum_log_div_den_goldenRatio_gt :
    ((3 * √5 - 1) / 2) * Real.log Real.goldenRatio <
      ∑' n : ℕ, Real.log ((Real.goldenRatio.convergent (n + 3)).den : ℝ) /
        ((Real.goldenRatio.convergent (n + 3)).den : ℝ) := by
  let g : ℕ → ℝ := fun n ↦
    Real.log Real.goldenRatio * (((n + 3 : ℕ) : ℝ) * Real.goldenRatio⁻¹ ^ (n + 3))
  let f : ℕ → ℝ := fun n ↦
    Real.log ((Real.goldenRatio.convergent (n + 3)).den : ℝ) /
      ((Real.goldenRatio.convergent (n + 3)).den : ℝ)
  have hg_hasSum : HasSum g (((3 * √5 - 1) / 2) * Real.log Real.goldenRatio) := by
    rw [mul_comm]
    exact hasSum_tail_three_coe_mul_inv_goldenRatio.mul_left (Real.log Real.goldenRatio)
  have hf_sum : Summable f :=
    (summable_log_div_den_convergent Real.goldenRatio_irrational).comp_injective
      (add_left_injective 3)
  have hlt : ∀ n : ℕ, g n < f n := by
    intro n
    have hq_eq : (Real.goldenRatio.convergent (n + 3)).den = Nat.fib (n + 4) :=
      den_convergent_goldenRatio (n + 3)
    have hfib_ge : 3 ≤ Nat.fib (n + 4) := by
      have h1 : Nat.fib 4 ≤ Nat.fib (n + 4) := Nat.fib_mono (by omega)
      simpa [Nat.fib] using h1
    have hexp_le : Real.exp 1 ≤ ((Real.goldenRatio.convergent (n + 3)).den : ℝ) := by
      rw [hq_eq]
      exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hfib_ge)
    have hq_lt : ((Real.goldenRatio.convergent (n + 3)).den : ℝ) < Real.goldenRatio ^ (n + 3) :=
      goldenRatio_den_lt_pow (by omega)
    have hanti := log_div_lt_log_div_of_exp_one_le hexp_le hq_lt
    have hg_eq : g n = Real.log (Real.goldenRatio ^ (n + 3)) / (Real.goldenRatio ^ (n + 3)) := by
      dsimp only [g]
      rw [Real.log_pow, inv_pow, ← div_eq_mul_inv]
      ring
    simpa [f, hg_eq] using hanti
  rw [← hg_hasSum.tsum_eq]
  exact hg_hasSum.summable.tsum_lt_tsum (i := 0) (fun n ↦ (hlt n).le) (hlt 0) hf_sum

/-- For `α = Real.goldenRatio - 1` (all partial quotients bounded by `M = 1`), the upper Lyapunov
exponent strictly exceeds `Real.log (M + 1) = Real.log 2`. -/
theorem boundedType_upperLyapunovExp_gt_log_bound :
    Irrational (Real.goldenRatio - 1) ∧
      (∀ k : ℕ, (Real.goldenRatio - 1).partialQuotient k ≤ 1) ∧
      ((Real.log ((1 : ℕ) + 1 : ℝ) : ℝ) : EReal) < upperLyapunovExp (Real.goldenRatio - 1) := by
  have hpq : ∀ k : ℕ, (Real.goldenRatio - 1).partialQuotient k ≤ 1 := fun k ↦ by
    rw [goldenRatio_sub_one_eq_infEvalInt, partialQuotient_infEvalInt_zero (fun _ _ ↦ le_rfl) k]
  have hup : upperLyapunovExp (Real.goldenRatio - 1) =
      ((2 * Real.log Real.goldenRatio : ℝ) : EReal) := by
    rw [upperLyapunovExp_def]
    exact (EReal.tendsto_coe.mpr
      (hasLyapunovExp_iff.mp hasLyapunovExp_goldenRatio_sub_one)).limsup_eq
  refine ⟨goldenRatio_sub_one_irrational, hpq, ?_⟩
  rw [hup, EReal.coe_lt_coe_iff]
  have h2 : (2 : ℝ) < Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]
  have hlog : Real.log 2 < Real.log (Real.goldenRatio ^ 2) :=
    Real.log_lt_log zero_lt_two h2
  rw [Real.log_pow] at hlog
  rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num]
  simpa using hlog

/-! ### 3. Euler's Constant: Explicit Threshold Counterexample -/

/-- At `γ = 2` and `n = 1` (`1 ≥ 2 / 2`), the inequality
`(2 * q_1 ^ (2 + 2))⁻¹ < (3 * a_2 * q_1 ^ 2)⁻¹` for `Real.exp 1` fails (`1 / 2` is not less
than `1 / 6`). -/
theorem exp_one_explicit_threshold_counterexample :
    (2 / (2 : ℝ) ≤ (1 : ℕ)) ∧
      ¬ ((2 * (((Real.exp 1).convergent 1).den : ℝ) ^ (2 + (2 : ℝ)))⁻¹ <
        (3 * (((Real.exp 1).partialQuotient 1 : ℝ)) *
          (((Real.exp 1).convergent 1).den : ℝ) ^ 2)⁻¹) := by
  refine ⟨by norm_num, ?_⟩
  rw [den_convergent_exp_one_one, partialQuotient_exp_one_one]
  norm_num

/-! ### 4. Sparse-Four Irrational: Exact Finite Lyapunov Exponent Without `B * exp (n L / 2)` -/

private def sparseFourSeq (j : ℕ) : ℕ :=
  if ∃ m ∈ Finset.range j, 2 ≤ m ∧ j = 2 ^ m then 4 else 1

private lemma one_le_sparseFourSeq (j : ℕ) : 1 ≤ sparseFourSeq j := by
  dsimp only [sparseFourSeq]
  split_ifs <;> omega

private lemma sparseFourSeq_le_four (j : ℕ) : sparseFourSeq j ≤ 4 := by
  dsimp only [sparseFourSeq]
  split_ifs <;> omega

private lemma sparseFourSeq_two_pow {m : ℕ} (hm : 2 ≤ m) : sparseFourSeq (2 ^ m) = 4 := by
  dsimp only [sparseFourSeq]
  have hcond : ∃ r ∈ Finset.range (2 ^ m), 2 ≤ r ∧ 2 ^ m = 2 ^ r :=
    ⟨m, Finset.mem_range.mpr Nat.lt_two_pow_self, hm, rfl⟩
  exact ite_eq_left_iff.mpr fun h ↦ (h hcond).elim

private lemma sparseFourSeq_eq_one_of_between {m n : ℕ}
    (hlo : 2 ^ m < n) (hhi : n < 2 ^ (m + 1)) :
    sparseFourSeq n = 1 := by
  dsimp only [sparseFourSeq]
  refine ite_eq_right_iff.mpr fun hcond ↦ ?_
  obtain ⟨r, _, _, rfl⟩ := hcond
  have h1 : m < r := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlo
  have h2 : r < m + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hhi
  omega

private lemma cfDenSeq_sparseFour_fib_propagate {K n₀ : ℕ}
    (h0 : K * Nat.fib (n₀ + 1) ≤ GenContFract.cfDenSeq sparseFourSeq n₀)
    (h1 : K * Nat.fib (n₀ + 2) ≤ GenContFract.cfDenSeq sparseFourSeq (n₀ + 1)) :
    ∀ d : ℕ, K * Nat.fib (n₀ + d + 1) ≤ GenContFract.cfDenSeq sparseFourSeq (n₀ + d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | k
    · simpa using h0
    · simpa [Nat.add_assoc] using h1
    · have ih0 := ih k (by omega)
      have ih1 := ih (k + 1) (by omega)
      have ha : 1 ≤ sparseFourSeq (n₀ + k + 2) := one_le_sparseFourSeq _
      have hrec : GenContFract.cfDenSeq sparseFourSeq (n₀ + (k + 2)) =
          sparseFourSeq (n₀ + k + 2) * GenContFract.cfDenSeq sparseFourSeq (n₀ + k + 1) +
            GenContFract.cfDenSeq sparseFourSeq (n₀ + k) := by
        simpa [Nat.add_assoc] using GenContFract.cfDenSeq_add_two sparseFourSeq (n₀ + k)
      have hfib : Nat.fib (n₀ + (k + 2) + 1) =
          Nat.fib (n₀ + k + 1) + Nat.fib (n₀ + (k + 1) + 1) := by
        rw [show n₀ + (k + 2) + 1 = (n₀ + k + 1) + 2 by omega,
          show n₀ + (k + 1) + 1 = (n₀ + k + 1) + 1 by omega]
        exact Nat.fib_add_two
      have hmul : GenContFract.cfDenSeq sparseFourSeq (n₀ + k + 1) ≤
          sparseFourSeq (n₀ + k + 2) * GenContFract.cfDenSeq sparseFourSeq (n₀ + k + 1) :=
        Nat.le_mul_of_pos_left _ ha
      rw [hrec, hfib, mul_add]
      have ih1' : K * Nat.fib (n₀ + (k + 1) + 1) ≤
          GenContFract.cfDenSeq sparseFourSeq (n₀ + k + 1) := by
        simpa [Nat.add_assoc] using ih1
      have h1' : K * Nat.fib (n₀ + (k + 1) + 1) ≤
          sparseFourSeq (n₀ + k + 2) * GenContFract.cfDenSeq sparseFourSeq (n₀ + k + 1) :=
        ih1'.trans hmul
      omega

private lemma cfDenSeq_sparseFour_ge_pow_mul_fib {m : ℕ} (hm : 1 ≤ m) :
    ∀ n ≥ 2 ^ m, 2 ^ (m - 1) * Nat.fib (n + 1) ≤ GenContFract.cfDenSeq sparseFourSeq n := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro n _
    have h0 : 1 * Nat.fib 1 ≤ GenContFract.cfDenSeq sparseFourSeq 0 := by simp [Nat.fib]
    have h1 : 1 * Nat.fib 2 ≤ GenContFract.cfDenSeq sparseFourSeq 1 := by
      have : 1 ≤ sparseFourSeq 1 := one_le_sparseFourSeq 1
      simpa [Nat.fib] using this
    simpa using cfDenSeq_sparseFour_fib_propagate h0 h1 n
  | succ k hk ih =>
    intro n hn
    set p : ℕ := 2 ^ (k + 1)
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hp : p = 2 ^ k + 2 ^ k := by dsimp only [p]; rw [pow_succ]; omega
    have hlo0 : 2 ^ k ≤ p - 2 := by omega
    have hlo1 : 2 ^ k ≤ p - 1 := by omega
    have hq_m2 : 2 ^ (k - 1) * Nat.fib (p - 1) ≤ GenContFract.cfDenSeq sparseFourSeq (p - 2) := by
      simpa [show p - 2 + 1 = p - 1 by omega] using ih (p - 2) hlo0
    have hq_m1 : 2 ^ (k - 1) * Nat.fib p ≤ GenContFract.cfDenSeq sparseFourSeq (p - 1) := by
      simpa [show p - 1 + 1 = p by omega] using ih (p - 1) hlo1
    have hsp : sparseFourSeq p = 4 := sparseFourSeq_two_pow (by omega)
    have hq_p_eq : GenContFract.cfDenSeq sparseFourSeq p =
        4 * GenContFract.cfDenSeq sparseFourSeq (p - 1) +
          GenContFract.cfDenSeq sparseFourSeq (p - 2) := by
      have heq : p = (p - 2) + 2 := by omega
      conv_lhs => rw [heq]
      rw [GenContFract.cfDenSeq_add_two, show p - 2 + 1 = p - 1 by omega, ← heq, hsp]
    have hq_p1_ge : GenContFract.cfDenSeq sparseFourSeq p +
          GenContFract.cfDenSeq sparseFourSeq (p - 1) ≤
        GenContFract.cfDenSeq sparseFourSeq (p + 1) := by
      have heq : p + 1 = (p - 1) + 2 := by omega
      rw [heq, GenContFract.cfDenSeq_add_two, show p - 1 + 1 = p by omega, ← heq]
      have ha1 : 1 ≤ sparseFourSeq (p + 1) := one_le_sparseFourSeq (p + 1)
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ ha1) _
    have hfib_mono : Nat.fib (p - 1) ≤ Nat.fib p := Nat.fib_mono (by omega)
    have hfib_p1 : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
      rw [show p + 1 = (p - 1) + 2 by omega, Nat.fib_add_two, show p - 1 + 1 = p by omega]
    have hfib_p2 : Nat.fib (p + 2) = Nat.fib p + Nat.fib (p + 1) := by
      rw [Nat.fib_add_two]
    have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    have hbase0 : 2 ^ k * Nat.fib (p + 1) ≤ GenContFract.cfDenSeq sparseFourSeq p := by
      rw [hq_p_eq, hfib_p1, hpow2]
      have h1 : 2 * 2 ^ (k - 1) * (Nat.fib (p - 1) + Nat.fib p) =
          2 * (2 ^ (k - 1) * Nat.fib p) + 2 * (2 ^ (k - 1) * Nat.fib (p - 1)) := by ring
      have h2 : 2 ^ (k - 1) * Nat.fib (p - 1) ≤ 2 ^ (k - 1) * Nat.fib p :=
        Nat.mul_le_mul_left _ hfib_mono
      omega
    have hbase1 : 2 ^ k * Nat.fib (p + 2) ≤ GenContFract.cfDenSeq sparseFourSeq (p + 1) := by
      have h1 : 2 ^ k * Nat.fib (p + 2) =
          4 * (2 ^ (k - 1) * Nat.fib p) + 2 * (2 ^ (k - 1) * Nat.fib (p - 1)) := by
        rw [hfib_p2, hfib_p1, hpow2]; ring
      have h2 : 2 ^ (k - 1) * Nat.fib (p - 1) ≤ 2 ^ (k - 1) * Nat.fib p :=
        Nat.mul_le_mul_left _ hfib_mono
      have h3 : 2 ^ k * Nat.fib (p + 2) ≤
          GenContFract.cfDenSeq sparseFourSeq p +
            GenContFract.cfDenSeq sparseFourSeq (p - 1) := by
        rw [hq_p_eq, h1]
        omega
      exact h3.trans hq_p1_ge
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [Nat.succ_sub_one, p] using cfDenSeq_sparseFour_fib_propagate hbase0 hbase1 d

private lemma cfDenSeq_sparseFour_le_pow_mul_fib (m : ℕ) :
    ∀ n < 2 ^ (m + 2), GenContFract.cfDenSeq sparseFourSeq n ≤ 4 ^ m * Nat.fib (n + 1) := by
  induction m with
  | zero =>
    intro n hn
    have hn4 : n < 4 := by simpa using hn
    have h1 : sparseFourSeq 1 = 1 := by decide
    have h2 : sparseFourSeq 2 = 1 := by decide
    have h3 : sparseFourSeq 3 = 1 := by decide
    interval_cases n
    · simp [Nat.fib]
    · simp [h1, Nat.fib]
    · simp [GenContFract.cfDenSeq_add_two, h1, h2, Nat.fib]
    · simp [GenContFract.cfDenSeq_add_two, h1, h2, h3, Nat.fib]
  | succ k ih =>
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      by_cases hlt : n < 2 ^ (k + 2)
      · exact (ih n hlt).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
      · have hge : 2 ^ (k + 2) ≤ n := Nat.le_of_not_lt hlt
        have hn4 : 4 ≤ n := by
          have : 4 ≤ 2 ^ (k + 2) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hrec : GenContFract.cfDenSeq sparseFourSeq n =
            sparseFourSeq n * GenContFract.cfDenSeq sparseFourSeq (n - 1) +
              GenContFract.cfDenSeq sparseFourSeq (n - 2) := by
          have heq : n = (n - 2) + 2 := by omega
          conv_lhs => rw [heq]
          rw [GenContFract.cfDenSeq_add_two, show n - 2 + 1 = n - 1 by omega, ← heq]
        have hfib : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := by
          rw [show n + 1 = (n - 1) + 2 by omega, Nat.fib_add_two, show n - 1 + 1 = n by omega]
        by_cases heq : n = 2 ^ (k + 2)
        · have hm1 : GenContFract.cfDenSeq sparseFourSeq (n - 1) ≤ 4 ^ k * Nat.fib n := by
            simpa [show n - 1 + 1 = n by omega] using ih (n - 1) (by omega)
          have hm2 : GenContFract.cfDenSeq sparseFourSeq (n - 2) ≤ 4 ^ k * Nat.fib (n - 1) := by
            simpa [show n - 2 + 1 = n - 1 by omega] using ih (n - 2) (by omega)
          have ha : sparseFourSeq n ≤ 4 := sparseFourSeq_le_four n
          have hmul1 : sparseFourSeq n * GenContFract.cfDenSeq sparseFourSeq (n - 1) ≤
              4 ^ (k + 1) * Nat.fib n := by
            calc sparseFourSeq n * GenContFract.cfDenSeq sparseFourSeq (n - 1)
                ≤ 4 * (4 ^ k * Nat.fib n) := Nat.mul_le_mul ha hm1
              _ = 4 ^ (k + 1) * Nat.fib n := by rw [pow_succ]; ring
          have hmul2 : GenContFract.cfDenSeq sparseFourSeq (n - 2) ≤
              4 ^ (k + 1) * Nat.fib (n - 1) :=
            hm2.trans (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
          rw [hrec, hfib, mul_add]
          omega
        · have hgt : 2 ^ (k + 2) < n := lt_of_le_of_ne hge (Ne.symm heq)
          have ha1 : sparseFourSeq n = 1 := sparseFourSeq_eq_one_of_between hgt hn
          have hm1 : GenContFract.cfDenSeq sparseFourSeq (n - 1) ≤
              4 ^ (k + 1) * Nat.fib n := by
            simpa [show n - 1 + 1 = n by omega] using ihn (n - 1) (by omega) (by omega)
          have hm2 : GenContFract.cfDenSeq sparseFourSeq (n - 2) ≤
              4 ^ (k + 1) * Nat.fib (n - 1) := by
            simpa [show n - 2 + 1 = n - 1 by omega] using ihn (n - 2) (by omega) (by omega)
          rw [hrec, ha1, one_mul, hfib, mul_add]
          omega

private lemma cfDenSeq_sparseFour_le_sq_mul_fib {n : ℕ} (hn : 1 ≤ n) :
    GenContFract.cfDenSeq sparseFourSeq n ≤ n ^ 2 * Nat.fib (n + 1) := by
  set m : ℕ := Nat.log 2 n
  have hlt1 : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt2 : n < 2 ^ (m + 2) :=
    hlt1.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  have hpow : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h4le : 4 ^ m ≤ n ^ 2 := by
    calc 4 ^ m = (2 ^ m) ^ 2 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm,
          pow_mul]
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hpow 2
  exact (cfDenSeq_sparseFour_le_pow_mul_fib m n hlt2).trans (Nat.mul_le_mul_right _ h4le)

private lemma tendsto_log_nat_div_nat_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (by
      have h : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact h)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hn1) hn_pos.le)]
  have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      rw [two_mul, ← Real.log_mul hsq_pos.ne' hsq_pos.ne', Real.mul_self_sqrt hn_pos.le]
    linarith [Real.log_le_sub_one_of_pos hsq_pos]
  calc Real.log (n : ℝ) / (n : ℝ)
      ≤ (2 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [Real.mul_self_sqrt hn_pos.le]
        exact div_le_div_of_nonneg_right hlog hn_pos.le
    _ = 2 / Real.sqrt (n : ℝ) := mul_div_mul_right 2 (Real.sqrt (n : ℝ)) hsq_pos.ne'

/-- There exists an irrational number `α ∈ (0, 1)` with exact finite Lyapunov exponent
`L = 2 * Real.log Real.goldenRatio` (so `λ⁻(α) = λ⁺(α) = L`) whose convergent denominators violate
`q_n ≤ B * exp (n * L / 2)` for every `B > 0` and `N : ℕ`. -/
theorem exists_upperLyapunovExp_finite_not_bdd_by_const_mul_exp :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ L : ℝ, Irrational α ∧ HasLyapunovExp α L ∧
      lowerLyapunovExp α = (L : EReal) ∧ upperLyapunovExp α = (L : EReal) ∧
      ∀ B > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N,
        B * Real.exp ((n : ℝ) * L / 2) < ((α.convergent n).den : ℝ) := by
  let α : ℝ := GenContFract.infEvalInt 0 sparseFourSeq
  let L : ℝ := 2 * Real.log Real.goldenRatio
  have hIoo : α ∈ Ioo (0 : ℝ) 1 := infEvalInt_zero_mem_Ioo fun i _ ↦ one_le_sparseFourSeq i
  have hIcc : α ∈ Icc (0 : ℝ) 1 := ⟨hIoo.1.le, hIoo.2.le⟩
  have hα : Irrational α := GenContFract.irrational_infEvalInt 0 fun i _ ↦ one_le_sparseFourSeq i
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hhas : HasLyapunovExp α L := by
    rw [hasLyapunovExp_iff_tendsto_two_mul_log_den hIcc hα]
    have hlow_tend : Tendsto (fun n : ℕ ↦ L - L / (n : ℝ)) atTop (𝓝 L) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat L)
    have hhigh_tend : Tendsto (fun n : ℕ ↦ L + 4 * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 L) := by
      simpa using tendsto_const_nhds.add (tendsto_log_nat_div_nat_zero.const_mul 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_ge : Real.goldenRatio ^ (n - 1 : ℕ) ≤ ((α.convergent n).den : ℝ) :=
        goldenRatio_pow_pred_le_den_convergent hα n
      have hlog_ge : ((n - 1 : ℕ) : ℝ) * Real.log Real.goldenRatio ≤
          Real.log ((α.convergent n).den : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos hφ_pos _) hden_ge
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hcast] at hlog_ge
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (div_nonneg zero_le_two hn_pos.le)
      have halg : (2 / (n : ℝ)) * (((n : ℝ) - 1) * Real.log Real.goldenRatio) =
          L - L / (n : ℝ) := by
        dsimp only [L]
        field_simp [hn_pos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_eq : (α.convergent n).den = GenContFract.cfDenSeq sparseFourSeq n :=
        den_convergent_infEvalInt_zero (fun i _ ↦ one_le_sparseFourSeq i) n
      have hfib_lt : (Nat.fib (n + 1) : ℝ) < Real.goldenRatio ^ n := by
        simpa [den_convergent_goldenRatio n] using goldenRatio_den_lt_pow hn
      have hq_le : ((α.convergent n).den : ℝ) ≤ (n : ℝ) ^ 2 * Real.goldenRatio ^ n := by
        rw [hden_eq]
        have h1 : (GenContFract.cfDenSeq sparseFourSeq n : ℝ) ≤
            (n : ℝ) ^ 2 * (Nat.fib (n + 1) : ℝ) := by
          exact_mod_cast cfDenSeq_sparseFour_le_sq_mul_fib hn
        exact h1.trans (mul_le_mul_of_nonneg_left hfib_lt.le (sq_nonneg _))
      have hlog_le : Real.log ((α.convergent n).den : ℝ) ≤
          2 * Real.log (n : ℝ) + (n : ℝ) * Real.log Real.goldenRatio := by
        have h1 := Real.log_le_log (Nat.cast_pos.mpr (α.convergent n).den_pos) hq_le
        rw [Real.log_mul (pow_ne_zero 2 hn_pos.ne') (pow_ne_zero n hφ_pos.ne'),
          Real.log_pow, Real.log_pow] at h1
        simpa using h1
      have hmul := mul_le_mul_of_nonneg_left hlog_le (div_nonneg zero_le_two hn_pos.le)
      have halg : (2 / (n : ℝ)) * (2 * Real.log (n : ℝ) + (n : ℝ) * Real.log Real.goldenRatio) =
          L + 4 * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp only [L]
        field_simp [hn_pos.ne']
        ring
      linarith
  have hlow_eq : lowerLyapunovExp α = (L : EReal) := by
    rw [lowerLyapunovExp_def]
    exact (EReal.tendsto_coe.mpr (hasLyapunovExp_iff.mp hhas)).liminf_eq
  have hup_eq : upperLyapunovExp α = (L : EReal) := by
    rw [upperLyapunovExp_def]
    exact (EReal.tendsto_coe.mpr (hasLyapunovExp_iff.mp hhas)).limsup_eq
  refine ⟨α, hIoo, L, hα, hhas, hlow_eq, hup_eq, ?_⟩
  intro B hB N
  set m : ℕ := max N (⌈B * Real.goldenRatio⌉₊ + 2)
  have hm1 : 1 ≤ m := by omega
  have hmN : N ≤ 2 ^ m := (le_max_left N _).trans Nat.lt_two_pow_self.le
  refine ⟨2 ^ m, hmN, ?_⟩
  have hexp_eq : Real.exp (((2 ^ m : ℕ) : ℝ) * L / 2) = Real.goldenRatio ^ (2 ^ m) := by
    have h1 : (((2 ^ m : ℕ) : ℝ) * L / 2) = ((2 ^ m : ℕ) : ℝ) * Real.log Real.goldenRatio := by
      dsimp only [L]; ring
    rw [h1, Real.exp_nat_mul, Real.exp_log hφ_pos]
  rw [hexp_eq]
  have hden_eq : (α.convergent (2 ^ m)).den = GenContFract.cfDenSeq sparseFourSeq (2 ^ m) :=
    den_convergent_infEvalInt_zero (fun i _ ↦ one_le_sparseFourSeq i) (2 ^ m)
  have hq_ge : ((2 ^ (m - 1) : ℕ) : ℝ) * (Nat.fib (2 ^ m + 1) : ℝ) ≤
      ((α.convergent (2 ^ m)).den : ℝ) := by
    rw [hden_eq]
    exact_mod_cast cfDenSeq_sparseFour_ge_pow_mul_fib hm1 (2 ^ m) le_rfl
  have hfib_ge : Real.goldenRatio ^ (2 ^ m) ≤ Real.goldenRatio * (Nat.fib (2 ^ m + 1) : ℝ) := by
    have h1 := goldenRatio_pow_pred_le_fib_succ (2 ^ m)
    have hpos2 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have hpow : Real.goldenRatio ^ (2 ^ m) =
        Real.goldenRatio * Real.goldenRatio ^ (2 ^ m - 1) := by
      conv_lhs => rw [show 2 ^ m = (2 ^ m - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    exact mul_le_mul_of_nonneg_left h1 hφ_pos.le
  have hB_lt : B * Real.goldenRatio < ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have h1 : B * Real.goldenRatio ≤ (⌈B * Real.goldenRatio⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈B * Real.goldenRatio⌉₊ < 2 ^ (m - 1) := by
      have hm2 : ⌈B * Real.goldenRatio⌉₊ < m - 1 := by
        have := le_max_right N (⌈B * Real.goldenRatio⌉₊ + 2)
        omega
      exact hm2.trans Nat.lt_two_pow_self
    exact h1.trans_lt (by exact_mod_cast h2)
  have hfib_pos : (0 : ℝ) < (Nat.fib (2 ^ m + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos _))
  calc B * Real.goldenRatio ^ (2 ^ m)
      ≤ B * (Real.goldenRatio * (Nat.fib (2 ^ m + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hfib_ge hB.le
    _ = (B * Real.goldenRatio) * (Nat.fib (2 ^ m + 1) : ℝ) := by ring
    _ < ((2 ^ (m - 1) : ℕ) : ℝ) * (Nat.fib (2 ^ m + 1) : ℝ) :=
        mul_lt_mul_of_pos_right hB_lt hfib_pos
    _ ≤ ((α.convergent (2 ^ m)).den : ℝ) := hq_ge

/-! ### 5. Simultaneous Membership in `D(1)` and Speed `q ↦ q ^ (-(2 + 1))` -/

private def doubleDenPair : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | n + 1 =>
    let p := doubleDenPair n
    (p.2, (2 * p.2) * p.2 + p.1)

private def doubleDigit : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => 2 * (doubleDenPair n).2

private lemma one_le_doubleDenPair_snd (n : ℕ) : 1 ≤ (doubleDenPair n).2 := by
  induction n with
  | zero => simp [doubleDenPair]
  | succ n ih =>
    simp only [doubleDenPair]
    nlinarith

private lemma one_le_doubleDigit : ∀ i, 1 ≤ i → 1 ≤ doubleDigit i
  | 0, hi => by omega
  | 1, _ => by decide
  | n + 2, _ => by
    have := one_le_doubleDenPair_snd n
    dsimp only [doubleDigit]
    omega

private lemma doubleDenPair_eq_cfDenSeq (n : ℕ) :
    doubleDenPair n =
      (GenContFract.cfDenSeq doubleDigit n, GenContFract.cfDenSeq doubleDigit (n + 1)) := by
  induction n with
  | zero => simp [doubleDenPair, doubleDigit]
  | succ n ih =>
    simp only [doubleDenPair, ih, Prod.mk.injEq, true_and]
    rw [GenContFract.cfDenSeq_add_two]
    simp [doubleDigit, ih]

private lemma doubleDigit_succ_eq (n : ℕ) :
    doubleDigit (n + 1) = 2 * GenContFract.cfDenSeq doubleDigit n := by
  cases n with
  | zero => simp [doubleDigit]
  | succ k => simp [doubleDigit, doubleDenPair_eq_cfDenSeq]

/-- There exists an irrational number belonging to `DiophantineClassOf 1` that is simultaneously
approximated at speed `q ↦ q ^ (-(2 + 1))`, showing that the two conditions are not mutually
exclusive at a fixed parameter `γ = 1`. -/
theorem exists_mem_diophantineClassOf_and_approximatedAtSpeed :
    ∃ α : ℝ, Irrational α ∧ α ∈ DiophantineClassOf 1 ∧
      ApproximatedAtSpeed (fun q ↦ (q : ℝ) ^ (-(2 + (1 : ℝ)))) α := by
  let α : ℝ := GenContFract.infEvalInt 0 doubleDigit
  have hα : Irrational α := GenContFract.irrational_infEvalInt 0 one_le_doubleDigit
  have hpq : ∀ n : ℕ, α.partialQuotient n = 2 * (α.convergent n).den := fun n ↦ by
    rw [partialQuotient_infEvalInt_zero one_le_doubleDigit n, doubleDigit_succ_eq n,
      den_convergent_infEvalInt_zero one_le_doubleDigit n]
  refine ⟨α, hα, ?_, ?_⟩
  · rw [mem_diophantineClassOf_iff_exists_den_bound zero_le_one hα]
    refine ⟨4, by norm_num, fun n ↦ ?_⟩
    set q : ℝ := ((α.convergent n).den : ℝ)
    have hq1 : 1 ≤ q := Nat.one_le_cast.mpr (α.convergent n).den_pos
    have hsucc : ((α.convergent (n + 1)).den : ℝ) ≤ (2 * q + 1) * q := by
      have hnat := hα.den_convergent_succ_le_partialQuotient_add_one_mul n
      rw [hpq n] at hnat
      have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
      simpa [q, Nat.cast_mul, Nat.cast_add] using hcast
    have hrpow : q ^ (1 + 1 : ℝ) = q ^ 2 := by
      rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow]
    nlinarith
  · rw [approximatedAtSpeed_iff]
    refine ⟨hα, infinite_of_infinite_convergent hα Set.infinite_univ fun n _ ↦ ?_⟩
    change |α - (α.convergent n : ℝ)| ≤ ((α.convergent n).den : ℝ) ^ (-(2 + (1 : ℝ)))
    set q : ℝ := ((α.convergent n).den : ℝ)
    have hqpos : 0 < q := Nat.cast_pos.mpr (α.convergent n).den_pos
    have hlt := abs_sub_convergent_lt_one_div_partialQuotient hα n
    rw [hpq n] at hlt
    have hcast : ((2 * (α.convergent n).den : ℕ) : ℝ) * q ^ 2 = 2 * q ^ 3 := by
      push_cast [q]; ring
    rw [hcast] at hlt
    have hrpow : q ^ (-(2 + (1 : ℝ))) = 1 / q ^ 3 := by
      rw [show -(2 + (1 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hqpos.le,
        Real.rpow_natCast, one_div]
    rw [hrpow]
    have hle : 1 / (2 * q ^ 3) ≤ 1 / q ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hqpos 3) (by nlinarith [pow_pos hqpos 3])
    exact hlt.le.trans hle

end

end Papers.arxiv_1506_00144
