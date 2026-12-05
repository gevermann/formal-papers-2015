module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinghui Wang and Shuhe Hu, "A note on the
   strong consistency of M-estimates in linear models", arXiv:1505.07178 (v1),
   https://arxiv.org/abs/1505.07178. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_1505_07178.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Auxiliary Lemmas: Bennett, Choi–Sung Weighted SLLN, Convex FTC, and Chen–Zhao Trace Bound
(`arXiv:1505.07178v1`)

Auxiliary lemmas used in proving Theorem A and Theorem 1 in `main.tex` (`arXiv:1505.07178v1`,
Appendix, lines 82–90, 113, 133–171, 256–265).

## Main declarations

- `Papers.arxiv_1505_07178.bennett_abs_sum_gt_le`,
  `Papers.arxiv_1505_07178.bennett_abs_sum_gt_le_of_sum_sq_le`: Appendix Lemma 1
  (`main.tex:83–86`), Bennett's concentration inequality for finite sums of independent centered
  bounded variables (including the degenerate zero-variance case `B_n^2 = 0`).
- `Papers.arxiv_1505_07178.choi_sung_weighted_slln`: Appendix Lemma 2 (`main.tex:87–90`),
  Choi–Sung (1987) almost-sure convergence of triangularly weighted i.i.d. integrable mean-zero
  sums `∑_{i < n} a_{ni} X_i → 0` a.s. when `max_{i < n} |a_{ni}| = O(n^{-1})`.
- `Papers.arxiv_1505_07178.sub_eq_intervalIntegral_of_hasSubgradientBetween`,
  `Papers.arxiv_1505_07178.sum_sub_eq_sum_intervalIntegral_add_linear`,
  `Papers.arxiv_1505_07178.signed_intervalIntegral_score_sub_nonneg`,
  `Papers.arxiv_1505_07178.half_mul_sq_le_intervalIntegral_score_mean`,
  `Papers.arxiv_1505_07178.abs_intervalIntegral_score_sub_le`,
  `Papers.arxiv_1505_07178.integral_sub_integral_sq_le_mul_integral`,
  `Papers.arxiv_1505_07178.integrable_score_of_hasScoreRegularity`: convex FTC for selector
  `ψ_- ≤ ψ ≤ ψ_+`, signed local integral nonnegativity, coercivity lower bound, variance bound,
  and score integrability deduced from regularity.
- `Papers.arxiv_1505_07178.eigenvalues₀_zero_mul_eigenvalues₀_last_le_trace_mul`,
  `Papers.arxiv_1505_07178.posDef_eigenvalues₀_last_pos`: Chen–Zhao (1995) eigenvalue–trace
  inequality `μ(A) ζ(B) ≤ tr(AB)` and positivity of `ζ(B)` for positive definite `B`.

## Source correspondence

- `main.tex` (`arXiv:1505.07178v1`), Appendix lines 82–90 (Lemmas 1 and 2), line 113 (convex
  integral decomposition), lines 133–171 (signed score integral bounds), and lines 256–260
  (Chen–Zhao inequality).

## Formalization notes

Routine implicit standing conventions in Lemma 2 (`main.tex:87–90`): almost-sure mode of
convergence and integrability of `X_1` for `E X_1 = 0` are stated explicitly in Lean.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Matrix Topology
open scoped Function

namespace Papers.arxiv_1505_07178

section BennettLemma

/-- Bennett's inequality (Bennett, 1962): for mutually independent centered variables `X_i`
satisfying `|X_i| ≤ b` a.e. with `b > 0`, `B_n^2 = ∑_{i < n} E[X_i^2]`, and `ε > 0`,
`P(|∑_{i < n} X_i| > ε) ≤ 2 * exp(-ε^2 / (2 b ε + 2 B_n^2))`. -/
theorem bennett_abs_sum_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {b : ℝ} (hb_pos : 0 < b)
    (hX : ∀ i, AEMeasurable (X i) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hb : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ b) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |∑ i ∈ Finset.range n, X i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * b * ε + 2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂P)) := by
  let v : ℝ := ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂P
  have hv_nonneg : 0 ≤ v :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)
  have hmono : P.real {ω | ε < |∑ i ∈ Finset.range n, X i ω|} ≤
      P.real {ω | ε ≤ |∑ i ∈ Finset.range n, X i ω|} :=
    measureReal_mono (fun _ hω ↦ le_of_lt (Set.mem_ofPred_eq.mp hω)) (measure_ne_top P _)
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hL2 : ∀ i ∈ Finset.range n, MemLp (X i) 2 P := fun i _ ↦
      MemLp.of_bound (hX i).aestronglyMeasurable b (by simpa using hb i)
    have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) P :=
      hindep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
    have hL2neg : ∀ i ∈ Finset.range n, MemLp (fun ω ↦ -X i ω) 2 P := fun i hi ↦ (hL2 i hi).neg
    have hv_neg : ∑ i ∈ Finset.range n, ∫ ω, (-X i ω) ^ 2 ∂P = 0 := by
      simpa only [neg_sq] using hv0.symm
    have hup : P.real {ω | ε ≤ ∑ i ∈ Finset.range n, X i ω} = 0 :=
      hindep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv0.symm hε
    have hlow : P.real {ω | ε ≤ -∑ i ∈ Finset.range n, X i ω} = 0 := by
      have h1 := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2neg hv_neg hε
      simpa only [Finset.sum_neg_distrib] using h1
    have hzero : P.real {ω | ε ≤ |∑ i ∈ Finset.range n, X i ω|} = 0 := by
      have hle : P.real {ω | ε ≤ |∑ i ∈ Finset.range n, X i ω|} ≤ 0 := by
        calc P.real {ω | ε ≤ |∑ i ∈ Finset.range n, X i ω|}
            ≤ P.real {ω | ε ≤ ∑ i ∈ Finset.range n, X i ω} +
                P.real {ω | ε ≤ -∑ i ∈ Finset.range n, X i ω} :=
              TauCeti.measureReal_le_abs_le_add
          _ = 0 := by rw [hup, hlow, add_zero]
      exact le_antisymm hle measureReal_nonneg
    refine hmono.trans ?_
    rw [hzero]
    positivity
  · have hben := hindep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (s := Finset.range n)
      (fun i _ ↦ hX i) (fun i _ ↦ hmean i) (fun i _ ↦ hb i) hb_pos hv_pos hε.le
    have hcomp := exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hε.le
    have hexp_le : Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) ≤
        Real.exp (-ε ^ 2 / (2 * b * ε + 2 * v)) := by
      refine Real.exp_le_exp.mpr ?_
      have hnum : 0 ≤ ε ^ 2 := sq_nonneg ε
      have hd1 : 0 < 2 * (v + b * ε / 3) := by positivity
      have hd2 : 0 < 2 * b * ε + 2 * v := by positivity
      rw [neg_div, neg_div, neg_le_neg_iff]
      refine div_le_div_of_nonneg_left hnum hd1 ?_
      linarith [mul_pos hb_pos hε]
    refine hmono.trans (hben.trans ?_)
    exact mul_le_mul_of_nonneg_left (hcomp.trans hexp_le) zero_le_two

/-- Bernstein-denominator form of Bennett's inequality: if `|X_i| ≤ b` a.e. (`b > 0`),
`E X_i = 0`, and `∑_{i < n} E[X_i^2] ≤ v_bound`, then
`P(|∑_{i < n} X_i| > ε) ≤ 2 * exp(-ε^2 / (2 b ε + 2 v_bound))`. -/
theorem bennett_abs_sum_gt_le_of_sum_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {b : ℝ} (hb_pos : 0 < b)
    (hX : ∀ i, AEMeasurable (X i) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hb : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ b) {n : ℕ} {v_bound ε : ℝ} (hε : 0 < ε)
    (hv : ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂P ≤ v_bound) :
    P.real {ω | ε < |∑ i ∈ Finset.range n, X i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * b * ε + 2 * v_bound)) := by
  have h1 := bennett_abs_sum_gt_le hindep hb_pos hX hmean hb n hε
  refine h1.trans ?_
  have hv0 : 0 ≤ ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)
  have hd1 : 0 < 2 * b * ε + 2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂P := by positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg ε) hd1 (by linarith)

end BennettLemma

section ChoiSungLemma

private lemma integrable_abs_sub_truncation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (K : ℝ) :
    Integrable (fun ω ↦ |f ω - truncation f K ω|) P :=
  (hf.sub hf.aestronglyMeasurable.integrable_truncation).abs

/-- **Choi–Sung weighted strong law of large numbers (1987)**: if `{X_n}_{n ≥ 0}` are i.i.d.
integrable mean-zero random variables and `{a_{ni}}` satisfies `max_{i < n} |a_{ni}| = O(n^{-1})`,
then `∑_{i < n} a_{ni} X_i → 0` almost surely as `n → ∞`. -/
theorem choi_sung_weighted_slln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hint : Integrable (X 0) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (a : ℕ → ℕ → ℝ)
    (ha : ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i < n, |a n i| ≤ C / (n : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a n i * X i ω) atTop (𝓝 0) := by
  rcases ha with ⟨C, hC, N₀, ha_bound⟩
  let tail : ℝ → ℕ → Ω → ℝ := fun K i ω ↦ X i ω - truncation (X i) K ω
  let ctr : ℝ → ℕ → Ω → ℝ := fun K i ω ↦ truncation (X i) K ω - ∫ y, truncation (X 0) K y ∂P
  have hX_meas : ∀ i, AEStronglyMeasurable (X i) P := fun i ↦ (hid i).aestronglyMeasurable_fst
  have htrunc_id : ∀ K i, IdentDistrib (truncation (X i) K) (truncation (X 0) K) P P :=
    fun K i ↦ (hid i).truncation
  have htrunc_int : ∀ K i, Integrable (truncation (X i) K) P := fun K i ↦
    (hX_meas i).integrable_truncation
  have htrunc_mean : ∀ K i, ∫ ω, truncation (X i) K ω ∂P = ∫ ω, truncation (X 0) K ω ∂P :=
    fun K i ↦ (htrunc_id K i).integral_eq
  have hctr_indep : ∀ K, iIndepFun (ctr K) P := fun K ↦ by
    have hm : ∀ _i : ℕ, Measurable (fun x : ℝ ↦
        Set.indicator (Set.Ioc (-K) K) id x - ∫ y, truncation (X 0) K y ∂P) := fun _i ↦
      (measurable_id.indicator measurableSet_Ioc).sub measurable_const
    exact hindep.comp _ hm
  have hctr_meas : ∀ K i, AEMeasurable (ctr K i) P := fun K i ↦
    ((hX_meas i).truncation.sub aestronglyMeasurable_const).aemeasurable
  have hctr_mean : ∀ K i, ∫ ω, ctr K i ω ∂P = 0 := fun K i ↦ by
    simp only [ctr]
    rw [integral_sub (htrunc_int K i) (integrable_const _), htrunc_mean K i, integral_const,
      probReal_univ, one_smul, sub_self]
  have hctr_bound : ∀ K : ℝ, 0 ≤ K → ∀ i ω, |ctr K i ω| ≤ 2 * K := fun K hK i ω ↦ by
    have h1 : |truncation (X i) K ω| ≤ K := by
      simpa [abs_of_nonneg hK] using abs_truncation_le_bound (X i) K ω
    have h2 : |∫ y, truncation (X 0) K y ∂P| ≤ K := by
      calc |∫ y, truncation (X 0) K y ∂P|
          ≤ ∫ y, |truncation (X 0) K y| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _y, K ∂P := by
          refine integral_mono (htrunc_int K 0).abs (integrable_const K) fun y ↦ ?_
          simpa [abs_of_nonneg hK] using abs_truncation_le_bound (X 0) K y
        _ = K := by simp
    calc |ctr K i ω|
        = |truncation (X i) K ω - ∫ y, truncation (X 0) K y ∂P| := rfl
      _ ≤ |truncation (X i) K ω| + |∫ y, truncation (X 0) K y ∂P| := abs_sub _ _
      _ ≤ K + K := add_le_add h1 h2
      _ = 2 * K := by ring
  -- Part 1: For every integer `K ≥ 1`, Bennett + Borel–Cantelli gives a.s. convergence of the
  -- truncated centered weighted sum `∑_{i < n} a n i * ctr K i`.
  have hctr_ae : ∀ K : ℕ, 1 ≤ K →
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω) atTop (𝓝 0) := by
    intro K hK
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hae_eps : ∀ m : ℕ, ∀ᵐ ω ∂P,
        ∀ᶠ n in atTop, |∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω| ≤ 1 / ((m : ℝ) + 1) := by
      intro m
      set ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      set c₀ : ℝ := ε ^ 2 / (4 * C * (K : ℝ) * ε + 8 * C ^ 2 * (K : ℝ) ^ 2)
      have hc₀ : 0 < c₀ := by positivity
      have hstep : ∀ n ≥ max N₀ 1,
          P.real {ω | ε < |∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω|} ≤
            2 * Real.exp (-c₀ * (n : ℝ)) := by
        intro n hn
        have hnN : N₀ ≤ n := (le_max_left _ _).trans hn
        have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        let Y : ℕ → Ω → ℝ := fun i ω ↦ (if i < n then a n i else 0) * ctr (K : ℝ) i ω
        have hY_sum : ∀ ω, ∑ i ∈ Finset.range n, Y i ω =
            ∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω := fun ω ↦
          Finset.sum_congr rfl fun i hi ↦ by simp [Y, Finset.mem_range.mp hi]
        have hY_indep : iIndepFun Y P :=
          (hctr_indep K).comp (fun i x ↦ (if i < n then a n i else 0) * x)
            (fun i ↦ measurable_const.mul measurable_id)
        have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦
          aemeasurable_const.mul (hctr_meas K i)
        have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
          simp only [Y, integral_const_mul, hctr_mean K i, mul_zero]
        have hb_pos : 0 < 2 * C * (K : ℝ) / (n : ℝ) := by positivity
        have hY_pt : ∀ i ω, |Y i ω| ≤ 2 * C * (K : ℝ) / (n : ℝ) := fun i ω ↦ by
          by_cases hi : i < n
          · calc |Y i ω|
                = |a n i| * |ctr (K : ℝ) i ω| := by simp [Y, hi, abs_mul]
              _ ≤ (C / (n : ℝ)) * (2 * K) :=
                mul_le_mul (ha_bound n hnN i hi) (hctr_bound K hKpos.le i ω) (abs_nonneg _)
                  (by positivity)
              _ = 2 * C * (K : ℝ) / (n : ℝ) := by ring
          · have hY0 : |Y i ω| = 0 := by simp [Y, hi]
            rw [hY0]
            positivity
        have hY_bound : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ 2 * C * (K : ℝ) / (n : ℝ) := fun i ↦
          Eventually.of_forall (hY_pt i)
        have hY_sq : ∑ i ∈ Finset.range n, ∫ ω, Y i ω ^ 2 ∂P ≤
            4 * C ^ 2 * (K : ℝ) ^ 2 / (n : ℝ) := by
          calc ∑ i ∈ Finset.range n, ∫ ω, Y i ω ^ 2 ∂P
              ≤ ∑ _i ∈ Finset.range n, (4 * C ^ 2 * (K : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
                refine Finset.sum_le_sum fun i _hi ↦ ?_
                have hpt : ∀ ω, Y i ω ^ 2 ≤ 4 * C ^ 2 * (K : ℝ) ^ 2 / (n : ℝ) ^ 2 := fun ω ↦ by
                  rw [← sq_abs]
                  calc |Y i ω| ^ 2 ≤ (2 * C * (K : ℝ) / (n : ℝ)) ^ 2 :=
                      pow_le_pow_left₀ (abs_nonneg _) (hY_pt i ω) 2
                    _ = 4 * C ^ 2 * (K : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
                have hL2 : MemLp (Y i) 2 P :=
                  MemLp.of_bound (hY_meas i).aestronglyMeasurable
                    (2 * C * (K : ℝ) / (n : ℝ)) (by simpa using hY_bound i)
                calc ∫ ω, Y i ω ^ 2 ∂P
                    ≤ ∫ _ω, 4 * C ^ 2 * (K : ℝ) ^ 2 / (n : ℝ) ^ 2 ∂P :=
                      integral_mono hL2.integrable_sq (integrable_const _) hpt
                  _ = 4 * C ^ 2 * (K : ℝ) ^ 2 / (n : ℝ) ^ 2 := by simp
            _ = 4 * C ^ 2 * (K : ℝ) ^ 2 / (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [hn_pos.ne']
        have hben := bennett_abs_sum_gt_le_of_sum_sq_le hY_indep hb_pos hY_meas hY_mean
          hY_bound hε hY_sq
        simp only [hY_sum] at hben
        refine hben.trans_eq ?_
        congr 2
        have hden : 2 * (2 * C * (K : ℝ) / (n : ℝ)) * ε +
            2 * (4 * C ^ 2 * (K : ℝ) ^ 2 / (n : ℝ)) =
            (4 * C * (K : ℝ) * ε + 8 * C ^ 2 * (K : ℝ) ^ 2) / (n : ℝ) := by
          field_simp [hn_pos.ne']
          ring
        rw [hden]
        dsimp only [c₀]
        field_simp [hn_pos.ne']
      have hsumm :
          Summable (fun n : ℕ ↦
            P.real {ω | ε < |∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω|}) := by
        have hgeom : Summable (fun n : ℕ ↦ 2 * Real.exp (-c₀ * (n : ℝ))) := by
          refine (summable_geometric_of_lt_one (Real.exp_pos (-c₀)).le
            (Real.exp_lt_one_iff.mpr (by linarith))).mul_left 2 |>.congr fun n ↦ ?_
          rw [← Real.exp_nat_mul]
          ring_nf
        refine hgeom.of_norm_bounded_eventually (Nat.cofinite_eq_atTop ▸ ?_)
        filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact hstep n hn
      have htop : (∑' n : ℕ, P {ω | ε < |∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω|}) ≠ ⊤ := by
        rw [show (fun n ↦ P {ω | ε < |∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω|}) =
            fun n ↦ ENNReal.ofReal
              (P.real {ω | ε < |∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω|}) from
          funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm,
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm]
        exact ENNReal.ofReal_ne_top
      exact (ae_eventually_notMem htop).mono fun _ hω ↦ hω.mono fun _ hn ↦ not_lt.mp hn
    filter_upwards [ae_all_iff.mpr hae_eps] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact (eventually_atTop.mp (hω m)).imp fun N hN n hn ↦ by
      rw [Real.dist_eq, sub_zero]
      exact (hN n hn).trans_lt hm
  -- Part 2: For every `K : ℕ`, apply Etemadi's SLLN (`strong_law_ae_real`) to `|tail K i|`.
  have htail_slln : ∀ K : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, |tail (K : ℝ) i ω|) / (n : ℝ)) atTop
        (𝓝 (∫ y, |tail (K : ℝ) 0 y| ∂P)) := fun K ↦ by
    have hm : Measurable (fun x : ℝ ↦ |x - Set.indicator (Set.Ioc (-(K : ℝ)) K) id x|) :=
      (measurable_id.sub (measurable_id.indicator measurableSet_Ioc)).norm
    have htail_id : ∀ i, IdentDistrib (fun ω ↦ |tail (K : ℝ) i ω|)
        (fun ω ↦ |tail (K : ℝ) 0 ω|) P P := fun i ↦ (hid i).comp hm
    have htail_indep : Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ |tail (K : ℝ) i ω|) :=
      fun i j hij ↦ (hindep.indepFun hij).comp hm hm
    exact strong_law_ae_real (fun i ω ↦ |tail (K : ℝ) i ω|)
      (integrable_abs_sub_truncation hint K) htail_indep htail_id
  -- Part 3: Truncation tail expectations `∫ |X 0 - truncation (X 0) K|` and
  -- `|∫ truncation (X 0) K|` vanish as `K → ∞`.
  have htail_mean_lim :
      Tendsto (fun K : ℕ ↦ ∫ y, |tail (K : ℝ) 0 y| ∂P) atTop (𝓝 0) := by
    have h_abs_sub : Tendsto (fun A : ℝ ↦ ∫ y, |X 0 y - truncation (X 0) A y| ∂P) atTop (𝓝 0) := by
      have h_int_eq : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂P := by simp
      rw [h_int_eq]
      refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ 2 * |X 0 y|) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun A ↦
          ((hX_meas 0).sub (hX_meas 0).truncation).norm
      · filter_upwards with A
        filter_upwards with y
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        calc |X 0 y - truncation (X 0) A y|
            ≤ |X 0 y| + |truncation (X 0) A y| := abs_sub _ _
          _ ≤ |X 0 y| + |X 0 y| := add_le_add le_rfl (abs_truncation_le_abs_self _ _ _)
          _ = 2 * |X 0 y| := by ring
      · exact hint.abs.const_mul 2
      · filter_upwards with y
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioi_mem_atTop |X 0 y|] with A hA
        rw [truncation_eq_self hA, sub_self, abs_zero]
    exact h_abs_sub.comp tendsto_natCast_atTop_atTop
  have htrunc_mean_lim :
      Tendsto (fun K : ℕ ↦ |∫ y, truncation (X 0) (K : ℝ) y ∂P|) atTop (𝓝 0) := by
    have h_to0 : Tendsto (fun K : ℕ ↦ ∫ y, truncation (X 0) (K : ℝ) y ∂P) atTop (𝓝 0) := by
      rw [← hmean]
      exact (tendsto_integral_truncation hint).comp tendsto_natCast_atTop_atTop
    simpa [abs_zero] using h_to0.abs
  -- Combine Parts 1, 2, 3 on the intersection of countably many full-measure events.
  have hcomb : ∀ᵐ ω ∂P,
      (∀ K : ℕ, 1 ≤ K →
        Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω) atTop (𝓝 0)) ∧
      (∀ K : ℕ, Tendsto (fun n ↦ (∑ i ∈ Finset.range n, |tail (K : ℝ) i ω|) / (n : ℝ))
        atTop (𝓝 (∫ y, |tail (K : ℝ) 0 y| ∂P))) :=
    (ae_all_iff.mpr fun K ↦ eventually_imp_distrib_left.mpr fun hK ↦ hctr_ae K hK).and
      (ae_all_iff.mpr htail_slln)
  filter_upwards [hcomb] with ω ⟨hω_ctr, hω_tail⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK1, hK_tail, hK_mean⟩ : ∃ K : ℕ, 1 ≤ K ∧
      C * (∫ y, |tail (K : ℝ) 0 y| ∂P) < ε / 4 ∧
      C * |∫ y, truncation (X 0) (K : ℝ) y ∂P| < ε / 4 := by
    have ht1 :=
      (htail_mean_lim.const_mul C).eventually (gt_mem_nhds (by linarith : C * 0 < ε / 4))
    have ht2 :=
      (htrunc_mean_lim.const_mul C).eventually (gt_mem_nhds (by linarith : C * 0 < ε / 4))
    rcases ((eventually_ge_atTop 1).and (ht1.and ht2)).exists with ⟨K, hK1, h1, h2⟩
    exact ⟨K, hK1, h1, h2⟩
  have hN1 : ∀ᶠ n in atTop, |∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω| < ε / 4 :=
    ((hω_ctr K hK1).eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / 4))).mono
      fun n hn ↦ by simpa [Real.dist_eq] using hn
  have hN2 : ∀ᶠ n in atTop,
      C * ((∑ i ∈ Finset.range n, |tail (K : ℝ) i ω|) / (n : ℝ)) < ε / 2 :=
    ((hω_tail K).const_mul C).eventually
      (gt_mem_nhds (by linarith : C * (∫ y, |tail (K : ℝ) 0 y| ∂P) < ε / 2))
  rcases eventually_atTop.mp ((Filter.eventually_ge_atTop (max N₀ 1)).and (hN1.and hN2))
    with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn_ge, hn_ctr, hn_tail⟩
  have hnN : N₀ ≤ n := (le_max_left _ _).trans hn_ge
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsplit : ∑ i ∈ Finset.range n, a n i * X i ω =
      ∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω +
      ∑ i ∈ Finset.range n, a n i * tail (K : ℝ) i ω +
      ∑ i ∈ Finset.range n, a n i * ∫ y, truncation (X 0) (K : ℝ) y ∂P := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [ctr, tail]
    ring
  have hterm2 : |∑ i ∈ Finset.range n, a n i * tail (K : ℝ) i ω| ≤
      C * ((∑ i ∈ Finset.range n, |tail (K : ℝ) i ω|) / (n : ℝ)) := by
    calc |∑ i ∈ Finset.range n, a n i * tail (K : ℝ) i ω|
        ≤ ∑ i ∈ Finset.range n, |a n i * tail (K : ℝ) i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, (C / (n : ℝ)) * |tail (K : ℝ) i ω| := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha_bound n hnN i (Finset.mem_range.mp hi)) (abs_nonneg _)
      _ = C * ((∑ i ∈ Finset.range n, |tail (K : ℝ) i ω|) / (n : ℝ)) := by
        rw [← Finset.mul_sum]; ring
  have hterm3 : |∑ i ∈ Finset.range n, a n i * ∫ y, truncation (X 0) (K : ℝ) y ∂P| ≤
      C * |∫ y, truncation (X 0) (K : ℝ) y ∂P| := by
    calc |∑ i ∈ Finset.range n, a n i * ∫ y, truncation (X 0) (K : ℝ) y ∂P|
        ≤ ∑ i ∈ Finset.range n, |a n i * ∫ y, truncation (X 0) (K : ℝ) y ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range n, (C / (n : ℝ)) * |∫ y, truncation (X 0) (K : ℝ) y ∂P| := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha_bound n hnN i (Finset.mem_range.mp hi)) (abs_nonneg _)
      _ = C * |∫ y, truncation (X 0) (K : ℝ) y ∂P| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_pos.ne']
  rw [Real.dist_eq, sub_zero, hsplit]
  calc |∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω +
        ∑ i ∈ Finset.range n, a n i * tail (K : ℝ) i ω +
        ∑ i ∈ Finset.range n, a n i * ∫ y, truncation (X 0) (K : ℝ) y ∂P|
      ≤ |∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω +
          ∑ i ∈ Finset.range n, a n i * tail (K : ℝ) i ω| +
        |∑ i ∈ Finset.range n, a n i * ∫ y, truncation (X 0) (K : ℝ) y ∂P| := abs_add_le _ _
    _ ≤ (|∑ i ∈ Finset.range n, a n i * ctr (K : ℝ) i ω| +
          |∑ i ∈ Finset.range n, a n i * tail (K : ℝ) i ω|) +
        |∑ i ∈ Finset.range n, a n i * ∫ y, truncation (X 0) (K : ℝ) y ∂P| := by
      gcongr; exact abs_add_le _ _
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

end ChoiSungLemma

section ConvexIntegralDecomposition

private lemma intervalIntegral_rightDeriv_eq_sub_of_convexOn {ρ : ℝ → ℝ}
    (hρ : ConvexOn ℝ Set.univ ρ) {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, derivWithin ρ (Ioi t) t = ρ v - ρ u := by
  have hcont : ContinuousOn ρ (Icc u v) :=
    (ConvexOn.continuousOn_interior hρ).mono (by simp)
  have hderiv : ∀ x ∈ Ioo u v, HasDerivWithinAt ρ (derivWithin ρ (Ioi x) x) (Ioi x) x :=
    fun x _ ↦ ConvexOn.hasDerivWithinAt_rightDeriv_of_mem_interior hρ (by simp)
  have hmono : Monotone (fun t : ℝ ↦ derivWithin ρ (Ioi t) t) := fun a b hab ↦
    ConvexOn.monotoneOn_rightDeriv hρ (by simp) (by simp) hab
  have hint : IntervalIntegrable (fun t : ℝ ↦ derivWithin ρ (Ioi t) t) volume u v :=
    hmono.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le huv hcont hderiv hint

/-- **Convex Fundamental Theorem of Calculus**: if `ρ : ℝ → ℝ` is convex with subgradient
selector `ψ_- ≤ ψ ≤ ψ_+` (`HasSubgradientBetween ρ ψ`), then for all `a, b : ℝ`,
`ρ b - ρ a = ∫ t in a..b, ψ t`. -/
theorem sub_eq_intervalIntegral_of_hasSubgradientBetween {ρ ψ : ℝ → ℝ}
    (h : HasSubgradientBetween ρ ψ) (a b : ℝ) :
    ρ b - ρ a = ∫ t in a..b, ψ t := by
  have h' := (hasSubgradientBetween_def ρ ψ).mp h
  have hmono : Monotone ψ := h.monotone
  have hint : ∀ u v : ℝ, IntervalIntegrable ψ volume u v := fun u v ↦ hmono.intervalIntegrable
  suffices hle : ∀ u v : ℝ, u ≤ v → ρ v - ρ u = ∫ t in u..v, ψ t by
    rcases le_total a b with hab | hab
    · exact hle a b hab
    · rw [← neg_sub (ρ a) (ρ b), intervalIntegral.integral_symm, hle b a hab]
  intro u v huv
  have hright_eq : ∫ t in u..v, derivWithin ρ (Ioi t) t = ρ v - ρ u :=
    intervalIntegral_rightDeriv_eq_sub_of_convexOn h'.1 huv
  have hleft_eq : ∫ t in u..v, derivWithin ρ (Iio t) t = ρ v - ρ u := by
    have hneg_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ ρ (-t)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simpa only [smul_eq_mul, neg_add, mul_neg, ← neg_mul] using
        h'.1.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    have hneg_right := intervalIntegral_rightDeriv_eq_sub_of_convexOn hneg_conv (neg_le_neg huv)
    have hpt : ∀ t : ℝ, derivWithin (fun s : ℝ ↦ ρ (-s)) (Ioi (-t)) (-t) =
        -derivWithin ρ (Iio t) t := fun t ↦ by
      have hd := ConvexOn.hasDerivWithinAt_leftDeriv_of_mem_interior h'.1 (x := t) (by simp)
      have hneg : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1) (Ioi (-t)) (-t) :=
        (hasDerivAt_id (-t)).neg.hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun s : ℝ ↦ ρ (-s)) (derivWithin ρ (Iio t) t * (-1))
          (Ioi (-t)) (-t) := by
        change HasDerivWithinAt (ρ ∘ (fun s : ℝ ↦ -s)) _ (Ioi (-t)) (-t)
        refine hd.comp_of_eq (-t) hneg ?_ (neg_neg t).symm
        intro s hs
        exact mem_Iio.mpr (by linarith [mem_Ioi.mp hs])
      rw [hcomp.derivWithin (uniqueDiffWithinAt_Ioi (-t))]
      ring
    have hcomp_int : ∫ x in (-v)..(-u), derivWithin (fun s : ℝ ↦ ρ (-s)) (Ioi x) x =
        ∫ t in u..v, -derivWithin ρ (Iio t) t := by
      rw [← intervalIntegral.integral_comp_neg
        (f := fun x ↦ derivWithin (fun s : ℝ ↦ ρ (-s)) (Ioi x) x)]
      exact intervalIntegral.integral_congr fun x _ ↦ hpt x
    rw [hcomp_int, intervalIntegral.integral_neg] at hneg_right
    simp only [neg_neg] at hneg_right
    linarith
  have hmono_left : Monotone (fun t : ℝ ↦ derivWithin ρ (Iio t) t) := fun a b hab ↦
    ConvexOn.monotoneOn_leftDeriv h'.1 (by simp) (by simp) hab
  have hmono_right : Monotone (fun t : ℝ ↦ derivWithin ρ (Ioi t) t) := fun a b hab ↦
    ConvexOn.monotoneOn_rightDeriv h'.1 (by simp) (by simp) hab
  have h_le : ∫ t in u..v, ψ t ≤ ∫ t in u..v, derivWithin ρ (Ioi t) t :=
    intervalIntegral.integral_mono_on huv (hint u v) hmono_right.intervalIntegrable
      fun x _ ↦ (h'.2 x).2
  have h_ge : ∫ t in u..v, derivWithin ρ (Iio t) t ≤ ∫ t in u..v, ψ t :=
    intervalIntegral.integral_mono_on huv hmono_left.intervalIntegrable (hint u v)
      fun x _ ↦ (h'.2 x).1
  linarith

/-- Decomposition of `D_n` (`main.tex:113`): `∑_{i < n} (ρ(e_i + d_i) - ρ(e_i))` expressed as
`∑_{i < n} ∫ t in 0..d_i, (ψ(e_i + t) - ψ(e_i)) + ∑_{i < n} d_i * ψ(e_i)`. -/
theorem sum_sub_eq_sum_intervalIntegral_add_linear {ρ ψ : ℝ → ℝ}
    (h : HasSubgradientBetween ρ ψ) (e d : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (ρ (e i + d i) - ρ (e i)) =
      ∑ i ∈ Finset.range n, (∫ t in (0 : ℝ)..(d i), (ψ (e i + t) - ψ (e i))) +
        ∑ i ∈ Finset.range n, d i * ψ (e i) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hshift : ∫ t in (0 : ℝ)..(d i), ψ (e i + t) = ∫ u in (e i)..(e i + d i), ψ u := by
    have heq := intervalIntegral.integral_comp_add_left (f := ψ) (a := (0 : ℝ)) (b := d i) (e i)
    simpa only [add_zero] using heq
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ψ (e i + t)) volume 0 (d i) := by
    have hmon : Monotone (fun t : ℝ ↦ ψ (e i + t)) := fun a b hab ↦ h.monotone (by linarith)
    exact hmon.intervalIntegrable
  have hint2 : IntervalIntegrable (fun _t : ℝ ↦ ψ (e i)) volume 0 (d i) :=
    continuous_const.intervalIntegrable _ _
  rw [sub_eq_intervalIntegral_of_hasSubgradientBetween h (e i) (e i + d i), ← hshift,
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, sub_add_cancel]

/-- Signed score increment nonnegativity: for any monotone `ψ : ℝ → ℝ` and any `u, d : ℝ`,
`0 ≤ ∫ t in (0 : ℝ)..d, (ψ (u + t) - ψ u)`. -/
theorem signed_intervalIntegral_score_sub_nonneg {ψ : ℝ → ℝ} (hψ : Monotone ψ) (u d : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..d, (ψ (u + t) - ψ u) := by
  rcases le_total 0 d with hd | hd
  · refine intervalIntegral.integral_nonneg hd fun t ht ↦ ?_
    exact sub_nonneg.mpr (hψ (by linarith [ht.1]))
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hd fun t ht ↦ ?_
    have : ψ (u + t) ≤ ψ u := hψ (by linarith [ht.2])
    linarith

/-- Signed lower-bound monotonicity for `∫_{0..d} f(t) dt`: if `f(t) ≥ g(t)` on `t ∈ [0, d]` for
`d ≥ 0` and `f(t) ≤ g(t)` on `t ∈ [d, 0]` for `d ≤ 0`, then
`∫ t in 0..d, g t ≤ ∫ t in 0..d, f t`. -/
theorem signed_intervalIntegral_le_of_sign {f g : ℝ → ℝ} {d : ℝ}
    (hf : IntervalIntegrable f volume 0 d) (hg : IntervalIntegrable g volume 0 d)
    (hpos : 0 ≤ d → ∀ t ∈ Set.Icc (0 : ℝ) d, g t ≤ f t)
    (hneg : d ≤ 0 → ∀ t ∈ Set.Icc d (0 : ℝ), f t ≤ g t) :
    ∫ t in (0 : ℝ)..d, g t ≤ ∫ t in (0 : ℝ)..d, f t := by
  rcases le_total 0 d with hd | hd
  · exact intervalIntegral.integral_mono_on hd hg hf (hpos hd)
  · rw [intervalIntegral.integral_symm d 0, intervalIntegral.integral_symm d 0, neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on hd hf.symm hg.symm (hneg hd)

/-- Under `HasScoreRegularity P e₁ ψ Δ C₁` (`E ψ(e₁) = 0`, `|E ψ(e₁ + u)| ≥ C₁ |u|` on `|u| < Δ`)
and monotonicity of `ψ`, if `|d| < Δ`, then `(C₁ / 2) * d ^ 2 ≤ ∫ t in 0..d, E ψ(e₁ + t)`. -/
theorem half_mul_sq_le_intervalIntegral_score_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e₁ : Ω → ℝ} {ψ : ℝ → ℝ} {Δ C₁ : ℝ}
    (hψ : Monotone ψ) (hint_u : ∀ u : ℝ, |u| < Δ → Integrable (fun ω ↦ ψ (e₁ ω + u)) P)
    (hreg : HasScoreRegularity P e₁ ψ Δ C₁) {d : ℝ} (hd : |d| < Δ) :
    (C₁ / 2) * d ^ 2 ≤ ∫ t in (0 : ℝ)..d, (∫ ω, ψ (e₁ ω + t) ∂P) := by
  have hreg' := (hasScoreRegularity_def P e₁ ψ Δ C₁).mp hreg
  have hΔ : 0 < Δ := lt_of_le_of_lt (abs_nonneg d) hd
  let G : ℝ → ℝ := fun t ↦ ∫ ω, ψ (e₁ ω + t) ∂P
  have hG_mono_loc : MonotoneOn G (Set.Ioo (-Δ) Δ) := by
    intro a ha b hb hab
    exact integral_mono (hint_u a (abs_lt.mpr ha)) (hint_u b (abs_lt.mpr hb)) fun ω ↦
      hψ (by linarith)
  have hG_zero : G 0 = 0 := by simpa [G] using hreg'.1
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-Δ) Δ := ⟨by linarith, hΔ⟩
  have hG_pos : ∀ t : ℝ, 0 ≤ t → t < Δ → C₁ * t ≤ G t := fun t ht0 htΔ ↦ by
    have ht_mem : t ∈ Set.Ioo (-Δ) Δ := ⟨by linarith, htΔ⟩
    have hnn : 0 ≤ G t := by
      rw [← hG_zero]
      exact hG_mono_loc h0_mem ht_mem ht0
    have hbound := hreg'.2 t (by rw [abs_of_nonneg ht0]; exact htΔ)
    rwa [abs_of_nonneg ht0, abs_of_nonneg hnn] at hbound
  have hG_neg : ∀ t : ℝ, -Δ < t → t ≤ 0 → G t ≤ C₁ * t := fun t htΔ ht0 ↦ by
    have ht_mem : t ∈ Set.Ioo (-Δ) Δ := ⟨htΔ, by linarith⟩
    have hnp : G t ≤ 0 := by
      rw [← hG_zero]
      exact hG_mono_loc ht_mem h0_mem ht0
    have hbound := hreg'.2 t (abs_lt.mpr ⟨htΔ, by linarith⟩)
    rw [abs_of_nonpos ht0, abs_of_nonpos hnp] at hbound
    linarith
  have hG_int : IntervalIntegrable G volume 0 d := by
    rcases le_total 0 d with hd0 | hd0
    · refine (hG_mono_loc.mono ?_).intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hd0] at ht
      exact ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 (lt_of_le_of_lt (le_abs_self d) hd)⟩
    · refine (hG_mono_loc.mono ?_).intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_ge hd0] at ht
      exact ⟨lt_of_lt_of_le (abs_lt.mp hd).1 ht.1, by linarith [ht.2]⟩
  have hlin_int : IntervalIntegrable (fun t : ℝ ↦ C₁ * t) volume 0 d :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h_le := signed_intervalIntegral_le_of_sign hG_int hlin_int
    (fun hd0 t ht ↦ hG_pos t ht.1 (lt_of_le_of_lt ht.2 (lt_of_le_of_lt (le_abs_self d) hd)))
    (fun hd0 t ht ↦ hG_neg t (lt_of_lt_of_le (abs_lt.mp hd).1 ht.1) ht.2)
  have hcalc : ∫ t in (0 : ℝ)..d, C₁ * t = (C₁ / 2) * d ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  exact hcalc ▸ h_le

/-- Pointwise bound on `∫_{0..d} (ψ(u + t) - ψ(u)) dt` under monotonicity of `ψ` and
local oscillation bound `HasOscillationBound ψ Δ C₀`: `0 ≤ ∫_{0..d} (ψ(u + t) - ψ(u)) dt ≤ C₀ * |d|`
when `|d| < Δ`. -/
theorem abs_intervalIntegral_score_sub_le {ψ : ℝ → ℝ} {Δ C₀ : ℝ}
    (hψ : Monotone ψ) (hosc : HasOscillationBound ψ Δ C₀)
    (u : ℝ) {d : ℝ} (hd : |d| < Δ) :
    ∫ t in (0 : ℝ)..d, (ψ (u + t) - ψ u) ≤ C₀ * |d| := by
  have hosc' := (hasOscillationBound_def ψ Δ C₀).mp hosc
  have hΔ : 0 < Δ := lt_of_le_of_lt (abs_nonneg d) hd
  rcases le_total 0 d with hd0 | hd0
  · have hint : IntervalIntegrable (fun t : ℝ ↦ ψ (u + t) - ψ u) volume 0 d := by
      have h1 : Monotone (fun t : ℝ ↦ ψ (u + t) - ψ u) := fun a b hab ↦
        sub_le_sub_right (hψ (by linarith)) _
      exact h1.intervalIntegrable
    have hconst : IntervalIntegrable (fun _ : ℝ ↦ C₀) volume 0 d :=
      continuous_const.intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hd0 hint hconst fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · have h0 : ψ (u + 0) - ψ u = 0 := by simp
        rw [h0]
        have hosc0 := hosc' u (Δ / 2) (half_pos hΔ) (half_lt_self hΔ)
        have hpos : 0 ≤ ψ (u + Δ / 2) - ψ u := sub_nonneg.mpr (hψ (by linarith))
        linarith
      · exact hosc' u t ht_pos (lt_of_le_of_lt ht.2 (by rwa [abs_of_nonneg hd0] at hd))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm d C₀] at hmono
    simpa [abs_of_nonneg hd0] using hmono
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    have hint : IntervalIntegrable (fun t : ℝ ↦ -(ψ (u + t) - ψ u)) volume d 0 := by
      have h1 : Monotone (fun t : ℝ ↦ ψ (u + t) - ψ u) := fun a b hab ↦
        sub_le_sub_right (hψ (by linarith)) _
      exact h1.intervalIntegrable.neg
    have hconst : IntervalIntegrable (fun _ : ℝ ↦ C₀) volume d 0 :=
      continuous_const.intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hd0 hint hconst fun t ht ↦ by
      rcases ht.2.eq_or_lt with rfl | ht_neg
      · have h0 : -(ψ (u + 0) - ψ u) = 0 := by simp
        rw [h0]
        have hosc0 := hosc' u (Δ / 2) (half_pos hΔ) (half_lt_self hΔ)
        have hpos : 0 ≤ ψ (u + Δ / 2) - ψ u := sub_nonneg.mpr (hψ (by linarith))
        linarith
      · have ht_pos : 0 < -t := by linarith
        have ht_lt : -t < Δ := by linarith [ht.1, (abs_lt.mp hd).1]
        have hosc_neg := hosc' (u + t) (-t) ht_pos ht_lt
        simpa [add_assoc] using hosc_neg
    rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hmono
    simpa [abs_of_nonpos hd0, mul_neg, neg_mul, mul_comm] using hmono

/-- Variance upper bound for nonnegative bounded random variables:
if `0 ≤ f ω ≤ B`, then `E[(f - E[f])^2] ≤ E[f^2] ≤ B * E[f]`. -/
theorem integral_sub_integral_sq_le_mul_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {B : ℝ} (hint : Integrable f P)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ B) :
    ∫ ω, (f ω - ∫ y, f y ∂P) ^ 2 ∂P ≤ B * ∫ ω, f ω ∂P := by
  rcases isEmpty_or_nonempty Ω with h_empty | ⟨⟨ω₀⟩⟩
  · have : P = 0 := by ext s _; simp [Set.eq_empty_of_isEmpty s]
    simp [this]
  have hB : 0 ≤ B := (hf_nn ω₀).trans (hf_le ω₀)
  have hf_L2 : MemLp f 2 P :=
    MemLp.of_bound hint.aestronglyMeasurable B (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]
      exact hf_le ω)
  have h_var_le : ∫ ω, (f ω - ∫ y, f y ∂P) ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
    have hexp : ∫ ω, (f ω - ∫ y, f y ∂P) ^ 2 ∂P =
        ∫ ω, f ω ^ 2 ∂P - (∫ y, f y ∂P) ^ 2 := by
      have h1 : (fun ω ↦ (f ω - ∫ y, f y ∂P) ^ 2) =
          fun ω ↦ (f ω ^ 2 - (2 * ∫ y, f y ∂P) * f ω) + (∫ y, f y ∂P) ^ 2 := by
        ext ω; ring
      have hint_sub : Integrable (fun ω ↦ f ω ^ 2 - (2 * ∫ y, f y ∂P) * f ω) P :=
        hf_L2.integrable_sq.sub (hint.const_mul _)
      have hsub_int : ∫ ω, f ω ^ 2 - (2 * ∫ y, f y ∂P) * f ω ∂P =
          ∫ ω, f ω ^ 2 ∂P - ∫ ω, (2 * ∫ y, f y ∂P) * f ω ∂P :=
        integral_sub hf_L2.integrable_sq (hint.const_mul _)
      rw [h1, integral_add hint_sub (integrable_const _), hsub_int, integral_const_mul,
        integral_const, probReal_univ, one_smul]
      ring
    linarith [sq_nonneg (∫ y, f y ∂P)]
  have h_sq_le : ∫ ω, f ω ^ 2 ∂P ≤ B * ∫ ω, f ω ∂P := by
    have hpt : ∀ ω, f ω ^ 2 ≤ B * f ω := fun ω ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hf_le ω) (hf_nn ω)
    calc ∫ ω, f ω ^ 2 ∂P
        ≤ ∫ ω, B * f ω ∂P := integral_mono hf_L2.integrable_sq (hint.const_mul B) hpt
      _ = B * ∫ ω, f ω ∂P := integral_const_mul B f
  exact h_var_le.trans h_sq_le

/-- Score regularity (`0 < C₁`, `0 < Δ`) combined with monotonicity and the local oscillation
bound `HasOscillationBound ψ Δ C₀` automatically implies integrability of `ψ(e₁)` and
`ψ(e₁ + u)` for every `|u| < Δ`. -/
theorem integrable_score_of_hasScoreRegularity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e₁ : Ω → ℝ} {ψ : ℝ → ℝ} {Δ C₀ C₁ : ℝ}
    (hΔ : 0 < Δ) (hC₁ : 0 < C₁) (he₁ : AEMeasurable e₁ P) (hψ : Monotone ψ)
    (hosc : HasOscillationBound ψ Δ C₀) (hreg : HasScoreRegularity P e₁ ψ Δ C₁) :
    Integrable (fun ω ↦ ψ (e₁ ω)) P ∧
      ∀ u : ℝ, |u| < Δ → Integrable (fun ω ↦ ψ (e₁ ω + u)) P := by
  have hreg' := (hasScoreRegularity_def P e₁ ψ Δ C₁).mp hreg
  have hosc' := (hasOscillationBound_def ψ Δ C₀).mp hosc
  have h_diff_int : ∀ u : ℝ, |u| < Δ →
      Integrable (fun ω ↦ ψ (e₁ ω + u) - ψ (e₁ ω)) P := fun u hu ↦ by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ψ (e₁ ω + u) - ψ (e₁ ω)) P :=
      ((hψ.measurable.comp_aemeasurable (he₁.add_const u)).sub
        (hψ.measurable.comp_aemeasurable he₁)).aestronglyMeasurable
    refine Integrable.of_bound hmeas C₀ (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
    · have hup : 0 ≤ ψ (e₁ ω) - ψ (e₁ ω + u) := sub_nonneg.mpr (hψ (by linarith))
      have hdn : ψ (e₁ ω) - ψ (e₁ ω + u) ≤ C₀ := by
        have := hosc' (e₁ ω + u) (-u) (by linarith) (by linarith [(abs_lt.mp hu).1])
        simpa [add_assoc] using this
      constructor <;> linarith
    · have h0 := hosc' (e₁ ω) (Δ / 2) (half_pos hΔ) (half_lt_self hΔ)
      have hpos : 0 ≤ ψ (e₁ ω + Δ / 2) - ψ (e₁ ω) := sub_nonneg.mpr (hψ (by linarith))
      simp only [add_zero, sub_self]
      constructor <;> linarith
    · have hup := hosc' (e₁ ω) u hu_pos (by rwa [abs_of_pos hu_pos] at hu)
      have hdn : 0 ≤ ψ (e₁ ω + u) - ψ (e₁ ω) := sub_nonneg.mpr (hψ (by linarith))
      constructor <;> linarith
  have hhalf_int : Integrable (fun ω ↦ ψ (e₁ ω + Δ / 2)) P := by
    by_contra hnot
    have hzero : ∫ ω, ψ (e₁ ω + Δ / 2) ∂P = 0 := integral_undef hnot
    have hreg_half := hreg'.2 (Δ / 2) (by rw [abs_of_pos (half_pos hΔ)]; exact half_lt_self hΔ)
    rw [abs_of_pos (half_pos hΔ)] at hreg_half
    have hpos : 0 < |∫ ω, ψ (e₁ ω + Δ / 2) ∂P| :=
      lt_of_lt_of_le (mul_pos hC₁ (half_pos hΔ)) hreg_half
    rw [hzero, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have h0_int : Integrable (fun ω ↦ ψ (e₁ ω)) P := by
    have heq : (fun ω ↦ ψ (e₁ ω)) =
        fun ω ↦ ψ (e₁ ω + Δ / 2) - (ψ (e₁ ω + Δ / 2) - ψ (e₁ ω)) := by
      ext ω; ring
    rw [heq]
    have hhalf_abs : |Δ / 2| < Δ := by
      rw [abs_of_pos (half_pos hΔ)]
      exact half_lt_self hΔ
    exact hhalf_int.sub (h_diff_int (Δ / 2) hhalf_abs)
  refine ⟨h0_int, fun u hu ↦ ?_⟩
  have heq : (fun ω ↦ ψ (e₁ ω + u)) = fun ω ↦ (ψ (e₁ ω + u) - ψ (e₁ ω)) + ψ (e₁ ω) := by
    ext ω; ring
  rw [heq]
  exact (h_diff_int u hu).add h0_int

end ConvexIntegralDecomposition

section ChenZhaoInequality

/-- **Chen–Zhao (1995) eigenvalue–trace inequality**: if `A, B : Matrix ι ι ℝ` are positive
semidefinite on a nonempty finite index type `ι`, then `λ_max(A) * λ_min(B) ≤ (A * B).trace`. -/
theorem eigenvalues₀_zero_mul_eigenvalues₀_last_le_trace_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
        hB.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (A * B).trace := by
  classical
  let μ : ℝ := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let ζ : ℝ :=
    hB.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hBsub : (B - ζ • (1 : Matrix ι ι ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hB.isHermitian.sub ((Matrix.isHermitian_one (n := ι) (α := ℝ)).smul
      (IsSelfAdjoint.all ζ)), fun x ↦ ?_⟩
    set v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hray : ζ * ‖v‖ ^ 2 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ :=
      hB.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
    have hinner : ⟪v, B.toEuclideanLin v⟫_ℝ = x ⬝ᵥ (B *ᵥ x) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
        v, dotProduct_comm]
    have hnorm : ‖v‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, dotProduct, sq]
    rw [hinner, hnorm] at hray
    have hquad : star x ⬝ᵥ ((B - ζ • (1 : Matrix ι ι ℝ)) *ᵥ x) =
        x ⬝ᵥ (B *ᵥ x) - ζ * (x ⬝ᵥ x) := by
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hquad]
    linarith
  have htr_nonneg : 0 ≤ (A * (B - ζ • (1 : Matrix ι ι ℝ))).trace := by
    let U := hA.isHermitian.eigenvectorUnitary
    have hspec : A = (U : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i) *
        (U : Matrix ι ι ℝ)ᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hA.isHermitian.spectral_theorem
    have htr : (A * (B - ζ • (1 : Matrix ι ι ℝ))).trace =
        (Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i) *
          ((U : Matrix ι ι ℝ)ᴴ * (B - ζ • 1) * (U : Matrix ι ι ℝ))).trace := by
      calc (A * (B - ζ • 1)).trace
          = (((U : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i) *
              (U : Matrix ι ι ℝ)ᴴ) * (B - ζ • 1)).trace := by rw [← hspec]
        _ = ((U : Matrix ι ι ℝ) * (Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i) *
              ((U : Matrix ι ι ℝ)ᴴ * (B - ζ • 1)))).trace := by simp only [Matrix.mul_assoc]
        _ = ((Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i) *
              ((U : Matrix ι ι ℝ)ᴴ * (B - ζ • 1))) * (U : Matrix ι ι ℝ)).trace :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA.eigenvalues_nonneg i) ?_
    have hconj := hBsub.conjTranspose_mul_mul_same (U : Matrix ι ι ℝ)
    simpa using hconj.dotProduct_mulVec_nonneg (Pi.single i 1)
  have hμ_le_tr : μ ≤ A.trace := hA.eigenvalues₀_zero_le_trace
  have hζ_nn : 0 ≤ ζ := Matrix.PosSemidef.eigenvalues₀_nonneg hB _
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at htr_nonneg
  calc μ * ζ ≤ A.trace * ζ := mul_le_mul_of_nonneg_right hμ_le_tr hζ_nn
    _ = ζ * A.trace := mul_comm _ _
    _ ≤ (A * B).trace := by linarith

/-- The smallest eigenvalue `eigenvalues₀ (card - 1)` of a positive definite real matrix is
strictly positive. -/
theorem posDef_eigenvalues₀_last_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    0 < hB.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB.isHermitian]
  exact Matrix.PosDef.eigenvalues_pos hB _

end ChenZhaoInequality

end Papers.arxiv_1505_07178
