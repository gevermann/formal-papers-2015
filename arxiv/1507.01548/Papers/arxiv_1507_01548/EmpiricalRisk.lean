module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souad Benchaira, Djamel Meraghni,
   Abdelhakim Necir, "Tail product-limit process for truncated data with application to extreme
   value index estimation", arXiv:1507.01548, https://arxiv.org/abs/1507.01548. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_01548.TailAsymptotics
public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.BetaConcentration

import PaperLib.Analysis.Asymptotics.Karamata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Empirical Risk-Set, Product-Limit, and Radon–Nikodym Convergence

This module establishes sample regularity properties, estimator decompositions, Radon–Nikodym
`withDensity` moment and tail identities, and uniform empirical risk-set and product-limit
convergence under the first-order regular variation conditions `(\ref{RV-1})` of Benchaira,
Meraghni, and Necir (`arXiv:1507.01548`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Sample regularity & estimator decomposition: `ae_injOn_sample_X`, `ae_pos_and_le_sample`,
  `empiricalRiskSet_eq_sub_of_le`, `sum_upperOrderStats_eq_sum_range_gt`, `hillDenom`, `hillNum`,
  `truncatedHillEstimator_eq_hillNum_div_hillDenom`, `productLimitEst_eq_exp_neg`,
  `productLimitEst_pos`, `productLimitEst_le_one`, `monotone_productLimitEst`,
  `abs_productLimitEst_sub_cdf_le`.
- Radon–Nikodym & Karamata tail identities: `setLIntegral_observedXLaw_mul_cdf_div_riskSetProb`,
  `integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff`,
  `setIntegral_observedXLaw_mul_cdf_div_riskSetProb`,
  `setIntegral_Ioi_cdf_div_riskSetProb_eq_survivalFun`,
  `setIntegral_Ioi_cdf_div_riskSetProb_mul_log_eq`,
  `setIntegral_Ioi_cdf_div_riskSetProb_sq_mul_le`,
  `setIntegral_Ioi_log_div_eq_setIntegral_inv_mul_survivalFun`,
  `tendsto_inv_survivalFun_mul_integral_Ioi_log_div`.
- Uniform convergence in probability: `tendsto_prob_exists_gt_tailQuantile_le`,
  `tendsto_prob_exists_mem_Icc_abs_empiricalRiskSet_div_sub_ge`,
  `tendsto_prob_exists_gt_thresh_abs_empiricalRiskSet_div_sub_ge`,
  `tendsto_prob_productLimitEst_thresholdOrderStat_sub_one`,
  `tendsto_prob_exists_ge_thresh_abs_productLimitEst_sub_one`,
  `tendsto_prob_exists_ge_thresh_abs_productLimitEst_sub_cdf`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1507.01548`), Sections 1 and 5.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_1507_01548

/-! ### 1. Sample Regularity and Estimator Decomposition -/

private lemma hasLaw_X_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : Measure ℝ} {X Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) (i : ℕ) :
    HasLaw (X i) (observedXLaw μX μY) P := by
  refine ⟨(hmeas i).1.aemeasurable, ?_⟩
  rw [observedXLaw_def, ← (hlaw i).map_eq,
    Measure.map_map measurable_fst ((hmeas i).1.prodMk (hmeas i).2)]; rfl

private lemma hasLaw_Y_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : Measure ℝ} {X Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) (i : ℕ) :
    HasLaw (Y i) (observedYLaw μX μY) P := by
  refine ⟨(hmeas i).2.aemeasurable, ?_⟩
  rw [observedYLaw_def, ← (hlaw i).map_eq,
    Measure.map_map measurable_snd ((hmeas i).1.prodMk (hmeas i).2)]; rfl

private lemma isProbabilityMeasure_observedXLaw_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ} {X Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) :
    IsProbabilityMeasure (observedXLaw μX μY) := by
  rw [← (hasLaw_X_of_hasLaw hmeas hlaw 0).map_eq]
  exact (Measure.isProbabilityMeasure_map_iff (hmeas 0).1.aemeasurable).mpr inferInstance

/-- For an i.i.d. sample `(X, Y)` from `truncatedLaw μX μY` with atomless `μX`, the first
`n` observations `X 0, ..., X (n - 1)` are almost surely pairwise distinct. -/
theorem ae_injOn_sample_X {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μX μY : Measure ℝ} [IsProbabilityMeasure μY]
    [NullSingletonClass μX] {X Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) (n : ℕ) :
    ∀ᵐ ω ∂P, Function.Injective (fun j : Fin n ↦ X j.val ω) := by
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  let _ : IsProbabilityMeasure (observedXLaw μX μY) :=
    isProbabilityMeasure_observedXLaw_of_hasLaw hmeas hlaw
  have hindX : iIndepFun X P := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hdiag : ∀ i j : Fin n, i ≠ j → ∀ᵐ ω ∂P, X i.val ω ≠ X j.val ω := fun i j hij ↦ by
    have hmap : P.map (fun ω ↦ (X i.val ω, X j.val ω)) =
        (observedXLaw μX μY).prod (observedXLaw μX μY) := by
      rw [(hindX.indepFun (Fin.val_ne_of_ne hij)).map_prod_eq_prod_map_map
          (hmeas i.val).1.aemeasurable (hmeas j.val).1.aemeasurable,
        (hasLaw_X_of_hasLaw hmeas hlaw i.val).map_eq,
        (hasLaw_X_of_hasLaw hmeas hlaw j.val).map_eq]
    have hm : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    rw [ae_iff, show {ω | ¬ X i.val ω ≠ X j.val ω} =
        (fun ω ↦ (X i.val ω, X j.val ω)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2} by ext; simp,
      ← Measure.map_apply ((hmeas i.val).1.prodMk (hmeas j.val).1) hm, hmap,
      Measure.prod_apply hm]
    rw [lintegral_congr fun x ↦ by
      rw [show Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} by ext; simp [eq_comm],
        measure_singleton], lintegral_zero]
  have hall : ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j → X i.val ω ≠ X j.val ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      if hij : i ≠ j then (hdiag i j hij).mono fun ω h _ ↦ h
      else Eventually.of_forall fun _ h ↦ absurd h hij
  exact hall.mono fun ω hω i j hij ↦ by_contra fun hne ↦ hω i j hne hij

/-- For a sample `(X, Y)` from `truncatedLaw μX μY` with `μX (Iic 0) = 0`, almost surely every
observation satisfies `0 < X i ω ∧ X i ω ≤ Y i ω`. -/
theorem ae_pos_and_le_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : Measure ℝ} [IsProbabilityMeasure μY] {X Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    (hX0 : μX (Iic 0) = 0) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, 0 < X i ω ∧ X i ω ≤ Y i ω := by
  refine ae_all_iff.mpr fun i ↦ Eventually.and ?_ ?_
  · rw [ae_iff, show {ω | ¬ 0 < X i ω} = X i ⁻¹' Iic 0 by ext; simp,
      ← Measure.map_apply (hmeas i).1 measurableSet_Iic,
      (hasLaw_X_of_hasLaw hmeas hlaw i).map_eq, observedXLaw_Iic_zero hX0]
  · have hm_not : MeasurableSet {q : ℝ × ℝ | ¬ q.1 ≤ q.2} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet.congr (by ext q; simp [not_le])
    rw [ae_iff, show {ω | ¬ X i ω ≤ Y i ω} =
        (fun ω ↦ (X i ω, Y i ω)) ⁻¹' {q : ℝ × ℝ | ¬ q.1 ≤ q.2} from rfl,
      ← Measure.map_apply ((hmeas i).1.prodMk (hmeas i).2) hm_not,
      (hlaw i).map_eq, truncatedLaw_def,
      cond_apply (isClosed_le continuous_fst continuous_snd).measurableSet,
      show ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ {q : ℝ × ℝ | ¬ q.1 ≤ q.2}) = ∅ by ext; simp,
      measure_empty, mul_zero]

/-- Whenever `∀ i < n, X i ω ≤ Y i ω`, the empirical risk-set function decomposes as
`C_n(z) = n⁻¹ ∑_{i < n} 1_{z ≤ Y_i} - n⁻¹ ∑_{i < n} 1_{z < X_i}`. -/
theorem empiricalRiskSet_eq_sub_of_le {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n : ℕ} {ω : Ω}
    (hXY : ∀ i < n, X i ω ≤ Y i ω) (z : ℝ) :
    empiricalRiskSet X Y n z ω =
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if z ≤ Y i ω then (1 : ℝ) else 0) -
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if z < X i ω then (1 : ℝ) else 0) := by
  rw [empiricalRiskSet_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle := hXY i (Finset.mem_range.mp hi)
  by_cases hY : z ≤ Y i ω <;> by_cases hX : z < X i ω
  · simp [hY, hX, not_le.mpr hX]
  · simp [hY, hX, not_lt.mp hX]
  · exact absurd (hX.trans_le hle).le hY
  · simp [hY, hX]

/-- When `X 0 ω, ..., X (n - 1) ω` are distinct and `k < n`, summing over the top `k` order
statistics equals summing over observations exceeding `thresholdOrderStat X n k ω`. -/
theorem sum_upperOrderStats_eq_sum_range_gt {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hk : k < n) (ω : Ω) (hinj : Function.Injective (fun j : Fin n ↦ X j.val ω))
    (g : ℝ → ℝ) :
    ∑ i : Fin k, g (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) =
      ∑ j ∈ Finset.range n, if thresholdOrderStat X n k ω < X j ω then g (X j ω) else 0 := by
  let x : Fin n → ℝ := fun j ↦ X j.val ω
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  let j₀ : Fin n := ⟨n - k - 1, by omega⟩
  have hstrict : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp σ.injective)
  have hthresh : thresholdOrderStat X n k ω = (x ∘ σ) j₀ := by
    rw [thresholdOrderStat_eq_orderStatistic X hk ω, TauCeti.orderStatistic_def]; rfl
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ (σ ⟨n - 1 - i.val, by omega⟩).val) ?_ ?_ ?_ ?_
  · intro i _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (σ ⟨n - 1 - i.val, by omega⟩).isLt, ?_⟩
    rw [hthresh]
    exact hstrict (show j₀ < ⟨n - 1 - i.val, by omega⟩ by simp [j₀, Fin.lt_def]; omega)
  · intro i₁ _ i₂ _ heq
    have hval : n - 1 - i₁.val = n - 1 - i₂.val := congrArg Fin.val (σ.injective (Fin.ext heq))
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨hj_lt, hj_gt⟩ := Finset.mem_filter.mp hj
    let m : Fin n := σ.symm ⟨j, Finset.mem_range.mp hj_lt⟩
    have hm_gt : j₀ < m := hstrict.lt_iff_lt.mp <| by
      rw [← hthresh]; simpa only [Function.comp_apply, m, Equiv.apply_symm_apply] using hj_gt
    have hi_lt : n - 1 - m.val < k := by
      dsimp only [j₀] at hm_gt; rw [Fin.lt_def] at hm_gt; simp only at hm_gt; omega
    refine ⟨⟨n - 1 - m.val, hi_lt⟩, Finset.mem_univ _, ?_⟩
    have hidx : (⟨n - 1 - (n - 1 - m.val), by omega⟩ : Fin n) = m := Fin.ext (by simp; omega)
    simp only [hidx, m, Equiv.apply_symm_apply]
  · intro i _; rw [orderedSample_apply, TauCeti.orderStatistic_def]

/-- Normalized empirical Hill denominator
$n^{-1} \sum_{j=0}^{n-1} \mathbf{1}_{X_j > X_{n-k:n}} \mathbf{F}_n(X_j) / C_n(X_j)$. -/
noncomputable def hillDenom {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, if thresholdOrderStat X n k ω < X j ω then
    productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω else 0

/-- Pointwise evaluation of `hillDenom`. -/
@[simp] lemma hillDenom_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    hillDenom X Y n k ω = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      if thresholdOrderStat X n k ω < X j ω then
        productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω else 0 := by rfl

/-- Function-level unfolding of `hillDenom`. -/
lemma hillDenom_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) :
    hillDenom X Y n k = fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      if thresholdOrderStat X n k ω < X j ω then
        productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω else 0 := by rfl

/-- Normalized empirical Hill numerator
$n^{-1} \sum_{j=0}^{n-1} \mathbf{1}_{X_j > X_{n-k:n}} (\mathbf{F}_n(X_j) / C_n(X_j))
\log(X_j / X_{n-k:n})$. -/
noncomputable def hillNum {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, if thresholdOrderStat X n k ω < X j ω then
    (productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω) *
      Real.log (X j ω / thresholdOrderStat X n k ω) else 0

/-- Pointwise evaluation of `hillNum`. -/
@[simp] lemma hillNum_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    hillNum X Y n k ω = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      if thresholdOrderStat X n k ω < X j ω then
        (productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω) *
          Real.log (X j ω / thresholdOrderStat X n k ω) else 0 := by rfl

/-- Function-level unfolding of `hillNum`. -/
lemma hillNum_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) :
    hillNum X Y n k = fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      if thresholdOrderStat X n k ω < X j ω then
        (productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω) *
          Real.log (X j ω / thresholdOrderStat X n k ω) else 0 := by rfl

/-- When `k < n` and `X 0 ω, ..., X (n - 1) ω` are distinct, the truncated Hill estimator
equals `hillNum X Y n k ω / hillDenom X Y n k ω`. -/
theorem truncatedHillEstimator_eq_hillNum_div_hillDenom {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    {n k : ℕ} (hk : k < n) (ω : Ω) (hinj : Function.Injective (fun j : Fin n ↦ X j.val ω)) :
    truncatedHillEstimator X Y n k hk ω = hillNum X Y n k ω / hillDenom X Y n k ω := by
  have hthresh : orderedSample X n ⟨n - 1 - k, by omega⟩ ω = thresholdOrderStat X n k ω := by
    rw [thresholdOrderStat_eq_orderStatistic X hk ω, orderedSample_apply]
    congr 1; ext; simp only; omega
  have hden := sum_upperOrderStats_eq_sum_range_gt X hk ω hinj
    (fun z ↦ productLimitEst X Y n z ω / empiricalRiskSet X Y n z ω)
  have hnum := sum_upperOrderStats_eq_sum_range_gt X hk ω hinj
    (fun z ↦ (productLimitEst X Y n z ω / empiricalRiskSet X Y n z ω) *
      Real.log (z / thresholdOrderStat X n k ω))
  rw [truncatedHillEstimator_apply, hthresh, hden, hnum]
  simp only [hillDenom_apply, hillNum_apply]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

/-- Exponential representation of Woodroofe's product-limit estimator:
$\mathbf{F}_n(z) = \exp(-n^{-1} \sum_{i < n} \mathbf{1}_{z < X_i} C_n(X_i)^{-1})$. -/
theorem productLimitEst_eq_exp_neg {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (z : ℝ) (ω : Ω) :
    productLimitEst X Y n z ω = Real.exp (-((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      if z < X i ω then (empiricalRiskSet X Y n (X i ω) ω)⁻¹ else 0)) := by
  rw [productLimitEst_apply, ← Real.exp_sum]; congr 1
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : z < X i ω
  · simp only [hi, ↓reduceIte, mul_inv]
  · simp only [hi, ↓reduceIte, mul_zero, neg_zero]

private lemma empiricalRiskSet_nonneg {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    0 ≤ empiricalRiskSet X Y n x ω := by
  rw [empiricalRiskSet_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Woodroofe's product-limit estimator is everywhere strictly positive. -/
theorem productLimitEst_pos {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (z : ℝ) (ω : Ω) :
    0 < productLimitEst X Y n z ω := by
  rw [productLimitEst_eq_exp_neg]; exact Real.exp_pos _

/-- Woodroofe's product-limit estimator is everywhere at most `1`. -/
theorem productLimitEst_le_one {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (z : ℝ) (ω : Ω) :
    productLimitEst X Y n z ω ≤ 1 := by
  rw [productLimitEst_eq_exp_neg, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ by
    split_ifs; exacts [inv_nonneg.mpr (empiricalRiskSet_nonneg X Y n (X i ω) ω), le_rfl])

/-- Woodroofe's product-limit estimator is monotone nondecreasing in `z`. -/
theorem monotone_productLimitEst {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Monotone (fun z ↦ productLimitEst X Y n z ω) := by
  intro z₁ z₂ hz; dsimp only
  rw [productLimitEst_eq_exp_neg, productLimitEst_eq_exp_neg, Real.exp_le_exp, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  by_cases h2 : z₂ < X i ω
  · simp [hz.trans_lt h2, h2]
  · simp only [h2, ↓reduceIte]; split_ifs
    exacts [inv_nonneg.mpr (empiricalRiskSet_nonneg X Y n (X i ω) ω), le_rfl]

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
  have hdiff : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hnn : 0 ≤ 1 - Real.exp (-(b - a)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h_le := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)) hnn
  linarith

/-- Hazard-difference bound for Woodroofe's product-limit estimator:
$|\mathbf{F}_n(z) - \mathbf{F}(z)| \le |\Lambda_n(z) - \Lambda(z)|$. -/
theorem abs_productLimitEst_sub_cdf_le {Ω : Type*} {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μX]
    [NullSingletonClass μY] (X Y : ℕ → Ω → ℝ) (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) (n : ℕ) {z : ℝ} (hz : 0 < cdf μX z)
    (hsurv : ∀ w ≥ z, 0 < survivalFun (cdf μY) w) (ω : Ω) :
    |productLimitEst X Y n z ω - cdf μX z| ≤
      |((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if z < X i ω then (empiricalRiskSet X Y n (X i ω) ω)⁻¹ else 0) -
        cumHazard (observedXLaw μX μY)
          (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)) z| := by
  rw [productLimitEst_eq_exp_neg, cdf_eq_exp_neg_cumHazard hX0 hY0 hp hz hsurv]
  refine abs_exp_neg_sub_exp_neg_le (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ by
      split_ifs; exacts [inv_nonneg.mpr (empiricalRiskSet_nonneg X Y n (X i ω) ω), le_rfl])) ?_
  rw [cumHazard_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun w hw ↦ inv_nonneg.mpr ?_
  rw [riskSetProb_eq_mul_survivalFun hX0 hY0 w]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) (cdf_nonneg μX w)) (hsurv w hw.le).le

/-! ### 2. Radon–Nikodym `withDensity` Moment and Tail Identities -/

private lemma measurable_survivalFun_cdf_er (μ : Measure ℝ) :
    Measurable (survivalFun (cdf μ)) := by
  rw [survivalFun_def]; exact measurable_const.sub (monotone_cdf μ).measurable

private lemma measurable_riskSetProb_er (μX μY : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) :
    Measurable (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)) := by
  have heq : riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) =
      fun z ↦ (truncationProb μX μY)⁻¹ * cdf μX z * survivalFun (cdf μY) z := by
    ext z; exact riskSetProb_eq_mul_survivalFun hX0 hY0 z
  rw [heq]
  exact (measurable_const.mul (monotone_cdf μX).measurable).mul (measurable_survivalFun_cdf_er μY)

private lemma riskSetProb_pos_of_mem_Ioi {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    {t z : ℝ} (ht : 0 < cdf μX t) (hsurv : ∀ w ≥ t, 0 < survivalFun (cdf μY) w) (hz : t < z) :
    0 < riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z := by
  rw [riskSetProb_eq_mul_survivalFun hX0 hY0 z]
  exact mul_pos (mul_pos (inv_pos.mpr hp) (lt_of_lt_of_le ht (monotone_cdf μX hz.le)))
    (hsurv z hz.le)

/-- Lebesgue integral transfer from `(observedXLaw μX μY)` with weight `cdf μX / C` to `μX`
on `(t, ∞)`. -/
theorem setLIntegral_observedXLaw_mul_cdf_div_riskSetProb {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    {t : ℝ} (ht : 0 < cdf μX t) (hsurv : ∀ z ≥ t, 0 < survivalFun (cdf μY) z)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z in Ioi t, ENNReal.ofReal
          (cdf μX z / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z) *
        h z ∂(observedXLaw μX μY) =
      ∫⁻ z in Ioi t, h z ∂μX := by
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  let g : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (C z)⁻¹ * h z
  have hC_meas : Measurable C := measurable_riskSetProb_er μX μY hX0 hY0
  have hC_ofReal : Measurable fun z ↦ ENNReal.ofReal (C z) :=
    ENNReal.measurable_ofReal.comp hC_meas
  have hcdf_ofReal : Measurable fun z ↦ ENNReal.ofReal (cdf μX z) :=
    ENNReal.measurable_ofReal.comp (monotone_cdf μX).measurable
  have hg_meas : Measurable g := (ENNReal.measurable_ofReal.comp hC_meas.inv).mul hh
  have h1 : ∫⁻ z in Ioi t, g z ∂(μX.withDensity (fun z ↦ ENNReal.ofReal (C z))) =
      ∫⁻ z in Ioi t, h z ∂μX := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul μX hC_ofReal hg_meas measurableSet_Ioi]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hCz := riskSetProb_pos_of_mem_Ioi hX0 hY0 hp ht hsurv hz; dsimp only [Pi.mul_apply, g]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hCz.le, mul_inv_cancel₀ hCz.ne', ENNReal.ofReal_one,
      one_mul]
  have h2 : ∫⁻ z in Ioi t, g z ∂((observedXLaw μX μY).withDensity
      (fun z ↦ ENNReal.ofReal (cdf μX z))) =
      ∫⁻ z in Ioi t, ENNReal.ofReal (cdf μX z / C z) * h z ∂(observedXLaw μX μY) := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul (observedXLaw μX μY)
      hcdf_ofReal hg_meas measurableSet_Ioi]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    dsimp only [Pi.mul_apply, g]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (cdf_nonneg μX z), div_eq_mul_inv]
  rw [← h2, ← withDensity_riskSetProb_eq_withDensity_cdf hX0 hY0 hp, h1]

/-- Integrability equivalence on `(t, ∞)` between `(cdf μX / C) * φ` under `observedXLaw` and
`φ` under `μX`. -/
theorem integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    {t : ℝ} (ht : 0 < cdf μX t) (hsurv : ∀ z ≥ t, 0 < survivalFun (cdf μY) z)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IntegrableOn
        (fun z ↦ (cdf μX z / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z) * φ z)
        (Ioi t) (observedXLaw μX μY) ↔ IntegrableOn φ (Ioi t) μX := by
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  have hprod_meas : Measurable (fun z ↦ (cdf μX z / C z) * φ z) :=
    ((monotone_cdf μX).measurable.div (measurable_riskSetProb_er μX μY hX0 hY0)).mul hφ
  have hL : ∫⁻ z in Ioi t, ‖(cdf μX z / C z) * φ z‖ₑ ∂(observedXLaw μX μY) =
      ∫⁻ z in Ioi t, ENNReal.ofReal (cdf μX z / C z) * ENNReal.ofReal ‖φ z‖
        ∂(observedXLaw μX μY) := setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
    have hr := div_nonneg (cdf_nonneg μX z)
      (riskSetProb_pos_of_mem_Ioi hX0 hY0 hp ht hsurv hz).le
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr,
      ENNReal.ofReal_mul hr, Real.norm_eq_abs]
  have hR : ∫⁻ z in Ioi t, ‖φ z‖ₑ ∂μX = ∫⁻ z in Ioi t, ENNReal.ofReal ‖φ z‖ ∂μX :=
    setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ (ofReal_norm (φ z)).symm
  have h_eq : ∫⁻ z in Ioi t, ‖(cdf μX z / C z) * φ z‖ₑ ∂(observedXLaw μX μY) =
      ∫⁻ z in Ioi t, ‖φ z‖ₑ ∂μX := by
    rw [hL, hR]
    exact setLIntegral_observedXLaw_mul_cdf_div_riskSetProb hX0 hY0 hp ht hsurv
      (ENNReal.measurable_ofReal.comp hφ.norm)
  exact ⟨fun ⟨_, _⟩ ↦ ⟨hφ.aestronglyMeasurable,
      by change ∫⁻ z in Ioi t, ‖φ z‖ₑ ∂μX < ⊤; rwa [← h_eq]⟩,
    fun ⟨_, _⟩ ↦ ⟨hprod_meas.aestronglyMeasurable,
      by change ∫⁻ z in Ioi t, ‖(cdf μX z / C z) * φ z‖ₑ ∂_ < ⊤; rwa [h_eq]⟩⟩

private lemma setIntegral_observedXLaw_mul_cdf_div_riskSetProb_nonneg {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    {t : ℝ} (ht : 0 < cdf μX t) (hsurv : ∀ z ≥ t, 0 < survivalFun (cdf μY) z)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_nn : ∀ z, 0 ≤ φ z)
    (hint : IntegrableOn φ (Ioi t) μX) :
    ∫ z in Ioi t, (cdf μX z / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z) * φ z
        ∂(observedXLaw μX μY) = ∫ z in Ioi t, φ z ∂μX := by
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  have hintL :=
    (integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff hX0 hY0 hp ht hsurv hφ).mpr hint
  have hnnL : ∀ᵐ z ∂((observedXLaw μX μY).restrict (Ioi t)), 0 ≤ (cdf μX z / C z) * φ z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ mul_nonneg
      (div_nonneg (cdf_nonneg μX z) (riskSetProb_pos_of_mem_Ioi hX0 hY0 hp ht hsurv hz).le)
      (hφ_nn z)
  have hL : ∫⁻ z in Ioi t, ENNReal.ofReal (cdf μX z / C z) * (ENNReal.ofReal ∘ φ) z
        ∂(observedXLaw μX μY) =
      ENNReal.ofReal (∫ z in Ioi t, (cdf μX z / C z) * φ z ∂(observedXLaw μX μY)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintL hnnL]
    exact setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ (ENNReal.ofReal_mul (div_nonneg
      (cdf_nonneg μX z) (riskSetProb_pos_of_mem_Ioi hX0 hY0 hp ht hsurv hz).le)).symm
  have htr := congrArg ENNReal.toReal (hL.symm.trans
    ((setLIntegral_observedXLaw_mul_cdf_div_riskSetProb hX0 hY0 hp ht hsurv
        (ENNReal.measurable_ofReal.comp hφ)).trans
      (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hφ_nn)).symm))
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnnL),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ hφ_nn z)] at htr

/-- Bochner set-integral transfer on `(t, ∞)` between `(cdf μX / C) * φ` under `observedXLaw`
and `φ` under `μX`. -/
theorem setIntegral_observedXLaw_mul_cdf_div_riskSetProb {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    {t : ℝ} (ht : 0 < cdf μX t) (hsurv : ∀ z ≥ t, 0 < survivalFun (cdf μY) z)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ z in Ioi t, (cdf μX z / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z) * φ z
        ∂(observedXLaw μX μY) = ∫ z in Ioi t, φ z ∂μX := by
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  by_cases hint : IntegrableOn φ (Ioi t) μX
  · let pos : ℝ → ℝ := fun z ↦ max (φ z) 0; let neg : ℝ → ℝ := fun z ↦ max (-φ z) 0
    have hpm : Measurable pos := hφ.max measurable_const
    have hnm : Measurable neg := hφ.neg.max measurable_const
    have hp_int : IntegrableOn pos (Ioi t) μX := hint.norm.mono' hpm.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
    have hn_int : IntegrableOn neg (Ioi t) μX := hint.norm.mono' hnm.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _))
    have hsub : ∀ z, pos z - neg z = φ z := fun z ↦ by
      dsimp only [pos, neg]; rcases le_total 0 (φ z) with h | h <;> simp [h]
    have hsplitL : ∫ z in Ioi t, (cdf μX z / C z) * φ z ∂(observedXLaw μX μY) =
        (∫ z in Ioi t, (cdf μX z / C z) * pos z ∂(observedXLaw μX μY)) -
          ∫ z in Ioi t, (cdf μX z / C z) * neg z ∂(observedXLaw μX μY) := by
      rw [← integral_sub
        ((integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff hX0 hY0 hp ht hsurv hpm).mpr
          hp_int)
        ((integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff hX0 hY0 hp ht hsurv hnm).mpr
          hn_int)]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [← mul_sub, hsub]
    have hsplitR :
        ∫ z in Ioi t, φ z ∂μX = (∫ z in Ioi t, pos z ∂μX) - ∫ z in Ioi t, neg z ∂μX := by
      rw [← integral_sub hp_int hn_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ (hsub z).symm
    rw [hsplitL, hsplitR,
      setIntegral_observedXLaw_mul_cdf_div_riskSetProb_nonneg hX0 hY0 hp ht hsurv hpm
        (fun z ↦ le_max_right _ _) hp_int,
      setIntegral_observedXLaw_mul_cdf_div_riskSetProb_nonneg hX0 hY0 hp ht hsurv hnm
        (fun z ↦ le_max_right _ _) hn_int]
  · have hintL : ¬ IntegrableOn (fun z ↦ (cdf μX z / C z) * φ z) (Ioi t) (observedXLaw μX μY) :=
      by rwa [integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff hX0 hY0 hp ht hsurv hφ]
    rw [integral_undef hintL, integral_undef hint]

/-- Evaluation $\int_{(t, \infty)} (\mathbf{F}(z) / C(z)) \, dF(z) = \overline{\mathbf{F}}(t)$. -/
theorem setIntegral_Ioi_cdf_div_riskSetProb_eq_survivalFun {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    {t : ℝ} (ht : 0 < cdf μX t) (hsurv : ∀ z ≥ t, 0 < survivalFun (cdf μY) z) :
    ∫ z in Ioi t, cdf μX z / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z
        ∂(observedXLaw μX μY) = survivalFun (cdf μX) t := by
  have h := setIntegral_observedXLaw_mul_cdf_div_riskSetProb hX0 hY0 hp ht hsurv
    (φ := fun _ ↦ (1 : ℝ)) measurable_const
  simpa only [mul_one, setIntegral_const, smul_eq_mul,
    Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_apply] using h

/-- Logarithmic tail integral transfer
$\int_{(t, \infty)} (\mathbf{F}(z) / C(z)) \log(z/t) \, dF(z) =
\int_{(t, \infty)} \log(z/t) \, d\mathbf{F}(z)$. -/
theorem setIntegral_Ioi_cdf_div_riskSetProb_mul_log_eq {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    {t : ℝ} (ht : 0 < cdf μX t) (hsurv : ∀ z ≥ t, 0 < survivalFun (cdf μY) z) :
    ∫ z in Ioi t, (cdf μX z / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z) *
          Real.log (z / t) ∂(observedXLaw μX μY) = ∫ z in Ioi t, Real.log (z / t) ∂μX :=
  setIntegral_observedXLaw_mul_cdf_div_riskSetProb hX0 hY0 hp ht hsurv
    (Real.measurable_log.comp (measurable_id.div_const t))

/-- Second-moment upper bound: for nonnegative measurable `φ` on `(t, ∞)`,
$\int_{(t, \infty)} (\mathbf{F}(z) / C(z))^2 \varphi(z) \, dF(z) \le
\int_{(t, \infty)} C(z)^{-1} \varphi(z) \, d\mathbf{F}(z)$. -/
theorem setIntegral_Ioi_cdf_div_riskSetProb_sq_mul_le {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    {t : ℝ} (ht : 0 < cdf μX t) (hsurv : ∀ z ≥ t, 0 < survivalFun (cdf μY) z)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_nn : ∀ z ∈ Ioi t, 0 ≤ φ z) :
    ∫ z in Ioi t, (cdf μX z / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z) ^ 2 * φ z
        ∂(observedXLaw μX μY) ≤
      ∫ z in Ioi t, (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z)⁻¹ * φ z ∂μX := by
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  have hC_meas : Measurable C := measurable_riskSetProb_er μX μY hX0 hY0
  have hψ_meas : Measurable (fun z ↦ (cdf μX z / C z) * φ z) :=
    ((monotone_cdf μX).measurable.div hC_meas).mul hφ
  rw [show (fun z ↦ (cdf μX z / C z) ^ 2 * φ z) =
        fun z ↦ (cdf μX z / C z) * ((cdf μX z / C z) * φ z) by ext z; ring,
    setIntegral_observedXLaw_mul_cdf_div_riskSetProb hX0 hY0 hp ht hsurv hψ_meas]
  have hpt : ∀ z ∈ Ioi t, (cdf μX z / C z) * φ z ≤ (C z)⁻¹ * φ z := fun z hz ↦ by
    have hCz := riskSetProb_pos_of_mem_Ioi hX0 hY0 hp ht hsurv hz
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_of_le_one_left
      (mul_nonneg (inv_nonneg.mpr hCz.le) (hφ_nn z hz)) (cdf_le_one μX z)
  by_cases hint : IntegrableOn (fun z ↦ (C z)⁻¹ * φ z) (Ioi t) μX
  · refine setIntegral_mono_on (hint.mono' hψ_meas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ ?_)) hint measurableSet_Ioi hpt
    have hCz := riskSetProb_pos_of_mem_Ioi hX0 hY0 hp ht hsurv hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (cdf_nonneg μX z) hCz.le)
      (hφ_nn z hz))]; exact hpt z hz
  · have hψ_not : ¬ IntegrableOn (fun z ↦ (cdf μX z / C z) * φ z) (Ioi t) μX := fun hψ_int ↦ by
      refine hint ((hψ_int.const_mul (cdf μX t)⁻¹).mono' (hC_meas.inv.mul hφ).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ ?_))
      have hCz := riskSetProb_pos_of_mem_Ioi hX0 hY0 hp ht hsurv hz
      have hcz_ge := monotone_cdf μX hz.le; have hcz_pos := lt_of_lt_of_le ht hcz_ge
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hCz.le) (hφ_nn z hz)),
        show (C z)⁻¹ * φ z = (cdf μX z)⁻¹ * ((cdf μX z / C z) * φ z) by
          field_simp [hcz_pos.ne', hCz.ne']]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hcz_pos ht).mpr hcz_ge)
        (mul_nonneg (div_nonneg hcz_pos.le hCz.le) (hφ_nn z hz))
    rw [integral_undef hψ_not, integral_undef hint]

/-- Tail Fubini identity: for `t > 0`,
$\int_{(t, \infty)} \log(z / t) \, d\mathbf{F}(z) =
\int_t^\infty w^{-1} \overline{\mathbf{F}}(w) \, dw$. -/
theorem setIntegral_Ioi_log_div_eq_setIntegral_inv_mul_survivalFun {μX : Measure ℝ}
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    ∫ z in Ioi t, Real.log (z / t) ∂μX = ∫ w in Ioi t, w⁻¹ * survivalFun (cdf μX) w := by
  let A : Set (ℝ × ℝ) := {q : ℝ × ℝ | t < q.2 ∧ q.2 < q.1}
  let F : ℝ × ℝ → ℝ≥0∞ := A.indicator fun q ↦ ENNReal.ofReal q.2⁻¹
  have hF_meas : Measurable F := (ENNReal.measurable_ofReal.comp measurable_snd.inv).indicator
    ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd continuous_fst).measurableSet)
  have hton := (lintegral_prod (μ := μX) (ν := volume) F hF_meas.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := μX) (ν := volume) F hF_meas.aemeasurable)
  have hlhs : ∫⁻ z, (∫⁻ w, F (z, w) ∂volume) ∂μX =
      ∫⁻ z in Ioi t, ENNReal.ofReal (Real.log (z / t)) ∂μX := by
    rw [← lintegral_indicator measurableSet_Ioi]; congr 1; ext z; by_cases hz : t < z
    · have hslice : (fun w ↦ F (z, w)) = (Ioo t z).indicator fun w ↦ ENNReal.ofReal w⁻¹ := by
        ext w; simp only [F, A, Set.indicator_apply, mem_ofPred_eq, Set.mem_Ioo]
      have hint : IntegrableOn (fun w : ℝ ↦ w⁻¹) (Ioc t z) volume :=
        (continuousOn_id.inv₀ fun w (hw : w ∈ Icc t z) ↦
          (ht.trans_le hw.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [hslice, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)), Set.indicator_of_mem hz,
        ← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
          fun w hw ↦ inv_nonneg.mpr (ht.trans hw.1).le),
        ← intervalIntegral.integral_of_le hz.le, integral_inv_of_pos ht (ht.trans hz)]
    · have hslice : (fun w ↦ F (z, w)) = fun _ ↦ 0 := by
        ext w; simp only [F, A, Set.indicator_apply, mem_ofPred_eq, ite_eq_right_iff, and_imp]
        exact fun h1 h2 ↦ absurd (h1.trans h2) hz
      rw [hslice, lintegral_zero, Set.indicator_of_notMem hz]
  have hrhs : ∫⁻ w, (∫⁻ z, F (z, w) ∂μX) ∂volume =
      ∫⁻ w in Ioi t, ENNReal.ofReal (w⁻¹ * survivalFun (cdf μX) w) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]; congr 1; ext w; by_cases hw : t < w
    · have hslice : (fun z ↦ F (z, w)) = (Ioi w).indicator fun _ ↦ ENNReal.ofReal w⁻¹ := by
        ext z; simp only [F, A, Set.indicator_apply, mem_ofPred_eq, Set.mem_Ioi, hw, true_and]
      rw [hslice, lintegral_indicator measurableSet_Ioi, setLIntegral_const,
        Set.indicator_of_mem hw,
        show μX (Ioi w) = ENNReal.ofReal (survivalFun (cdf μX) w) by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μX _), ← Measure.real_def,
            Measure.measureReal_Ioi_eq_one_sub_cdf, survivalFun_apply],
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (ht.trans hw).le), mul_comm]
    · have hslice : (fun z ↦ F (z, w)) = fun _ ↦ 0 := by
        ext z; simp only [F, A, Set.indicator_apply, mem_ofPred_eq, hw, false_and, ↓reduceIte]
      rw [hslice, lintegral_zero, Set.indicator_of_notMem hw]
  rw [hlhs, hrhs] at hton
  have hlog_meas : Measurable (fun z : ℝ ↦ Real.log (z / t)) :=
    Real.measurable_log.comp (measurable_id.div_const t)
  have hsurv_meas : Measurable (fun w : ℝ ↦ w⁻¹ * survivalFun (cdf μX) w) :=
    measurable_id.inv.mul (measurable_survivalFun_cdf_er μX)
  have hL_nn : ∀ z ∈ Ioi t, 0 ≤ Real.log (z / t) := fun z hz ↦
    Real.log_nonneg ((one_le_div ht).mpr hz.le)
  have hR_nn : ∀ w ∈ Ioi t, 0 ≤ w⁻¹ * survivalFun (cdf μX) w := fun w hw ↦
    mul_nonneg (inv_nonneg.mpr (ht.trans hw).le)
      (by rw [survivalFun_apply]; exact sub_nonneg.mpr (cdf_le_one μX w))
  have hint_iff : IntegrableOn (fun z ↦ Real.log (z / t)) (Ioi t) μX ↔
      IntegrableOn (fun w ↦ w⁻¹ * survivalFun (cdf μX) w) (Ioi t) volume := by
    have hL_norm : ∫⁻ z in Ioi t, ‖Real.log (z / t)‖ₑ ∂μX =
        ∫⁻ z in Ioi t, ENNReal.ofReal (Real.log (z / t)) ∂μX :=
      setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hL_nn z hz)]
    have hR_norm : ∫⁻ w in Ioi t, ‖w⁻¹ * survivalFun (cdf μX) w‖ₑ ∂volume =
        ∫⁻ w in Ioi t, ENNReal.ofReal (w⁻¹ * survivalFun (cdf μX) w) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hR_nn w hw)]
    have h_enorm : ∫⁻ z in Ioi t, ‖Real.log (z / t)‖ₑ ∂μX =
        ∫⁻ w in Ioi t, ‖w⁻¹ * survivalFun (cdf μX) w‖ₑ ∂volume := by
      rw [hL_norm, hR_norm, hton]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨hsurv_meas.aestronglyMeasurable,
        by change ∫⁻ w in Ioi t, ‖_‖ₑ ∂volume < ⊤; rwa [← h_enorm]⟩,
      fun ⟨_, _⟩ ↦ ⟨hlog_meas.aestronglyMeasurable,
        by change ∫⁻ z in Ioi t, ‖_‖ₑ ∂μX < ⊤; rwa [h_enorm]⟩⟩
  by_cases h1 : IntegrableOn (fun z ↦ Real.log (z / t)) (Ioi t) μX
  · have htr := congrArg ENNReal.toReal
      ((ofReal_integral_eq_lintegral_ofReal h1
          ((ae_restrict_mem measurableSet_Ioi).mono hL_nn)).trans
        (hton.trans (ofReal_integral_eq_lintegral_ofReal (hint_iff.mp h1)
          ((ae_restrict_mem measurableSet_Ioi).mono hR_nn)).symm))
    rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hL_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hR_nn)] at htr
  · have h2 : ¬ IntegrableOn (fun w ↦ w⁻¹ * survivalFun (cdf μX) w) (Ioi t) volume :=
      fun h ↦ h1 (hint_iff.mpr h)
    rw [integral_undef h1, integral_undef h2]

/-- Karamata tail-integral limit: if $\overline{\mathbf{F}}$ is regularly varying of index
$-1 / \gamma_1$ with $\gamma_1 > 0$, then
$\overline{\mathbf{F}}(t)^{-1} \int_{(t, \infty)} \log(z/t)\, d\mathbf{F}(z) \to \gamma_1$ as
$t \to \infty$. -/
theorem tendsto_inv_survivalFun_mul_integral_Ioi_log_div {μX : Measure ℝ}
    [IsProbabilityMeasure μX] {γ₁ : ℝ} (hγ₁ : 0 < γ₁)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁)) :
    Tendsto (fun t : ℝ ↦ (survivalFun (cdf μX) t)⁻¹ * ∫ z in Ioi t, Real.log (z / t) ∂μX)
      atTop (𝓝 γ₁) := by
  let L : ℝ → ℝ := fun w ↦ w ^ (1 / γ₁) * survivalFun (cdf μX) w
  have hL : IsSlowlyVarying L := by
    simpa only [L, neg_div, neg_neg] using
      isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrvX
  have heq := hL.isEquivalent_setIntegral_Ioi_rpow_mul
    ((measurable_id.pow_const (1 / γ₁)).mul (measurable_survivalFun_cdf_er μX))
    (α := -1 - 1 / γ₁) (by linarith [one_div_pos.mpr hγ₁])
  have hden_ne : ∀ᶠ t in atTop, t ^ (-1 - 1 / γ₁ + 1) * L t / (-(-1 - 1 / γ₁) - 1) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with t ht hLt
    exact div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hLt.ne')
      (by linarith [one_div_pos.mpr hγ₁])
  have hlim := ((isEquivalent_iff_tendsto_one hden_ne).mp heq).const_mul γ₁
  rw [mul_one] at hlim
  refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
  have hSt_pos := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX t
  have h_lhs : ∫ z in Ioi t, Real.log (z / t) ∂μX = ∫ w in Ioi t, w ^ (-1 - 1 / γ₁) * L w := by
    rw [setIntegral_Ioi_log_div_eq_setIntegral_inv_mul_survivalFun ht]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    dsimp only [L]; rw [← mul_assoc, ← Real.rpow_add (ht.trans hw),
      show -1 - 1 / γ₁ + 1 / γ₁ = -1 by ring, Real.rpow_neg_one]
  have h_rhs : t ^ (-1 - 1 / γ₁ + 1) * L t / (-(-1 - 1 / γ₁) - 1) =
      γ₁ * survivalFun (cdf μX) t := by
    dsimp only [L]; rw [show -1 - 1 / γ₁ + 1 = -(1 / γ₁) by ring,
      show -(-1 - 1 / γ₁) - 1 = 1 / γ₁ by ring, ← mul_assoc, ← Real.rpow_add ht,
      neg_add_cancel, Real.rpow_zero, one_mul, div_eq_mul_inv, one_div, inv_inv, mul_comm _ γ₁]
  dsimp only [Pi.div_apply]; rw [← h_lhs, h_rhs]; field_simp [hγ₁.ne', hSt_pos.ne']

/-! ### 3. Uniform Empirical Risk-Set and Product-Limit Convergence under `(\ref{RV-1})` -/

/-- For any $\delta > 0$, eventually $\mathbf{P}(\exists j < n,\, X_j > \mathbb{U}_F(n / \delta))
\le \delta$. -/
theorem tendsto_prob_exists_gt_tailQuantile_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μX μY : Measure ℝ} [IsProbabilityMeasure μY]
    [NullSingletonClass μX] {X Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, P.real {ω | ∃ j ∈ Finset.range n,
      tailQuantile (observedXLaw μX μY) ((n : ℝ) / δ) < X j ω} ≤ δ := by
  let _ : IsProbabilityMeasure (observedXLaw μX μY) :=
    isProbabilityMeasure_observedXLaw_of_hasLaw hmeas hlaw
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop δ] with n hn
  have hn_pos : (0 : ℝ) < n := hδ.trans hn
  have ht_gt : 1 < (n : ℝ) / δ := (one_lt_div hδ).mpr hn
  have h0 : 0 < 1 - 1 / ((n : ℝ) / δ) :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht_gt)).mpr ht_gt)
  have h1 : 1 - 1 / ((n : ℝ) / δ) < 1 := sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans ht_gt))
  set M : ℝ := tailQuantile (observedXLaw μX μY) ((n : ℝ) / δ)
  rw [show {ω | ∃ j ∈ Finset.range n, M < X j ω} = ⋃ j ∈ Finset.range n, {ω | M < X j ω} by
    ext ω; simp]
  refine (measureReal_biUnion_finset_le (Finset.range n) fun j ↦ {ω | M < X j ω}).trans_eq ?_
  have heach : ∀ j ∈ Finset.range n, P.real {ω | M < X j ω} = δ / n := fun j _ ↦ by
    rw [show {ω | M < X j ω} = X j ⁻¹' Ioi M from rfl, Measure.real_def,
      ← Measure.map_apply (hmeas j).1 measurableSet_Ioi,
      (hasLaw_X_of_hasLaw hmeas hlaw j).map_eq, ← Measure.real_def,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
    dsimp only [M]
    rw [tailQuantile_apply, Measure.cdf_quantile_of_noAtoms (observedXLaw μX μY) h0 h1]
    field_simp [hδ.ne', hn_pos.ne']; ring
  rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ hn_pos.ne']

private lemma observedYSurvival_pos_of_rv {μX μY : Measure ℝ} {γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) (y : ℝ) :
    0 < observedYSurvival μX μY y := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  obtain ⟨z₀, hz₀⟩ :=
    eventually_atTop.mp (isRegularlyVarying_observedYSurvival (μX := μX) hrvY).eventually_pos
  have hz := hz₀ (max y z₀) (le_max_right y z₀)
  rw [← survivalFun_observedYLaw_eq hp, survivalFun_apply] at hz ⊢
  have := isProbabilityMeasure_observedYLaw hp
  linarith [monotone_cdf (observedYLaw μX μY) (le_max_left y z₀)]

private lemma measureReal_avg_indicator_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ}
    {Z : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) ν P) (s : Set ℝ) (hs : MeasurableSet s)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ |((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, s.indicator (fun _ ↦ (1 : ℝ)) (Z i ω)) -
        ν.real s|} ≤ ν.real s / ((n : ℝ) * δ ^ 2) := by
  classical
  let f : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hs
  let I : ℕ → Ω → ℝ := fun i ω ↦ f (Z i ω)
  have hI_bd : ∀ i ω, I i ω ∈ Icc (0 : ℝ) 1 := fun i ω ↦ by
    dsimp only [I, f]; by_cases h : Z i ω ∈ s <;> simp [h]
  have hI_mem : ∀ i, MemLp (I i) 2 P := fun i ↦
    memLp_of_bounded (Eventually.of_forall (hI_bd i))
      (hf_meas.comp (hmeas i)).aestronglyMeasurable 2
  have hmean_i : ∀ i, P[I i] = ν.real s := fun i ↦ by
    change ∫ ω, (f ∘ Z i) ω ∂P = ν.real s
    rw [(hlaw i).integral_comp hf_meas.aestronglyMeasurable]
    simp only [f, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  let S : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, I i ω
  have hS_mem : MemLp S 2 P := by
    rw [show S = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, I i by ext ω; simp [S, smul_eq_mul]]
    exact (memLp_finsetSum' (Finset.range n) fun i _ ↦ hI_mem i).const_smul (n : ℝ)⁻¹
  have hS_mean : P[S] = ν.real s := by
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hI_mem i).integrable one_le_two]
    simp only [hmean_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hn.ne'), one_mul]
  have hvar_i : ∀ i, Var[I i; P] ≤ ν.real s := fun i ↦
    (variance_le_sub_mul_sub (μ := P) (Eventually.of_forall (hI_bd i))
      (hf_meas.comp (hmeas i)).aemeasurable).trans (by
        rw [hmean_i i, sub_zero]
        exact mul_le_of_le_one_left measureReal_nonneg
          (by linarith [measureReal_nonneg (μ := ν) (s := s)]))
  have hvar_sum : Var[∑ i ∈ Finset.range n, I i; P] ≤ (n : ℝ) * ν.real s := by
    rw [IndepFun.variance_sum (fun i _ ↦ hI_mem i)
      (fun i _ j _ hij ↦ (hindep.comp (fun _ ↦ f) (fun _ ↦ hf_meas)).indepFun hij)]
    exact (Finset.sum_le_sum fun i _ ↦ hvar_i i).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hvar_S : Var[S; P] ≤ ν.real s / (n : ℝ) := by
    rw [show S = fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, I i) ω by ext ω; simp [S],
      variance_const_mul]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_left hvar_sum (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])
  have hcheb := meas_ge_le_variance_div_sq hS_mem hδ
  rw [hS_mean] at hcheb; change P.real {ω | δ ≤ |S ω - ν.real s|} ≤ _; rw [measureReal_def]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg δ)))).trans
    ((div_le_div_of_nonneg_right hvar_S (sq_nonneg δ)).trans_eq (div_div _ _ _))

private lemma measureReal_empSurv_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY] {X Y : ℕ → Ω → ℝ}
    (hp : 0 < truncationProb μX μY) (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {n : ℕ} (hn : 0 < n) (z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ |((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if z ≤ Y i ω then (1 : ℝ) else 0) -
        observedYSurvival μX μY z|} ≤ observedYSurvival μX μY z / ((n : ℝ) * δ ^ 2) := by
  let _ : NullSingletonClass (observedYLaw μX μY) := nullSingletonClass_observedYLaw
  let _ : IsProbabilityMeasure (observedYLaw μX μY) := isProbabilityMeasure_observedYLaw hp
  have hindY : iIndepFun Y P := hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hreal : (observedYLaw μX μY).real (Ici z) = observedYSurvival μX μY z := by
    rw [Measure.real_def, measure_congr (Ioi_ae_eq_Ici (μ := observedYLaw μX μY) (a := z)).symm,
      ← Measure.real_def, Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_apply,
      survivalFun_observedYLaw_eq hp z]
  simpa only [Set.indicator_apply, mem_Ici, hreal] using measureReal_avg_indicator_sub_ge_le
    (fun i ↦ (hmeas i).2) hindY (hasLaw_Y_of_hasLaw hmeas hlaw) (Ici z) measurableSet_Ici hn hδ

private lemma measureReal_empTail_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY] {X Y : ℕ → Ω → ℝ}
    (hp : 0 < truncationProb μX μY) (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {n : ℕ} (hn : 0 < n) (z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ |((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if z < X i ω then (1 : ℝ) else 0) -
        observedXSurvival μX μY z|} ≤ observedXSurvival μX μY z / ((n : ℝ) * δ ^ 2) := by
  let _ : IsProbabilityMeasure (observedXLaw μX μY) := isProbabilityMeasure_observedXLaw hp
  have hindX : iIndepFun X P := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hreal : (observedXLaw μX μY).real (Ioi z) = observedXSurvival μX μY z := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_apply,
      survivalFun_observedXLaw_eq hp z]
  simpa only [Set.indicator_apply, mem_Ioi, hreal] using measureReal_avg_indicator_sub_ge_le
    (fun i ↦ (hmeas i).1) hindX (hasLaw_X_of_hasLaw hmeas hlaw) (Ioi z) measurableSet_Ioi hn hδ

private lemma exists_mem_Icc_antitone_grid {K : ℕ} (hK : 0 < K) (g : Fin (K + 1) → ℝ)
    {z : ℝ} (hlo : g ⟨K, Nat.lt_succ_self K⟩ ≤ z) (hhi : z ≤ g ⟨0, Nat.succ_pos K⟩) :
    ∃ r : Fin K, z ∈ Icc (g r.succ) (g r.castSucc) := by
  by_contra hnone; push Not at hnone
  have hstep : ∀ m ≤ K, ∃ hlt : K - m < K + 1,
      g ⟨K - m, hlt⟩ ≤ z ∧ (0 < m → g ⟨K - m, hlt⟩ < z) := by
    intro m hm; induction m with
    | zero => exact ⟨by omega, by simpa using hlo, fun h ↦ absurd h (lt_irrefl 0)⟩
    | succ m ih =>
      obtain ⟨_, hm_le, _⟩ := ih (by omega)
      let r : Fin K := ⟨K - (m + 1), by omega⟩
      have hnot := hnone r
      rw [mem_Icc, not_and_or, not_le, not_le,
        show r.succ = ⟨K - m, by omega⟩ from Fin.ext (by simp [r]; omega)] at hnot
      rcases hnot with hlt | hgt
      · exact absurd hm_le (not_le_of_gt hlt)
      · exact ⟨by omega, hgt.le, fun _ ↦ by
          simpa only [show r.castSucc = ⟨K - (m + 1), by omega⟩ from
            Fin.ext (by simp [r])] using hgt⟩
  obtain ⟨_, _, hlt⟩ := hstep K le_rfl
  rw [show (⟨K - K, by omega⟩ : Fin (K + 1)) = ⟨0, Nat.succ_pos K⟩ from Fin.ext (by simp)] at hlt
  exact not_le_of_gt (hlt hK) hhi

private lemma exists_geom_antitone_grid (Gbar Q : ℝ → ℝ) (hGbar_anti : Antitone Gbar)
    (hGbar_pos : ∀ z, 0 < Gbar z) (hGbar_le1 : ∀ z, Gbar z ≤ 1)
    (hQ_eval : ∀ p, 0 < p → p < 1 → Gbar (Q p) = 1 - p)
    (hQ_gt : ∀ p, 0 < p → p < 1 → ∀ y, 1 - p < Gbar y → y ≤ Q p)
    {b M ε : ℝ} (hbn : b ≤ M) (hε : 0 < ε) :
    ∃ (K : ℕ) (g : Fin (K + 1) → ℝ), 0 < K ∧
      g ⟨0, Nat.succ_pos K⟩ = M ∧ g ⟨K, Nat.lt_succ_self K⟩ = b ∧
      (∀ r : Fin (K + 1), b ≤ g r) ∧
      (∀ r : Fin K, Gbar (g r.succ) ≤ (1 + ε) * Gbar (g r.castSucc)) ∧
      ∑ r : Fin (K + 1), (Gbar (g r))⁻¹ ≤ 2 * (Gbar M)⁻¹ * ((1 + ε) / ε) := by
  classical
  let a : ℝ := Gbar M; have ha_pos : 0 < a := hGbar_pos M
  have hex : ∃ m : ℕ, Gbar b ≤ a * (1 + ε) ^ m :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by linarith)).const_mul_atTop
      ha_pos).eventually_ge_atTop (Gbar b) |>.exists
  let R : ℕ := Nat.find hex; let K : ℕ := max R 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hK_bd : Gbar b ≤ a * (1 + ε) ^ K := (Nat.find_spec hex).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (le_max_left R 1)) ha_pos.le)
  let g : Fin (K + 1) → ℝ := fun r ↦
    if r.val = 0 then M else if r.val = K then b else Q (1 - a * (1 + ε) ^ r.val)
  have hg_lt_R : ∀ r : ℕ, 0 < r → r < K → r < R := fun r _ hrK ↦ by dsimp only [K] at hrK; omega
  have hg_level : ∀ r : ℕ, 0 < r → r < K →
      0 < 1 - a * (1 + ε) ^ r ∧ 1 - a * (1 + ε) ^ r < 1 := fun r hr0 hrK ↦
    ⟨sub_pos.mpr ((not_le.mp (Nat.find_min hex (hg_lt_R r hr0 hrK))).trans_le (hGbar_le1 b)),
      sub_lt_self 1 (mul_pos ha_pos (pow_pos (by linarith) r))⟩
  have hg_eval : ∀ (r : ℕ) (hr : r < K),
      Gbar (g ⟨r, Nat.lt_succ_of_lt hr⟩) = a * (1 + ε) ^ r := by
    intro r hr; by_cases hr0 : r = 0
    · subst hr0; simp [g, a]
    · have hlev := hg_level r (Nat.pos_of_ne_zero hr0) hr
      dsimp only [g]; simp only [hr0, ↓reduceIte, hr.ne]; rw [hQ_eval _ hlev.1 hlev.2]; ring
  have hg_step : ∀ r : Fin K, Gbar (g r.succ) ≤ (1 + ε) * Gbar (g r.castSucc) := fun r ↦ by
    rw [show r.castSucc = ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ from rfl, hg_eval r.val r.isLt]
    by_cases hlast : r.val + 1 = K
    · have hK_val : g r.succ = b := by dsimp only [g]; simp [Fin.val_succ, hlast, hK_pos.ne']
      rw [hK_val]
      exact hK_bd.trans_eq (by rw [congrArg ((1 + ε) ^ ·) hlast.symm, pow_succ']; ring)
    · have hlt : r.val + 1 < K := lt_of_le_of_ne r.isLt hlast
      rw [show r.succ = ⟨r.val + 1, Nat.lt_succ_of_lt hlt⟩ from rfl, hg_eval (r.val + 1) hlt,
        pow_succ']; ring_nf; exact le_rfl
  have hg_ge_bn : ∀ r : Fin (K + 1), b ≤ g r := fun r ↦ by
    by_cases hr0 : r.val = 0
    · dsimp only [g]; simpa [hr0] using hbn
    · by_cases hrK : r.val = K
      · dsimp only [g]; simp [hrK, hK_pos.ne']
      · have hr_lt : r.val < K := lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) hrK
        have hlev := hg_level r.val (Nat.pos_of_ne_zero hr0) hr_lt
        have hlt_Gb := not_le.mp (Nat.find_min hex (hg_lt_R r.val (Nat.pos_of_ne_zero hr0) hr_lt))
        dsimp only [g]; simp only [hr0, ↓reduceIte, hrK]
        exact hQ_gt _ hlev.1 hlev.2 b (by linarith)
  let q : ℝ := (1 + ε)⁻¹
  have hgeom : ∑ m ∈ Finset.range K, q ^ m ≤ (1 + ε) / ε := by
    have h1q : 1 - q = ε / (1 + ε) := by
      dsimp only [q]; field_simp [(by linarith : (1 : ℝ) + ε ≠ 0)]; ring
    rw [geom_sum_eq (inv_lt_one_of_one_lt₀ (by linarith)).ne, ← neg_div_neg_eq, neg_sub,
      neg_sub, h1q]
    exact (div_le_div_of_nonneg_right
      (by linarith [pow_nonneg (inv_nonneg.mpr (by linarith) : 0 ≤ q) K])
      (by positivity)).trans_eq (one_div_div _ _)
  have hcast : ∑ r : Fin K, (Gbar (g r.castSucc))⁻¹ = a⁻¹ * ∑ m ∈ Finset.range K, q ^ m := by
    rw [Finset.sum_congr rfl (fun r _ ↦ by
        rw [show r.castSucc = ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ from rfl,
          hg_eval r.val r.isLt, mul_inv, ← inv_pow]),
      ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hlast : (Gbar (g (Fin.last K)))⁻¹ ≤ a⁻¹ * ∑ m ∈ Finset.range K, q ^ m := by
    have hKm1 : K - 1 < K := Nat.sub_lt hK_pos zero_lt_one
    have hK_eq : g (Fin.last K) = b := by dsimp only [g]; simp [Fin.val_last, hK_pos.ne']
    have hK_le := inv_anti₀ (hGbar_pos _)
      (hGbar_anti (hK_eq.le.trans (hg_ge_bn ⟨K - 1, Nat.lt_succ_of_lt hKm1⟩)))
    rw [hg_eval (K - 1) hKm1, mul_inv, ← inv_pow] at hK_le
    exact hK_le.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun m _ ↦
      pow_nonneg (inv_nonneg.mpr (by linarith)) m) (Finset.mem_range.mpr hKm1))
      (inv_pos.mpr ha_pos).le)
  refine ⟨K, g, hK_pos, by dsimp only [g]; simp, by dsimp only [g]; simp [hK_pos.ne'],
    hg_ge_bn, hg_step, ?_⟩
  rw [Fin.sum_univ_castSucc, hcast]
  change a⁻¹ * ∑ m ∈ Finset.range K, q ^ m + (Gbar (g (Fin.last K)))⁻¹ ≤ 2 * a⁻¹ * ((1 + ε) / ε)
  linarith [mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 2 * a⁻¹)]

/-- Uniform convergence in probability of $C_n(z) / C(z) \to 1$ on $[b_n, \mathbb{U}_F(n/\delta)]$
for any deterministic sequence $b_n \to \infty$ with $b_n \le \mathbb{U}_F(n/\delta)$. -/
theorem tendsto_prob_exists_mem_Icc_abs_empiricalRiskSet_div_sub_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {X Y : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {δ : ℝ} (hδ : 0 < δ) {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop)
    (hb_le : ∀ᶠ n in atTop, b n ≤ tailQuantile (observedXLaw μX μY) ((n : ℝ) / δ))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∃ z ∈ Icc (b n)
          (tailQuantile (observedXLaw μX μY) ((n : ℝ) / δ)),
        η ≤ |empiricalRiskSet X Y n z ω /
          riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z - 1|})
      atTop (𝓝 0) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let _ : IsProbabilityMeasure (observedXLaw μX μY) := isProbabilityMeasure_observedXLaw hp
  let _ : IsProbabilityMeasure (observedYLaw μX μY) := isProbabilityMeasure_observedYLaw hp
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  let _ : NullSingletonClass (observedYLaw μX μY) := nullSingletonClass_observedYLaw
  let Fbar := observedXSurvival μX μY; let Gbar := observedYSurvival μX μY
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  let M : ℕ → ℝ := fun n ↦ tailQuantile (observedXLaw μX μY) ((n : ℝ) / δ)
  have hGbar_anti : Antitone Gbar := fun x y hxy ↦ by
    dsimp only [Gbar]; rw [← survivalFun_observedYLaw_eq hp x, ← survivalFun_observedYLaw_eq hp y,
      survivalFun_apply, survivalFun_apply]; exact sub_le_sub_left (monotone_cdf _ hxy) 1
  have hGbar_pos : ∀ z, 0 < Gbar z := observedYSurvival_pos_of_rv hrvY
  have hGbar_le1 : ∀ z, Gbar z ≤ 1 := fun z ↦ by
    dsimp only [Gbar]; rw [← survivalFun_observedYLaw_eq hp z, survivalFun_apply]
    linarith [cdf_nonneg (observedYLaw μX μY) z]
  have hFbar_nn : ∀ z, 0 ≤ Fbar z := fun z ↦ by
    dsimp only [Fbar]; rw [← survivalFun_observedXLaw_eq hp z, survivalFun_apply]
    linarith [cdf_le_one (observedXLaw μX μY) z]
  have hC_eq : ∀ z, C z = Gbar z - Fbar z := fun z ↦ by
    dsimp only [C, Fbar, Gbar]; rw [riskSetProb_apply]
    linarith [observedXCdf_add_observedXSurvival hX0 hp z,
      observedYCdf_add_observedYSurvival hY0 hp z]
  let ε : ℝ := min (1 / 4) (η / 28)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη (by norm_num))
  have hF_ratio : Tendsto (fun z : ℝ ↦ Fbar z / Gbar z) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_riskSetProb_div_observedYSurvival hX0 hY0 hrvY)
    rw [sub_self] at h1
    exact h1.congr fun z ↦ by
      change 1 - C z / Gbar z = Fbar z / Gbar z
      rw [hC_eq z]; field_simp [(hGbar_pos z).ne']; ring
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp (hF_ratio.eventually (Iio_mem_nhds hε_pos))
  have hFbar_le : ∀ z ≥ Z₀, Fbar z ≤ ε * Gbar z := fun z hz ↦
    (div_le_iff₀ (hGbar_pos z)).mp (hZ₀ z hz).le
  have hC_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * Gbar (M n)) atTop atTop := by
    have h_comp := ((tendsto_rpow_mul_riskSetProb_tailQuantile hX0 hY0 hγ₁ hγ₂ hrvX hrvY
      zero_lt_one le_rfl).comp
      (Tendsto.atTop_div_const hδ tendsto_natCast_atTop_atTop)).const_mul_atTop hδ
    refine tendsto_atTop_mono' atTop (eventually_gt_atTop 0 |>.mono fun n _ ↦ ?_) h_comp
    dsimp only [Function.comp_apply, M]; rw [div_one, Real.rpow_one]
    have hC_le_G : C (M n) ≤ Gbar (M n) := by rw [hC_eq]; linarith [hFbar_nn (M n)]
    rw [show δ * ((n : ℝ) / δ * C (M n)) = (n : ℝ) * C (M n) by field_simp [hδ.ne']]
    exact mul_le_mul_of_nonneg_left hC_le_G (Nat.cast_nonneg n)
  have hbd_zero : Tendsto (fun n : ℕ ↦ (4 * (1 + ε) / ε ^ 3) * ((n : ℝ) * Gbar (M n))⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hC_top).const_mul (4 * (1 + ε) / ε ^ 3)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbd_zero
  filter_upwards [eventually_gt_atTop 0, hb_le, hb_top.eventually_ge_atTop Z₀]
    with n hn hbn hZ0_le
  let Gn : ℝ → Ω → ℝ := fun z ω ↦
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if z ≤ Y i ω then (1 : ℝ) else 0
  let Fn' : ℝ → Ω → ℝ := fun z ω ↦
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if z < X i ω then (1 : ℝ) else 0
  have hGn_anti : ∀ ω, Antitone (fun z ↦ Gn z ω) := fun ω z₁ z₂ hz ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
      split_ifs with h2 h1 h1 <;> first | exact le_rfl | exact absurd (hz.trans h2) h1 | norm_num)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hFn'_anti : ∀ ω, Antitone (fun z ↦ Fn' z ω) := fun ω z₁ z₂ hz ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
      split_ifs with h2 h1 h1 <;>
        first | exact le_rfl | exact absurd (hz.trans_lt h2) h1 | norm_num)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hFn'_nn : ∀ z ω, 0 ≤ Fn' z ω := fun z ω ↦ mul_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have hQ_eval : ∀ p, 0 < p → p < 1 → Gbar ((observedYLaw μX μY).quantile p) = 1 - p :=
    fun p h0 h1 ↦ by
      dsimp only [Gbar]; rw [← survivalFun_observedYLaw_eq hp, survivalFun_apply,
        Measure.cdf_quantile_of_noAtoms (observedYLaw μX μY) h0 h1]
  have hQ_gt : ∀ p, 0 < p → p < 1 → ∀ y, 1 - p < Gbar y → y ≤ (observedYLaw μX μY).quantile p :=
    fun p h0 h1 y hy ↦ by
      dsimp only [Gbar] at hy; rw [← survivalFun_observedYLaw_eq hp, survivalFun_apply] at hy
      exact ((Measure.lt_quantile_iff (observedYLaw μX μY) h0 h1).mpr (by linarith)).le
  obtain ⟨K, g, hK_pos, hg_0, hg_K, hg_ge_bn, hg_step, hinv_sum⟩ :=
    exists_geom_antitone_grid Gbar (observedYLaw μX μY).quantile hGbar_anti hGbar_pos hGbar_le1
      hQ_eval hQ_gt hbn hε_pos
  let Bad : Set Ω := {ω | ¬ ∀ i < n, X i ω ≤ Y i ω} ∪
    ⋃ r : Fin (K + 1), ({ω | ε * Gbar (g r) ≤ |Gn (g r) ω - Gbar (g r)|} ∪
      {ω | ε * Gbar (g r) ≤ |Fn' (g r) ω - Fbar (g r)|})
  have hsub : {ω | ∃ z ∈ Icc (b n) (M n), η ≤ |empiricalRiskSet X Y n z ω / C z - 1|} ⊆ Bad := by
    intro ω ⟨z, hz, hη_le⟩; by_contra hnot
    simp only [Bad, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hnot
    obtain ⟨hXY_not, hgrid⟩ := hnot; push Not at hXY_not
    change z ∈ Icc (b n) (tailQuantile (observedXLaw μX μY) ((n : ℝ) / δ)) at hz
    rw [← hg_K, ← hg_0] at hz
    obtain ⟨r, hz_cell⟩ := exists_mem_Icc_antitone_grid hK_pos g hz.1 hz.2
    have hGn_hi := abs_lt.mp (not_le.mp (hgrid r.succ).1)
    have hGn_lo := abs_lt.mp (not_le.mp (hgrid r.castSucc).1)
    have hFn_hi := abs_lt.mp (not_le.mp (hgrid r.succ).2)
    have hG_cell : Gbar (g r.castSucc) ≤ Gbar z ∧ Gbar z ≤ Gbar (g r.succ) :=
      ⟨hGbar_anti hz_cell.2, hGbar_anti hz_cell.1⟩
    have hGs_le_z : Gbar (g r.succ) ≤ (1 + ε) * Gbar z :=
      (hg_step r).trans (mul_le_mul_of_nonneg_left hG_cell.1 (by linarith))
    have hGs_eps : ε * Gbar (g r.succ) ≤ 2 * ε * Gbar z := by
      nlinarith [hGs_le_z, hε_pos, min_le_left (1 / 4 : ℝ) (η / 28), hGbar_pos z]
    have hGn_sub : |Gn z ω - Gbar z| ≤ 3 * ε * Gbar z := abs_le.mpr
      ⟨by linarith [hGn_anti ω hz_cell.2, hGn_lo.1, hG_cell.2, hg_step r,
          mul_le_mul_of_nonneg_left hG_cell.1 hε_pos.le],
       by linarith [hGn_anti ω hz_cell.1, hGn_hi.2, hGs_le_z, hGs_eps]⟩
    have hFz_le : Fbar z ≤ ε * Gbar z := hFbar_le z (hZ0_le.trans (hg_K ▸ hz.1))
    have hFn_sub : |Fn' z ω - Fbar z| ≤ 4 * ε * Gbar z := abs_le.mpr
      ⟨by linarith [hFn'_nn z ω, hFz_le, mul_nonneg hε_pos.le (hGbar_pos z).le],
       by linarith [hFn'_anti ω hz_cell.1, hFn_hi.2,
         hFbar_le (g r.succ) (hZ0_le.trans (hg_ge_bn r.succ)), hFbar_nn z, hGs_eps]⟩
    have hC_sub : |empiricalRiskSet X Y n z ω - C z| ≤ 7 * ε * Gbar z := by
      rw [empiricalRiskSet_eq_sub_of_le X Y hXY_not z, hC_eq z,
        show (Gn z ω - Fn' z ω) - (Gbar z - Fbar z) = (Gn z ω - Gbar z) - (Fn' z ω - Fbar z) by
          ring]
      exact (abs_sub _ _).trans (by linarith)
    have hCz_lo : (3 / 4 : ℝ) * Gbar z ≤ C z := by
      rw [hC_eq z]; nlinarith [hFz_le, min_le_left (1 / 4 : ℝ) (η / 28), hGbar_pos z]
    have hCz_pos : 0 < C z := lt_of_lt_of_le (mul_pos (by norm_num) (hGbar_pos z)) hCz_lo
    have hdiv_lt : |empiricalRiskSet X Y n z ω / C z - 1| < η := by
      rw [show empiricalRiskSet X Y n z ω / C z - 1 =
          (empiricalRiskSet X Y n z ω - C z) / C z by field_simp [hCz_pos.ne'],
        abs_div, abs_of_pos hCz_pos, div_lt_iff₀ hCz_pos]
      nlinarith [hC_sub, min_le_right (1 / 4 : ℝ) (η / 28), hCz_lo, hGbar_pos z, hη]
    exact not_le_of_gt hdiv_lt hη_le
  have hnull : P.real {ω | ¬ ∀ i < n, X i ω ≤ Y i ω} = 0 := by
    rw [measureReal_eq_zero_iff, ← compl_compl {ω | ¬ ∀ i < n, X i ω ≤ Y i ω}]
    refine ae_iff.mp ((ae_pos_and_le_sample hmeas hlaw hX0).mono fun ω hω ↦ ?_)
    simpa only [mem_compl_iff, mem_ofPred_eq, not_not] using fun i _ ↦ (hω i).2
  have hbad_le : P.real Bad ≤ (2 / ((n : ℝ) * ε ^ 2)) * ∑ r : Fin (K + 1), (Gbar (g r))⁻¹ := by
    refine (measureReal_union_le _ _).trans ((add_le_add (le_of_eq hnull)
      (measureReal_iUnion_fintype_le _)).trans ?_)
    rw [zero_add, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
    have hGr_pos := hGbar_pos (g r)
    have h1 := measureReal_empSurv_ge_le hp hmeas hindep hlaw hn (g r) (mul_pos hε_pos hGr_pos)
    have h2 := measureReal_empTail_gt_le hp hmeas hindep hlaw hn (g r) (mul_pos hε_pos hGr_pos)
    change P.real {ω | ε * Gbar (g r) ≤ |Gn (g r) ω - Gbar (g r)|} ≤
      Gbar (g r) / ((n : ℝ) * (ε * Gbar (g r)) ^ 2) at h1
    change P.real {ω | ε * Gbar (g r) ≤ |Fn' (g r) ω - Fbar (g r)|} ≤
      Fbar (g r) / ((n : ℝ) * (ε * Gbar (g r)) ^ 2) at h2
    have h2' := div_le_div_of_nonneg_right
      ((hFbar_le (g r) (hZ0_le.trans (hg_ge_bn r))).trans (mul_le_of_le_one_left hGr_pos.le
        ((min_le_left (1 / 4 : ℝ) (η / 28)).trans (by norm_num) : ε ≤ 1)))
      (by positivity : 0 ≤ (n : ℝ) * (ε * Gbar (g r)) ^ 2)
    have h_two : 2 * (Gbar (g r) / ((n : ℝ) * (ε * Gbar (g r)) ^ 2)) =
        (2 / ((n : ℝ) * ε ^ 2)) * (Gbar (g r))⁻¹ := by
      field_simp [hGr_pos.ne', hε_pos.ne', (Nat.cast_pos.mpr hn).ne']
    exact (measureReal_union_le _ _).trans (by linarith [h1, h2, h2', h_two])
  refine (measureReal_mono hsub (measure_ne_top P _)).trans (hbad_le.trans ?_)
  exact (mul_le_mul_of_nonneg_left hinv_sum (by positivity)).trans_eq (by rw [mul_inv]; ring)

/-- Uniform convergence in probability of $C_n(X_j) / C(X_j) \to 1$ over all observations
$X_j > X_{n-k:n}$, given a lower tail quantile bracket $b_n$. -/
theorem tendsto_prob_exists_gt_thresh_abs_empiricalRiskSet_div_sub_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {X Y : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {k : ℕ → ℕ} {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop)
    (hb_le : ∀ δ > 0, ∀ᶠ n in atTop, b n ≤ tailQuantile (observedXLaw μX μY) ((n : ℝ) / δ))
    (hb_thresh : Tendsto (fun n : ℕ ↦ P.real {ω | thresholdOrderStat X n (k n) ω < b n})
      atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∃ j ∈ Finset.range n,
        thresholdOrderStat X n (k n) ω < X j ω ∧
        η ≤ |empiricalRiskSet X Y n (X j ω) ω /
          riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) (X j ω) - 1|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (ε / 3) (1 / 2)
  have hδ : 0 < δ := lt_min (div_pos hε (by norm_num)) (by norm_num)
  have hδ_le : δ ≤ ε / 3 := min_le_left _ _
  have h1 := hb_thresh.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))
  have h2 := tendsto_prob_exists_gt_tailQuantile_le hmeas hlaw hδ
  have h3 := (tendsto_prob_exists_mem_Icc_abs_empiricalRiskSet_div_sub_ge hX0 hY0 hγ₁ hγ₂ hrvX
    hrvY hmeas hindep hlaw hδ hb_top (hb_le δ hδ) hη).eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hN1, hN2, hN3⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let M := tailQuantile (observedXLaw μX μY) ((n : ℝ) / δ)
  have hsub : {ω | ∃ j ∈ Finset.range n, thresholdOrderStat X n (k n) ω < X j ω ∧
        η ≤ |empiricalRiskSet X Y n (X j ω) ω /
          riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) (X j ω) - 1|} ⊆
      ({ω | thresholdOrderStat X n (k n) ω < b n} ∪ {ω | ∃ j ∈ Finset.range n, M < X j ω}) ∪
      {ω | ∃ z ∈ Icc (b n) M, η ≤ |empiricalRiskSet X Y n z ω /
        riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z - 1|} := by
    intro ω ⟨j, hj, hj_gt, hη_le⟩
    by_cases hT : thresholdOrderStat X n (k n) ω < b n
    · exact Or.inl (Or.inl hT)
    · by_cases hM : M < X j ω
      · exact Or.inl (Or.inr ⟨j, hj, hM⟩)
      · exact Or.inr ⟨X j ω, ⟨(not_lt.mp hT).trans hj_gt.le, not_lt.mp hM⟩, hη_le⟩
  have hle := (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  linarith

private lemma observedXSurvival_pos_of_rv {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) (x : ℝ) :
    0 < observedXSurvival μX μY x := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  obtain ⟨z₀, hz₀⟩ :=
    eventually_atTop.mp (isRegularlyVarying_observedXSurvival hγ₁ hγ₂ hrvX hrvY).eventually_pos
  have hz := hz₀ (max x z₀) (le_max_right x z₀)
  rw [← survivalFun_observedXLaw_eq hp, survivalFun_apply] at hz ⊢
  have := isProbabilityMeasure_observedXLaw hp
  linarith [monotone_cdf (observedXLaw μX μY) (le_max_left x z₀)]

private lemma sample_X_reg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μX μY : Measure ℝ} [IsProbabilityMeasure μY]
    [NullSingletonClass μX] {X Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) :
    iIndepFun X P ∧ (∀ j, IdentDistrib (X j) (X 0) P P) ∧ Continuous (cdf (P.map (X 0))) := by
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  let _ : IsProbabilityMeasure (observedXLaw μX μY) :=
    isProbabilityMeasure_observedXLaw_of_hasLaw hmeas hlaw
  refine ⟨hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst), fun j ↦
    ⟨(hmeas j).1.aemeasurable, (hmeas 0).1.aemeasurable, by
      rw [(hasLaw_X_of_hasLaw hmeas hlaw j).map_eq, (hasLaw_X_of_hasLaw hmeas hlaw 0).map_eq]⟩,
    by rw [(hasLaw_X_of_hasLaw hmeas hlaw 0).map_eq]; exact Measure.continuous_cdf_of_noAtoms _⟩

private lemma tendsto_prob_thresh_lt_quant_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μX]
    {γ₂ : ℝ} (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {X Y : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {k : ℕ → ℕ} (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | thresholdOrderStat X n (k n) ω <
        tailQuantile (observedXLaw μX μY) ((n : ℝ) / (2 * (k n : ℝ)))}) atTop (𝓝 0) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let _ : IsProbabilityMeasure (observedXLaw μX μY) := isProbabilityMeasure_observedXLaw hp
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  obtain ⟨hindX, hident, hcont⟩ := sample_X_reg hmeas hindep hlaw
  have hbeta := tendsto_prob_two_mul_ratio_lt_survival_thresholdOrderStat hindX hident
    (fun j ↦ (hmeas j).1) hcont (hkn.mono fun _ h ↦ ⟨lt_trans Nat.zero_lt_one h.1, h.2⟩) hk_top
  rw [(hasLaw_X_of_hasLaw hmeas hlaw 0).map_eq] at hbeta
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbeta
  filter_upwards [hkn, hkn_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with n hn hratio
  have hk_pos : (0 : ℝ) < k n := by exact_mod_cast lt_trans Nat.zero_lt_one hn.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_trans Nat.zero_lt_one (hn.1.trans hn.2)
  have hp_eq : 1 - 1 / ((n : ℝ) / (2 * (k n : ℝ))) = 1 - 2 * ((k n : ℝ) / (n : ℝ)) := by
    field_simp [hk_pos.ne', hn_pos.ne']
  have h0 : 0 < 1 - 1 / ((n : ℝ) / (2 * (k n : ℝ))) := by rw [hp_eq]; linarith
  have h1 : 1 - 1 / ((n : ℝ) / (2 * (k n : ℝ))) < 1 := by
    rw [hp_eq]; linarith [div_pos hk_pos hn_pos]
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  rw [mem_ofPred_eq, tailQuantile_apply,
    Measure.lt_quantile_iff (observedXLaw μX μY) h0 h1, hp_eq] at hω
  rw [mem_ofPred_eq]; linarith

/-- Convergence in probability of $\mathbf{F}_n(X_{n-k:n}) \to 1$. -/
theorem tendsto_prob_productLimitEst_thresholdOrderStat_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {X Y : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {k : ℕ → ℕ} (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
        P.real {ω | η ≤ |productLimitEst X Y n (thresholdOrderStat X n (k n) ω) ω - 1|})
      atTop (𝓝 0) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let _ : IsProbabilityMeasure (observedXLaw μX μY) := isProbabilityMeasure_observedXLaw hp
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  let C : ℝ → ℝ := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  let b : ℕ → ℝ := fun n ↦ tailQuantile (observedXLaw μX μY) ((n : ℝ) / (2 * (k n : ℝ)))
  have hC_meas : Measurable C := measurable_riskSetProb_er μX μY hX0 hY0
  have hb_top : Tendsto b atTop atTop := by
    have hr_zero : Tendsto (fun n : ℕ ↦ 2 * ((k n : ℝ) / (n : ℝ))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [mul_zero] using hkn_zero.const_mul 2)
        (hkn.mono fun n hn ↦ mul_pos zero_lt_two (div_pos
          (by exact_mod_cast lt_trans zero_lt_one hn.1)
          (by exact_mod_cast (lt_trans zero_lt_one hn.1).trans hn.2)))
    refine (tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY).comp
      ((tendsto_inv_nhdsGT_zero.comp hr_zero).congr' (hkn.mono fun n hn ↦ ?_))
    dsimp only [Function.comp_apply]; field_simp [Nat.cast_ne_zero.mpr (by omega : k n ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  have hb_le : ∀ δ > 0, ∀ᶠ n in atTop, b n ≤ tailQuantile (observedXLaw μX μY) ((n : ℝ) / δ) := by
    intro δ hδ
    filter_upwards [hkn, (tendsto_natCast_atTop_atTop.comp hk_top).eventually_ge_atTop (δ / 2),
      tendsto_natCast_atTop_atTop.eventually_gt_atTop δ,
      hkn_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hkd hnd hrat
    have hk_pos : (0 : ℝ) < k n := by exact_mod_cast lt_trans Nat.zero_lt_one hn.1
    have hn_pos : (0 : ℝ) < n := hδ.trans hnd
    have h2k : δ ≤ 2 * (k n : ℝ) := by dsimp only [Function.comp_apply] at hkd; linarith
    have h1 : 1 < (n : ℝ) / (2 * (k n : ℝ)) := by
      rw [one_lt_div (by positivity)]; linarith [(div_lt_iff₀ hn_pos).mp hrat]
    have h2 : 1 < (n : ℝ) / δ := (one_lt_div hδ).mpr hnd
    dsimp only [b]; rw [tailQuantile_apply, tailQuantile_apply]
    exact Measure.monotoneOn_quantile (observedXLaw μX μY)
      ⟨sub_pos.mpr ((div_lt_one (zero_lt_one.trans h1)).mpr h1),
        sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans h1))⟩
      ⟨sub_pos.mpr ((div_lt_one (zero_lt_one.trans h2)).mpr h2),
        sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans h2))⟩
      (sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans h1)
        (div_le_div_of_nonneg_left hn_pos.le hδ h2k)) 1)
  let S : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (Ioi (b n)).indicator (fun z ↦ (C z)⁻¹) (X j ω)
  have hc_ev : ∀ᶠ n in atTop, (1 / 2 : ℝ) < cdf μX (b n) :=
    ((tendsto_cdf_atTop μX).comp hb_top).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hS_lim : Tendsto (fun n : ℕ ↦ P.real {ω | η / 2 ≤ S n ω}) atTop (𝓝 0) := by
    have hu_lim : Tendsto (fun n : ℕ ↦
        (η / 2)⁻¹ * ((cdf μX (b n))⁻¹ * survivalFun (cdf μX) (b n))) atTop (𝓝 0) := by
      have hc1 : Tendsto (fun n ↦ cdf μX (b n)) atTop (𝓝 1) := (tendsto_cdf_atTop μX).comp hb_top
      have hsf : Tendsto (fun n ↦ survivalFun (cdf μX) (b n)) atTop (𝓝 0) := by
        simpa only [survivalFun_apply, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hc1
      simpa only [inv_one, mul_zero] using ((hc1.inv₀ one_ne_zero).mul hsf).const_mul (η / 2)⁻¹
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hu_lim
    filter_upwards [hkn, hc_ev] with n hn hc_half
    have hc_pos : 0 < cdf μX (b n) := by linarith
    have hsurvY : ∀ z ≥ b n, 0 < survivalFun (cdf μY) z := fun z _ ↦
      survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY z
    let g : ℝ → ℝ := (Ioi (b n)).indicator (fun z ↦ (C z)⁻¹)
    have hg_meas : Measurable g := hC_meas.inv.indicator measurableSet_Ioi
    have hratio_int : IntegrableOn (fun z ↦ cdf μX z / C z) (Ioi (b n)) (observedXLaw μX μY) := by
      simpa only [mul_one] using
        (integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff hX0 hY0 hp hc_pos hsurvY
          (φ := fun _ ↦ (1 : ℝ)) measurable_const).mpr (integrable_const (1 : ℝ)).integrableOn
    have hCinv_le : ∀ z ∈ Ioi (b n),
        (C z)⁻¹ ≤ (cdf μX (b n))⁻¹ * (cdf μX z / C z) := fun z hz ↦ by
      have hCz := riskSetProb_pos_of_mem_Ioi hX0 hY0 hp hc_pos hsurvY hz
      have hcz_pos := hc_pos.trans_le (monotone_cdf μX hz.le)
      rw [show (C z)⁻¹ = (cdf μX z)⁻¹ * (cdf μX z / C z) by field_simp [hcz_pos.ne', hCz.ne']]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hcz_pos hc_pos).mpr (monotone_cdf μX hz.le))
        (div_nonneg (cdf_nonneg μX z) hCz.le)
    have hCinv_int : IntegrableOn (fun z ↦ (C z)⁻¹) (Ioi (b n)) (observedXLaw μX μY) :=
      (hratio_int.const_mul (cdf μX (b n))⁻¹).mono' hC_meas.inv.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (inv_nonneg.mpr (riskSetProb_pos_of_mem_Ioi hX0 hY0 hp hc_pos hsurvY hz).le)]
          exact hCinv_le z hz)
    have hg_le : ∫ z, g z ∂(observedXLaw μX μY) ≤
        (cdf μX (b n))⁻¹ * survivalFun (cdf μX) (b n) := by
      rw [integral_indicator measurableSet_Ioi]
      refine (setIntegral_mono_on hCinv_int (hratio_int.const_mul _) measurableSet_Ioi
        hCinv_le).trans_eq ?_
      rw [integral_const_mul,
        setIntegral_Ioi_cdf_div_riskSetProb_eq_survivalFun hX0 hY0 hp hc_pos hsurvY]
    have hj_int : ∀ j, Integrable (fun ω ↦ g (X j ω)) P := fun j ↦
      (integrable_map_measure hg_meas.aestronglyMeasurable (hmeas j).1.aemeasurable).mp
        (by rw [(hasLaw_X_of_hasLaw hmeas hlaw j).map_eq]
            exact (integrable_indicator_iff measurableSet_Ioi).mpr hCinv_int)
    have hS_int : Integrable (S n) P :=
      (integrable_finsetSum (Finset.range n) fun j _ ↦ hj_int j).const_mul (n : ℝ)⁻¹
    have hS_nn : ∀ ω, 0 ≤ S n ω := fun ω ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun z hz ↦
        inv_nonneg.mpr (riskSetProb_pos_of_mem_Ioi hX0 hY0 hp hc_pos hsurvY hz).le) (X j ω))
    have hS_mean : ∫ ω, S n ω ∂P = ∫ z, g z ∂(observedXLaw μX μY) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hj_mean : ∀ j, ∫ ω, g (X j ω) ∂P = ∫ z, g z ∂(observedXLaw μX μY) := fun j ↦
        (hasLaw_X_of_hasLaw hmeas hlaw j).integral_comp hg_meas.aestronglyMeasurable
      dsimp only [S]
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hj_int j,
        Finset.sum_congr rfl fun j _ ↦ hj_mean j, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
    have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hS_nn) hS_int (η / 2)
    rw [hS_mean] at hmark; exact (le_inv_mul_iff₀ (half_pos hη)).mpr (hmark.trans hg_le)
  have h1 := tendsto_prob_thresh_lt_quant_zero hrvY hmeas hindep hlaw hkn hk_top hkn_zero
  have h2 := tendsto_prob_exists_gt_thresh_abs_empiricalRiskSet_div_sub_ge hX0 hY0 hγ₁ hγ₂ hrvX
    hrvY hmeas hindep hlaw hb_top hb_le h1 (by norm_num : (0 : ℝ) < 1 / 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (h1.add h2).add hS_lim)
  filter_upwards [hc_ev] with n hc_half
  have hc_pos : 0 < cdf μX (b n) := by linarith
  have hsurvY : ∀ z ≥ b n, 0 < survivalFun (cdf μY) z := fun z _ ↦
    survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY z
  have hsub : {ω | η ≤ |productLimitEst X Y n (thresholdOrderStat X n (k n) ω) ω - 1|} ⊆
      ({ω | thresholdOrderStat X n (k n) ω < b n} ∪
        {ω | ∃ j ∈ Finset.range n, thresholdOrderStat X n (k n) ω < X j ω ∧
          (1 / 2 : ℝ) ≤
            |empiricalRiskSet X Y n (X j ω) ω / C (X j ω) - 1|}) ∪ {ω | η / 2 ≤ S n ω} := by
    intro ω hω; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists] at hnot
    obtain ⟨⟨hT, hC_good⟩, hS_lt⟩ := hnot; push Not at hT hS_lt
    have hle1 := productLimitEst_le_one X Y n (thresholdOrderStat X n (k n) ω) ω
    rw [mem_ofPred_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub] at hω
    let sum_n : ℝ := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      if thresholdOrderStat X n (k n) ω < X j ω then (empiricalRiskSet X Y n (X j ω) ω)⁻¹ else 0
    have hsum_le : 1 - productLimitEst X Y n (thresholdOrderStat X n (k n) ω) ω ≤ sum_n := by
      rw [productLimitEst_eq_exp_neg]; linarith [Real.add_one_le_exp (-sum_n)]
    have hterm : ∀ j ∈ Finset.range n,
        (if thresholdOrderStat X n (k n) ω < X j ω then (empiricalRiskSet X Y n (X j ω) ω)⁻¹
          else 0) ≤ 2 * (Ioi (b n)).indicator (fun z ↦ (C z)⁻¹) (X j ω) := fun j hj ↦ by
      by_cases hXj : thresholdOrderStat X n (k n) ω < X j ω
      · have hbn_X : b n < X j ω := hT.trans_lt hXj
        have hCX_pos : 0 < C (X j ω) :=
          riskSetProb_pos_of_mem_Ioi hX0 hY0 hp hc_pos hsurvY hbn_X
        have hgood := abs_lt.mp (not_le.mp (fun h ↦ hC_good j ⟨hj, hXj, h⟩))
        have h12 : (1 / 2 : ℝ) < empiricalRiskSet X Y n (X j ω) ω / C (X j ω) := by
          linarith [hgood.1]
        have hCn_gt : C (X j ω) / 2 < empiricalRiskSet X Y n (X j ω) ω := by
          linarith [(lt_div_iff₀ hCX_pos).mp h12]
        have hinv : (empiricalRiskSet X Y n (X j ω) ω)⁻¹ ≤ 2 * (C (X j ω))⁻¹ :=
          (inv_anti₀ (half_pos hCX_pos) hCn_gt.le).trans_eq (by rw [inv_div]; ring)
        simpa only [hXj, ↓reduceIte, Set.indicator_of_mem (mem_Ioi.mpr hbn_X)] using hinv
      · simp only [hXj, ↓reduceIte]
        exact mul_nonneg zero_le_two (Set.indicator_nonneg (fun z hz ↦
          inv_nonneg.mpr (riskSetProb_pos_of_mem_Ioi hX0 hY0 hp hc_pos hsurvY hz).le) (X j ω))
    have hle_2S : sum_n ≤ 2 * S n ω :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
        (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
        (by dsimp only [S]; rw [← Finset.mul_sum]; ring)
    linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

/-- Uniform convergence in probability of $\sup_{z \ge X_{n-k:n}} |\mathbf{F}_n(z) - 1| \to 0$. -/
theorem tendsto_prob_exists_ge_thresh_abs_productLimitEst_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {X Y : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {k : ℕ → ℕ} (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∃ z : ℝ, thresholdOrderStat X n (k n) ω ≤ z ∧
        η ≤ |productLimitEst X Y n z ω - 1|}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono (fun ω ⟨z, htz, hη_le⟩ ↦ ?_)
      (measure_ne_top P _))
    (tendsto_prob_productLimitEst_thresholdOrderStat_sub_one hX0 hY0 hγ₁ hγ₂ hrvX hrvY
      hmeas hindep hlaw hkn hk_top hkn_zero hη)
  have h1 := monotone_productLimitEst X Y n ω htz
  have h2 := productLimitEst_le_one X Y n z ω
  rw [abs_of_nonpos (sub_nonpos.mpr h2), neg_sub] at hη_le
  rw [mem_ofPred_eq, abs_of_nonpos (sub_nonpos.mpr (h1.trans h2)), neg_sub]; linarith

/-- Uniform convergence in probability of
$\sup_{z \ge X_{n-k:n}} |\mathbf{F}_n(z) - \mathbf{F}(z)| \to 0$. -/
theorem tendsto_prob_exists_ge_thresh_abs_productLimitEst_sub_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {X Y : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {k : ℕ → ℕ} (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∃ z : ℝ, thresholdOrderStat X n (k n) ω ≤ z ∧
        η ≤ |productLimitEst X Y n z ω - cdf μX z|}) atTop (𝓝 0) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let _ : IsProbabilityMeasure (observedXLaw μX μY) := isProbabilityMeasure_observedXLaw hp
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop μX).eventually (Ioi_mem_nhds (by linarith : 1 - η / 2 < 1)))
  have hx₀_lt1 : cdf (P.map (X 0)) x₀ < 1 := by
    rw [(hasLaw_X_of_hasLaw hmeas hlaw 0).map_eq, ← sub_pos, ← survivalFun_apply,
      survivalFun_observedXLaw_eq hp x₀]
    exact observedXSurvival_pos_of_rv hγ₁ hγ₂ hrvX hrvY x₀
  obtain ⟨hindX, hident, hcont⟩ := sample_X_reg hmeas hindep hlaw
  have h_le : Tendsto (fun n ↦ P.real {ω | thresholdOrderStat X n (k n) ω ≤ x₀}) atTop (𝓝 0) :=
    tendsto_prob_thresholdOrderStat_le_zero hindX hident (fun j ↦ (hmeas j).1) hcont
      (hkn.mono fun _ h ↦ ⟨lt_trans Nat.zero_lt_one h.1, h.2⟩) hkn_zero hx₀_lt1
  have h_one := tendsto_prob_productLimitEst_thresholdOrderStat_sub_one hX0 hY0 hγ₁ hγ₂
    hrvX hrvY hmeas hindep hlaw hkn hk_top hkn_zero (half_pos hη)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using h_le.add h_one)
  filter_upwards with n
  have hsub : {ω | ∃ z : ℝ, thresholdOrderStat X n (k n) ω ≤ z ∧
        η ≤ |productLimitEst X Y n z ω - cdf μX z|} ⊆
      {ω | thresholdOrderStat X n (k n) ω ≤ x₀} ∪
      {ω | η / 2 ≤ |productLimitEst X Y n (thresholdOrderStat X n (k n) ω) ω - 1|} := by
    intro ω ⟨z, htz, hη_le⟩; by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨hx0_lt, hFn_lt⟩ := hnot
    have hF1 := monotone_productLimitEst X Y n ω htz
    have hF2 := productLimitEst_le_one X Y n z ω
    have h1 : |productLimitEst X Y n z ω - 1| < η / 2 := by
      have hFn_lt' : |productLimitEst X Y n (thresholdOrderStat X n (k n) ω) ω - 1| < η / 2 :=
        lt_of_not_ge hFn_lt
      rw [abs_of_nonpos (sub_nonpos.mpr hF2), neg_sub]
      rw [abs_of_nonpos (sub_nonpos.mpr (hF1.trans hF2)), neg_sub] at hFn_lt'; linarith
    have h2 : |1 - cdf μX z| < η / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (cdf_le_one μX z))]
      linarith [hx₀ x₀ le_rfl, monotone_cdf μX ((lt_of_not_ge hx0_lt).le.trans htz)]
    have htri := abs_add_le (productLimitEst X Y n z ω - 1) (1 - cdf μX z)
    rw [sub_add_sub_cancel] at htri; linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)

end Papers.arxiv_1507_01548
