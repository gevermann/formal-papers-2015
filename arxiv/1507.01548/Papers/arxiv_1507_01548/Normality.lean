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

public import Papers.arxiv_1507_01548.RemainderBounds
public import Papers.arxiv_1507_01548.ThresholdShift

import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration

/-!
# Asymptotic Normality of the Truncated Hill Estimator (Corollary 1)

Formalizes Corollary 1 (`\label{Cor1}`, `main.tex:451-467`) of Benchaira, Meraghni, and Necir
(`arXiv:1507.01548`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
under second-order regular variation of both $\mathbb{U}_{\mathbf{F}}$ and
$\mathbb{U}_{\mathbf{G}}$ with $0 < \gamma_1 < \gamma_2$, $\tau_1, \tau_2 < 0$, intermediate order
sequence $k_n$, and bias limit $\sqrt{k_n} \mathbf{A}_0(n/k_n) \to \lambda$, the scaled estimator
$\sqrt{k_n}(\widehat{\gamma}_1 - \gamma_1)$ converges in distribution to
$\mathcal{N}(\lambda / (1 - \tau_1), \sigma^2)$.

The proof bypasses the broken fixed-Wiener-space intermediate approximation in Theorems 1 and 2
(Part 2) by combining:
1. asymptotic normality of the empirical influence sum at the random threshold (`ThresholdShift`);
2. vanishing in probability of the $\sqrt{k_n}$-scaled linear approximation remainder and
   convergence to $1$ of the normalized denominator (`RemainderBounds`);
3. Slutsky metric-perturbation and ratio stability (`MeasureTheory.TendstoInDistribution`).

## Main declarations

- `Papers.arxiv_1507_01548.cor1_asymptoticNormality`: asymptotic normality of
  `truncatedHillEstimator` (Corollary 3.1 of `arXiv:1507.01548`).

## Source correspondence

`main.tex` (`arXiv:1507.01548`), Section 3 (Corollary 3.1, `main.tex:451-467`).
See `Papers/arxiv_1507_01548/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the fixed-space Wiener representation issue in Theorem 2.1 and Theorem 3.1 (Part 2), which this
direct distributional proof avoids, and for the minor typo $1 - \tau$ in the bias denominator at
`main.tex:1416, 1431` (matching $1 - \tau_1$ in Corollary 3.1).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1507_01548

/-! ### 1. Measurability of Empirical Estimator Components -/

private lemma measurable_empiricalRiskSet_n {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (n : ℕ) {Z : Ω → ℝ} (hZ : Measurable Z) :
    Measurable (fun ω ↦ empiricalRiskSet X Y n (Z ω) ω) := by
  have heq : (fun ω ↦ empiricalRiskSet X Y n (Z ω) ω) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if X i ω ≤ Z ω ∧ Z ω ≤ Y i ω then (1 : ℝ) else 0 := by
    ext ω; rw [empiricalRiskSet_apply]
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurableSet_le (hX i) hZ).inter (measurableSet_le hZ (hY i)))
    measurable_const measurable_const)

private lemma measurable_productLimitEst_n {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (n : ℕ) {Z : Ω → ℝ} (hZ : Measurable Z) :
    Measurable (fun ω ↦ productLimitEst X Y n (Z ω) ω) := by
  have heq : (fun ω ↦ productLimitEst X Y n (Z ω) ω) =
      fun ω ↦ ∏ i ∈ Finset.range n,
        if Z ω < X i ω then
          Real.exp (-((n : ℝ) * empiricalRiskSet X Y n (X i ω) ω)⁻¹)
        else 1 := by
    ext ω; rw [productLimitEst_apply, Finset.prod_filter]
  rw [heq]
  exact Finset.measurable_prod _ fun i _ ↦ Measurable.ite (measurableSet_lt hZ (hX i))
    (((measurable_const.mul (measurable_empiricalRiskSet_n hX hY n (hX i))).inv.neg).exp)
    measurable_const

private lemma measurable_hillDenom_n {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (n k : ℕ) : Measurable (hillDenom X Y n k) := by
  rw [hillDenom_def]
  have hT := measurable_thresholdOrderStat hX n k
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ ?_
    measurable_const)
  · exact measurableSet_lt hT (hX j)
  · exact (measurable_productLimitEst_n hX hY n (hX j)).div
      (measurable_empiricalRiskSet_n hX hY n (hX j))

private lemma measurable_hillNum_n {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (n k : ℕ) : Measurable (hillNum X Y n k) := by
  rw [hillNum_def]
  have hT := measurable_thresholdOrderStat hX n k
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ ?_
    measurable_const)
  · exact measurableSet_lt hT (hX j)
  · refine ((measurable_productLimitEst_n hX hY n (hX j)).div
      (measurable_empiricalRiskSet_n hX hY n (hX j))).mul ?_
    exact Real.measurable_log.comp ((hX j).div hT)

private lemma measurable_orderedSample_n {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) (j : Fin n) :
    Measurable (orderedSample X n j) := by
  have heq : orderedSample X n j =
      fun ω ↦ TauCeti.orderStatistic j (fun i : Fin n ↦ X i.val ω) := by
    ext ω; rw [orderedSample_apply]
  rw [heq]
  exact (TauCeti.measurable_orderStatistic j).comp (Measurable.of_eval fun i ↦ hX i.val)

private lemma measurable_truncatedHillEstimator_n {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (n k : ℕ) (hk : k < n) : Measurable (truncatedHillEstimator X Y n k hk) := by
  have heq : truncatedHillEstimator X Y n k hk =
      fun ω ↦ (∑ i : Fin k,
        productLimitEst X Y n (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω /
          empiricalRiskSet X Y n
            (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω)⁻¹ *
        ∑ i : Fin k,
          (productLimitEst X Y n
              (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω /
            empiricalRiskSet X Y n
              (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω) *
            Real.log
              (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω /
                orderedSample X n ⟨n - 1 - k, by omega⟩ ω) := by
    ext ω; rw [truncatedHillEstimator_apply]
  rw [heq]
  have hthresh := measurable_orderedSample_n hX n ⟨n - 1 - k, by omega⟩
  have hw : ∀ i : Fin k, Measurable (fun ω ↦
      productLimitEst X Y n (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω /
        empiricalRiskSet X Y n
          (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω) := fun i ↦ by
    have htop := measurable_orderedSample_n hX n ⟨n - 1 - i.val, by omega⟩
    exact (measurable_productLimitEst_n hX hY n htop).div
      (measurable_empiricalRiskSet_n hX hY n htop)
  refine (Finset.measurable_sum _ fun i _ ↦ hw i).inv.mul
    (Finset.measurable_sum _ fun i _ ↦ ?_)
  have htop := measurable_orderedSample_n hX n ⟨n - 1 - i.val, by omega⟩
  exact (hw i).mul (Real.measurable_log.comp (htop.div hthresh))

/-! ### 2. Asymptotic Normality of the Truncated Hill Estimator (Corollary 1) -/

/-- **Corollary 1** (`\label{Cor1}`, `main.tex:451-467`) of Benchaira, Meraghni, and Necir
(`arXiv:1507.01548`): under second-order regular variation of $\mathbb{U}_{\mathbf{F}}$ and
$\mathbb{U}_{\mathbf{G}}$ with $0 < \gamma_1 < \gamma_2$ and $\tau_1, \tau_2 < 0$, an intermediate
sequence $k_n$ satisfying $1 < k_n < n$, $k_n \to \infty$, and $k_n / n \to 0$, and
$\sqrt{k_n} \mathbf{A}_0(n/k_n) \to \lambda$, the scaled truncated Hill estimator satisfies
$\sqrt{k_n} (\widehat{\gamma}_1 - \gamma_1) \xrightarrow{\mathcal{D}}
\mathcal{N}(\lambda / (1 - \tau_1), \sigma^2)$. -/
theorem cor1_asymptoticNormality
    {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ}
    {k : ℕ → ℕ} {A₀ : ℝ → ℝ} {lam : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hγ₁ : 0 < γ₁) (hγlt : γ₁ < γ₂) (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0)
    (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hA₀ : A₀ ~[atTop] fun t ↦
      A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t)))
    (hA₀_lim : Tendsto (fun n ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n)) atTop (𝓝 lam))
    [IsProbabilityMeasure P]
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) :
    TendstoInDistribution
      (fun n ω ↦ if hkn' : k n < n then
        Real.sqrt (k n) * (truncatedHillEstimator X Y n (k n) hkn' ω - γ₁)
      else 0)
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal (lam / (1 - τ₁))
        (NNReal.mk (asymptoticVariance γ₁ γ₂) (asymptoticVariance_pos hγ₁ hγlt).le)) := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγlt
  have hrvX := isRegularlyVarying_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  have hrvY := isRegularlyVarying_survivalFun_of_tailQuantile hγ₂ hτ₂ hAG_meas hG
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let _ : IsProbabilityMeasure (observedXLaw μX μY) := isProbabilityMeasure_observedXLaw hp
  let FbarX : ℝ → ℝ := survivalFun (cdf μX)
  let a : ℕ → ℝ := fun n ↦ tailQuantile (observedXLaw μX μY) ((n : ℝ) / k n)
  let S_lin : ℕ → Ω → ℝ := fun n ω ↦
    (Real.sqrt (k n) / ((n : ℝ) * FbarX (a n))) *
      ∑ j ∈ Finset.range n, cor1Influence μX μY γ₁ (thresholdOrderStat X n (k n) ω) (X j ω)
  let N : ℕ → Ω → ℝ := fun n ω ↦
    Real.sqrt (k n) * (hillNum X Y n (k n) ω - γ₁ * hillDenom X Y n (k n) ω) / FbarX (a n)
  let D : ℕ → Ω → ℝ := fun n ω ↦ hillDenom X Y n (k n) ω / FbarX (a n)
  let G : Measure ℝ := gaussianReal (lam / (1 - τ₁))
    (NNReal.mk (asymptoticVariance γ₁ γ₂) (asymptoticVariance_pos hγ₁ hγlt).le)
  have hS_lin : TendstoInDistribution S_lin atTop (id : ℝ → ℝ) (fun _ ↦ P) G :=
    tendstoInDistribution_cor1Influence_sum_scaled hX0 hY0 hγ₁ hγlt hτ₁ hAF_meas hF hrvY
      hkn hk_top hkn_zero hA₀ hA₀_lim hmeas hindep hlaw
  have hX : ∀ i, Measurable (X i) := fun i ↦ (hmeas i).1
  have hY : ∀ i, Measurable (Y i) := fun i ↦ (hmeas i).2
  have hD_aem : ∀ n, AEMeasurable (D n) P := fun n ↦
    ((measurable_hillDenom_n hX hY n (k n)).div_const (FbarX (a n))).aemeasurable
  have hN_aem : ∀ n, AEMeasurable (N n) P := fun n ↦
    ((measurable_const.mul ((measurable_hillNum_n hX hY n (k n)).sub
      (measurable_const.mul (measurable_hillDenom_n hX hY n (k n))))).div_const
      (FbarX (a n))).aemeasurable
  have hN_dist : TendstoInDistribution N atTop (id : ℝ → ℝ) (fun _ ↦ P) G := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hS_lin hN_aem fun ε hε ↦ ?_
    have hrem := tendsto_prob_hill_linearRemainder hX0 hY0 hγ₁ hγlt hrvX hrvY hkn hk_top
      hkn_zero hmeas hindep hlaw hε
    refine hrem.congr' ?_
    filter_upwards [hkn] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast ((zero_lt_one.trans hn.1).trans hn.2).ne'
    congr 2
    ext ω
    simp only [Real.dist_eq, N, S_lin]
    have hlin : (Real.sqrt (k n) / ((n : ℝ) * FbarX (a n))) *
          ∑ j ∈ Finset.range n,
            cor1Influence μX μY γ₁ (thresholdOrderStat X n (k n) ω) (X j ω) =
        Real.sqrt (k n) * linearNum μX μY X γ₁ n (k n) ω / FbarX (a n) := by
      rw [linearNum_apply]
      field_simp [hn_ne]
    rw [hlin, ← sub_div, ← mul_sub]
  have hD_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |D n ω - 1|}) atTop (𝓝 0) :=
    fun _ hε ↦ tendsto_prob_hillDenom_div_survivalFun_sub_one hX0 hY0 hγ₁ hγlt hrvX hrvY hkn
      hk_top hkn_zero hmeas hindep hlaw hε
  have hND_dist :
      TendstoInDistribution (fun n ω ↦ N n ω / D n ω) atTop (id : ℝ → ℝ) (fun _ ↦ P) G := by
    simpa only [div_one] using
      hN_dist.div_of_tendsto_measure_abs_sub_ge one_ne_zero hD_aem hD_prob
  let T : ℕ → Ω → ℝ := fun n ω ↦ if hkn' : k n < n then
    Real.sqrt (k n) * (truncatedHillEstimator X Y n (k n) hkn' ω - γ₁) else 0
  have hT_aem : ∀ n, AEMeasurable (T n) P := fun n ↦ by
    dsimp only [T]
    by_cases hkn' : k n < n
    · simp only [dite_eq_left hkn']
      exact (measurable_const.mul ((measurable_truncatedHillEstimator_n hX hY n (k n) hkn').sub
        measurable_const)).aemeasurable
    · simp only [dite_eq_right hkn']
      exact aemeasurable_const
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hND_dist hT_aem fun ε hε ↦ ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hD_prob (1 / 2) (by norm_num))
  filter_upwards [hkn] with n hn
  have hFa_pos : 0 < FbarX (a n) := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX (a n)
  have hinj_null : P.real {ω | ¬ Function.Injective (fun j : Fin n ↦ X j.val ω)} = 0 := by
    rw [measureReal_eq_zero_iff, ← compl_compl {ω | ¬ _}]
    exact ae_iff.mp ((ae_injOn_sample_X hmeas hindep hlaw n).mono fun ω hω ↦ by simpa using hω)
  have hsub : {ω | ε ≤ dist (T n ω) (N n ω / D n ω)} ⊆
      {ω | ¬ Function.Injective (fun j : Fin n ↦ X j.val ω)} ∪
        {ω | (1 / 2 : ℝ) ≤ |D n ω - 1|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq] at hnot
    push Not at hnot
    obtain ⟨hinj, hD⟩ := hnot
    have hD_pos : 0 < D n ω := by linarith [(abs_lt.mp hD).1]
    have hden_ne : hillDenom X Y n (k n) ω ≠ 0 := by
      intro hzero
      have : D n ω = 0 := by simp only [D, hzero, zero_div]
      linarith
    have heq : T n ω = N n ω / D n ω := by
      dsimp only [T, N, D]
      rw [dite_eq_left hn.2, truncatedHillEstimator_eq_hillNum_div_hillDenom X Y hn.2 ω hinj]
      field_simp [hFa_pos.ne', hden_ne]
    rw [Set.mem_ofPred_eq, heq, dist_self] at hω
    exact hε.not_ge hω
  have hle := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rwa [hinj_null, zero_add] at hle

end Papers.arxiv_1507_01548
