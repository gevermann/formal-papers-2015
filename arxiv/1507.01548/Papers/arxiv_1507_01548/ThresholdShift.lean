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

public import Papers.arxiv_1507_01548.Consistency
public import Papers.arxiv_1507_01548.InfluenceAsymptotics
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Conditional-Threshold Asymptotic Normality for the Truncated Hill Influence Sum

This module proves asymptotic normality of the scaled influence-function sum evaluated at the
random intermediate threshold $X_{n-k:n}$ in Corollary 1 of Benchaira, Meraghni, and Necir
(`arXiv:1507.01548`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- shrinking-bracket concentration of $X_{n-k:n}$ around $\mathbb{U}_F(n / k_n)$ at rate
  $\delta_n = k_n^{-1/4}$;
- exact reduction to upper order statistics and conditional disintegration via
  `ProbabilityTheory.measureReal_threshold_and_sum_upperOrderStats_eq_integral`;
- uniform Kolmogorov convergence of the conditional distribution over the shrinking threshold
  bracket via subsequence contradiction, Karamata's Uniform Convergence Theorem, the Lyapunov CLT,
  Slutsky's theorem, and Pólya's uniform CDF theorem.

## Main declarations

- `Papers.arxiv_1507_01548.tendstoInDistribution_cor1Influence_sum_scaled`: weak convergence of
  $\frac{\sqrt{k_n}}{n \overline{\mathbf{F}}(a_n)} \sum_{j=0}^{n-1} \psi_{X_{n-k:n}}(X_j)$ to
  $\mathcal{N}(\lambda / (1 - \tau_1), \sigma^2)$.

## Source correspondence

`main.tex` (`arXiv:1507.01548`), Section 3 (Corollary 3.1).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1507_01548

/-! ### 1. Measurability, Conditional Excess Moments, and Sum Reduction -/

private noncomputable abbrev Fobs (μX μY : Measure ℝ) : Measure ℝ := observedXLaw μX μY

private lemma hasLaw_X_ts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : Measure ℝ} {X Y : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) (i : ℕ) :
    HasLaw (X i) (observedXLaw μX μY) P :=
  ⟨(hmeas i).1.aemeasurable, by
    rw [observedXLaw_def, ← (hlaw i).map_eq,
      Measure.map_map measurable_fst ((hmeas i).1.prodMk (hmeas i).2)]
    rfl⟩

private lemma observedXSurvival_pos_ts {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) (q : ℝ) :
    0 < observedXSurvival μX μY q := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let _ := isProbabilityMeasure_observedXLaw hp
  have hrvF : IsRegularlyVarying (survivalFun (cdf (observedXLaw μX μY)))
      (-1 / harmonicTailIndex γ₁ γ₂) :=
    (isRegularlyVarying_observedXSurvival hγ₁ hγ₂ hrvX hrvY).congr
      (Eventually.of_forall fun x ↦ (survivalFun_observedXLaw_eq hp x).symm)
  rw [← survivalFun_observedXLaw_eq hp q]
  exact survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvF q

private lemma cdf_observedXLaw_lt_one {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) (q : ℝ) :
    cdf (observedXLaw μX μY) q < 1 := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hpos := observedXSurvival_pos_ts hγ₁ hγ₂ hrvX hrvY q
  rw [← survivalFun_observedXLaw_eq hp q, survivalFun_apply] at hpos
  linarith

private lemma measurable_uncurry_cor1Influence {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (γ₁ : ℝ) :
    Measurable (Function.uncurry (cor1Influence μX μY γ₁)) := by
  have hrisk : Measurable (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)) := by
    rw [show riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) =
        fun z ↦ (truncationProb μX μY)⁻¹ * cdf μX z * (1 - cdf μY z) from
      funext fun z ↦ by rw [riskSetProb_eq_mul_survivalFun hX0 hY0 z, survivalFun_apply]]
    exact (measurable_const.mul (monotone_cdf μX).measurable).mul
      (measurable_const.sub (monotone_cdf μY).measurable)
  have hS_lt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h_eq : Function.uncurry (cor1Influence μX μY γ₁) = fun p : ℝ × ℝ ↦
      if p.1 < p.2 then
        (cdf μX p.2 / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) p.2) *
          (Real.log (p.2 / p.1) - γ₁)
      else 0 := by
    ext p; exact cor1Influence_apply μX μY γ₁ p.1 p.2
  rw [h_eq]
  exact Measurable.ite hS_lt
    ((((monotone_cdf μX).measurable.div hrisk).comp measurable_snd).mul
      ((Real.measurable_log.comp (measurable_snd.div measurable_fst)).sub_const γ₁))
    measurable_const

private lemma measurable_cond_pi_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (k : ℕ) {φ : ℝ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ)) (s x : ℝ) :
    Measurable fun q : ℝ ↦
      (Measure.pi fun _ : Fin k ↦ cond μ (Ioi q)).real
        {y : Fin k → ℝ | s * ∑ i : Fin k, φ q (y i) ≤ x} := by
  let ρ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  let T : Set (ℝ × (Fin k → ℝ)) :=
    {p | (s * ∑ i : Fin k, φ p.1 (p.2 i)) ≤ x ∧ ∀ j : Fin k, p.1 < p.2 j}
  have hT_le : MeasurableSet {p : ℝ × (Fin k → ℝ) | (s * ∑ i : Fin k, φ p.1 (p.2 i)) ≤ x} :=
    measurableSet_le
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        hφ.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))))
      measurable_const
  have hT_gt : MeasurableSet {p : ℝ × (Fin k → ℝ) | ∀ j : Fin k, p.1 < p.2 j} := by
    rw [show {p : ℝ × (Fin k → ℝ) | ∀ j : Fin k, p.1 < p.2 j} =
        ⋂ j : Fin k, {p : ℝ × (Fin k → ℝ) | p.1 < p.2 j} by ext p; simp]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
  have hT : MeasurableSet T := hT_le.inter hT_gt
  have hρ_meas : Measurable fun q : ℝ ↦ ρ (Prod.mk q ⁻¹' T) := by
    have heq : (fun q : ℝ ↦ ρ (Prod.mk q ⁻¹' T)) =
        fun q ↦ ∫⁻ y, T.indicator 1 (q, y) ∂ρ := by
      funext q
      rw [← lintegral_indicator_one (hT.preimage measurable_prodMk_left)]
      rfl
    rw [heq]
    exact (measurable_const.indicator hT).lintegral_prod_right'
  have hIoi_meas : Measurable fun q : ℝ ↦ μ (Ioi q) :=
    (show Antitone (fun q : ℝ ↦ μ (Ioi q)) from fun _ _ hq ↦
      measure_mono (Ioi_subset_Ioi hq)).measurable
  have h_eq : (fun q : ℝ ↦
      (Measure.pi fun _ : Fin k ↦ cond μ (Ioi q)).real
        {y : Fin k → ℝ | s * ∑ i : Fin k, φ q (y i) ≤ x}) =
      fun q ↦ ((μ (Ioi q))⁻¹ ^ k * ρ (Prod.mk q ⁻¹' T)).toReal := by
    funext q
    rw [measureReal_def]
    congr 1
    let _ : IsFiniteMeasure (cond μ (Ioi q)) := by
      by_cases h0 : μ (Ioi q) = 0
      · rw [cond_eq_zero_of_meas_eq_zero h0]; infer_instance
      · let _ := cond_isProbabilityMeasure h0; infer_instance
    have hpi : (Measure.pi fun _ : Fin k ↦ cond μ (Ioi q)) =
        ((μ (Ioi q))⁻¹ ^ k) • ρ.restrict (Set.univ.pi fun _ : Fin k ↦ Ioi q) := by
      refine Measure.pi_eq (μ := fun _ : Fin k ↦ cond μ (Ioi q)) fun t ht ↦ ?_
      have hinter : Set.univ.pi t ∩ Set.univ.pi (fun _ : Fin k ↦ Ioi q) =
          Set.univ.pi (fun i ↦ Ioi q ∩ t i) := by
        ext y; simp [and_comm, forall_and]
      rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi ht), hinter, Measure.pi_pi,
        smul_eq_mul, show (μ (Ioi q))⁻¹ ^ k = ∏ _ : Fin k, (μ (Ioi q))⁻¹ by simp,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (cond_apply measurableSet_Ioi μ (t i)).symm
    have hS_meas : MeasurableSet {y : Fin k → ℝ | s * ∑ i : Fin k, φ q (y i) ≤ x} :=
      (hT_le.preimage measurable_prodMk_left)
    have hpre : {y : Fin k → ℝ | s * ∑ i : Fin k, φ q (y i) ≤ x} ∩
          Set.univ.pi (fun _ : Fin k ↦ Ioi q) = Prod.mk q ⁻¹' T := by
      ext y; simp [T]
    rw [hpi, smul_apply, Measure.restrict_apply hS_meas, hpre, smul_eq_mul]
  rw [h_eq]
  exact ((hIoi_meas.inv.pow_const k).mul hρ_meas).ennreal_toReal

private lemma cond_Ioi_eq_smul_restrict (μ : Measure ℝ) (q : ℝ) :
    cond μ (Ioi q) = (μ (Ioi q))⁻¹ • μ.restrict (Ioi q) := by
  ext s hs
  rw [cond_apply measurableSet_Ioi, smul_apply, Measure.restrict_apply hs, smul_eq_mul,
    Set.inter_comm]

private lemma integrable_cond_Ioi_of_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ} (hq : cdf μ q < 1) {g : ℝ → ℝ} (hg : Integrable g μ) :
    Integrable g (cond μ (Ioi q)) := by
  have hne : μ (Ioi q) ≠ 0 := by
    intro h0
    have hr : μ.real (Ioi q) = 0 := by simp [measureReal_def, h0]
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hr
    linarith
  rw [cond_Ioi_eq_smul_restrict]
  exact hg.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne)

private lemma integral_cond_Ioi_eq_of_eqOn_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ} {g : ℝ → ℝ} (hg0 : ∀ w ≤ q, g w = 0) :
    ∫ z, g z ∂(cond μ (Ioi q)) = (1 - cdf μ q)⁻¹ * ∫ z, g z ∂μ := by
  rw [cond_Ioi_eq_smul_restrict, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← Measure.real_def, Measure.measureReal_Ioi_eq_one_sub_cdf]
  congr 1
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  ext z
  by_cases hz : q < z
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz, hg0 z (not_lt.mp hz)]

private lemma sum_cor1Influence_eq_sum_upperOrderStats {Ω : Type*} (μX μY : Measure ℝ) (γ₁ : ℝ)
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k < n) (ω : Ω)
    (hinj : Function.Injective (fun j : Fin n ↦ X j.val ω)) :
    ∑ j ∈ Finset.range n,
        cor1Influence μX μY γ₁ (thresholdOrderStat X n k ω) (X j ω) =
      ∑ i : Fin k,
        cor1Influence μX μY γ₁ (thresholdOrderStat X n k ω) (upperOrderStats X n k ω i) := by
  let T := thresholdOrderStat X n k ω
  have hsum := sum_upperOrderStats_eq_sum_range_gt X hk ω hinj (cor1Influence μX μY γ₁ T)
  have hrhs : (∑ j ∈ Finset.range n, if T < X j ω then cor1Influence μX μY γ₁ T (X j ω) else 0) =
      ∑ j ∈ Finset.range n, cor1Influence μX μY γ₁ T (X j ω) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hlt
    · rfl
    · rw [cor1Influence_apply, ite_eq_right hlt]
  have hlhs : (∑ i : Fin k, cor1Influence μX μY γ₁ T
        (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω)) =
      ∑ i : Fin k, cor1Influence μX μY γ₁ T (upperOrderStats X n k ω i) := by
    refine (Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ fun i ↦ ?_).symm
    have hidx : (⟨n - 1 - (Fin.rev i).val, by omega⟩ : Fin n) =
        ⟨n - k + i.val, by omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    rw [orderedSample_apply, hidx, ← upperOrderStats_eq_orderStatistic X hk.le ω i]
  rw [← hrhs, ← hsum, hlhs]

private lemma rpow_abs_sub_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    |a - b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
  have h1 : |a - b| ≤ 2 * max |a| |b| :=
    (abs_sub a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|])
  have h2 : |a - b| ^ p ≤ (2 * max |a| |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp
  have h3 : (max |a| |b|) ^ p ≤ |a| ^ p + |b| ^ p := by
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg a) p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg b) p]
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg a))] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two p))

private lemma tendsto_measureReal_dist_ge_of_eventually_lt_ts {ι E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [PseudoMetricSpace E]
    {f g : (i : ι) → Ω i → E} {l : Filter ι} {ε : ℝ}
    (h : ∀ᶠ i in l, ∀ ω, dist (f i ω) (g i ω) < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (f i ω) (g i ω)}) l (𝓝 0) :=
  tendsto_const_nhds.congr' <| h.mono fun i hi ↦ by
    dsimp only
    rw [Set.eq_empty_of_forall_notMem (s := {ω | ε ≤ dist (f i ω) (g i ω)})
      fun ω hge ↦ not_lt_of_ge hge (hi ω), measureReal_empty]

private lemma tendsto_div_comp_one_of_rv {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hf_meas : Measurable f) {u c : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun m ↦ f (c m * u m) / f (u m)) atTop (𝓝 1) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hf.tendstoUniformlyOn_div hf_meas (a := (1 / 2 : ℝ)) (b := 2) (by norm_num))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc_pow : Tendsto (fun m ↦ (c m) ^ ρ) atTop (𝓝 ((1 : ℝ) ^ ρ)) :=
    (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)).tendsto.comp hc
  rw [Real.one_rpow] at hc_pow
  filter_upwards [hu.eventually (hunif (ε / 2) (half_pos hε)),
    hc.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
    hc_pow.eventually (Metric.ball_mem_nhds 1 (half_pos hε))] with m hfx hc_mem hc_ball
  have h1 : |f (c m * u m) / f (u m) - (c m) ^ ρ| < ε / 2 := by
    simpa [Real.dist_eq, abs_sub_comm] using hfx (c m) hc_mem
  have h2 : |(c m) ^ ρ - 1| < ε / 2 := by simpa [Real.dist_eq] using hc_ball
  rw [Real.dist_eq]
  have htri : |f (c m * u m) / f (u m) - 1| ≤
      |f (c m * u m) / f (u m) - (c m) ^ ρ| + |(c m) ^ ρ - 1| := by
    simpa using abs_sub_le (f (c m * u m) / f (u m)) ((c m) ^ ρ) 1
  linarith

/-! ### 2. Shrinking Threshold Bracket Concentration -/

private lemma tendsto_prob_not_shrinking_bracket {μX μY : Measure ℝ} {γ₂ : ℝ}
    {k : ℕ → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX]
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | thresholdOrderStat X n (k n) ω ∉
      Ico (tailQuantile (observedXLaw μX μY)
          ((n : ℝ) / ((1 + (k n : ℝ) ^ (-(1 / 4 : ℝ))) * k n)))
        (tailQuantile (observedXLaw μX μY)
          ((n : ℝ) / ((1 - (k n : ℝ) ^ (-(1 / 4 : ℝ))) * k n)))}) atTop (𝓝 0) := by
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  let _ := isProbabilityMeasure_observedXLaw
    (truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY)
  have hindX := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hident (j) : IdentDistrib (X j) (X 0) P P :=
    ⟨(hmeas j).1.aemeasurable, (hmeas 0).1.aemeasurable, by
      rw [(hasLaw_X_ts hmeas hlaw j).map_eq, (hasLaw_X_ts hmeas hlaw 0).map_eq]⟩
  have hcont : Continuous (cdf (P.map (X 0))) := by
    rw [(hasLaw_X_ts hmeas hlaw 0).map_eq]; exact Measure.continuous_cdf_of_noAtoms _
  have hk_real : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_top
  have hk_pow_lim : Tendsto (fun n : ℕ ↦ 8 * (k n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hk_real).const_mul 8
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hk_pow_lim
  filter_upwards [hkn, hk_real.eventually_ge_atTop (256 : ℝ),
    hkn_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hk_big hrat
  let δ : ℝ := (k n : ℝ) ^ (-(1 / 4 : ℝ))
  have hk_pos : (0 : ℝ) < k n := by exact_mod_cast lt_trans zero_lt_one hn.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_trans zero_lt_one hn.1).trans hn.2
  have hkn_le : (k n : ℝ) ≤ n := by exact_mod_cast hn.2.le
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hk_pos _
  have hk_pow : (4 : ℝ) ≤ (k n : ℝ) ^ (1 / 4 : ℝ) := by
    have h4 : (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) := by norm_num
    have h1 : ((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ (k n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (h4 ▸ hk_big) (by norm_num)
    rwa [← Real.rpow_mul (by norm_num), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h1
  have hδ_le_quarter : δ ≤ 1 / 4 := by
    dsimp only [δ]
    rw [Real.rpow_neg hk_pos.le]
    exact ((inv_le_inv₀ (Real.rpow_pos_of_pos hk_pos _) (by norm_num)).mpr hk_pow).trans_eq
      (one_div _).symm
  have hδ_half : δ < 1 / 2 := hδ_le_quarter.trans_lt (by norm_num)
  have hck : (1 : ℝ) ≤ (δ / 2) * k n := by
    have hprod : δ * (k n : ℝ) = (k n : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp only [δ]
      calc (k n : ℝ) ^ (-(1 / 4 : ℝ)) * (k n : ℝ)
          = (k n : ℝ) ^ (-(1 / 4 : ℝ)) * (k n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (k n : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
    have hge2 : (2 : ℝ) ≤ (k n : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (4 : ℝ) ^ (3 : ℝ) := by norm_num
      have h2 : ((k n : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℝ) = (k n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_mul hk_pos.le]; norm_num
      calc (2 : ℝ) ≤ (4 : ℝ) ^ (3 : ℝ) := h1
        _ ≤ ((k n : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hk_pow (by norm_num)
        _ = (k n : ℝ) ^ (3 / 4 : ℝ) := h2
    linarith [hprod]
  have hdiff_nn : 0 ≤ ((k n : ℝ) + 1) / ((n : ℝ) + 1) - (k n : ℝ) / n :=
    sub_nonneg.mpr ((div_le_div_iff₀ hn_pos (by positivity)).mpr (by nlinarith))
  have hdiff_le : ((k n : ℝ) + 1) / ((n : ℝ) + 1) - (k n : ℝ) / n ≤
      (δ / 2) * ((k n : ℝ) / n) := by
    rw [div_sub_div _ _ (by positivity) hn_pos.ne', ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith [mul_le_mul_of_nonneg_right hck (by positivity : 0 ≤ (n : ℝ) * (n + 1))]
  have hsub : {ω | thresholdOrderStat X n (k n) ω ∉
        Ico (tailQuantile (observedXLaw μX μY) ((n : ℝ) / ((1 + δ) * k n)))
          (tailQuantile (observedXLaw μX μY) ((n : ℝ) / ((1 - δ) * k n)))} ⊆
      {ω | (δ / 2) * ((k n : ℝ) / n) ≤
        |(1 - cdf (P.map (X 0)) (thresholdOrderStat X n (k n) ω)) -
          ((k n : ℝ) + 1) / ((n : ℝ) + 1)|} := fun ω hω ↦ by
    rw [mem_ofPred_eq, mem_Ico, not_and_or, not_le, not_lt] at hω
    rw [mem_ofPred_eq, (hasLaw_X_ts hmeas hlaw 0).map_eq]
    have hpc (c : ℝ) (hc1 : 0 < c) (hc3 : c < 3 / 2) :
        (0 < 1 - c * ((k n : ℝ) / n) ∧ 1 - c * ((k n : ℝ) / n) < 1) ∧
        1 - 1 / ((n : ℝ) / (c * k n)) = 1 - c * ((k n : ℝ) / n) :=
      ⟨⟨by nlinarith, by nlinarith [mul_pos hc1 (div_pos hk_pos hn_pos)]⟩,
        by field_simp [hk_pos.ne', hn_pos.ne', hc1.ne']⟩
    rcases hω with hlt | hge
    · obtain ⟨hm, heq⟩ := hpc (1 + δ) (by linarith) (by linarith)
      rw [tailQuantile_apply, heq, Measure.lt_quantile_iff _ hm.1 hm.2, add_mul, one_mul] at hlt
      exact (le_abs_self _).trans' (by linarith)
    · obtain ⟨hm, heq⟩ := hpc (1 - δ) (by linarith) (by linarith)
      rw [tailQuantile_apply, heq, Measure.quantile_le_iff _ hm.1 hm.2, sub_mul, one_mul] at hge
      rw [abs_sub_comm]
      exact (le_abs_self _).trans' (by linarith)
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_abs_survival_thresholdOrderStat_sub_ge_le hindX hident (fun j ↦ (hmeas j).1)
      hcont hn.2 (by positivity : 0 < (δ / 2) * ((k n : ℝ) / n))).trans ?_)
  have h8 : ((k n : ℝ) + 1) * ((n : ℝ) - k n) /
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * ((δ / 2) * ((k n : ℝ) / n)) ^ 2) ≤
      (8 / δ ^ 2) / k n := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity),
      show 8 * ((n + 1) ^ 2 * (n + 2) * ((δ / 2) * ((k n : ℝ) / n)) ^ 2) =
        2 * δ ^ 2 * (k n : ℝ) ^ 2 * ((n + 1) ^ 2 * (n + 2)) / (n : ℝ) ^ 2 by
      field_simp [hn_pos.ne']; ring, le_div_iff₀ (sq_pos_of_pos hn_pos)]
    nlinarith [mul_le_mul_of_nonneg_right (show ((k n : ℝ) + 1) * (n - k n) ≤ 2 * k n * n by
        nlinarith [show (1 : ℝ) ≤ k n from by exact_mod_cast hn.1.le])
        (by positivity : 0 ≤ δ ^ 2 * k n * (n : ℝ) ^ 2),
      mul_le_mul_of_nonneg_left (show (n : ℝ) ^ 3 ≤ (n + 1) ^ 2 * (n + 2) by nlinarith)
        (by positivity : 0 ≤ 2 * δ ^ 2 * (k n : ℝ) ^ 2)]
  refine h8.trans_eq ?_
  have hδsq : δ ^ 2 * (k n : ℝ) = (k n : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [δ]
    calc ((k n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * (k n : ℝ)
        = (k n : ℝ) ^ (-(1 / 2 : ℝ)) * (k n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, ← Real.rpow_one (k n : ℝ)]
          norm_num
      _ = (k n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
  rw [div_div, hδsq, Real.rpow_neg hk_pos.le, div_eq_mul_inv]

/-! ### 3. Uniform Conditional Kolmogorov Convergence over the Bracket -/

private lemma eventually_forall_mem_Ico_abs_cond_cdf_sub_lt
    {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ : ℝ} {A_F : ℝ → ℝ}
    {k : ℕ → ℕ} {A₀ : ℝ → ℝ} {lam : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hγ₁ : 0 < γ₁) (hγlt : γ₁ < γ₂) (hτ₁ : τ₁ < 0)
    (hAF_meas : Measurable A_F)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hA₀ : A₀ ~[atTop] fun t ↦
      A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t)))
    (hA₀_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n)) atTop (𝓝 lam))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ q ∈ Ico (tailQuantile (observedXLaw μX μY)
          ((n : ℝ) / ((1 + (k n : ℝ) ^ (-(1 / 4 : ℝ))) * k n)))
        (tailQuantile (observedXLaw μX μY)
          ((n : ℝ) / ((1 - (k n : ℝ) ^ (-(1 / 4 : ℝ))) * k n))),
      ∀ x : ℝ,
        |(Measure.pi fun _ : Fin (k n) ↦ cond (observedXLaw μX μY) (Ioi q)).real
            {y : Fin (k n) → ℝ |
              (Real.sqrt (k n) / ((n : ℝ) * survivalFun (cdf μX)
                (tailQuantile (observedXLaw μX μY) ((n : ℝ) / k n)))) *
                ∑ i : Fin (k n), cor1Influence μX μY γ₁ q (y i) ≤ x} -
          cdf (gaussianReal (lam / (1 - τ₁))
            (NNReal.mk (asymptoticVariance γ₁ γ₂)
              (asymptoticVariance_pos hγ₁ hγlt).le)) x| < ε := by
  classical
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγlt
  have hrvX := isRegularlyVarying_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  have hS_so := hasSecondOrderRegularVariation_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let _ : IsProbabilityMeasure (observedXLaw μX μY) := isProbabilityMeasure_observedXLaw hp
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  let S : ℝ → ℝ := survivalFun (cdf μX)
  let Fbar : ℝ → ℝ := observedXSurvival μX μY
  let RSet : ℝ → ℝ := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  let tQ : ℝ → ℝ := tailQuantile (observedXLaw μX μY)
  let δ_br : ℕ → ℝ := fun n ↦ (k n : ℝ) ^ (-(1 / 4 : ℝ))
  let q_lo : ℕ → ℝ := fun n ↦ tQ ((n : ℝ) / ((1 + δ_br n) * k n))
  let q_hi : ℕ → ℝ := fun n ↦ tQ ((n : ℝ) / ((1 - δ_br n) * k n))
  let a : ℕ → ℝ := fun n ↦ tQ ((n : ℝ) / k n)
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (k n) / ((n : ℝ) * S (a n))
  let σ_sq : ℝ := asymptoticVariance γ₁ γ₂
  have hσ_sq_pos : 0 < σ_sq := asymptoticVariance_pos hγ₁ hγlt
  let σ_nn : ℝ≥0 := NNReal.mk σ_sq hσ_sq_pos.le
  let b₀ : ℝ := lam / (1 - τ₁)
  let G : ℝ → ℝ := cdf (gaussianReal b₀ σ_nn)
  let cond_cdf : ℕ → ℝ → ℝ → ℝ := fun n q x ↦
    (Measure.pi fun _ : Fin (k n) ↦ cond (observedXLaw μX μY) (Ioi q)).real
      {y : Fin (k n) → ℝ | s n * ∑ i : Fin (k n), cor1Influence μX μY γ₁ q (y i) ≤ x}
  by_contra hnot
  have hfreq :
      ∃ᶠ n in atTop, ∃ q ∈ Ico (q_lo n) (q_hi n), ∃ x : ℝ, ε ≤ |cond_cdf n q x - G x| := by
    dsimp only [q_lo, q_hi, cond_cdf, s, a, S, tQ, δ_br, G, b₀, σ_nn, σ_sq]
    push Not at hnot
    exact hnot
  have hk_real : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_top
  have hδ_zero : Tendsto δ_br atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hk_real
  have hnk_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / k n) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hkn_zero, hkn.mono fun n hn ↦
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))⟩)).congr
      fun n ↦ by simp [inv_div]
  have ha_top : Tendsto a atTop atTop :=
    (tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY).comp hnk_top
  have hqlo_top : Tendsto q_lo atTop atTop := by
    refine (tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY).comp ?_
    have hden : Tendsto (fun n : ℕ ↦ (1 + δ_br n) * ((k n : ℝ) / n)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add hδ_zero).mul hkn_zero
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hden, ?_⟩)).congr' ?_
    · filter_upwards [hkn, hδ_zero.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hδ
      exact mul_pos (by linarith [hδ.1]) (div_pos (Nat.cast_pos.mpr (by omega))
        (Nat.cast_pos.mpr (by omega)))
    · filter_upwards [hkn] with n hn
      have hk0 : (k n : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hn.1).ne'
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast ((zero_lt_one.trans hn.1).trans hn.2).ne'
      dsimp only [Function.comp_apply]; field_simp [hk0, hn0]
  have hgood : ∀ᶠ n in atTop,
      (1 < k n ∧ k n < n) ∧ δ_br n < 1 / 2 ∧ 0 < q_lo n ∧ 0 < cdf μX (q_lo n) ∧
        1 < (n : ℝ) / ((1 + δ_br n) * k n) ∧ 1 < (n : ℝ) / ((1 - δ_br n) * k n) := by
    have hratio_lo : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) / ((1 + δ_br n) * k n) := by
      have hden : Tendsto (fun n : ℕ ↦ (1 + δ_br n) * ((k n : ℝ) / n)) atTop (𝓝 0) := by
        simpa only [add_zero, mul_zero] using
          ((tendsto_const_nhds (x := (1 : ℝ))).add hδ_zero).mul hkn_zero
      filter_upwards [hkn, hδ_zero.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 2)), hden.eventually (gt_mem_nhds one_pos)] with n hn hδ hlt
      have hk0 : (0 : ℝ) < k n := by exact_mod_cast zero_lt_one.trans hn.1
      have hpos : 0 < (1 + δ_br n) * k n := mul_pos (by linarith [hδ.1]) hk0
      rw [one_lt_div hpos]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn.1).trans hn.2
      rw [← div_lt_one hn0] at *
      linarith [show (1 + δ_br n) * (k n : ℝ) / n = (1 + δ_br n) * ((k n : ℝ) / n) by ring]
    have hratio_hi : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) / ((1 - δ_br n) * k n) := by
      filter_upwards [hratio_lo, hkn, hδ_zero.eventually (Ioo_mem_nhds
        (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))] with n hlo hn hδ
      have hk0 : (0 : ℝ) < k n := by exact_mod_cast zero_lt_one.trans hn.1
      have hpos : 0 < (1 - δ_br n) * k n := mul_pos (by linarith [hδ.2]) hk0
      have hδ_nn : 0 ≤ δ_br n := Real.rpow_nonneg hk0.le _
      exact hlo.trans_le (div_le_div_of_nonneg_left (by positivity) hpos (by nlinarith))
    exact hkn.and ((hδ_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      ((hqlo_top.eventually_gt_atTop (0 : ℝ)).and
        (((tendsto_cdf_atTop μX).comp hqlo_top).eventually (lt_mem_nhds zero_lt_one) |>.and
          (hratio_lo.and hratio_hi))))
  obtain ⟨φ₀, hφ₀_mono, hφ₀_all⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hgood)
  choose q₀ hq₀_mem x₀ hx₀_bad using fun m ↦ (hφ₀_all m).1
  have hgood₀ : ∀ m, (1 < k (φ₀ m) ∧ k (φ₀ m) < φ₀ m) ∧ δ_br (φ₀ m) < 1 / 2 ∧
      0 < q_lo (φ₀ m) ∧ 0 < cdf μX (q_lo (φ₀ m)) ∧
      1 < (φ₀ m : ℝ) / ((1 + δ_br (φ₀ m)) * k (φ₀ m)) ∧
      1 < (φ₀ m : ℝ) / ((1 - δ_br (φ₀ m)) * k (φ₀ m)) := fun m ↦ (hφ₀_all m).2
  have hφ₀_top : Tendsto φ₀ atTop atTop := hφ₀_mono.tendsto_atTop
  have hq₀_pos : ∀ m, 0 < q₀ m := fun m ↦ (hgood₀ m).2.2.1.trans_le (hq₀_mem m).1
  have hq₀_cdf : ∀ m, 0 < cdf μX (q₀ m) := fun m ↦
    (hgood₀ m).2.2.2.1.trans_le (monotone_cdf μX (hq₀_mem m).1)
  have hq₀_top : Tendsto q₀ atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (hq₀_mem m).1) (hqlo_top.comp hφ₀_top)
  have ha₀_top : Tendsto (fun m ↦ a (φ₀ m)) atTop atTop := ha_top.comp hφ₀_top
  have hδ₀_zero : Tendsto (fun m ↦ δ_br (φ₀ m)) atTop (𝓝 0) := hδ_zero.comp hφ₀_top
  have hk₀_top : Tendsto (fun m ↦ (k (φ₀ m) : ℝ)) atTop atTop := hk_real.comp hφ₀_top
  have hu₀_top : Tendsto (fun m ↦ (φ₀ m : ℝ) / k (φ₀ m)) atTop atTop := hnk_top.comp hφ₀_top
  have htQ_meas : Measurable tQ := by
    rw [show tQ = fun t ↦ (observedXLaw μX μY).quantile (1 - 1 / t) from tailQuantile_def _]
    exact (Measure.measurable_quantile _).comp
      (measurable_const.sub (measurable_const.div measurable_id))
  have hS_meas : Measurable S := by
    dsimp only [S]; rw [survivalFun_def]
    exact measurable_const.sub (monotone_cdf μX).measurable
  have hq₀_ratio : Tendsto (fun m ↦ q₀ m / a (φ₀ m)) atTop (𝓝 1) := by
    have htQ_rv := isRegularlyVarying_tailQuantile_observedXLaw hγ₁ hγ₂ hrvX hrvY
    have hc_lo : Tendsto (fun m ↦ (1 + δ_br (φ₀ m))⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero, inv_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add hδ₀_zero).inv₀ (by norm_num)
    have hc_hi : Tendsto (fun m ↦ (1 - δ_br (φ₀ m))⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero, inv_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ₀_zero).inv₀ (by norm_num)
    have hlo : Tendsto (fun m ↦ q_lo (φ₀ m) / a (φ₀ m)) atTop (𝓝 1) := by
      refine (tendsto_div_comp_one_of_rv htQ_rv htQ_meas hu₀_top hc_lo).congr fun m ↦ ?_
      dsimp only [q_lo, a]
      rw [inv_mul_eq_div, div_div, mul_comm (k (φ₀ m) : ℝ)]
    have hhi : Tendsto (fun m ↦ q_hi (φ₀ m) / a (φ₀ m)) atTop (𝓝 1) := by
      refine (tendsto_div_comp_one_of_rv htQ_rv htQ_meas hu₀_top hc_hi).congr fun m ↦ ?_
      dsimp only [q_hi, a]
      rw [inv_mul_eq_div, div_div, mul_comm (k (φ₀ m) : ℝ)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [ha₀_top.eventually_gt_atTop (0 : ℝ)] with m ham
      exact div_le_div_of_nonneg_right (hq₀_mem m).1 ham.le
    · filter_upwards [ha₀_top.eventually_gt_atTop (0 : ℝ)] with m ham
      exact div_le_div_of_nonneg_right (hq₀_mem m).2.le ham.le
  have hS₀_ratio : Tendsto (fun m ↦ S (q₀ m) / S (a (φ₀ m))) atTop (𝓝 1) := by
    refine (tendsto_div_comp_one_of_rv hrvX hS_meas ha₀_top hq₀_ratio).congr' ?_
    filter_upwards [ha₀_top.eventually_gt_atTop (0 : ℝ)] with m ham
    rw [div_mul_cancel₀ _ ham.ne']
  have hFbar₀_ratio :
      Tendsto (fun m ↦ (k (φ₀ m) : ℝ) / ((φ₀ m : ℝ) * Fbar (q₀ m))) atTop (𝓝 1) := by
    have hFbar_anti : Antitone Fbar := fun x y hxy ↦ by
      dsimp only [Fbar]
      rw [← survivalFun_observedXLaw_eq hp x, ← survivalFun_observedXLaw_eq hp y,
        survivalFun_apply, survivalFun_apply]
      linarith [monotone_cdf (observedXLaw μX μY) hxy]
    have hmid : Tendsto (fun m ↦ ((φ₀ m : ℝ) / k (φ₀ m)) * Fbar (q₀ m)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hδ₀_zero)
        (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hδ₀_zero) ?_ ?_
      · filter_upwards with m
        have h1 : Fbar (q_hi (φ₀ m)) ≤ Fbar (q₀ m) := hFbar_anti (hq₀_mem m).2.le
        have hval : Fbar (q_hi (φ₀ m)) =
            (1 - δ_br (φ₀ m)) * ((k (φ₀ m) : ℝ) / φ₀ m) := by
          dsimp only [Fbar, q_hi, tQ]
          rw [observedXSurvival_tailQuantile_observedXLaw hp (hgood₀ m).2.2.2.2.2]
          have hk0 : (k (φ₀ m) : ℝ) ≠ 0 := by
            exact_mod_cast (zero_lt_one.trans (hgood₀ m).1.1).ne'
          have hn0 : (φ₀ m : ℝ) ≠ 0 := by
            exact_mod_cast ((zero_lt_one.trans (hgood₀ m).1.1).trans (hgood₀ m).1.2).ne'
          field_simp [hk0, hn0]
        rw [hval] at h1
        have hpos : 0 < (φ₀ m : ℝ) / k (φ₀ m) := div_pos
          (Nat.cast_pos.mpr ((zero_lt_one.trans (hgood₀ m).1.1).trans (hgood₀ m).1.2))
          (Nat.cast_pos.mpr (zero_lt_one.trans (hgood₀ m).1.1))
        calc 1 - δ_br (φ₀ m)
            = ((φ₀ m : ℝ) / k (φ₀ m)) * ((1 - δ_br (φ₀ m)) * ((k (φ₀ m) : ℝ) / φ₀ m)) := by
              have hk0 : (k (φ₀ m) : ℝ) ≠ 0 := by
                exact_mod_cast (zero_lt_one.trans (hgood₀ m).1.1).ne'
              have hn0 : (φ₀ m : ℝ) ≠ 0 := by
                exact_mod_cast ((zero_lt_one.trans (hgood₀ m).1.1).trans (hgood₀ m).1.2).ne'
              field_simp [hk0, hn0]
          _ ≤ ((φ₀ m : ℝ) / k (φ₀ m)) * Fbar (q₀ m) := mul_le_mul_of_nonneg_left h1 hpos.le
      · filter_upwards with m
        have h1 : Fbar (q₀ m) ≤ Fbar (q_lo (φ₀ m)) := hFbar_anti (hq₀_mem m).1
        have hval : Fbar (q_lo (φ₀ m)) =
            (1 + δ_br (φ₀ m)) * ((k (φ₀ m) : ℝ) / φ₀ m) := by
          dsimp only [Fbar, q_lo, tQ]
          rw [observedXSurvival_tailQuantile_observedXLaw hp (hgood₀ m).2.2.2.2.1]
          have hk0 : (k (φ₀ m) : ℝ) ≠ 0 := by
            exact_mod_cast (zero_lt_one.trans (hgood₀ m).1.1).ne'
          have hn0 : (φ₀ m : ℝ) ≠ 0 := by
            exact_mod_cast ((zero_lt_one.trans (hgood₀ m).1.1).trans (hgood₀ m).1.2).ne'
          field_simp [hk0, hn0]
        rw [hval] at h1
        have hpos : 0 < (φ₀ m : ℝ) / k (φ₀ m) := div_pos
          (Nat.cast_pos.mpr ((zero_lt_one.trans (hgood₀ m).1.1).trans (hgood₀ m).1.2))
          (Nat.cast_pos.mpr (zero_lt_one.trans (hgood₀ m).1.1))
        calc ((φ₀ m : ℝ) / k (φ₀ m)) * Fbar (q₀ m)
            ≤ ((φ₀ m : ℝ) / k (φ₀ m)) * ((1 + δ_br (φ₀ m)) * ((k (φ₀ m) : ℝ) / φ₀ m)) :=
              mul_le_mul_of_nonneg_left h1 hpos.le
          _ = 1 + δ_br (φ₀ m) := by
              have hk0 : (k (φ₀ m) : ℝ) ≠ 0 := by
                exact_mod_cast (zero_lt_one.trans (hgood₀ m).1.1).ne'
              have hn0 : (φ₀ m : ℝ) ≠ 0 := by
                exact_mod_cast ((zero_lt_one.trans (hgood₀ m).1.1).trans (hgood₀ m).1.2).ne'
              field_simp [hk0, hn0]
    simpa only [inv_one] using (hmid.inv₀ one_ne_zero).congr fun m ↦ by
      rw [mul_inv, inv_div, ← div_eq_mul_inv, div_div]
  have hS_pos : ∀ t, 0 < S t := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX
  have hS_zero : Tendsto S atTop (𝓝 0) := by
    dsimp only [S]; rw [survivalFun_def]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop μX)
  have h1S_top : Tendsto (fun x : ℝ ↦ 1 / S x) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hS_zero, Eventually.of_forall hS_pos⟩)).congr fun x ↦ by simp
  have hAF₀_ratio :
      Tendsto (fun m ↦ A_F (1 / S (q₀ m)) / A_F (1 / S (a (φ₀ m)))) atTop (𝓝 1) := by
    let t₁ : ℕ → ℝ := fun m ↦ 1 / S (a (φ₀ m))
    let t₂ : ℕ → ℝ := fun m ↦ 1 / S (q₀ m)
    have ht₁_top : Tendsto t₁ atTop atTop := h1S_top.comp ha₀_top
    have ht₂_top : Tendsto t₂ atTop atTop := h1S_top.comp hq₀_top
    have hc_t : Tendsto (fun m ↦ t₂ m / t₁ m) atTop (𝓝 1) := by
      have hinv := hS₀_ratio.inv₀ one_ne_zero; rw [inv_one] at hinv
      exact hinv.congr fun m ↦ by
        dsimp only [t₁, t₂]
        field_simp [(hS_pos (q₀ m)).ne', (hS_pos (a (φ₀ m))).ne']
    have habs_lim := (tendsto_div_comp_one_of_rv
        (hasSecondOrderRegularVariation_iff.mp hF).2.2.2.1
        (continuous_abs.measurable.comp hAF_meas) ht₁_top hc_t).congr'
      (Eventually.of_forall fun m ↦ by
        have ht₁0 : t₁ m ≠ 0 := by dsimp only [t₁]; exact one_div_ne_zero (hS_pos _).ne'
        rw [div_mul_cancel₀ _ ht₁0])
    rcases hF.eventually_const_sign_aux hτ₁ hAF_meas with hpos | hneg
    · refine habs_lim.congr' ?_
      filter_upwards [ht₁_top.eventually hpos, ht₂_top.eventually hpos] with m h1 h2
      rw [abs_of_pos h1, abs_of_pos h2]
    · refine habs_lim.congr' ?_
      filter_upwards [ht₁_top.eventually hneg, ht₂_top.eventually hneg] with m h1 h2
      rw [abs_of_neg h1, abs_of_neg h2, neg_div_neg_eq]
  have hFbar_pos : ∀ q, 0 < Fbar q := observedXSurvival_pos_ts hγ₁ hγ₂ hrvX hrvY
  let ν : ℝ → Measure ℝ := fun q ↦ cond (observedXLaw μX μY) (Ioi q)
  have hν_prob (q : ℝ) : IsProbabilityMeasure (ν q) :=
    isProbabilityMeasure_cond_Ioi (cdf_observedXLaw_lt_one hγ₁ hγ₂ hrvX hrvY q)
  let μ₀ : ℕ → ℝ := fun m ↦ ∫ z, cor1Influence μX μY γ₁ (q₀ m) z ∂(ν (q₀ m))
  let v₀ : ℕ → ℝ := fun m ↦ ∫ z, (cor1Influence μX μY γ₁ (q₀ m) z - μ₀ m) ^ 2 ∂(ν (q₀ m))
  have hμ₀_eq (m : ℕ) : μ₀ m = (Fbar (q₀ m))⁻¹ * ∫ z, cor1Influence μX μY γ₁ (q₀ m) z
      ∂(observedXLaw μX μY) := by
    dsimp only [μ₀, ν, Fbar]
    rw [integral_cond_Ioi_eq_of_eqOn_Iic
        (fun w hw ↦ by rw [cor1Influence_apply, ite_eq_right (not_lt.mpr hw)]),
      ← survivalFun_observedXLaw_eq hp (q₀ m), survivalFun_apply]
  have hv₀_eq (m : ℕ) :
      v₀ m = (Fbar (q₀ m))⁻¹ * ∫ z, (cor1Influence μX μY γ₁ (q₀ m) z) ^ 2 ∂(observedXLaw μX μY) -
        (μ₀ m) ^ 2 := by
    let ψ := cor1Influence μX μY γ₁ (q₀ m)
    have h_int1 : Integrable ψ (ν (q₀ m)) := integrable_cond_Ioi_of_integrable
      (cdf_observedXLaw_lt_one hγ₁ hγ₂ hrvX hrvY (q₀ m))
      (integrable_cor1Influence hX0 hY0 hγ₁ hrvX hrvY (hq₀_pos m) (hq₀_cdf m))
    have h_int2 : Integrable (fun z ↦ (ψ z) ^ 2) (ν (q₀ m)) := integrable_cond_Ioi_of_integrable
      (cdf_observedXLaw_lt_one hγ₁ hγ₂ hrvX hrvY (q₀ m))
      (integrable_sq_cor1Influence hX0 hY0 hγ₁ hγlt hrvX hrvY (hq₀_pos m) (hq₀_cdf m))
    have h_int_m : Integrable (fun z ↦ 2 * μ₀ m * ψ z) (ν (q₀ m)) := h_int1.const_mul _
    have h_int2_sub : Integrable (fun z ↦ (ψ z) ^ 2 - 2 * μ₀ m * ψ z) (ν (q₀ m)) :=
      h_int2.sub h_int_m
    have h_sq_eq :
        (fun z ↦ (ψ z - μ₀ m) ^ 2) = fun z ↦ ((ψ z) ^ 2 - 2 * μ₀ m * ψ z) + (μ₀ m) ^ 2 :=
      funext fun z ↦ by ring
    have h_split : ∫ z, (ψ z - μ₀ m) ^ 2 ∂(ν (q₀ m)) =
        (∫ z, (ψ z) ^ 2 ∂(ν (q₀ m))) - 2 * μ₀ m * (∫ z, ψ z ∂(ν (q₀ m))) + (μ₀ m) ^ 2 := by
      rw [h_sq_eq, integral_add h_int2_sub (integrable_const _),
        integral_sub h_int2 h_int_m, integral_const_mul, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have h_sec : ∫ z, (ψ z) ^ 2 ∂(ν (q₀ m)) =
        (Fbar (q₀ m))⁻¹ * ∫ z, (ψ z) ^ 2 ∂(observedXLaw μX μY) := by
      dsimp only [ν, Fbar, ψ]
      rw [integral_cond_Ioi_eq_of_eqOn_Iic (fun w hw ↦ by
          rw [cor1Influence_apply, ite_eq_right (not_lt.mpr hw), zero_pow (by norm_num)]),
        ← survivalFun_observedXLaw_eq hp (q₀ m), survivalFun_apply]
    dsimp only [v₀, ψ] at h_split ⊢
    rw [h_split, h_sec]
    change _ - 2 * μ₀ m * μ₀ m + (μ₀ m) ^ 2 = _
    ring
  have hbias_div_lim : Tendsto (fun m ↦
      ((S (q₀ m))⁻¹ * ∫ z, cor1Influence μX μY γ₁ (q₀ m) z ∂(observedXLaw μX μY)) /
        A_F (1 / S (q₀ m))) atTop (𝓝 (1 / (1 - τ₁))) :=
    (tendsto_bias_cor1Influence_div_AF hX0 hY0 hγ₁ hτ₁ hAF_meas hF hrvY).comp hq₀_top
  have hAF_lim_zero : Tendsto (fun m ↦ A_F (1 / S (q₀ m))) atTop (𝓝 0) :=
    (hF.tendsto_aux_nhds_zero hτ₁ hAF_meas).comp (h1S_top.comp hq₀_top)
  have hW_lim : Tendsto (fun m ↦ (Fbar (q₀ m) / S (q₀ m)) ^ 2 * v₀ m) atTop (𝓝 σ_sq) := by
    have hvar_lim : Tendsto (fun m ↦
        (Fbar (q₀ m) / (S (q₀ m)) ^ 2) *
          ∫ z, (cor1Influence μX μY γ₁ (q₀ m) z) ^ 2 ∂(observedXLaw μX μY))
        atTop (𝓝 σ_sq) :=
      (tendsto_var_cor1Influence hX0 hY0 hγ₁ hγlt hrvX hrvY).comp hq₀_top
    have hmu_sq_lim :
        Tendsto (fun m ↦ (Fbar (q₀ m) / S (q₀ m)) ^ 2 * (μ₀ m) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun m ↦ (((S (q₀ m))⁻¹ * ∫ z, cor1Influence μX μY γ₁ (q₀ m) z
          ∂(observedXLaw μX μY)) / A_F (1 / S (q₀ m))) ^ 2 * (A_F (1 / S (q₀ m))) ^ 2)
          atTop (𝓝 ((1 / (1 - τ₁)) ^ 2 * 0 ^ 2)) :=
        (hbias_div_lim.pow 2).mul (hAF_lim_zero.pow 2)
      rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hsq
      refine hsq.congr' ?_
      filter_upwards [(h1S_top.comp hq₀_top).eventually hF.eventually_ne_zero] with m hAF_ne
      rw [hμ₀_eq m]
      dsimp only [Function.comp_apply] at hAF_ne
      field_simp [(hFbar_pos (q₀ m)).ne', (hS_pos (q₀ m)).ne', hAF_ne]
    simpa only [sub_zero] using (hvar_lim.sub hmu_sq_lim).congr fun m ↦ by
      rw [hv₀_eq m]; field_simp [(hFbar_pos (q₀ m)).ne', (hS_pos (q₀ m)).ne']
  let δ : ℝ := min 1 ((γ₂ / γ₁ - 1) / 2)
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (div_pos (sub_pos.mpr ((one_lt_div hγ₁).mpr hγlt)) two_pos)
  obtain ⟨K, hK_pos, hlyap_ev⟩ := lyapunov_moment_bound_cor1Influence hX0 hY0 hγ₁ hγlt hrvX hrvY
  have hv₀_ev : ∀ᶠ m in atTop, 0 < v₀ m := by
    filter_upwards [hW_lim.eventually (lt_mem_nhds hσ_sq_pos)] with m hWm
    have hc_pos : 0 < (Fbar (q₀ m) / S (q₀ m)) ^ 2 :=
      sq_pos_of_pos (div_pos (hFbar_pos _) (hS_pos _))
    exact pos_of_mul_pos_right hWm hc_pos.le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hv₀_ev.and (hq₀_top.eventually hlyap_ev))
  let φ : ℕ → ℕ := fun m ↦ φ₀ (m + M₀)
  let q : ℕ → ℝ := fun m ↦ q₀ (m + M₀)
  let x : ℕ → ℝ := fun m ↦ x₀ (m + M₀)
  let μ : ℕ → ℝ := fun m ↦ μ₀ (m + M₀)
  let v : ℕ → ℝ := fun m ↦ v₀ (m + M₀)
  let hshift : Tendsto (fun m : ℕ ↦ m + M₀) atTop atTop := tendsto_add_atTop_nat M₀
  have hφ_top : Tendsto φ atTop atTop := hφ₀_top.comp hshift
  have hq_top : Tendsto q atTop atTop := hq₀_top.comp hshift
  have hk_top_m : Tendsto (fun m ↦ (k (φ m) : ℝ)) atTop atTop := hk₀_top.comp hshift
  have hq_pos : ∀ m, 0 < q m := fun m ↦ hq₀_pos (m + M₀)
  have hq_cdf : ∀ m, 0 < cdf μX (q m) := fun m ↦ hq₀_cdf (m + M₀)
  have hv_pos : ∀ m, 0 < v m := fun m ↦ (hM₀ (m + M₀) (Nat.le_add_left M₀ m)).1
  have hlyap_all : ∀ m,
      Integrable (fun z ↦ |cor1Influence μX μY γ₁ (q m) z| ^ (2 + δ)) (observedXLaw μX μY) ∧
        ∫ z, |cor1Influence μX μY γ₁ (q m) z| ^ (2 + δ) ∂(observedXLaw μX μY) ≤
          K * (S (q m) / RSet (q m) ^ (1 + δ)) :=
    fun m ↦ (hM₀ (m + M₀) (Nat.le_add_left M₀ m)).2
  have hk_ge_two : ∀ m, 1 < k (φ m) := fun m ↦ (hgood₀ (m + M₀)).1.1
  have hk_ge_one : ∀ m, 1 ≤ k (φ m) := fun m ↦ (hk_ge_two m).le
  let Ωm : ℕ → Type := fun m ↦ Fin (k (φ m)) → ℝ
  let Pm : (m : ℕ) → Measure (Ωm m) := fun m ↦ Measure.pi fun _ : Fin (k (φ m)) ↦ ν (q m)
  let _ (m : ℕ) : IsProbabilityMeasure (Pm m) := by dsimp only [Pm]; infer_instance
  let Ym : (m : ℕ) → ℕ → Ωm m → ℝ := fun m j ω ↦
    if h : j < k (φ m) then cor1Influence μX μY γ₁ (q m) (ω ⟨j, h⟩) else 0
  have hindep_m (m : ℕ) : iIndepFun ((Finset.range (k (φ m))).restrict (Ym m)) (Pm m) := by
    have hpi : iIndepFun (fun (i : Fin (k (φ m))) (ω : Ωm m) ↦
        cor1Influence μX μY γ₁ (q m) (ω i)) (Pm m) :=
      iIndepFun_pi (fun _ ↦ (measurable_cor1Influence hX0 hY0 γ₁ (q m)).aemeasurable)
    let f : ↥(Finset.range (k (φ m))) → Fin (k (φ m)) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    refine (hpi.precomp hf).congr ?_
    intro j
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp only [Finset.restrict, Ym, f]
    rw [dite_eq_left (Finset.mem_range.mp j.2)]
  have hident_m (m : ℕ) (j : ℕ) (hj : j < k (φ m)) :
      IdentDistrib (Ym m j) (Ym m 0) (Pm m) (Pm m) := by
    have hj0 : 0 < k (φ m) := zero_lt_one.trans (hk_ge_two m)
    have hm_j : Measurable (Ym m j) := by
      have heq : Ym m j = fun ω ↦ cor1Influence μX μY γ₁ (q m) (ω ⟨j, hj⟩) := by
        funext ω; dsimp only [Ym]; rw [dite_eq_left hj]
      rw [heq]
      exact (measurable_cor1Influence hX0 hY0 γ₁ (q m)).comp (measurable_pi_apply _)
    have hm_0 : Measurable (Ym m 0) := by
      have heq : Ym m 0 = fun ω ↦ cor1Influence μX μY γ₁ (q m) (ω ⟨0, hj0⟩) := by
        funext ω; dsimp only [Ym]; rw [dite_eq_left hj0]
      rw [heq]
      exact (measurable_cor1Influence hX0 hY0 γ₁ (q m)).comp (measurable_pi_apply _)
    refine ⟨hm_j.aemeasurable, hm_0.aemeasurable, ?_⟩
    have hmap_j : (Pm m).map (Ym m j) = (ν (q m)).map (cor1Influence μX μY γ₁ (q m)) := by
      have heq : Ym m j = (cor1Influence μX μY γ₁ (q m)) ∘ (Function.eval ⟨j, hj⟩) := by
        funext ω; dsimp only [Ym, Function.comp_apply, Function.eval]; rw [dite_eq_left hj]
      dsimp only [Pm]
      rw [heq, ← Measure.map_map (measurable_cor1Influence hX0 hY0 γ₁ (q m))
        (measurable_pi_apply _),
        (measurePreserving_eval (fun _ : Fin (k (φ m)) ↦ ν (q m)) ⟨j, hj⟩).map_eq]
    have hmap_0 : (Pm m).map (Ym m 0) = (ν (q m)).map (cor1Influence μX μY γ₁ (q m)) := by
      have heq : Ym m 0 = (cor1Influence μX μY γ₁ (q m)) ∘ (Function.eval ⟨0, hj0⟩) := by
        funext ω; dsimp only [Ym, Function.comp_apply, Function.eval]; rw [dite_eq_left hj0]
      dsimp only [Pm]
      rw [heq, ← Measure.map_map (measurable_cor1Influence hX0 hY0 γ₁ (q m))
        (measurable_pi_apply _),
        (measurePreserving_eval (fun _ : Fin (k (φ m)) ↦ ν (q m)) ⟨0, hj0⟩).map_eq]
    rw [hmap_j, hmap_0]
  have hmp0 (m : ℕ) : MeasurePreserving (Function.eval ⟨0, zero_lt_one.trans (hk_ge_two m)⟩)
      (Pm m) (ν (q m)) := by
    dsimp only [Pm]; exact measurePreserving_eval _ _
  have hY0_eq (m : ℕ) : Ym m 0 = (cor1Influence μX μY γ₁ (q m)) ∘
      (Function.eval ⟨0, zero_lt_one.trans (hk_ge_two m)⟩) := by
    funext ω; dsimp only [Ym, Function.comp_apply, Function.eval]
    rw [dite_eq_left (zero_lt_one.trans (hk_ge_two m))]
  have hμ_m (m : ℕ) : ∫ ω, Ym m 0 ω ∂(Pm m) = μ m := by
    rw [hY0_eq m]
    dsimp only [μ, μ₀]
    rw [← (hmp0 m).map_eq]
    exact (integral_map
      (φ := Function.eval (⟨0, zero_lt_one.trans (hk_ge_two m)⟩ : Fin (k (φ m))))
      (measurable_pi_apply _).aemeasurable
      (measurable_cor1Influence hX0 hY0 γ₁ (q m)).aestronglyMeasurable).symm
  have hv_m (m : ℕ) : ∫ ω, (Ym m 0 ω - μ m) ^ 2 ∂(Pm m) = v m := by
    rw [hY0_eq m]
    dsimp only [Function.comp_apply, v, v₀]
    rw [← (hmp0 m).map_eq]
    exact (integral_map (μ := Pm m) (β := ℝ)
      (φ := Function.eval (⟨0, zero_lt_one.trans (hk_ge_two m)⟩ : Fin (k (φ m))))
      (measurable_pi_apply _).aemeasurable
      (((measurable_cor1Influence hX0 hY0 γ₁ (q m)).sub_const (μ m)).pow_const
        2).aestronglyMeasurable).symm
  have hint_m (m : ℕ) : Integrable (fun ω ↦ |Ym m 0 ω - μ m| ^ (2 + δ)) (Pm m) := by
    have hbase : Integrable (fun z ↦ |cor1Influence μX μY γ₁ (q m) z| ^ (2 + δ)) (ν (q m)) :=
      integrable_cond_Ioi_of_integrable (cdf_observedXLaw_lt_one hγ₁ hγ₂ hrvX hrvY (q m))
        (hlyap_all m).1
    have hcomp : Integrable (fun ω ↦ |Ym m 0 ω| ^ (2 + δ)) (Pm m) := by
      rw [show (fun ω ↦ |Ym m 0 ω| ^ (2 + δ)) =
          (fun z ↦ |cor1Influence μX μY γ₁ (q m) z| ^ (2 + δ)) ∘
            (Function.eval (⟨0, zero_lt_one.trans (hk_ge_two m)⟩ : Fin (k (φ m)))) by
          funext ω; rw [hY0_eq m]; rfl]
      exact (hmp0 m).integrable_comp_of_integrable hbase
    refine ((hcomp.add (integrable_const (|μ m| ^ (2 + δ)))).const_mul
      ((2 : ℝ) ^ (2 + δ))).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · rw [hY0_eq m]
      exact (((continuous_abs.measurable.comp
        ((measurable_cor1Influence hX0 hY0 γ₁ (q m)).sub_const (μ m))).pow_const _).comp
        (measurable_pi_apply _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact rpow_abs_sub_le (by positivity) (Ym m 0 ω) (μ m)
  have hW_m : Tendsto (fun m ↦ (Fbar (q m) / S (q m)) ^ 2 * v m) atTop (𝓝 σ_sq) :=
    hW_lim.comp hshift
  have hlyap_m : Tendsto (fun m ↦ (k (φ m) : ℝ) ^ (-δ / 2) * v m ^ (-(2 + δ) / 2) *
      ∫ ω, |Ym m 0 ω - μ m| ^ (2 + δ) ∂(Pm m)) atTop (𝓝 0) := by
    have hk_neg_lim : Tendsto (fun m ↦ (k (φ m) : ℝ) ^ (-δ / 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (half_pos hδ_pos)).comp hk_top_m).congr fun _ ↦ by
        dsimp only [Function.comp_apply]; rw [neg_div]
    have hRSC_lim : Tendsto (fun m ↦ Fbar (q m) / (S (q m) * RSet (q m))) atTop
        (𝓝 (harmonicTailIndex γ₁ γ₂ / γ₁)) := by
      have h1 := (tendsto_observedXSurvival_div_mul hγ₁ hγ₂ hrvX hrvY).comp hq_top
      have h2 := (tendsto_const_nhds (x := truncationProb μX μY)).div
        ((tendsto_cdf_atTop μX).comp hq_top) one_ne_zero
      have hlim := h1.mul h2
      rw [div_one, mul_right_comm, inv_mul_cancel₀ hp.ne', one_mul] at hlim
      refine hlim.congr' ?_
      filter_upwards with m
      dsimp only [Fbar, RSet, S, Function.comp_apply, Pi.div_apply]
      rw [riskSetProb_eq_mul_survivalFun hX0 hY0 (q m)]
      have hSY : 0 < survivalFun (cdf μY) (q m) :=
        survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY (q m)
      field_simp [(hS_pos (q m)).ne', hSY.ne', (hq_cdf m).ne', hp.ne']
    have hW_pow_lim : Tendsto (fun m ↦ ((Fbar (q m) / S (q m)) ^ 2 * v m) ^ (-(2 + δ) / 2))
        atTop (𝓝 (σ_sq ^ (-(2 + δ) / 2))) :=
      (ContinuousAt.rpow_const continuousAt_id (Or.inl hσ_sq_pos.ne')).tendsto.comp hW_m
    have hRSC_pow_lim : Tendsto (fun m ↦ (Fbar (q m) / (S (q m) * RSet (q m))) ^ (1 + δ))
        atTop (𝓝 ((harmonicTailIndex γ₁ γ₂ / γ₁) ^ (1 + δ))) := by
      have hpos : harmonicTailIndex γ₁ γ₂ / γ₁ ≠ 0 := by
        rw [harmonicTailIndex_apply]; positivity
      exact (ContinuousAt.rpow_const continuousAt_id (Or.inl hpos)).tendsto.comp hRSC_lim
    have hmu_v_lim : Tendsto (fun m ↦ |μ m| / Real.sqrt (v m)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun m ↦ (|μ m| / Real.sqrt (v m)) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m ↦ ((Fbar (q m) / S (q m)) ^ 2 * (μ m) ^ 2) /
            ((Fbar (q m) / S (q m)) ^ 2 * v m)) atTop (𝓝 (0 / σ_sq)) := by
          have hnum : Tendsto (fun m ↦ (Fbar (q m) / S (q m)) ^ 2 * (μ m) ^ 2) atTop (𝓝 0) := by
            have hnum0 : Tendsto (fun m ↦ (Fbar (q₀ m) / S (q₀ m)) ^ 2 * (μ₀ m) ^ 2)
                atTop (𝓝 0) := by
              have hsq0 : Tendsto (fun m ↦ (((S (q₀ m))⁻¹ * ∫ z, cor1Influence μX μY γ₁ (q₀ m) z
                  ∂(observedXLaw μX μY)) / A_F (1 / S (q₀ m))) ^ 2 * (A_F (1 / S (q₀ m))) ^ 2)
                  atTop (𝓝 ((1 / (1 - τ₁)) ^ 2 * 0 ^ 2)) :=
                (hbias_div_lim.pow 2).mul (hAF_lim_zero.pow 2)
              rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hsq0
              refine hsq0.congr' ?_
              filter_upwards [(h1S_top.comp hq₀_top).eventually hF.eventually_ne_zero]
                with m hAF_ne
              rw [hμ₀_eq m]
              dsimp only [Function.comp_apply] at hAF_ne
              field_simp [(hFbar_pos (q₀ m)).ne', (hS_pos (q₀ m)).ne', hAF_ne]
            exact hnum0.comp hshift
          exact hnum.div hW_m hσ_sq_pos.ne'
        rw [zero_div] at h1
        refine h1.congr' (Eventually.of_forall fun m ↦ ?_)
        dsimp only
        simp only [div_pow, sq_abs, Real.sq_sqrt (hv_pos m).le]
        field_simp [(hFbar_pos (q m)).ne', (hS_pos (q m)).ne', (hv_pos m).ne']
      rw [Metric.tendsto_nhds] at hsq ⊢
      intro η hη
      filter_upwards [hsq (η ^ 2) (sq_pos_of_pos hη)] with m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hm
      exact lt_of_pow_lt_pow_left₀ 2 hη.le hm
    have hterm1 : Tendsto (fun m ↦
        K * ((Fbar (q m) / S (q m)) ^ 2 * v m) ^ (-(2 + δ) / 2) *
          (k (φ m) : ℝ) ^ (-δ / 2) * (Fbar (q m) / (S (q m) * RSet (q m))) ^ (1 + δ))
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (((hW_pow_lim.const_mul K).mul hk_neg_lim).mul hRSC_pow_lim)
    have hterm2 : Tendsto (fun m ↦
        (k (φ m) : ℝ) ^ (-δ / 2) * (|μ m| / Real.sqrt (v m)) ^ (2 + δ)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun m ↦ mul_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (div_nonneg (abs_nonneg _)
          (Real.sqrt_nonneg _)) _)) ?_ hk_neg_lim
      filter_upwards [hmu_v_lim.eventually (gt_mem_nhds zero_lt_one)] with m hm1
      have hpow1 : (|μ m| / Real.sqrt (v m)) ^ (2 + δ) ≤ 1 :=
        Real.rpow_le_one (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hm1.le (by positivity)
      exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow1
    have h_rhs : Tendsto (fun m ↦ (2 : ℝ) ^ (2 + δ) *
        (K * ((Fbar (q m) / S (q m)) ^ 2 * v m) ^ (-(2 + δ) / 2) *
          (k (φ m) : ℝ) ^ (-δ / 2) * (Fbar (q m) / (S (q m) * RSet (q m))) ^ (1 + δ) +
        (k (φ m) : ℝ) ^ (-δ / 2) * (|μ m| / Real.sqrt (v m)) ^ (2 + δ))) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (hterm1.add hterm2).const_mul ((2 : ℝ) ^ (2 + δ))
    refine squeeze_zero' (Eventually.of_forall fun m ↦ mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (hv_pos m).le _))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) ?_ h_rhs
    refine Eventually.of_forall fun m ↦ ?_
    have h_split : ∫ ω, |Ym m 0 ω - μ m| ^ (2 + δ) ∂(Pm m) ≤
        (2 : ℝ) ^ (2 + δ) *
          ((∫ ω, |Ym m 0 ω| ^ (2 + δ) ∂(Pm m)) + |μ m| ^ (2 + δ)) := by
      have hbase : Integrable (fun z ↦ |cor1Influence μX μY γ₁ (q m) z| ^ (2 + δ)) (ν (q m)) :=
        integrable_cond_Ioi_of_integrable (cdf_observedXLaw_lt_one hγ₁ hγ₂ hrvX hrvY (q m))
          (hlyap_all m).1
      have hcomp : Integrable (fun ω ↦ |Ym m 0 ω| ^ (2 + δ)) (Pm m) := by
        rw [show (fun ω ↦ |Ym m 0 ω| ^ (2 + δ)) =
            (fun z ↦ |cor1Influence μX μY γ₁ (q m) z| ^ (2 + δ)) ∘
              (Function.eval (⟨0, zero_lt_one.trans (hk_ge_two m)⟩ : Fin (k (φ m)))) by
            funext ω; rw [hY0_eq m]; rfl]
        exact (hmp0 m).integrable_comp_of_integrable hbase
      have hint_rhs : Integrable (fun ω ↦ (2 : ℝ) ^ (2 + δ) *
          (|Ym m 0 ω| ^ (2 + δ) + |μ m| ^ (2 + δ))) (Pm m) :=
        (hcomp.add (integrable_const _)).const_mul _
      have hle := integral_mono (hint_m m) hint_rhs fun ω ↦
        rpow_abs_sub_le (by positivity) (Ym m 0 ω) (μ m)
      rw [integral_const_mul, integral_add hcomp (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul] at hle
      exact hle
    have h_first : ∫ ω, |Ym m 0 ω| ^ (2 + δ) ∂(Pm m) ≤
        (Fbar (q m))⁻¹ * (K * (S (q m) / RSet (q m) ^ (1 + δ))) := by
      have h1 : ∫ ω, |Ym m 0 ω| ^ (2 + δ) ∂(Pm m) =
          ∫ z, |cor1Influence μX μY γ₁ (q m) z| ^ (2 + δ) ∂(ν (q m)) := by
        rw [hY0_eq m, ← (hmp0 m).map_eq]
        exact (integral_map (μ := Pm m) (β := ℝ)
          (φ := Function.eval (⟨0, zero_lt_one.trans (hk_ge_two m)⟩ : Fin (k (φ m))))
          (measurable_pi_apply _).aemeasurable
          ((continuous_abs.measurable.comp
            (measurable_cor1Influence hX0 hY0 γ₁ (q m))).pow_const
              (2 + δ)).aestronglyMeasurable).symm
      have h2 : ∫ z, |cor1Influence μX μY γ₁ (q m) z| ^ (2 + δ) ∂(ν (q m)) =
          (Fbar (q m))⁻¹ * ∫ z, |cor1Influence μX μY γ₁ (q m) z| ^ (2 + δ)
            ∂(observedXLaw μX μY) := by
        dsimp only [ν, Fbar]
        rw [integral_cond_Ioi_eq_of_eqOn_Iic (fun w hw ↦ by
            rw [cor1Influence_apply, ite_eq_right (not_lt.mpr hw), abs_zero,
              Real.zero_rpow (by positivity)]),
          ← survivalFun_observedXLaw_eq hp (q m), survivalFun_apply]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (hlyap_all m).2 (inv_nonneg.mpr (hFbar_pos _).le)
    have h_mul1 : (k (φ m) : ℝ) ^ (-δ / 2) * v m ^ (-(2 + δ) / 2) *
          ((Fbar (q m))⁻¹ * (K * (S (q m) / RSet (q m) ^ (1 + δ)))) =
        K * ((Fbar (q m) / S (q m)) ^ 2 * v m) ^ (-(2 + δ) / 2) *
          (k (φ m) : ℝ) ^ (-δ / 2) * (Fbar (q m) / (S (q m) * RSet (q m))) ^ (1 + δ) := by
      have hFb := hFbar_pos (q m)
      have hSm := hS_pos (q m)
      have hRm : 0 < RSet (q m) := by
        dsimp only [RSet]; rw [riskSetProb_eq_mul_survivalFun hX0 hY0 (q m)]
        exact mul_pos (mul_pos (inv_pos.mpr hp) (hq_cdf m))
          (survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY (q m))
      have hvm := hv_pos m
      have hratio_pos : 0 < Fbar (q m) / S (q m) := div_pos hFb hSm
      have hW_pos : 0 < (Fbar (q m) / S (q m)) ^ 2 * v m := mul_pos (sq_pos_of_pos hratio_pos) hvm
      have hv_split : v m ^ (-(2 + δ) / 2) =
          ((Fbar (q m) / S (q m)) ^ 2 * v m) ^ (-(2 + δ) / 2) *
            (Fbar (q m) / S (q m)) ^ (2 + δ) := by
        have h_eq : ((Fbar (q m) / S (q m)) ^ 2 * v m) ^ (-(2 + δ) / 2) =
            (Fbar (q m) / S (q m)) ^ (-(2 + δ)) * v m ^ (-(2 + δ) / 2) := by
          rw [Real.mul_rpow (sq_nonneg _) hvm.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hratio_pos.le]
          congr 2; ring
        rw [h_eq, mul_right_comm, ← Real.rpow_add hratio_pos, neg_add_cancel, Real.rpow_zero,
          one_mul]
      rw [hv_split]
      have h_alg : (Fbar (q m) / S (q m)) ^ (2 + δ) * (Fbar (q m))⁻¹ *
            (S (q m) / RSet (q m) ^ (1 + δ)) =
          (Fbar (q m) / (S (q m) * RSet (q m))) ^ (1 + δ) := by
        rw [Real.div_rpow hFb.le hSm.le, Real.div_rpow hFb.le (mul_pos hSm hRm).le,
          Real.mul_rpow hSm.le hRm.le]
        have hF_add : Fbar (q m) ^ (2 + δ) * (Fbar (q m))⁻¹ = Fbar (q m) ^ (1 + δ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hFb]; congr 1; ring
        have hS_add : S (q m) ^ (2 + δ) = S (q m) * S (q m) ^ (1 + δ) := by
          conv_lhs =>
            rw [show (2 + δ : ℝ) = 1 + (1 + δ) by ring, Real.rpow_add hSm, Real.rpow_one]
        calc Fbar (q m) ^ (2 + δ) / S (q m) ^ (2 + δ) * (Fbar (q m))⁻¹ *
              (S (q m) / RSet (q m) ^ (1 + δ))
            = (Fbar (q m) ^ (2 + δ) * (Fbar (q m))⁻¹) *
                (S (q m) / S (q m) ^ (2 + δ)) / RSet (q m) ^ (1 + δ) := by ring
          _ = Fbar (q m) ^ (1 + δ) * (S (q m) / (S (q m) * S (q m) ^ (1 + δ))) /
                RSet (q m) ^ (1 + δ) := by rw [hF_add, hS_add]
          _ = Fbar (q m) ^ (1 + δ) / (S (q m) ^ (1 + δ) * RSet (q m) ^ (1 + δ)) := by
              field_simp [hSm.ne', (Real.rpow_pos_of_pos hRm (1 + δ)).ne']
      calc (k (φ m) : ℝ) ^ (-δ / 2) * (((Fbar (q m) / S (q m)) ^ 2 * v m) ^ (-(2 + δ) / 2) *
            (Fbar (q m) / S (q m)) ^ (2 + δ)) *
            ((Fbar (q m))⁻¹ * (K * (S (q m) / RSet (q m) ^ (1 + δ))))
          = K * ((Fbar (q m) / S (q m)) ^ 2 * v m) ^ (-(2 + δ) / 2) *
              (k (φ m) : ℝ) ^ (-δ / 2) *
              ((Fbar (q m) / S (q m)) ^ (2 + δ) * (Fbar (q m))⁻¹ *
                (S (q m) / RSet (q m) ^ (1 + δ))) := by ring
        _ = K * ((Fbar (q m) / S (q m)) ^ 2 * v m) ^ (-(2 + δ) / 2) *
              (k (φ m) : ℝ) ^ (-δ / 2) * (Fbar (q m) / (S (q m) * RSet (q m))) ^ (1 + δ) := by
          rw [h_alg]
    have h_mul2 : v m ^ (-(2 + δ) / 2) * |μ m| ^ (2 + δ) =
        (|μ m| / Real.sqrt (v m)) ^ (2 + δ) := by
      have hvm := hv_pos m
      rw [Real.div_rpow (abs_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hvm.le]
      conv_rhs => rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg hvm.le]
      congr 2; ring
    have hpref_nn : 0 ≤ (k (φ m) : ℝ) ^ (-δ / 2) * v m ^ (-(2 + δ) / 2) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (hv_pos m).le _)
    calc (k (φ m) : ℝ) ^ (-δ / 2) * v m ^ (-(2 + δ) / 2) *
          ∫ ω, |Ym m 0 ω - μ m| ^ (2 + δ) ∂(Pm m)
        ≤ (k (φ m) : ℝ) ^ (-δ / 2) * v m ^ (-(2 + δ) / 2) *
            ((2 : ℝ) ^ (2 + δ) *
              ((∫ ω, |Ym m 0 ω| ^ (2 + δ) ∂(Pm m)) + |μ m| ^ (2 + δ))) :=
          mul_le_mul_of_nonneg_left h_split hpref_nn
      _ ≤ (k (φ m) : ℝ) ^ (-δ / 2) * v m ^ (-(2 + δ) / 2) *
            ((2 : ℝ) ^ (2 + δ) *
              ((Fbar (q m))⁻¹ * (K * (S (q m) / RSet (q m) ^ (1 + δ))) + |μ m| ^ (2 + δ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (add_le_add h_first le_rfl) (Real.rpow_nonneg zero_le_two _)) hpref_nn
      _ = (2 : ℝ) ^ (2 + δ) *
            ((k (φ m) : ℝ) ^ (-δ / 2) * v m ^ (-(2 + δ) / 2) *
              ((Fbar (q m))⁻¹ * (K * (S (q m) / RSet (q m) ^ (1 + δ)))) +
              (k (φ m) : ℝ) ^ (-δ / 2) * (v m ^ (-(2 + δ) / 2) * |μ m| ^ (2 + δ))) := by ring
      _ = (2 : ℝ) ^ (2 + δ) *
            (K * ((Fbar (q m) / S (q m)) ^ 2 * v m) ^ (-(2 + δ) / 2) *
              (k (φ m) : ℝ) ^ (-δ / 2) * (Fbar (q m) / (S (q m) * RSet (q m))) ^ (1 + δ) +
            (k (φ m) : ℝ) ^ (-δ / 2) * (|μ m| / Real.sqrt (v m)) ^ (2 + δ)) := by
          rw [h_mul1, h_mul2]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub_of_lyapunov
    (fun m ↦ hk_ge_one m) hδ_pos hindep_m hident_m hμ_m hv_m hv_pos hint_m hlyap_m
    (HasLaw.id (μ := gaussianReal 0 1))
  let σ_m : ℕ → ℝ := fun m ↦ s (φ m) * Real.sqrt ((k (φ m) : ℝ) * v m)
  let b_m : ℕ → ℝ := fun m ↦ s (φ m) * (k (φ m) : ℝ) * μ m
  have hσ_lim : Tendsto σ_m atTop (𝓝 (Real.sqrt σ_sq)) := by
    have hsq : Tendsto (fun m ↦ (σ_m m) ^ 2) atTop (𝓝 σ_sq) := by
      have hprod := (hW_m.mul ((hS₀_ratio.comp hshift).pow 2)).mul
        ((hFbar₀_ratio.comp hshift).pow 2)
      simp only [one_pow, mul_one] at hprod
      refine hprod.congr' (Eventually.of_forall fun m ↦ ?_)
      have hk0 : (k (φ m) : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (hk_ge_two m)).ne'
      have hn0 : (φ m : ℝ) ≠ 0 := by
        exact_mod_cast ((zero_lt_one.trans (hk_ge_two m)).trans (hgood₀ (m + M₀)).1.2).ne'
      dsimp only [σ_m, s, Function.comp_apply, φ, q]
      simp only [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hv_pos m).le)]
      field_simp [(hFbar_pos (q₀ (m + M₀))).ne', (hS_pos (q₀ (m + M₀))).ne',
        (hS_pos (a (φ₀ (m + M₀)))).ne', hk0, hn0]
    have hsqrt := hsq.sqrt
    refine hsqrt.congr fun m ↦ ?_
    have hnn : 0 ≤ σ_m m := mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hS_pos _).le)) (Real.sqrt_nonneg _)
    exact Real.sqrt_sq hnn
  have hb_lim : Tendsto b_m atTop (𝓝 b₀) := by
    have ha_ne_lim : Tendsto (fun m ↦ A_F (1 / S (a (φ₀ m))) / A₀ ((φ₀ m : ℝ) / k (φ₀ m)))
        atTop (𝓝 1) := by
      have hAF_ne : ∀ᶠ x in atTop, A_F (1 / S x) ≠ 0 :=
        hS_so.eventually_ne_zero.mono fun x hx h0 ↦ hx (by rw [h0, zero_div])
      have hAe := (isEquivalent_iff_tendsto_one
        ((tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY).eventually hAF_ne)).mp hA₀
      have hinv := (hAe.inv₀ one_ne_zero).comp hu₀_top
      rw [inv_one] at hinv
      exact hinv.congr fun m ↦ by
        dsimp only [Function.comp_apply, Pi.div_apply, a, tQ]; rw [inv_div]
    have hcomb := (((((hFbar₀_ratio.comp hshift).mul (hS₀_ratio.comp hshift)).mul
      (hA₀_lim.comp hφ_top)).mul (ha_ne_lim.comp hshift)).mul (hAF₀_ratio.comp hshift)).mul
      (hbias_div_lim.comp hshift)
    simp only [one_mul, mul_one, mul_one_div] at hcomb
    refine hcomb.congr' ?_
    have hAF_ne : ∀ᶠ x in atTop, A_F (1 / S x) ≠ 0 :=
      hS_so.eventually_ne_zero.mono fun x hx h0 ↦ hx (by rw [h0, zero_div])
    have hA0_ne : ∀ᶠ t in atTop, A₀ t ≠ 0 := by
      have hAe := (isEquivalent_iff_tendsto_one
        ((tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY).eventually hAF_ne)).mp hA₀
      exact (hAe.eventually (lt_mem_nhds zero_lt_one)).mono fun t hpos h0 ↦ by
        rw [Pi.div_apply, h0, zero_div] at hpos; exact lt_irrefl 0 hpos
    filter_upwards [(hnk_top.comp hφ_top).eventually hA0_ne,
      ha₀_top.comp hshift |>.eventually hAF_ne, hq_top.eventually hAF_ne] with m hA0m hAFam hAFqm
    have hk0 : (k (φ m) : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (hk_ge_two m)).ne'
    have hn0 : (φ m : ℝ) ≠ 0 := by
      exact_mod_cast ((zero_lt_one.trans (hk_ge_two m)).trans (hgood₀ (m + M₀)).1.2).ne'
    have hμeq : μ m = (Fbar (q m))⁻¹ * ∫ z, cor1Influence μX μY γ₁ (q m) z
        ∂(observedXLaw μX μY) := hμ₀_eq (m + M₀)
    dsimp only [Function.comp_apply, φ] at hA0m hk0 hn0
    dsimp only [b_m, s, Function.comp_apply, a, φ, q, μ] at hAFam hAFqm ⊢
    dsimp only [μ, q] at hμeq
    rw [hμeq]
    field_simp [hk0, hn0, (hFbar_pos (q₀ (m + M₀))).ne', (hS_pos (q₀ (m + M₀))).ne',
      (hS_pos (tQ ((φ₀ (m + M₀) : ℝ) / k (φ₀ (m + M₀))))).ne', hA0m, hAFam, hAFqm]
  let S_cond : (m : ℕ) → Ωm m → ℝ := fun m ω ↦
    s (φ m) * ∑ i : Fin (k (φ m)), cor1Influence μX μY γ₁ (q m) (ω i)
  have hS_cond_eq (m : ℕ) (ω : Ωm m) :
      S_cond m ω =
        σ_m m * ((Real.sqrt ((k (φ m) : ℝ) * v m))⁻¹ *
          ∑ j ∈ Finset.range (k (φ m)), (Ym m j ω - μ m)) + b_m m := by
    have hsum_eq : ∑ i : Fin (k (φ m)), cor1Influence μX μY γ₁ (q m) (ω i) =
        ∑ j ∈ Finset.range (k (φ m)), Ym m j ω := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Ym]; rw [dite_eq_left i.isLt]
    have hsplit : ∑ j ∈ Finset.range (k (φ m)), Ym m j ω =
        (∑ j ∈ Finset.range (k (φ m)), (Ym m j ω - μ m)) + (k (φ m) : ℝ) * μ m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sub_add_cancel]
    have hsq_ne : Real.sqrt ((k (φ m) : ℝ) * v m) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (hk_ge_one m)) (hv_pos m))).ne'
    dsimp only [S_cond, σ_m, b_m]
    rw [hsum_eq, hsplit, mul_add]
    congr 1
    · field_simp [hsq_ne]
    · ring
  have hSlutsky : TendstoInDistribution S_cond atTop
      (fun z ↦ Real.sqrt σ_sq * z + b₀) Pm (gaussianReal 0 1) := by
    have hpair : Tendsto (fun m ↦ (σ_m m, b_m m)) atTop (𝓝 (Real.sqrt σ_sq, b₀)) :=
      hσ_lim.prodMk_nhds hb_lim
    have hres := hclt.continuous_comp_prodMk_of_tendsto_measure_dist_ge (E' := ℝ × ℝ) (F := ℝ)
      (W := fun m _ ↦ (σ_m m, b_m m)) (c := (Real.sqrt σ_sq, b₀))
      (g := fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 * p.1 + p.2.2) (by fun_prop)
      (fun _ ↦ aemeasurable_const) fun η hη ↦
        tendsto_measureReal_dist_ge_of_eventually_lt_ts <|
          (hpair.eventually (Metric.ball_mem_nhds _ hη)).mono fun _ hm _ ↦ hm
    exact hres.congr (fun m ↦ Eventually.of_forall fun ω ↦ (hS_cond_eq m ω).symm)
      EventuallyEq.rfl
  have hZ_law : HasLaw (fun z : ℝ ↦ Real.sqrt σ_sq * z + b₀)
      (gaussianReal b₀ σ_nn) (gaussianReal 0 1) := by
    have h1 := gaussianReal_add_const
      (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (Real.sqrt σ_sq)) b₀
    have hv_eq : NNReal.mk ((Real.sqrt σ_sq) ^ 2) (sq_nonneg _) * 1 = σ_nn :=
      NNReal.eq (by simp [σ_nn, Real.sq_sqrt hσ_sq_pos.le])
    rwa [mul_zero, zero_add, hv_eq] at h1
  have hS_cond_aem (m : ℕ) : AEMeasurable (S_cond m) (Pm m) :=
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_cor1Influence hX0 hY0 γ₁ (q m)).comp (measurable_pi_apply i))).aemeasurable
  have hPolya := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (show σ_nn ≠ 0 from fun h ↦ hσ_sq_pos.ne' (congrArg NNReal.toReal h))
    hS_cond_aem hZ_law).mp hSlutsky
  obtain ⟨m, hm⟩ := (hPolya.eventually (gt_mem_nhds hε)).exists
  have hbdd := bddAbove_range_abs_measureReal_le_sub (Pm m) (gaussianReal b₀ σ_nn) (S_cond m) id
  have h_le_sSup : |cond_cdf (φ m) (q m) (x m) - G (x m)| ≤
      sSup (Set.range fun y : ℝ ↦ |(Pm m).real {ω | S_cond m ω ≤ y} - G y|) := by
    have hpt : |cond_cdf (φ m) (q m) (x m) - G (x m)| =
        |(Pm m).real {ω | S_cond m ω ≤ x m} - G (x m)| := rfl
    rw [hpt]
    refine le_csSup ?_ ⟨x m, rfl⟩
    simpa only [G, cdf_eq_real, Set.Iic_def, id_eq] using hbdd
  exact not_lt_of_ge (hx₀_bad (m + M₀)) (h_le_sSup.trans_lt hm)

/-! ### 4. Main Theorem: Conditional-Threshold CLT for the Truncated Hill Influence Sum -/

/-- Conditional-threshold asymptotic normality of the truncated Hill influence sum: under the
second-order regular variation condition on $\mathbb{U}_{\mathbf{F}}$, regular variation of
$\overline{\mathbf{G}}$ with $0 < \gamma_1 < \gamma_2$, and $\sqrt{k_n} A_0(n/k_n) \to \lambda$,
\[
  \frac{\sqrt{k_n}}{n \overline{\mathbf{F}}(\mathbb{U}_F(n/k_n))}
  \sum_{j=0}^{n-1} \psi_{X_{n-k:n}}(X_j)
  \xrightarrow{d} \mathcal{N}\!\left(\frac{\lambda}{1 - \tau_1},\, \sigma^2\right).
\] -/
theorem tendstoInDistribution_cor1Influence_sum_scaled
    {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ : ℝ} {A_F : ℝ → ℝ}
    {k : ℕ → ℕ} {A₀ : ℝ → ℝ} {lam : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hγ₁ : 0 < γ₁) (hγlt : γ₁ < γ₂) (hτ₁ : τ₁ < 0)
    (hAF_meas : Measurable A_F)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hA₀ : A₀ ~[atTop] fun t ↦
      A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t)))
    (hA₀_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n)) atTop (𝓝 lam))
    [IsProbabilityMeasure P]
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) :
    TendstoInDistribution
      (fun n ω ↦
        (Real.sqrt (k n) /
          ((n : ℝ) *
            survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) ((n : ℝ) / k n)))) *
          ∑ j ∈ Finset.range n,
            cor1Influence μX μY γ₁ (thresholdOrderStat X n (k n) ω) (X j ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal (lam / (1 - τ₁))
        (NNReal.mk (asymptoticVariance γ₁ γ₂) (asymptoticVariance_pos hγ₁ hγlt).le)) := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγlt
  have hrvX := isRegularlyVarying_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let _ : IsProbabilityMeasure (observedXLaw μX μY) := isProbabilityMeasure_observedXLaw hp
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  have hφ_meas : Measurable (Function.uncurry (cor1Influence μX μY γ₁)) :=
    measurable_uncurry_cor1Influence hX0 hY0 γ₁
  let S : ℝ → ℝ := survivalFun (cdf μX)
  let tQ : ℝ → ℝ := tailQuantile (observedXLaw μX μY)
  let a : ℕ → ℝ := fun n ↦ tQ ((n : ℝ) / k n)
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (k n) / ((n : ℝ) * S (a n))
  let δ_br : ℕ → ℝ := fun n ↦ (k n : ℝ) ^ (-(1 / 4 : ℝ))
  let A : ℕ → Set ℝ := fun n ↦
    Ico (tQ ((n : ℝ) / ((1 + δ_br n) * k n))) (tQ ((n : ℝ) / ((1 - δ_br n) * k n)))
  let Sn : ℕ → Ω → ℝ := fun n ω ↦
    s n * ∑ j ∈ Finset.range n, cor1Influence μX μY γ₁ (thresholdOrderStat X n (k n) ω) (X j ω)
  let σ_sq : ℝ := asymptoticVariance γ₁ γ₂
  have hσ_sq_pos : 0 < σ_sq := asymptoticVariance_pos hγ₁ hγlt
  let σ_nn : ℝ≥0 := NNReal.mk σ_sq hσ_sq_pos.le
  let b₀ : ℝ := lam / (1 - τ₁)
  let G : ℝ → ℝ := cdf (gaussianReal b₀ σ_nn)
  have hSn_aem : ∀ n, AEMeasurable (Sn n) P := fun n ↦
    (measurable_const.mul (Finset.measurable_sum (Finset.range n) fun j _ ↦
      hφ_meas.comp ((measurable_thresholdOrderStat (fun i ↦ (hmeas i).1) n (k n)).prodMk
        (hmeas j).1))).aemeasurable
  change TendstoInDistribution Sn atTop id (fun _ ↦ P) (gaussianReal b₀ σ_nn)
  rw [tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (show σ_nn ≠ 0 from fun h ↦ hσ_sq_pos.ne' (congrArg NNReal.toReal h)) hSn_aem HasLaw.id]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_br := tendsto_prob_not_shrinking_bracket hrvY hmeas hindep hlaw hkn hk_top hkn_zero
  have h_unif := eventually_forall_mem_Ico_abs_cond_cdf_sub_lt hX0 hY0 hγ₁ hγlt hτ₁ hAF_meas hF
    hrvY hkn hk_top hkn_zero hA₀ hA₀_lim (by positivity : 0 < ε / 4)
  have hindX : iIndepFun X P := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hidentX (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(hmeas j).1.aemeasurable, (hmeas 0).1.aemeasurable, by
      rw [(hasLaw_X_ts hmeas hlaw j).map_eq, (hasLaw_X_ts hmeas hlaw 0).map_eq]⟩
  have hlaw0 : P.map (X 0) = observedXLaw μX μY := (hasLaw_X_ts hmeas hlaw 0).map_eq
  let _ : NullSingletonClass (P.map (X 0)) := hlaw0.symm ▸ ‹_›
  filter_upwards [hkn, h_br.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)), h_unif]
    with n hn hbr_lt h_unif_n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ?_]
  swap
  · have hbdd := bddAbove_range_abs_measureReal_le_sub P (gaussianReal b₀ σ_nn) (Sn n) id
    exact (abs_nonneg _).trans
      (le_csSup (by simpa only [G, cdf_eq_real, Set.Iic_def, id_eq] using hbdd) ⟨0, rfl⟩)
  let Tn : Ω → ℝ := thresholdOrderStat X n (k n)
  let Un : Ω → Fin (k n) → ℝ := upperOrderStats X n (k n)
  let Sn' : Ω → ℝ := fun ω ↦ s n * ∑ i : Fin (k n), cor1Influence μX μY γ₁ (Tn ω) (Un ω i)
  have hS_pos_a : 0 < S (a n) := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX (a n)
  have hs_pos : 0 < s n := div_pos
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (zero_lt_one.trans hn.1)))
    (mul_pos (Nat.cast_pos.mpr ((zero_lt_one.trans hn.1).trans hn.2)) hS_pos_a)
  have hSn_ae : Sn n =ᵐ[P] Sn' :=
    (ae_injOn_sample_X hmeas hindep hlaw n).mono fun ω hω ↦ by
      dsimp only [Sn, Sn', Tn, Un]
      rw [sum_cor1Influence_eq_sum_upperOrderStats μX μY γ₁ X hn.2 ω hω]
  let cond_cdf : ℝ → ℝ → ℝ := fun q x ↦
    (Measure.pi fun _ : Fin (k n) ↦ cond (observedXLaw μX μY) (Ioi q)).real
      {y : Fin (k n) → ℝ | s n * ∑ i : Fin (k n), cor1Influence μX μY γ₁ q (y i) ≤ x}
  have h_pt (x : ℝ) : |P.real {ω | Sn n ω ≤ x} - G x| ≤ 3 * (ε / 4) := by
    have h_ae_set : P.real {ω | Sn n ω ≤ x} = P.real {ω | Sn' ω ≤ x} := by
      have hnull : P {ω | ¬ Sn n ω = Sn' ω} = 0 := ae_iff.mp hSn_ae
      exact measureReal_congr (ae_eq_set.mpr
        ⟨measure_mono_null (s := {ω | Sn n ω ≤ x} \ {ω | Sn' ω ≤ x})
            (t := {ω | ¬ Sn n ω = Sn' ω})
            (fun ω h heq ↦ h.2 (show Sn' ω ≤ x from heq ▸ h.1)) hnull,
         measure_mono_null (s := {ω | Sn' ω ≤ x} \ {ω | Sn n ω ≤ x})
            (t := {ω | ¬ Sn n ω = Sn' ω})
            (fun ω h heq ↦ h.2 (show Sn n ω ≤ x from heq.symm ▸ h.1)) hnull⟩)
    let B₁ : Set Ω := {ω | Tn ω ∈ A n ∧ Sn' ω ≤ x}
    let B₂ : Set Ω := {ω | Tn ω ∉ A n}
    have h_sub1 : B₁ ⊆ {ω | Sn' ω ≤ x} := fun _ h ↦ h.2
    have h_sub2 : {ω | Sn' ω ≤ x} ⊆ B₁ ∪ B₂ := fun ω h ↦
      (em (Tn ω ∈ A n)).elim (fun hA ↦ Or.inl ⟨hA, h⟩) (fun hA ↦ Or.inr hA)
    have hB₁_le : P.real B₁ ≤ P.real {ω | Sn' ω ≤ x} :=
      measureReal_mono h_sub1 (measure_ne_top P _)
    have h_le_B₁ : P.real {ω | Sn' ω ≤ x} ≤ P.real B₁ + P.real B₂ :=
      (measureReal_mono h_sub2 (measure_ne_top P _)).trans (measureReal_union_le B₁ B₂)
    have h_diff1 : |P.real {ω | Sn' ω ≤ x} - P.real B₁| ≤ P.real B₂ :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hB₁_int : P.real B₁ = ∫ q in A n, cond_cdf q x ∂(P.map Tn) := by
      have hB₁_eq : B₁ = {ω | Tn ω ∈ A n ∧
          (∑ i : Fin (k n), cor1Influence μX μY γ₁ (Tn ω) (Un ω i)) ∈ Iic (x / s n)} := by
        ext ω; simp only [B₁, Sn', mem_ofPred_eq, mem_Iic, mul_comm (s n), ← le_div_iff₀ hs_pos]
      have hA_lt : A n ⊆ {q | cdf (P.map (X 0)) q < 1} := fun q _ ↦ by
        rw [hlaw0]; exact cdf_observedXLaw_lt_one hγ₁ hγ₂ hrvX hrvY q
      rw [hB₁_eq]
      have hdis := measureReal_threshold_and_sum_upperOrderStats_eq_integral hindX hidentX
        (fun j ↦ (hmeas j).1) hn.2 measurableSet_Ico hA_lt hφ_meas
        (C := Iic (x / s n)) measurableSet_Iic
      refine hdis.trans (setIntegral_congr_fun measurableSet_Ico fun q _ ↦ ?_)
      congr 1
      · simp only [hlaw0]
      · ext y; simp only [mem_ofPred_eq, mem_Iic, mul_comm (s n), ← le_div_iff₀ hs_pos]
    let _ : IsProbabilityMeasure (P.map Tn) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_thresholdOrderStat (fun i ↦ (hmeas i).1) n (k n)).aemeasurable).mpr
        inferInstance
    have hG_split : G x = (∫ _ in A n, G x ∂(P.map Tn)) + (∫ _ in (A n)ᶜ, G x ∂(P.map Tn)) := by
      rw [integral_add_compl measurableSet_Ico (integrable_const (G x)), integral_const,
        probReal_univ, one_smul]
    have hG_compl_nn : 0 ≤ ∫ _ in (A n)ᶜ, G x ∂(P.map Tn) :=
      setIntegral_nonneg measurableSet_Ico.compl fun _ _ ↦ cdf_nonneg _ _
    have hG_compl_le : ∫ _ in (A n)ᶜ, G x ∂(P.map Tn) ≤ P.real B₂ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def, Measure.map_apply
        (measurable_thresholdOrderStat (fun i ↦ (hmeas i).1) n (k n)) measurableSet_Ico.compl,
        ← Measure.real_def]
      exact mul_le_of_le_one_left measureReal_nonneg (cdf_le_one _ _)
    have hcond_meas : Measurable (fun q ↦ cond_cdf q x) :=
      measurable_cond_pi_le (k n) hφ_meas (s n) x
    let _ (q : ℝ) : IsProbabilityMeasure (cond (observedXLaw μX μY) (Ioi q)) :=
      isProbabilityMeasure_cond_Ioi (cdf_observedXLaw_lt_one hγ₁ hγ₂ hrvX hrvY q)
    have hcond_int : IntegrableOn (fun q ↦ cond_cdf q x) (A n) (P.map Tn) :=
      (Integrable.of_mem_Icc (0 : ℝ) 1 hcond_meas.aemeasurable
        (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)).integrableOn
    have h_int_err : |∫ q in A n, (cond_cdf q x - G x) ∂(P.map Tn)| ≤ ε / 4 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h_mono : ∫ q in A n, ‖cond_cdf q x - G x‖ ∂(P.map Tn) ≤
          ∫ _ in A n, (ε / 4) ∂(P.map Tn) :=
        setIntegral_mono_on
          (hcond_int.sub (integrableOn_const (C := G x) (hs := measure_ne_top _ _))).norm
          (integrableOn_const (C := ε / 4) (hs := measure_ne_top _ _)) measurableSet_Ico
          fun q hq ↦ by rw [Real.norm_eq_abs]; exact (h_unif_n q hq x).le
      refine h_mono.trans ?_
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) measureReal_le_one
    have h_diff2 : |P.real B₁ - G x| ≤ ε / 4 + P.real B₂ := by
      rw [hB₁_int, hG_split, sub_add_eq_sub_sub,
        ← integral_sub hcond_int (integrableOn_const (C := G x) (hs := measure_ne_top _ _))]
      have htri2 := abs_sub_le (∫ q in A n, (cond_cdf q x - G x) ∂(P.map Tn)) 0
        (∫ _ in (A n)ᶜ, G x ∂(P.map Tn))
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hG_compl_nn] at htri2
      exact htri2.trans (add_le_add h_int_err hG_compl_le)
    rw [h_ae_set]
    have htri := abs_sub_le (P.real {ω | Sn' ω ≤ x}) (P.real B₁) (G x)
    linarith [hbr_lt]
  have hsup :
      sSup (Set.range fun x : ℝ ↦ |P.real {ω | Sn n ω ≤ x} - G x|) ≤ 3 * (ε / 4) :=
    csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ by subst hx; exact h_pt x
  exact hsup.trans_lt (by linarith)

end Papers.arxiv_1507_01548
