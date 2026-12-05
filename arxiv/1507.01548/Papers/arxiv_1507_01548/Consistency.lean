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

public import Papers.arxiv_1507_01548.EmpiricalRisk

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Weak Consistency of the Truncated Hill Estimator (Theorem 2, Part 1)

Proves weak consistency $\widehat{\gamma}_1 \xrightarrow{\mathbf{P}} \gamma_1$ of the truncated
Hill estimator (`arXiv:1507.01548`, Section 3, `\label{Theorem2}`, Part 1) under regular variation
with $0 < \gamma_1 < \gamma_2$, $k_n \to \infty$, and $k_n / n \to 0$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1507.01548».tendsto_tailQuantile_scaled_atTop`,
  `Papers.«arxiv-1507.01548».tailQuantile_scaled_eventually_le`,
  `Papers.«arxiv-1507.01548».tendsto_prob_not_bracket`,
  `Papers.«arxiv-1507.01548».tendsto_survivalFun_tailQuantile_ratio`: intermediate threshold
  brackets and quantile ratios.
- `Papers.«arxiv-1507.01548».integrableOn_Ioi_inv_riskSetProb_mul_both`,
  `Papers.«arxiv-1507.01548».tendsto_n_mul_survivalFun_mul_riskSetProb`,
  `Papers.«arxiv-1507.01548».detSum`, `Papers.«arxiv-1507.01548».detSum_apply`,
  `Papers.«arxiv-1507.01548».detSum_def`, `Papers.«arxiv-1507.01548».detSum_mono_thresh`,
  `Papers.«arxiv-1507.01548».tendsto_prob_detSum_div_ratio_ge`: deterministic tail sum and
  Chebyshev concentration.
- `Papers.«arxiv-1507.01548».theorem2_part1_consistency`: weak consistency of
  `truncatedHillEstimator`.

## Source correspondence

`main.tex` (`arXiv:1507.01548`), Section 3 (`\label{Theorem2}`,
Part 1).

## Formalization notes

None (Theorem 2 Part 1 is sound unconditionally; see `Papers/arxiv-1507.01548/README.md` under
`## Formalization Notes` and `## Refuted Key Results` for Theorem 2 Part 2).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_1507_01548

private noncomputable abbrev RSet (μX μY : Measure ℝ) : ℝ → ℝ :=
  riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)

private noncomputable abbrev tQ (μX μY : Measure ℝ) : ℝ → ℝ := tailQuantile (observedXLaw μX μY)

section

variable {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ} {k : ℕ → ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X Y : ℕ → Ω → ℝ}

/-! ### 1. Threshold Order-Statistic Brackets and Quantile Ratios -/

private lemma hasLaw_X_c (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) (i : ℕ) :
    HasLaw (X i) (observedXLaw μX μY) P :=
  ⟨(hmeas i).1.aemeasurable, by rw [observedXLaw_def, ← (hlaw i).map_eq,
    Measure.map_map measurable_fst ((hmeas i).1.prodMk (hmeas i).2)]; rfl⟩

private lemma measurable_riskSetProb_c (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) : Measurable (RSet μX μY) := by
  rw [show RSet μX μY = fun z ↦ (truncationProb μX μY)⁻¹ * cdf μX z * (1 - cdf μY z) from
    funext fun z ↦ by rw [RSet, riskSetProb_eq_mul_survivalFun hX0 hY0 z, survivalFun_apply]]
  exact (measurable_const.mul (monotone_cdf μX).measurable).mul
    (measurable_const.sub (monotone_cdf μY).measurable)

private lemma riskSetProb_pos_of_cdf_pos [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {z : ℝ} (hz : 0 < cdf μX z) : 0 < RSet μX μY z := by
  rw [RSet, riskSetProb_eq_mul_survivalFun hX0 hY0 z]
  exact mul_pos (mul_pos (inv_pos.mpr hp) hz) (survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY z)

private lemma riskSetProb_nonneg_c [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) (z : ℝ) : 0 ≤ RSet μX μY z := by
  rw [RSet, riskSetProb_eq_mul_survivalFun hX0 hY0 z, survivalFun_apply]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) (cdf_nonneg μX z))
    (sub_nonneg.mpr (cdf_le_one μY z))

private lemma tendsto_scaled_ratio_atTop (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (↑n : ℝ) / (c * k n)) atTop atTop :=
  (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [mul_zero] using hkn_zero.const_mul c) (hkn.mono fun n hn ↦ mul_pos hc
      (div_pos (by exact_mod_cast zero_lt_one.trans hn.1)
        (by exact_mod_cast (zero_lt_one.trans hn.1).trans hn.2))))).congr'
    (hkn.mono fun n hn ↦ by
      have hk : (k n : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hn.1).ne'
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast ((zero_lt_one.trans hn.1).trans hn.2).ne'
      dsimp only [Function.comp_apply]; field_simp [hk, hn0])

/-- Divergence of scaled observed tail quantiles $\mathbb{U}_F(n / (c k_n)) \to \infty$ for any
fixed $c > 0$. -/
theorem tendsto_tailQuantile_scaled_atTop [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n)))
      atTop atTop :=
  (tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY).comp
    (tendsto_scaled_ratio_atTop hkn hkn_zero hc)

/-- Eventually $\mathbb{U}_F(n / (c k_n)) \le \mathbb{U}_F(n / \delta)$ for every $\delta > 0$. -/
theorem tailQuantile_scaled_eventually_le [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n)) ≤
        tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / δ) := by
  intro δ hδ
  let _ := isProbabilityMeasure_observedXLaw
    (truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY)
  have hIoo (x : ℝ) (hx : 1 < x) : 1 - 1 / x ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one (zero_lt_one.trans hx)).mpr hx), sub_lt_self 1 (by positivity)⟩
  filter_upwards [hkn, (tendsto_natCast_atTop_atTop.comp hk_top).eventually_ge_atTop (δ / c),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop δ,
    (tendsto_scaled_ratio_atTop hkn hkn_zero hc).eventually_gt_atTop 1] with n hn hkd hnd h1
  rw [tailQuantile_apply, tailQuantile_apply]
  exact Measure.monotoneOn_quantile _ (hIoo _ h1) (hIoo _ ((one_lt_div hδ).mpr hnd))
    (sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans h1)
      (div_le_div_of_nonneg_left (hδ.trans hnd).le hδ
        (by dsimp only [Function.comp_apply] at hkd; linarith [(div_le_iff₀ hc).mp hkd]))) 1)

/-- Concentration of the intermediate threshold order statistic $X_{n-k:n}$ in the quantile bracket
$[\mathbb{U}_F(n / ((1+\delta)k_n)),\, \mathbb{U}_F(n / ((1-\delta)k_n)))$. -/
theorem tendsto_prob_not_bracket [IsProbabilityMeasure P] [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μX]
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_half : δ < 1 / 2) : Tendsto (fun n : ℕ ↦ P.real {ω | ¬ (
      tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / ((1 + δ) * k n)) ≤
        thresholdOrderStat X n (k n) ω ∧
      thresholdOrderStat X n (k n) ω <
        tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / ((1 - δ) * k n)))}) atTop (𝓝 0) := by
  let _ : NullSingletonClass (observedXLaw μX μY) := nullSingletonClass_observedXLaw
  let _ := isProbabilityMeasure_observedXLaw
    (truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY)
  have hindX := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hident (j) : IdentDistrib (X j) (X 0) P P := ⟨(hmeas j).1.aemeasurable,
    (hmeas 0).1.aemeasurable, by rw [(hasLaw_X_c hmeas hlaw j).map_eq,
      (hasLaw_X_c hmeas hlaw 0).map_eq]⟩
  have hcont : Continuous (cdf (P.map (X 0))) := by
    rw [(hasLaw_X_c hmeas hlaw 0).map_eq]; exact Measure.continuous_cdf_of_noAtoms _
  have hk_real : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_top
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_nhds.div_atTop hk_real : Tendsto (fun n : ℕ ↦ (8 / δ ^ 2) / k n) atTop (𝓝 0))
  filter_upwards [hkn, hk_real.eventually_ge_atTop (2 / δ),
    hkn_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hk_big hrat
  have hk_pos : (0 : ℝ) < k n := by exact_mod_cast lt_trans zero_lt_one hn.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_trans zero_lt_one hn.1).trans hn.2
  have hkn_le : (k n : ℝ) ≤ n := by exact_mod_cast hn.2.le
  have hdiff_nn : 0 ≤ ((k n : ℝ) + 1) / ((↑n : ℝ) + 1) - (k n : ℝ) / n :=
    sub_nonneg.mpr ((div_le_div_iff₀ hn_pos (by positivity)).mpr (by nlinarith))
  have hdiff_le : ((k n : ℝ) + 1) / ((↑n : ℝ) + 1) - (k n : ℝ) / n ≤
      (δ / 2) * ((k n : ℝ) / n) := by
    have hck : (1 : ℝ) ≤ (δ / 2) * k n := by linarith [(div_le_iff₀ hδ0).mp hk_big]
    rw [div_sub_div _ _ (by positivity) hn_pos.ne', ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith [mul_le_mul_of_nonneg_right hck (by positivity : 0 ≤ (↑n : ℝ) * (↑n + 1))]
  have hsub : {ω | ¬ (tQ μX μY ((↑n : ℝ) / ((1 + δ) * k n)) ≤ thresholdOrderStat X n (k n) ω ∧
        thresholdOrderStat X n (k n) ω < tQ μX μY ((↑n : ℝ) / ((1 - δ) * k n)))} ⊆
      {ω | (δ / 2) * ((k n : ℝ) / n) ≤ |(1 - cdf (P.map (X 0)) (thresholdOrderStat X n (k n) ω)) -
        ((k n : ℝ) + 1) / ((↑n : ℝ) + 1)|} := fun ω hω ↦ by
    rw [mem_ofPred_eq, not_and_or, not_le, not_lt] at hω
    rw [mem_ofPred_eq, (hasLaw_X_c hmeas hlaw 0).map_eq]
    have hpc (c : ℝ) (hc1 : 0 < c) (hc3 : c < 3 / 2) :
        (0 < 1 - c * ((k n : ℝ) / n) ∧ 1 - c * ((k n : ℝ) / n) < 1) ∧
        1 - 1 / ((↑n : ℝ) / (c * k n)) = 1 - c * ((k n : ℝ) / n) :=
      ⟨⟨by nlinarith, by nlinarith [mul_pos hc1 (div_pos hk_pos hn_pos)]⟩,
        by field_simp [hk_pos.ne', hn_pos.ne', hc1.ne']⟩
    rcases hω with hlt | hge
    · obtain ⟨hm, heq⟩ := hpc (1 + δ) (by linarith) (by linarith)
      rw [tQ, tailQuantile_apply, heq, Measure.lt_quantile_iff _ hm.1 hm.2, add_mul,
        one_mul] at hlt; exact (le_abs_self _).trans' (by linarith)
    · obtain ⟨hm, heq⟩ := hpc (1 - δ) (by linarith) (by linarith)
      rw [tQ, tailQuantile_apply, heq, Measure.quantile_le_iff _ hm.1 hm.2, sub_mul,
        one_mul] at hge; rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith)
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_abs_survival_thresholdOrderStat_sub_ge_le hindX hident (fun j ↦ (hmeas j).1)
      hcont hn.2 (by positivity : 0 < (δ / 2) * ((k n : ℝ) / n))).trans ?_)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity),
    show 8 * ((↑n + 1) ^ 2 * (↑n + 2) * ((δ / 2) * ((k n : ℝ) / n)) ^ 2) =
      2 * δ ^ 2 * (k n : ℝ) ^ 2 * ((↑n + 1) ^ 2 * (↑n + 2)) / (↑n : ℝ) ^ 2 by
    field_simp [hn_pos.ne']; ring, le_div_iff₀ (sq_pos_of_pos hn_pos)]
  nlinarith [mul_le_mul_of_nonneg_right (show ((k n : ℝ) + 1) * (↑n - k n) ≤ 2 * k n * n by
      nlinarith [show (1 : ℝ) ≤ k n from by exact_mod_cast hn.1.le])
      (by positivity : 0 ≤ δ ^ 2 * k n * (↑n : ℝ) ^ 2),
    mul_le_mul_of_nonneg_left (show (↑n : ℝ) ^ 3 ≤ (↑n + 1) ^ 2 * (↑n + 2) by nlinarith)
      (by positivity : 0 ≤ 2 * δ ^ 2 * (k n : ℝ) ^ 2)]

/-- Asymptotic survival ratio $\overline{\mathbf{F}}(\mathbb{U}_F(n / (c k_n))) /
\overline{\mathbf{F}}(\mathbb{U}_F(n / k_n)) \to c^{\gamma / \gamma_1}$. -/
theorem tendsto_survivalFun_tailQuantile_ratio [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μX] [NullSingletonClass μY] (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
        survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n))) /
          survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / k n)))
      atTop (𝓝 (c ^ (harmonicTailIndex γ₁ γ₂ / γ₁))) := by
  let γ := harmonicTailIndex γ₁ γ₂; let FbarX := survivalFun (cdf μX)
  have ha_top := by
    simpa only [one_mul] using tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero one_pos
  have hU_ratio : Tendsto (fun n : ℕ ↦
      tQ μX μY ((↑n : ℝ) / (c * k n)) / tQ μX μY ((↑n : ℝ) / k n)) atTop (𝓝 (c ^ (-γ))) := by
    have hdiv := ((isRegularlyVarying_tailQuantile_observedXLaw hγ₁ hγ₂ hrvX hrvY).tendsto_div
      (inv_pos.mpr hc)).comp
      (by simpa only [one_mul] using tendsto_scaled_ratio_atTop hkn hkn_zero one_pos)
    rw [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le] at hdiv
    exact hdiv.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 2; ring
  set L : ℝ := c ^ (-γ); have hL : 0 < L := Real.rpow_pos_of_pos hc (-γ)
  have hF_anti : Antitone FbarX := fun x y hxy ↦ by
    dsimp only [FbarX]; rw [survivalFun_apply, survivalFun_apply]; linarith [monotone_cdf μX hxy]
  rw [show c ^ (γ / γ₁) = L ^ (-1 / γ₁) by
      dsimp only [L]; rw [← Real.rpow_mul hc.le]; congr 1; ring, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp
    ((continuousAt_id : ContinuousAt (fun x : ℝ ↦ x) L).rpow_const
      (p := -1 / γ₁) (Or.inl hL.ne')) (ε / 2) (half_pos hε)
  let t : ℝ := min (r / 2) (L / 2)
  have ht0 : 0 < t := lt_min (half_pos hr0) (half_pos hL)
  have ht_lt : t < r := (min_le_left _ _).trans_lt (half_lt_self hr0)
  have htm : 0 < L - t := sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self hL))
  have h_p := hr (x := L + t)
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]; exact ht_lt)
  have h_m := hr (x := L - t)
    (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht0]; exact ht_lt)
  rw [Real.dist_eq, abs_lt] at h_p h_m; dsimp only [id_eq] at h_p h_m
  filter_upwards [ha_top.eventually_gt_atTop (0 : ℝ),
    hU_ratio.eventually (Ioo_mem_nhds (by linarith : L - t < L) (by linarith : L < L + t)),
    ((hrvX.tendsto_div (by linarith : 0 < L + t)).comp ha_top).eventually
      (Metric.ball_mem_nhds _ (half_pos hε)),
    ((hrvX.tendsto_div htm).comp ha_top).eventually (Metric.ball_mem_nhds _ (half_pos hε))]
    with n ha hrat hlo hhi
  have hFa := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX
    (tQ μX μY ((↑n : ℝ) / k n))
  rw [Real.dist_eq] at hlo hhi ⊢
  have hlo' := (abs_lt.mp hlo).1; have hhi' := (abs_lt.mp hhi).2
  have hlo_F := div_le_div_of_nonneg_right (hF_anti ((div_le_iff₀ ha).mp hrat.2.le)) hFa.le
  have hhi_F := div_le_div_of_nonneg_right (hF_anti ((le_div_iff₀ ha).mp hrat.1.le)) hFa.le
  dsimp only [Function.comp_apply, FbarX] at hlo' hhi' hlo_F hhi_F
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### 2. Tonelli–Potter Moment Bounds and Chebyshev Laws of Large Numbers -/

private lemma setLIntegral_Ioi_rpow_div_sub_one [IsProbabilityMeasure μX] {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) : ∫⁻ z in Ioi t, ENNReal.ofReal ((z / t) ^ α - 1) ∂μX =
      ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (α * u ^ (α - 1) * survivalFun (cdf μX) (t * u)) := by
  let A : Set (ℝ × ℝ) := {q : ℝ × ℝ | 1 < q.2 ∧ t * q.2 < q.1}
  let F := A.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (α * q.2 ^ (α - 1))
  have hF_meas : Measurable F := (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_snd.pow_const (α - 1)))).indicator
    ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isOpen_lt (continuous_const.mul continuous_snd) continuous_fst).measurableSet)
  have hlhs : ∫⁻ z, (∫⁻ u, F (z, u) ∂volume) ∂μX =
      ∫⁻ z in Ioi t, ENNReal.ofReal ((z / t) ^ α - 1) ∂μX := by
    rw [← lintegral_indicator measurableSet_Ioi]; congr 1; ext z; by_cases hz : t < z
    · have hint : IntegrableOn (fun u : ℝ ↦ α * u ^ (α - 1)) (Ioc 1 (z / t)) volume :=
        (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu ↦
          Or.inl (by linarith [hu.1] : 0 < u).ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [show (fun u ↦ F (z, u)) = (Ioo 1 (z / t)).indicator fun u ↦
          ENNReal.ofReal (α * u ^ (α - 1)) from funext fun u ↦ by
            simp only [F, A, Set.indicator_apply, mem_ofPred_eq, mem_Ioo, lt_div_iff₀ ht,
              mul_comm u t], lintegral_indicator measurableSet_Ioo,
        Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)), Set.indicator_of_mem hz,
        ← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
          fun u hu ↦ mul_nonneg hα.le (Real.rpow_nonneg (zero_le_one.trans hu.1.le) _)),
        ← intervalIntegral.integral_of_le ((one_lt_div ht).mpr hz).le,
        intervalIntegral.integral_const_mul, _root_.integral_rpow (Or.inl (by linarith)),
        show α - 1 + 1 = α by ring, Real.one_rpow]; congr 1; field_simp [hα.ne']
    · rw [show (fun u ↦ F (z, u)) = fun _ ↦ 0 from funext fun u ↦ by
          simp only [F, A, Set.indicator_apply, mem_ofPred_eq, ite_eq_right_iff, and_imp]
          exact fun hu htu ↦ absurd ((lt_mul_of_one_lt_right ht hu).trans htu) hz,
        lintegral_zero, Set.indicator_of_notMem hz]
  have hrhs : ∫⁻ u, (∫⁻ z, F (z, u) ∂μX) ∂volume = ∫⁻ u in Ioi (1 : ℝ),
      ENNReal.ofReal (α * u ^ (α - 1) * survivalFun (cdf μX) (t * u)) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]; congr 1; ext u; by_cases hu : 1 < u
    · rw [show (fun z ↦ F (z, u)) = (Ioi (t * u)).indicator fun _ ↦
          ENNReal.ofReal (α * u ^ (α - 1)) from funext fun z ↦ by
            simp only [F, A, Set.indicator_apply, mem_ofPred_eq, mem_Ioi, hu, true_and],
        lintegral_indicator measurableSet_Ioi, setLIntegral_const, Set.indicator_of_mem hu,
        show μX (Ioi (t * u)) = ENNReal.ofReal (survivalFun (cdf μX) (t * u)) by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μX _), ← Measure.real_def,
            Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_apply],
        ← ENNReal.ofReal_mul (mul_nonneg hα.le (Real.rpow_nonneg (zero_lt_one.trans hu).le _)),
        mul_comm]
    · rw [show (fun z ↦ F (z, u)) = fun _ ↦ 0 from funext fun z ↦ by
          simp only [F, A, Set.indicator_apply, mem_ofPred_eq, hu, false_and, ↓reduceIte],
        lintegral_zero, Set.indicator_of_notMem hu]
  exact hlhs.symm.trans ((lintegral_prod (μ := μX) (ν := volume) F hF_meas.aemeasurable).symm.trans
    ((lintegral_prod_symm (μ := μX) (ν := volume) F hF_meas.aemeasurable).trans hrhs))

private lemma integrableOn_Ioi_rpow_div_and_le [IsProbabilityMeasure μX] {α : ℝ} (hγ₁ : 0 < γ₁)
    (hα0 : 0 < α) (hα1 : α < 1 / γ₁) (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁)) :
    ∃ K > 0, ∃ T > 0, ∀ t ≥ T, IntegrableOn (fun z ↦ (z / t) ^ α) (Ioi t) μX ∧
      ∫ z in Ioi t, (z / t) ^ α ∂μX ≤ K * survivalFun (cdf μX) t := by
  let δ := (1 / γ₁ - α) / 2; have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨A, hA, T₀, hT₀, hpos, hpot⟩ := hrvX.hasPotterBound
    (by rw [survivalFun_def]; exact measurable_const.sub (monotone_cdf μX).measurable) δ hδ
  let r := α - 1 / γ₁ + δ - 1; have hr : r < -1 := by dsimp only [r, δ]; linarith
  have heval_r : ∫ u in Ioi (1 : ℝ), u ^ r = 2 / (1 / γ₁ - α) := by
    rw [integral_Ioi_rpow_of_lt hr zero_lt_one, Real.one_rpow,
      show r + 1 = -((1 / γ₁ - α) / 2) by dsimp only [r, δ]; ring]
    field_simp [(sub_pos.mpr hα1).ne']
  let K' := α * A * (2 / (1 / γ₁ - α)); let FbarX := survivalFun (cdf μX)
  refine ⟨K' + 1, by positivity, max T₀ 1, lt_of_lt_of_le hT₀ (le_max_left _ _), fun t ht ↦ ?_⟩
  have htT := (le_max_left _ _).trans ht; have ht0 := hT₀.trans_le htT; have hF_pos := hpos t htT
  have hle_u (u : ℝ) (hu : u ∈ Ioi 1) :
      α * u ^ (α - 1) * FbarX (t * u) ≤ (α * A * FbarX t) * u ^ r := by
    have hu0 := zero_lt_one.trans hu
    have hpot_u := hpot t htT (t * u) (htT.trans (le_mul_of_one_le_right ht0.le hu.le))
    rw [mul_div_cancel_left₀ u ht0.ne', max_rpow_eq_of_one_le hu.le hδ] at hpot_u
    have hpow : u ^ (α - 1) * (u ^ (-1 / γ₁) * u ^ δ) = u ^ r := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; dsimp only [r]; ring
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hF_pos).mp hpot_u)
      (mul_nonneg hα0.le (Real.rpow_nonneg hu0.le _))).trans_eq (by rw [← hpow]; ring)
  have hlin_ub :
      ∫⁻ z in Ioi t, ENNReal.ofReal ((z / t) ^ α - 1) ∂μX ≤ ENNReal.ofReal (K' * FbarX t) := by
    rw [setLIntegral_Ioi_rpow_div_sub_one hα0 ht0]
    refine (setLIntegral_mono' measurableSet_Ioi fun u hu ↦
      ENNReal.ofReal_le_ofReal (hle_u u hu)).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_Ioi_rpow_of_lt hr zero_lt_one).const_mul _)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg (zero_lt_one.trans hu).le _)),
      integral_const_mul, heval_r]; congr 1; dsimp only [K']; ring
  have hlin_tot :
      ∫⁻ z in Ioi t, ENNReal.ofReal ((z / t) ^ α) ∂μX ≤ ENNReal.ofReal ((K' + 1) * FbarX t) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun z hz ↦ show ENNReal.ofReal ((z / t) ^ α) =
          ENNReal.ofReal ((z / t) ^ α - 1) + 1 by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add
          (sub_nonneg.mpr (Real.one_le_rpow ((one_le_div ht0).mpr hz.le) hα0.le)) zero_le_one,
          sub_add_cancel]), lintegral_add_right _ measurable_const, setLIntegral_const, one_mul,
      ← ENNReal.ofReal_toReal (measure_ne_top μX _), ← Measure.real_def,
      Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_apply, add_one_mul,
      ENNReal.ofReal_add (mul_nonneg (by dsimp only [K']; positivity) hF_pos.le) hF_pos.le]
    exact add_le_add hlin_ub le_rfl
  have hint : IntegrableOn (fun z : ℝ ↦ (z / t) ^ α) (Ioi t) μX :=
    ⟨((measurable_id.div_const t).pow_const α).aestronglyMeasurable, by
      change ∫⁻ z in Ioi t, ‖(z / t) ^ α‖ₑ ∂μX < ⊤
      rw [setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by rw [← ofReal_norm,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (div_pos (ht0.trans hz) ht0).le _)]]
      exact hlin_tot.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by dsimp only [K']; positivity)
    hF_pos.le)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioi).mono
    fun z hz ↦ Real.rpow_nonneg (div_pos (ht0.trans hz) ht0).le _)]

/-- Uniform weighted $L^2$ tail moment bounds for $C(z)^{-1}$ and $C(z)^{-1}(\log(z/t))^2$ under
first-order regular variation with $0 < \gamma_1 < \gamma_2$. -/
theorem integrableOn_Ioi_inv_riskSetProb_mul_both [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγlt : γ₁ < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    ∃ K₀ > 0, ∃ K₂ > 0, ∃ T > 0, ∀ t ≥ T,
      (IntegrableOn (fun z ↦
          (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z)⁻¹ * (1 : ℝ) ^ 2)
        (Ioi t) μX ∧
        ∫ z in Ioi t,
            (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z)⁻¹ * (1 : ℝ) ^ 2 ∂μX ≤
          K₀ * (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) t)⁻¹ *
            survivalFun (cdf μX) t) ∧
      (IntegrableOn (fun z ↦
          (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z)⁻¹ *
            (Real.log (z / t)) ^ 2)
        (Ioi t) μX ∧
        ∫ z in Ioi t,
            (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z)⁻¹ *
              (Real.log (z / t)) ^ 2 ∂μX ≤
          K₂ * (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) t)⁻¹ *
            survivalFun (cdf μX) t) := by
  have hγ₂ := hγ₁.trans hγlt
  let p := (1 / γ₁ - 1 / γ₂) / 2; let δ := p / 2; let α := 1 / γ₂ + p + δ
  have hp0 : 0 < p := by dsimp only [p]; linarith [one_div_lt_one_div_of_lt hγ₁ hγlt]
  have hδ : 0 < δ := half_pos hp0
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα1 : α < 1 / γ₁ := by dsimp only [α, δ, p] at hp0 ⊢; linarith
  have hC_meas := measurable_riskSetProb_c μX μY hX0 hY0
  have hp_tr := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  obtain ⟨A, hA, T₁, hT₁, hposC, hpotC⟩ :=
    (isRegularlyVarying_riskSetProb hX0 hY0 hrvY).hasPotterBound hC_meas δ hδ
  obtain ⟨K_α, hK_α, T₂, hT₂, hpow⟩ := integrableOn_Ioi_rpow_div_and_le hγ₁ hα0 hα1 hrvX
  refine ⟨A * K_α, mul_pos hA hK_α, (2 / p) ^ 2 * (A * K_α), mul_pos (by positivity)
    (mul_pos hA hK_α), max T₁ T₂, lt_of_lt_of_le hT₁ (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht₁ := (le_max_left _ _).trans ht; have ht0 := hT₁.trans_le ht₁
  have hCt_pos := hposC t ht₁; obtain ⟨hint_α, hle_α⟩ := hpow t ((le_max_right _ _).trans ht)
  have h_of_bd {M : ℝ} (hM : 0 ≤ M) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
      (hψ : ∀ z ∈ Ioi t, 0 ≤ ψ z ∧ ψ z ≤ M * (z / t) ^ p) :
      IntegrableOn (fun z ↦ (RSet μX μY z)⁻¹ * ψ z) (Ioi t) μX ∧
        ∫ z in Ioi t, (RSet μX μY z)⁻¹ * ψ z ∂μX ≤
          M * (A * K_α) * (RSet μX μY t)⁻¹ * survivalFun (cdf μX) t := by
    have hpt' (z) (hz : z ∈ Ioi t) :
        (RSet μX μY z)⁻¹ * ψ z ≤ (M * A * (RSet μX μY t)⁻¹) * (z / t) ^ α := by
      have hz0 := ht0.trans hz; have htz := div_pos ht0 hz0
      have hpot := hpotC z (ht₁.trans hz.le) t ht₁
      rw [max_rpow_eq_of_le_one htz ((div_le_one hz0).mpr hz.le) hδ, mul_assoc, ← Real.rpow_add htz,
        show -1 / γ₂ + -δ = -(1 / γ₂ + δ) by ring, Real.rpow_neg htz.le, ← Real.inv_rpow htz.le,
        inv_div, div_le_iff₀ (hposC z (ht₁.trans hz.le)),
        ← mul_inv_le_iff₀ (hposC z (ht₁.trans hz.le))] at hpot
      have hm := mul_le_mul_of_nonneg_left hpot (inv_nonneg.mpr hCt_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hCt_pos.ne', one_mul] at hm
      have hpt : (RSet μX μY z)⁻¹ * (z / t) ^ p ≤ A * (RSet μX μY t)⁻¹ * (z / t) ^ α := by
        simpa only [mul_assoc, ← Real.rpow_add (div_pos hz0 ht0),
          show 1 / γ₂ + δ + p = α by dsimp only [α]; ring] using mul_le_mul_of_nonneg_right
          (hm.trans_eq (by ring) : (RSet μX μY z)⁻¹ ≤ A * (RSet μX μY t)⁻¹ * (z / t) ^ (1 / γ₂ + δ))
          (Real.rpow_nonneg (div_pos hz0 ht0).le p)
      exact (mul_le_mul_of_nonneg_left (hψ z hz).2
        (inv_nonneg.mpr (riskSetProb_nonneg_c hX0 hY0 hp_tr z))).trans (by
          rw [show (RSet μX μY z)⁻¹ * (M * (z / t) ^ p) = M * ((RSet μX μY z)⁻¹ * (z / t) ^ p)
            by ring]
          exact (mul_le_mul_of_nonneg_left hpt hM).trans_eq (by ring))
    have hint_ψ : IntegrableOn (fun z ↦ (RSet μX μY z)⁻¹ * ψ z) (Ioi t) μX :=
      (hint_α.const_mul _).mono' (hC_meas.inv.mul hψm).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (inv_nonneg.mpr (riskSetProb_nonneg_c hX0 hY0 hp_tr z)) (hψ z hz).1)]
          exact hpt' z hz)
    refine ⟨hint_ψ, ((setIntegral_mono_on hint_ψ (hint_α.const_mul _) measurableSet_Ioi
        hpt').trans_eq (integral_const_mul _ _)).trans
      ((mul_le_mul_of_nonneg_left hle_α (by positivity)).trans_eq (by ring))⟩
  refine ⟨?_, h_of_bd (by positivity : 0 ≤ (2 / p) ^ 2)
      ((Real.measurable_log.comp (measurable_id.div_const t)).pow_const 2) fun z hz ↦ ?_⟩
  · simpa only [one_mul] using h_of_bd zero_le_one (ψ := fun _ ↦ (1 : ℝ) ^ 2) measurable_const
      (fun z hz ↦ ⟨by positivity, by
        simpa only [one_pow, one_mul] using Real.one_le_rpow ((one_le_div ht0).mpr hz.le) hp0.le⟩)
  · have hu : 1 < z / t := (one_lt_div ht0).mpr hz; have hu0 := zero_lt_one.trans hu
    have hlog_le : Real.log (z / t) ≤ (2 / p) * (z / t) ^ (p / 2) := by
      have h1 := (Real.log_rpow hu0 (p / 2)).symm
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (p / 2))
      rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; nlinarith
    refine ⟨sq_nonneg _, (pow_le_pow_left₀ (Real.log_nonneg hu.le) hlog_le 2).trans_eq ?_⟩
    rw [mul_pow, ← Real.rpow_natCast ((z / t) ^ (p / 2)) 2, ← Real.rpow_mul hu0.le,
      show (p / 2) * ((2 : ℕ) : ℝ) = p by norm_num]

/-- Divergence $n \overline{\mathbf{F}}(q_n) C(q_n) \to \infty$ at intermediate quantiles
$q_n = \mathbb{U}_F(n / (c k_n))$. -/
theorem tendsto_n_mul_survivalFun_mul_riskSetProb [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
        (↑n : ℝ) *
          survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n))) *
          riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
            (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n))))
      atTop atTop := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let γ := harmonicTailIndex γ₁ γ₂
  have hγ : 0 < γ := by dsimp only [γ]; rw [harmonicTailIndex_apply]; positivity
  have hratio : Tendsto (fun x : ℝ ↦ (survivalFun (cdf μX) x * RSet μX μY x) /
      observedXSurvival μX μY x) atTop (𝓝 (γ₁ / γ)) := by
    have h1 : Tendsto (fun x ↦ (truncationProb μX μY)⁻¹ * cdf μX x) atTop
        (𝓝 (truncationProb μX μY)⁻¹) := by
      simpa only [mul_one] using (tendsto_cdf_atTop μX).const_mul (truncationProb μX μY)⁻¹
    have hdiv := h1.div (tendsto_observedXSurvival_div_mul hγ₁ hγ₂ hrvX hrvY)
      (mul_ne_zero (inv_ne_zero hp.ne') (div_pos hγ hγ₁).ne')
    rw [show (truncationProb μX μY)⁻¹ / ((truncationProb μX μY)⁻¹ * (γ / γ₁)) = γ₁ / γ by
      field_simp [hp.ne', hγ.ne', hγ₁.ne']] at hdiv
    refine hdiv.congr' (eventually_atTop.mpr ⟨0, fun x _ ↦ ?_⟩)
    have hSX := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX x
    have hSY := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY x
    dsimp only [Pi.div_apply]; rw [RSet, riskSetProb_eq_mul_survivalFun hX0 hY0 x]
    field_simp [hSX.ne', hSY.ne']
  refine (((tendsto_natCast_atTop_atTop.comp hk_top).const_mul_atTop hc).atTop_mul_pos
    (div_pos hγ₁ hγ)
    (hratio.comp (tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero hc))).congr' ?_
  filter_upwards [hkn, (tendsto_scaled_ratio_atTop hkn hkn_zero hc).eventually_gt_atTop 1]
    with n hn ht1
  have hk0 : (k n : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hn.1).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast ((zero_lt_one.trans hn.1).trans hn.2).ne'
  have hF_eval := observedXSurvival_tailQuantile_observedXLaw (μX := μX) (μY := μY) hp ht1
  have hF_pos :
      0 < observedXSurvival μX μY (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n))) := by
    rw [hF_eval]; positivity
  dsimp only [Function.comp_apply] at *; rw [hF_eval]
  field_simp [hk0, hn0, hc.ne', hF_pos.ne']

/-- Deterministic tail sum
$n^{-1} \sum_{j < n} \mathbf{1}_{t < X_j} (\mathbf{F}(X_j) / C(X_j)) \varphi(X_j)$. -/
noncomputable def detSum {Ω : Type*} (μX μY : Measure ℝ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (t : ℝ) (φ : ℝ → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
    if t < X j ω then
      (cdf μX (X j ω) / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) (X j ω)) *
        φ (X j ω)
    else 0

/-- Pointwise evaluation of `detSum`. -/
@[simp] lemma detSum_apply {Ω : Type*} (μX μY : Measure ℝ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (t : ℝ) (φ : ℝ → ℝ) (ω : Ω) :
    detSum μX μY X n t φ ω = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      if t < X j ω then
        (cdf μX (X j ω) / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) (X j ω)) *
          φ (X j ω)
      else 0 := by rfl

/-- Function-level unfolding of `detSum`. -/
lemma detSum_def {Ω : Type*} (μX μY : Measure ℝ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (t : ℝ) (φ : ℝ → ℝ) :
    detSum μX μY X n t φ = fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      if t < X j ω then
        (cdf μX (X j ω) / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) (X j ω)) *
          φ (X j ω)
      else 0 := by rfl

omit [MeasurableSpace Ω] in
/-- Monotonicity of `detSum` in the threshold and integrand. -/
theorem detSum_mono_thresh [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {φ₁ φ₂ : ℝ → ℝ} (hnn : ∀ z, t₁ < z → 0 ≤ φ₁ z) (hle : ∀ z, t₂ < z → φ₂ z ≤ φ₁ z) :
    detSum μX μY X n t₂ φ₂ ω ≤ detSum μX μY X n t₁ φ₁ ω := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hw := div_nonneg (cdf_nonneg μX (X j ω)) (riskSetProb_nonneg_c hX0 hY0 hp (X j ω))
  by_cases h2 : t₂ < X j ω
  · simp only [h2, ht.trans_lt h2, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hle _ h2) hw
  · simp only [h2, ↓reduceIte]; split_ifs with h1; exacts [mul_nonneg hw (hnn _ h1), le_rfl]

/-- Chebyshev concentration for `detSum` normalized by $\overline{\mathbf{F}}(a_n)$ around
its limiting expectation ratio. -/
theorem tendsto_prob_detSum_div_ratio_ge [IsProbabilityMeasure P] [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγlt : γ₁ < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) {c u₀ τ : ℝ} (hc : 0 < c)
    (hτ : 0 < τ) {φ : ℕ → ℝ → ℝ} (hφ_meas : ∀ n, Measurable (φ n))
    (hmean : Tendsto (fun n : ℕ ↦
      (survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n))))⁻¹ *
        ∫ z in Ioi (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n))), φ n z ∂μX)
      atTop (𝓝 u₀)) {K : ℝ} (hK : 0 < K)
    (hL2 : ∀ᶠ n : ℕ in atTop, IntegrableOn (fun z ↦
        (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z)⁻¹ * (φ n z) ^ 2)
        (Ioi (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n)))) μX ∧
      ∫ z in Ioi (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n))),
          (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z)⁻¹ * (φ n z) ^ 2 ∂μX ≤
        K * (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
            (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n))))⁻¹ *
          survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n)))) :
    Tendsto (fun n : ℕ ↦ P.real {ω | τ ≤
        |detSum μX μY X n (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / (c * k n))) (φ n) ω /
          survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) ((↑n : ℝ) / k n)) -
          u₀ * c ^ (harmonicTailIndex γ₁ γ₂ / γ₁)|}) atTop (𝓝 0) := by
  have hγ₂ := hγ₁.trans hγlt
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let _ := isProbabilityMeasure_observedXLaw hp; let FbarX := survivalFun (cdf μX)
  let t (n : ℕ) := tQ μX μY ((↑n : ℝ) / (c * k n)); let a (n : ℕ) := tQ μX μY ((↑n : ℝ) / k n)
  let r₀ := c ^ (harmonicTailIndex γ₁ γ₂ / γ₁); let τ' := τ / (3 * (r₀ + 1))
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos hc _; have hτ' : 0 < τ' := div_pos hτ (by positivity)
  have hM := (monotone_cdf μX).measurable.div (measurable_riskSetProb_c μX μY hX0 hY0)
  have hindX := hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hr_lim := tendsto_survivalFun_tailQuantile_ratio hγ₁ hγ₂ hrvX hrvY hkn hkn_zero hc
  have hu_tend : Tendsto (fun n ↦ |u₀| * |FbarX (t n) / FbarX (a n) - r₀|) atTop (𝓝 0) := by
    simpa only [r₀, sub_self, abs_zero, mul_zero] using (hr_lim.sub_const r₀).abs.const_mul |u₀|
  have hm_tend : Tendsto (fun n ↦
      |(FbarX (t n))⁻¹ * ∫ z in Ioi (t n), φ n z ∂μX - u₀| * (r₀ + 1)) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul] using (hmean.sub_const u₀).abs.mul_const (r₀ + 1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    ((tendsto_const_nhds (x := K / τ' ^ 2)).div_atTop
      (tendsto_n_mul_survivalFun_mul_riskSetProb hX0 hY0 hγ₁ hγ₂ hrvX hrvY hkn hk_top hkn_zero hc))
  filter_upwards [eventually_gt_atTop 0, ((tendsto_cdf_atTop μX).comp
      (tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero hc)).eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hL2, hr_lim.eventually (Iio_mem_nhds (lt_add_one r₀)),
    hu_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < τ / 3)),
    hm_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < τ / 3))]
    with n hn hc_half ⟨hint_Cinv, hle_Cinv⟩ hr_lt hu_lt hm_lt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hct_pos : 0 < cdf μX (t n) := by dsimp only [Function.comp_apply] at hc_half; linarith
  have hsurvY (z) (_ : z ≥ t n) := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY z
  have hCt_pos := riskSetProb_pos_of_cdf_pos hX0 hY0 hp hrvY hct_pos
  have hS_pos := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX (t n)
  have ha_pos := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX (a n)
  let g := (Ioi (t n)).indicator (fun z ↦ (cdf μX z / RSet μX μY z) * φ n z)
  have hg_meas : Measurable g := (hM.mul (hφ_meas n)).indicator measurableSet_Ioi
  have hg_sq_eq : (fun z ↦ g z ^ 2) =
      (Ioi (t n)).indicator (fun z ↦ (cdf μX z / RSet μX μY z) ^ 2 * φ n z ^ 2) := by
    ext z; by_cases hz : z ∈ Ioi (t n) <;> simp [g, hz, mul_pow]
  have hsq_int : Integrable (fun z ↦ g z ^ 2) (observedXLaw μX μY) := by
    rw [hg_sq_eq, integrable_indicator_iff measurableSet_Ioi]
    refine ((integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff hX0 hY0 hp hct_pos hsurvY
      (φ := fun z ↦ (cdf μX z / RSet μX μY z) * (φ n z) ^ 2)
      (hM.mul ((hφ_meas n).pow_const 2))).mpr (hint_Cinv.mono'
        (hM.mul ((hφ_meas n).pow_const 2)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ by
          have hCz := riskSetProb_pos_of_cdf_pos hX0 hY0 hp hrvY
            (hct_pos.trans_le (monotone_cdf μX hz.le))
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (cdf_nonneg μX z) hCz.le)
            (sq_nonneg _)), div_eq_mul_inv, mul_assoc]
          exact mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hCz.le) (sq_nonneg _))
            (cdf_le_one μX z)))).congr_fun (fun z _ ↦ by ring) measurableSet_Ioi
  let I (i : ℕ) (ω : Ω) := g (X i ω); let S (ω : Ω) := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, I i ω
  have hI_mem (i : ℕ) : MemLp (I i) 2 P :=
    (memLp_two_iff_integrable_sq (hg_meas.comp (hmeas i).1).aestronglyMeasurable).mpr
      ((integrable_map_measure (hg_meas.pow_const 2).aestronglyMeasurable
        (hmeas i).1.aemeasurable).mp (by rwa [(hasLaw_X_c hmeas hlaw i).map_eq]))
  have hS_mem : MemLp S 2 P := by
    rw [show S = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, I i by ext ω; simp [S, smul_eq_mul]]
    exact (memLp_finsetSum' (Finset.range n) fun i _ ↦ hI_mem i).const_smul (n : ℝ)⁻¹
  have hS_mean : P[S] = ∫ z in Ioi (t n), φ n z ∂μX := by
    have hI_m (i) : P[I i] = ∫ z in Ioi (t n), φ n z ∂μX := by
      change ∫ ω, (g ∘ X i) ω ∂P = ∫ z in Ioi (t n), φ n z ∂μX
      rw [(hasLaw_X_c hmeas hlaw i).integral_comp hg_meas.aestronglyMeasurable,
        integral_indicator measurableSet_Ioi]
      exact setIntegral_observedXLaw_mul_cdf_div_riskSetProb hX0 hY0 hp hct_pos hsurvY (hφ_meas n)
    simp [S, integral_const_mul, integral_finsetSum _ fun i _ ↦ (hI_mem i).integrable one_le_two,
      hI_m, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne']
  have hvar_S : Var[S; P] ≤ (K * (RSet μX μY (t n))⁻¹ * FbarX (t n)) / (n : ℝ) := by
    rw [show S = fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, I i) ω by ext ω; simp [S],
      variance_const_mul, IndepFun.variance_sum (fun i _ ↦ hI_mem i)
        (fun i _ j _ hij ↦ (hindX.comp (fun _ ↦ g) (fun _ ↦ hg_meas)).indepFun hij)]
    have hvar_i (i) : Var[I i; P] ≤ K * (RSet μX μY (t n))⁻¹ * FbarX (t n) := by
      have h1 : Var[I i; P] ≤ ∫ ω, ((fun z ↦ g z ^ 2) ∘ X i) ω ∂P :=
        variance_le_expectation_sq (hI_mem i).aestronglyMeasurable
      rw [(hasLaw_X_c hmeas hlaw i).integral_comp (hg_meas.pow_const 2).aestronglyMeasurable,
        hg_sq_eq, integral_indicator measurableSet_Ioi] at h1
      exact h1.trans ((setIntegral_Ioi_cdf_div_riskSetProb_sq_mul_le hX0 hY0 hp hct_pos hsurvY
        ((hφ_meas n).pow_const 2) (fun z _ ↦ sq_nonneg _)).trans hle_Cinv)
    have hsum_le : ∑ i ∈ Finset.range n, Var[I i; P] ≤
        (n : ℝ) * (K * (RSet μX μY (t n))⁻¹ * FbarX (t n)) :=
      (Finset.sum_le_sum fun i _ ↦ hvar_i i).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])
  have hsub : {ω | τ ≤ |detSum μX μY X n (t n) (φ n) ω / FbarX (a n) - u₀ * r₀|} ⊆
      {ω | τ' * FbarX (t n) ≤ |S ω - P[S]|} := fun ω hω ↦ by
    rw [mem_ofPred_eq] at hω ⊢; rw [hS_mean]
    set D := detSum μX μY X n (t n) (φ n) ω; set E := ∫ z in Ioi (t n), φ n z ∂μX
    set r := FbarX (t n) / FbarX (a n)
    have hde : D / FbarX (a n) - u₀ * r₀ =
        ((D - E) / FbarX (t n)) * r + ((FbarX (t n))⁻¹ * E - u₀) * r + u₀ * (r - r₀) := by
      dsimp only [r, FbarX]; field_simp [hS_pos.ne', ha_pos.ne']; ring
    have htri := (congrArg abs hde).trans_le (abs_add_three _ _ _)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hS_pos.le ha_pos.le)] at htri
    have hkey : τ / 3 ≤ |(D - E) / FbarX (t n)| * (r₀ + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hr_lt.le (abs_nonneg ((D - E) / FbarX (t n))),
        mul_le_mul_of_nonneg_left hr_lt.le (abs_nonneg ((FbarX (t n))⁻¹ * E - u₀))]
    rw [abs_div, abs_of_pos hS_pos] at hkey
    exact (le_div_iff₀ hS_pos).mp
      (by dsimp only [τ']; rw [← div_div, div_le_iff₀ (by positivity)]; exact hkey)
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_; rw [measureReal_def]
  refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (meas_ge_le_variance_div_sq hS_mem (mul_pos hτ' hS_pos))).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))) |>.trans
    (div_le_div_of_nonneg_right hvar_S (sq_nonneg _))).trans_eq ?_
  dsimp only [FbarX, t]; field_simp [hn_pos.ne', hS_pos.ne', hCt_pos.ne', hτ'.ne']

/-! ### 3. Weak Consistency of the Truncated Hill Estimator (Theorem 2, Part 1) -/

omit [MeasurableSpace Ω] in
private lemma hill_sandwich_of_good [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {n k : ℕ} {δ t_lo t_hi : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) (ht_lo_pos : 0 < t_lo)
    (hcdf_lo : (1 / 2 : ℝ) ≤ cdf μX t_lo) {ω : Ω}
    (hbr : t_lo ≤ thresholdOrderStat X n k ω ∧ thresholdOrderStat X n k ω < t_hi)
    (hC_good : ∀ j ∈ Finset.range n, thresholdOrderStat X n k ω < X j ω →
      |empiricalRiskSet X Y n (X j ω) ω / RSet μX μY (X j ω) - 1| < δ / 4)
    (hF_good : ∀ z : ℝ, thresholdOrderStat X n k ω ≤ z →
      |productLimitEst X Y n z ω - cdf μX z| < δ / 8) :
    (1 - δ) * detSum μX μY X n t_hi (fun _ ↦ 1) ω ≤ hillDenom X Y n k ω ∧
      hillDenom X Y n k ω ≤ (1 + δ) * detSum μX μY X n t_lo (fun _ ↦ 1) ω ∧
    (1 - δ) * detSum μX μY X n t_hi (fun z ↦ Real.log (z / t_hi)) ω ≤ hillNum X Y n k ω ∧
      hillNum X Y n k ω ≤ (1 + δ) * detSum μX μY X n t_lo (fun z ↦ Real.log (z / t_lo)) ω := by
  let T := thresholdOrderStat X n k ω; have hT_pos : 0 < T := ht_lo_pos.trans_le hbr.1
  have hw_sand (j) (hj : j ∈ Finset.range n) (hXj : T < X j ω) :
      (1 - δ) * (cdf μX (X j ω) / RSet μX μY (X j ω)) ≤
        productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω ∧
      productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω ≤
        (1 + δ) * (cdf μX (X j ω) / RSet μX μY (X j ω)) := by
    have hcdf_ge := hcdf_lo.trans (monotone_cdf μX (hbr.1.trans hXj.le))
    have hCj := riskSetProb_pos_of_cdf_pos hX0 hY0 hp hrvY (by linarith : 0 < cdf μX (X j ω))
    have hF := abs_lt.mp (hF_good (X j ω) hXj.le); have hC := abs_lt.mp (hC_good j hj hXj)
    have hC_lo : (1 - δ / 4) * RSet μX μY (X j ω) < empiricalRiskSet X Y n (X j ω) ω :=
      (lt_div_iff₀ hCj).mp (by linarith)
    have hC_hi : empiricalRiskSet X Y n (X j ω) ω < (1 + δ / 4) * RSet μX μY (X j ω) :=
      (div_lt_iff₀ hCj).mp (by linarith)
    have hCn := lt_trans (mul_pos (by linarith) hCj) hC_lo
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hCj hCn, div_le_div_iff₀ hCn hCj]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (1 - δ / 4) * cdf μX (X j ω)
          ≤ productLimitEst X Y n (X j ω) ω) hCj.le,
        mul_le_mul_of_nonneg_left hC_hi.le (by nlinarith : 0 ≤ (1 - δ) * cdf μX (X j ω))],
      by nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : productLimitEst X Y n (X j ω) ω
          ≤ (1 + δ / 4) * cdf μX (X j ω)) hCj.le,
        mul_le_mul_of_nonneg_left hC_lo.le (by nlinarith : 0 ≤ (1 + δ) * cdf μX (X j ω))]⟩
  let empSum (ψ : ℝ → ℝ) := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, if T < X j ω then
    (productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω) * ψ (X j ω) else 0
  have hsum_sand (ψ : ℝ → ℝ) (hψ : ∀ z, T < z → 0 ≤ ψ z) :
      (1 - δ) * detSum μX μY X n T ψ ω ≤ empSum ψ ∧
        empSum ψ ≤ (1 + δ) * detSum μX μY X n T ψ ω := by
    simp only [detSum, empSum, mul_left_comm (1 - δ), mul_left_comm (1 + δ)]
    refine ⟨mul_le_mul_of_nonneg_left ?_ (by positivity),
        mul_le_mul_of_nonneg_left ?_ (by positivity)⟩ <;>
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        by_cases hXj : T < X j ω
        · simp only [hXj, ↓reduceIte, ← mul_assoc]
          first | exact mul_le_mul_of_nonneg_right (hw_sand j hj hXj).1 (hψ _ hXj)
                | exact mul_le_mul_of_nonneg_right (hw_sand j hj hXj).2 (hψ _ hXj)
        · simp only [hXj, ↓reduceIte, mul_zero, le_rfl]
  have hden_T : (1 - δ) * detSum μX μY X n T (fun _ ↦ 1) ω ≤ hillDenom X Y n k ω ∧
      hillDenom X Y n k ω ≤ (1 + δ) * detSum μX μY X n T (fun _ ↦ 1) ω := by
    simpa only [hillDenom_apply, empSum, mul_one] using hsum_sand _ (fun _ _ ↦ zero_le_one)
  have hnum_T : (1 - δ) * detSum μX μY X n T (fun z ↦ Real.log (z / T)) ω ≤ hillNum X Y n k ω ∧
      hillNum X Y n k ω ≤ (1 + δ) * detSum μX μY X n T (fun z ↦ Real.log (z / T)) ω := by
    simpa only [hillNum_apply, empSum] using
      hsum_sand _ (fun z hz ↦ Real.log_nonneg ((one_le_div hT_pos).mpr hz.le))
  have hlog_anti {a b z : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbz : b < z) :
      Real.log (z / b) ≤ Real.log (z / a) := Real.log_le_log
    (div_pos ((ha.trans_le hab).trans hbz) (ha.trans_le hab))
    (div_le_div_of_nonneg_left ((ha.trans_le hab).trans hbz).le ha hab)
  exact ⟨(mul_le_mul_of_nonneg_left (detSum_mono_thresh hX0 hY0 hp X n ω hbr.2.le
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)) (by linarith)).trans hden_T.1,
    hden_T.2.trans (mul_le_mul_of_nonneg_left (detSum_mono_thresh hX0 hY0 hp X n ω hbr.1
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)) (by linarith)),
    (mul_le_mul_of_nonneg_left (detSum_mono_thresh hX0 hY0 hp X n ω hbr.2.le (fun z hz ↦
      Real.log_nonneg ((one_le_div hT_pos).mpr hz.le)) (fun z hz ↦
      hlog_anti hT_pos hbr.2.le hz)) (by linarith)).trans hnum_T.1,
    hnum_T.2.trans (mul_le_mul_of_nonneg_left (detSum_mono_thresh hX0 hY0 hp X n ω hbr.1 (fun z hz ↦
      Real.log_nonneg ((one_le_div ht_lo_pos).mpr hz.le)) (fun z hz ↦
      hlog_anti ht_lo_pos hbr.1 hz)) (by linarith))⟩

end

/-- **Theorem 2 (Part 1)** of Benchaira, Meraghni, and Necir (`arXiv:1507.01548`): under the
first-order regular variation conditions `(\ref{RV-1})` with $0 < \gamma_1 < \gamma_2$,
intermediate sequence $1 < k_n < n$ satisfying $k_n \to \infty$ and $k_n / n \to 0$, the truncated
Hill estimator $\widehat{\gamma}_1$ converges in probability to $\gamma_1$. -/
theorem theorem2_part1_consistency
    {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ} {k : ℕ → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hγ₁ : 0 < γ₁) (hγlt : γ₁ < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    [IsProbabilityMeasure P]
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) :
    TendstoInMeasure P
      (fun n ω ↦ if hkn' : k n < n then truncatedHillEstimator X Y n (k n) hkn' ω else 0)
      atTop (fun _ ↦ γ₁) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hγ₂ := hγ₁.trans hγlt; let γ := harmonicTailIndex γ₁ γ₂; let FbarX := survivalFun (cdf μX)
  let φ (s x : ℝ) := ((1 + s * x) / (1 - s * x)) *
    ((γ₁ * (1 + s * x) ^ (γ / γ₁) + s * x) / ((1 - s * x) ^ (γ / γ₁) - s * x))
  have hφ_c (s : ℝ) : ContinuousAt (φ s) 0 := by dsimp only [φ]; fun_prop (disch := norm_num)
  have hB_c : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (γ / γ₁) - 2 * x) 0 := by
    fun_prop (disch := norm_num)
  have hC_c : ContinuousAt (fun x : ℝ ↦ γ₁ * (1 - x) ^ (γ / γ₁) - 2 * x) 0 := by
    fun_prop (disch := norm_num)
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp
    ((((hφ_c 1).tendsto.eventually (Iio_mem_nhds (by simp [φ, hε] : φ 1 0 < γ₁ + ε))).and
      ((hφ_c (-1)).tendsto.eventually (Ioi_mem_nhds (by simp [φ, hε] : γ₁ - ε < φ (-1) 0)))).and
     ((hB_c.tendsto.eventually
        (Ioi_mem_nhds (by norm_num : (0 : ℝ) < (1 - 0) ^ (γ / γ₁) - 2 * 0))).and
      (hC_c.tendsto.eventually
        (Ioi_mem_nhds (by simpa using hγ₁ : (0 : ℝ) < γ₁ * (1 - 0) ^ (γ / γ₁) - 2 * 0)))))
  let δ := min (r / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (half_pos hr0) (by norm_num)
  have hδ_half : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨⟨hu_lt, hl_gt⟩, hδB, hδC⟩ := hr (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_left _ _).trans_lt (half_lt_self hr0))
  let cB := (1 - δ) ^ (γ / γ₁); let cD := (1 + δ) ^ (γ / γ₁)
  let q_lo (n : ℕ) := tQ μX μY ((↑n : ℝ) / ((1 + δ) * k n))
  let q_hi (n : ℕ) := tQ μX μY ((↑n : ℝ) / ((1 - δ) * k n))
  let a (n : ℕ) := tQ μX μY ((↑n : ℝ) / k n)
  have hq_lo_top :=
    tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero (by linarith : (0 : ℝ) < 1 + δ)
  have h_br := tendsto_prob_not_bracket hrvY hmeas hindep hlaw hkn hk_top hkn_zero hδ0 hδ_half
  have h_C := tendsto_prob_exists_gt_thresh_abs_empiricalRiskSet_div_sub_ge hX0 hY0 hγ₁ hγ₂ hrvX
    hrvY hmeas hindep hlaw hq_lo_top (tailQuantile_scaled_eventually_le hrvY hkn hk_top hkn_zero
      (by linarith : (0 : ℝ) < 1 + δ)) (squeeze_zero' (Eventually.of_forall fun _ ↦
        measureReal_nonneg) (Eventually.of_forall fun n ↦ measureReal_mono
        (fun ω hω ↦ by rw [mem_ofPred_eq] at hω ⊢; exact fun h ↦ (not_le_of_gt hω) h.1)
        (measure_ne_top P _)) h_br) (by positivity : (0 : ℝ) < δ / 4)
  have h_F := tendsto_prob_exists_ge_thresh_abs_productLimitEst_sub_cdf hX0 hY0 hγ₁ hγ₂ hrvX hrvY
    hmeas hindep hlaw hkn hk_top hkn_zero (by positivity : (0 : ℝ) < δ / 8)
  obtain ⟨K₀, hK₀, K₂, hK₂, T₁, _, hbd_both⟩ :=
    integrableOn_Ioi_inv_riskSetProb_mul_both hX0 hY0 hγ₁ hγlt hrvX hrvY
  have h1_int (t : ℝ) : (survivalFun (cdf μX) t)⁻¹ * ∫ _ in Ioi t, (1 : ℝ) ∂μX = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf,
      ← survivalFun_apply, inv_mul_cancel₀
        (survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX t).ne']
  have h_num_lim {c : ℝ} (hc : 0 < c) :=
    let qt (n : ℕ) := tQ μX μY ((↑n : ℝ) / (c * k n))
    let hqt := tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero hc
    tendsto_prob_detSum_div_ratio_ge hX0 hY0 hγ₁ hγlt hrvX hrvY hmeas hindep hlaw hkn hk_top
      hkn_zero hc hδ0 (φ := fun n z ↦ Real.log (z / qt n))
      (fun n ↦ Real.measurable_log.comp (measurable_id.div_const (qt n)))
      ((tendsto_inv_survivalFun_mul_integral_Ioi_log_div hγ₁ hrvX).comp hqt) hK₂
      (hqt.eventually_ge_atTop T₁ |>.mono fun n hn ↦ (hbd_both (qt n) hn).2)
  have h_den_lim {c : ℝ} (hc : 0 < c) : Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      |detSum μX μY X n (tQ μX μY ((↑n : ℝ) / (c * k n))) (fun _ ↦ 1) ω / FbarX (a n) -
        c ^ (harmonicTailIndex γ₁ γ₂ / γ₁)|}) atTop (𝓝 0) := by
    simpa only [one_mul] using tendsto_prob_detSum_div_ratio_ge hX0 hY0 hγ₁ hγlt hrvX hrvY hmeas
      hindep hlaw hkn hk_top hkn_zero hc hδ0 (u₀ := 1) (φ := fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ measurable_const) (by simp_rw [h1_int]; exact tendsto_const_nhds) hK₀
      ((tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero hc).eventually_ge_atTop T₁
        |>.mono fun n hn ↦ (hbd_both _ hn).1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using ((((((h_br.add h_C).add h_F).add
      (h_num_lim (by linarith : (0 : ℝ) < 1 + δ))).add
      (h_den_lim (by linarith : (0 : ℝ) < 1 - δ))).add
      (h_num_lim (by linarith : (0 : ℝ) < 1 - δ))).add
      (h_den_lim (by linarith : (0 : ℝ) < 1 + δ))))
  filter_upwards [hkn, hq_lo_top.eventually_gt_atTop (0 : ℝ),
    ((tendsto_cdf_atTop μX).comp hq_lo_top).eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hq_pos hcdf_half
  have hinj_null : P.real {ω | ¬ Function.Injective (fun j : Fin n ↦ X j.val ω)} = 0 := by
    rw [measureReal_eq_zero_iff, ← compl_compl {ω | ¬ _}]
    exact ae_iff.mp ((ae_injOn_sample_X hmeas hindep hlaw n).mono fun ω hω ↦ by simpa using hω)
  let E₀ := {ω | ¬ Function.Injective (fun j : Fin n ↦ X j.val ω)}
  let E₁ := {ω | ¬ (q_lo n ≤ thresholdOrderStat X n (k n) ω ∧
    thresholdOrderStat X n (k n) ω < q_hi n)}
  let E₂ := {ω | ∃ j ∈ Finset.range n, thresholdOrderStat X n (k n) ω < X j ω ∧
    δ / 4 ≤ |empiricalRiskSet X Y n (X j ω) ω / RSet μX μY (X j ω) - 1|}
  let E₃ := {ω | ∃ z : ℝ, thresholdOrderStat X n (k n) ω ≤ z ∧
    δ / 8 ≤ |productLimitEst X Y n z ω - cdf μX z|}
  let E₄ := {ω | δ ≤ |detSum μX μY X n (q_lo n) (fun z ↦ Real.log (z / q_lo n)) ω /
    FbarX (a n) - γ₁ * cD|}
  let E₅ := {ω | δ ≤ |detSum μX μY X n (q_hi n) (fun _ ↦ 1) ω / FbarX (a n) - cB|}
  let E₆ := {ω | δ ≤ |detSum μX μY X n (q_hi n) (fun z ↦ Real.log (z / q_hi n)) ω /
    FbarX (a n) - γ₁ * cB|}
  let E₇ := {ω | δ ≤ |detSum μX μY X n (q_lo n) (fun _ ↦ 1) ω / FbarX (a n) - cD|}
  have hsub : {ω | ε ≤ ‖(if hkn' : k n < n then
        truncatedHillEstimator X Y n (k n) hkn' ω else 0) - γ₁‖} ⊆
      E₀ ∪ (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇) := by
    intro ω hω; by_contra hnot; simp only [mem_union, not_or] at hnot
    obtain ⟨h0, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩ := hnot
    simp only [E₀, E₁, E₂, E₃, E₄, E₅, E₆, E₇, mem_ofPred_eq] at h0 h1 h2 h3 h4 h5 h6 h7
    push Not at h0 h1 h2 h3 h4 h5 h6 h7
    have hsand := hill_sandwich_of_good hX0 hY0 hp hrvY hδ0 hδ_half (t_lo := q_lo n)
      hq_pos hcdf_half.le h1 h2 h3
    have hFa := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX (a n)
    set dLo := detSum μX μY X n (q_hi n) (fun _ ↦ 1) ω / FbarX (a n)
    set dHi := detSum μX μY X n (q_lo n) (fun _ ↦ 1) ω / FbarX (a n)
    set nLo := detSum μX μY X n (q_hi n) (fun z ↦ Real.log (z / q_hi n)) ω / FbarX (a n)
    set nHi := detSum μX μY X n (q_lo n) (fun z ↦ Real.log (z / q_lo n)) ω / FbarX (a n)
    set HD := hillDenom X Y n (k n) ω / FbarX (a n); set HN := hillNum X Y n (k n) ω / FbarX (a n)
    rw [abs_lt] at h4 h5 h6 h7
    have hδB' : 0 < dLo := by dsimp only [cB] at h5 hδB ⊢; linarith
    have hδC' : 0 < nLo := by dsimp only [cB] at h6 hδC ⊢; linarith
    have hd_lo := (div_le_div_of_nonneg_right hsand.1 hFa.le).trans_eq' (mul_div_assoc _ _ _)
    have hd_hi := (div_le_div_of_nonneg_right hsand.2.1 hFa.le).trans_eq (mul_div_assoc _ _ _)
    have hn_lo := (div_le_div_of_nonneg_right hsand.2.2.1 hFa.le).trans_eq' (mul_div_assoc _ _ _)
    have hn_hi := (div_le_div_of_nonneg_right hsand.2.2.2 hFa.le).trans_eq (mul_div_assoc _ _ _)
    have hDen_pos : 0 < HD := lt_of_lt_of_le (mul_pos (by linarith) hδB') hd_lo
    have h_est : (if hkn' : k n < n then truncatedHillEstimator X Y n (k n) hkn' ω else 0) =
        HN / HD := by
      simp only [hn.2, ↓reduceDIte]
      rw [truncatedHillEstimator_eq_hillNum_div_hillDenom X Y hn.2 ω h0,
        div_div_div_cancel_right₀ hFa.ne']
    have h_hi : HN / HD < γ₁ + ε := by
      have h_φ : ((1 + δ) / (1 - δ)) * ((γ₁ * cD + δ) / (cB - δ)) = φ 1 δ := by
        simp only [φ, cB, cD, one_mul]
      calc HN / HD ≤ ((1 + δ) * nHi) / ((1 - δ) * dLo) := div_le_div₀
            ((mul_nonneg (by linarith) hδC'.le).trans (hn_lo.trans hn_hi)) hn_hi
            (mul_pos (by linarith) hδB') hd_lo
        _ = ((1 + δ) / (1 - δ)) * (nHi / dLo) := mul_div_mul_comm _ _ _ _
        _ ≤ ((1 + δ) / (1 - δ)) * ((γ₁ * cD + δ) / (cB - δ)) := mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) (by linarith [h4.2])
              (by dsimp only [cB] at hδB ⊢; linarith) (by linarith [h5.1]))
            (div_nonneg (by linarith) (by linarith))
        _ < γ₁ + ε := h_φ ▸ hu_lt
    have hdHi_pos : 0 < dHi := lt_of_lt_of_le hδB' (div_le_div_of_nonneg_right
      (detSum_mono_thresh hX0 hY0 hp X n ω (h1.1.trans_lt h1.2).le
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)) hFa.le)
    have h_lo : γ₁ - ε < HN / HD := by
      have h_φ : ((1 - δ) / (1 + δ)) * ((γ₁ * cB - δ) / (cD + δ)) = φ (-1) δ := by
        simp only [φ, cB, cD, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
      calc γ₁ - ε < ((1 - δ) / (1 + δ)) * ((γ₁ * cB - δ) / (cD + δ)) := h_φ ▸ hl_gt
        _ ≤ ((1 - δ) / (1 + δ)) * (nLo / dHi) := mul_le_mul_of_nonneg_left (div_le_div₀
            hδC'.le (by linarith [h6.1]) hdHi_pos (by linarith [h7.2]))
            (div_nonneg (by linarith) (by linarith))
        _ = ((1 - δ) * nLo) / ((1 + δ) * dHi) := (mul_div_mul_comm _ _ _ _).symm
        _ ≤ HN / HD := div_le_div₀ (mul_nonneg (by linarith) hδC'.le |>.trans hn_lo) hn_lo
            hDen_pos hd_hi
    rw [mem_ofPred_eq, Real.norm_eq_abs, h_est] at hω
    exact not_lt_of_ge hω (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hle_u : P.real {ω | ε ≤ ‖(if hkn' : k n < n then
        truncatedHillEstimator X Y n (k n) hkn' ω else 0) - γ₁‖} ≤
      P.real E₁ + P.real E₂ + P.real E₃ + P.real E₄ + P.real E₅ + P.real E₆ + P.real E₇ := by
    have h0 := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    have hU (A B : Set Ω) := measureReal_union_le (μ := P) A B
    rw [show P.real E₀ = 0 from hinj_null, zero_add] at h0
    linarith [h0, hU (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆) E₇, hU (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) E₆,
      hU (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅, hU (E₁ ∪ E₂ ∪ E₃) E₄, hU (E₁ ∪ E₂) E₃, hU E₁ E₂]
  simpa only [E₁, E₂, E₃, E₄, E₅, E₆, E₇, q_lo, q_hi, a, FbarX, cB, cD, γ, RSet] using hle_u

end Papers.arxiv_1507_01548
