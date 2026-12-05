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

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Linear Approximation Remainder and Normalized Denominator Limit

Proves convergence in probability of the normalized truncated Hill denominator to `1` and
vanishing of the $\sqrt{k_n}$-scaled linear remainder in the influence-function expansion of
`hillNum - γ₁ * hillDenom` (`arXiv:1507.01548`, Section 3 and Section 5), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1507_01548.linearNum`, `Papers.arxiv_1507_01548.linearNum_apply`,
  `Papers.arxiv_1507_01548.linearNum_def`: empirical average of the influence function
  `cor1Influence` evaluated at `thresholdOrderStat`.
- `Papers.arxiv_1507_01548.tendsto_prob_hillDenom_div_survivalFun_sub_one`: weak convergence of
  `hillDenom / FbarX (a n)` to `1`.
- `Papers.arxiv_1507_01548.tendsto_prob_hill_linearRemainder`: vanishing in probability of the
  normalized linear approximation remainder.

## Source correspondence

`main.tex` (`arXiv:1507.01548`), Section 3 and Section 5 (Corollary 3.1).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_1507_01548

private noncomputable abbrev RSet (μX μY : Measure ℝ) : ℝ → ℝ :=
  riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)

private noncomputable abbrev tQ (μX μY : Measure ℝ) : ℝ → ℝ := tailQuantile (observedXLaw μX μY)

private noncomputable abbrev cumHazErr {Ω : Type*} (μX μY : Measure ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (z : ℝ) (ω : Ω) : ℝ := ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if z < X i ω
  then (RSet μX μY (X i ω))⁻¹ else 0) - (-Real.log (cdf μX z))

private noncomputable abbrev remU {Ω : Type*} (μX μY : Measure ℝ) (X Y : ℕ → Ω → ℝ)
    (n : ℕ) (q : ℝ) (ω : Ω) : ℝ :=
  (2 / (n : ℝ)) * ∑ j ∈ Finset.range n, if q < X j ω then
    |empiricalRiskSet X Y n (X j ω) ω - RSet μX μY (X j ω)| / (RSet μX μY (X j ω)) ^ 2 else 0

private noncomputable abbrev remB {Ω : Type*} (μX μY : Measure ℝ) (X Y : ℕ → Ω → ℝ) (γ₁ : ℝ)
    (n k : ℕ) (q a : ℝ) (ω : Ω) : ℝ :=
  (2 * Real.sqrt k / (n * survivalFun (cdf μX) a)) * ∑ j ∈ Finset.range n,
    if q < X j ω then (cdf μX (X j ω) / (RSet μX μY (X j ω)) ^ 2) *
      |empiricalRiskSet X Y n (X j ω) ω - RSet μX μY (X j ω)| * (Real.log (X j ω / q) + γ₁)
    else 0

private noncomputable abbrev remA₂ {Ω : Type*} (μX μY : Measure ℝ) (X : ℕ → Ω → ℝ) (γ₁ : ℝ)
    (n k : ℕ) (q a : ℝ) (ω : Ω) : ℝ := (2 * Real.sqrt k / (n * survivalFun (cdf μX) a)) *
  ∑ j ∈ Finset.range n, if q < X j ω then (RSet μX μY (X j ω))⁻¹ *
    |cumHazErr μX μY X n (X j ω) ω| * (Real.log (X j ω / q) + γ₁) else 0

/-! ### 1. Linear Numerator and Normalized Hill Denominator Limit -/

/-- Empirical linear approximation to `hillNum - γ₁ * hillDenom` formed by averaging
`cor1Influence μX μY γ₁ (thresholdOrderStat X n k ω) (X j ω)` over `j < n`. -/
noncomputable def linearNum {Ω : Type*} (μX μY : Measure ℝ) (X : ℕ → Ω → ℝ) (γ₁ : ℝ)
    (n k : ℕ) (ω : Ω) : ℝ := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
  cor1Influence μX μY γ₁ (thresholdOrderStat X n k ω) (X j ω)

/-- Pointwise evaluation of `linearNum`. -/
@[simp] lemma linearNum_apply {Ω : Type*} (μX μY : Measure ℝ) (X : ℕ → Ω → ℝ) (γ₁ : ℝ)
    (n k : ℕ) (ω : Ω) : linearNum μX μY X γ₁ n k ω = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
  cor1Influence μX μY γ₁ (thresholdOrderStat X n k ω) (X j ω) := by rfl

/-- Function-level unfolding of `linearNum`. -/
lemma linearNum_def {Ω : Type*} (μX μY : Measure ℝ) (X : ℕ → Ω → ℝ) (γ₁ : ℝ) (n k : ℕ) :
    linearNum μX μY X γ₁ n k = fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
  cor1Influence μX μY γ₁ (thresholdOrderStat X n k ω) (X j ω) := by rfl

section

variable {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ} {k : ℕ → ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X Y : ℕ → Ω → ℝ}

private lemma hasLaw_X_r (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) (i : ℕ) :
    HasLaw (X i) (observedXLaw μX μY) P :=
  ⟨(hmeas i).1.aemeasurable, by rw [observedXLaw_def, ← (hlaw i).map_eq,
    Measure.map_map measurable_fst ((hmeas i).1.prodMk (hmeas i).2)]; rfl⟩

private lemma measurable_riskSetProb_r (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) : Measurable (RSet μX μY) := by
  rw [show RSet μX μY = fun z ↦ (truncationProb μX μY)⁻¹ * cdf μX z * (1 - cdf μY z) from
    funext fun z ↦ by rw [RSet, riskSetProb_eq_mul_survivalFun hX0 hY0 z, survivalFun_apply]]
  exact (measurable_const.mul (monotone_cdf μX).measurable).mul (measurable_const.sub
    (monotone_cdf μY).measurable)

private lemma riskSetProb_pos_of_cdf_pos_r [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {z : ℝ} (hz : 0 < cdf μX z) : 0 < RSet μX μY z := by
  rw [RSet, riskSetProb_eq_mul_survivalFun hX0 hY0 z]
  exact mul_pos (mul_pos (inv_pos.mpr hp) hz)
    (survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY z)

private lemma riskSetProb_nonneg_r [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) (z : ℝ) : 0 ≤ RSet μX μY z := by
  rw [RSet, riskSetProb_eq_mul_survivalFun hX0 hY0 z, survivalFun_apply]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) (cdf_nonneg μX z)) (sub_nonneg.mpr
    (cdf_le_one μY z))

private lemma riskSetProb_le_one_r [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) (z : ℝ) : RSet μX μY z ≤ 1 := by
  let _ := isProbabilityMeasure_truncatedLaw hp
  rw [RSet, ← truncatedLaw_Iic_prod_Ici_eq_riskSetProb hX0 hY0 hp z]; exact measureReal_le_one

private lemma tendsto_scaled_ratio_atTop_r (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (↑n : ℝ) / (c * k n)) atTop atTop :=
  (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [mul_zero] using hkn_zero.const_mul c) (hkn.mono fun n hn ↦ mul_pos hc
      (div_pos (by exact_mod_cast zero_lt_one.trans hn.1)
        (by exact_mod_cast (zero_lt_one.trans hn.1).trans hn.2))))).congr'
    (hkn.mono fun n hn ↦ by dsimp only [Function.comp_apply]; field_simp
      [(Nat.cast_pos.mpr (zero_lt_one.trans hn.1)).ne',
       (Nat.cast_pos.mpr ((zero_lt_one.trans hn.1).trans hn.2)).ne'])

omit [MeasurableSpace Ω] in
private lemma hillDenom_sandwich_of_good [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {n k : ℕ} {δ t_lo t_hi : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hcdf_lo : (1 / 2 : ℝ) ≤ cdf μX t_lo) {ω : Ω}
    (hbr : t_lo ≤ thresholdOrderStat X n k ω ∧ thresholdOrderStat X n k ω < t_hi)
    (hC_good : ∀ j ∈ Finset.range n, thresholdOrderStat X n k ω < X j ω →
      |empiricalRiskSet X Y n (X j ω) ω / RSet μX μY (X j ω) - 1| < δ / 4)
    (hF_good : ∀ z : ℝ, thresholdOrderStat X n k ω ≤ z →
      |productLimitEst X Y n z ω - cdf μX z| < δ / 8) :
    (1 - δ) * detSum μX μY X n t_hi (fun _ ↦ 1) ω ≤ hillDenom X Y n k ω ∧
      hillDenom X Y n k ω ≤ (1 + δ) * detSum μX μY X n t_lo (fun _ ↦ 1) ω := by
  let T := thresholdOrderStat X n k ω
  have hw_sand (j) (hj : j ∈ Finset.range n) (hXj : T < X j ω) :
      (1 - δ) * (cdf μX (X j ω) / RSet μX μY (X j ω)) ≤
        productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω ∧
      productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω ≤
        (1 + δ) * (cdf μX (X j ω) / RSet μX μY (X j ω)) := by
    let Fn := productLimitEst X Y n (X j ω) ω; let Cn := empiricalRiskSet X Y n (X j ω) ω
    let Cj := RSet μX μY (X j ω); let Fj := cdf μX (X j ω)
    have hcdf_ge := hcdf_lo.trans (monotone_cdf μX (hbr.1.trans hXj.le))
    have hCj : 0 < Cj := riskSetProb_pos_of_cdf_pos_r (z := X j ω) hX0 hY0 hp hrvY (by linarith)
    have hF := abs_lt.mp (hF_good (X j ω) hXj.le); have hC := abs_lt.mp (hC_good j hj hXj)
    have hC_lo := (lt_div_iff₀ hCj).mp (by linarith : 1 - δ / 4 < Cn / Cj)
    have hC_hi := (div_lt_iff₀ hCj).mp (by linarith : Cn / Cj < 1 + δ / 4)
    have hCn := lt_trans (mul_pos (by linarith) hCj) hC_lo
    have hδF : δ / 8 ≤ (δ / 4) * Fj := by nlinarith
    change (1 - δ) * (Fj / Cj) ≤ Fn / Cn ∧ Fn / Cn ≤ (1 + δ) * (Fj / Cj)
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hCj hCn, div_le_div_iff₀ hCn hCj]
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_right hCj.le (by linarith : 0 ≤ Fn -
        (1 - δ / 4) * Fj), mul_le_mul_of_nonneg_left hC_hi.le (by nlinarith : 0 ≤ (1 - δ) * Fj)],
      by nlinarith [mul_le_mul_of_nonneg_right hCj.le (by linarith : 0 ≤ (1 + δ / 4) * Fj - Fn),
        mul_le_mul_of_nonneg_left hC_lo.le (by nlinarith : 0 ≤ (1 + δ) * Fj)]⟩
  have hden_T : (1 - δ) * detSum μX μY X n T (fun _ ↦ 1) ω ≤ hillDenom X Y n k ω ∧
      hillDenom X Y n k ω ≤ (1 + δ) * detSum μX μY X n T (fun _ ↦ 1) ω := by
    simp only [detSum_apply, hillDenom_apply, mul_one, mul_left_comm (1 - δ),
      mul_left_comm (1 + δ)]
    refine ⟨mul_le_mul_of_nonneg_left ?_ (by positivity),
      mul_le_mul_of_nonneg_left ?_ (by positivity)⟩ <;>
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      by_cases hXj : thresholdOrderStat X n k ω < X j ω <;> simp only [T, hXj, ↓reduceIte]
      · first | exact (hw_sand j hj hXj).1 | exact (hw_sand j hj hXj).2
      · rw [mul_zero]
  exact ⟨(mul_le_mul_of_nonneg_left (detSum_mono_thresh hX0 hY0 hp X n ω hbr.2.le
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)) (by linarith)).trans hden_T.1,
    hden_T.2.trans (mul_le_mul_of_nonneg_left (detSum_mono_thresh hX0 hY0 hp X n ω hbr.1
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)) (by linarith))⟩

end

/-- Convergence in probability of the normalized truncated Hill denominator
`hillDenom X Y n (k n) ω / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) (n / k n))`
to `1`. -/
theorem tendsto_prob_hillDenom_div_survivalFun_sub_one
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
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0))
    [IsProbabilityMeasure P]
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
        |hillDenom X Y n (k n) ω /
          survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) ((n : ℝ) / k n)) - 1|})
      atTop (𝓝 0) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hγ₂ := hγ₁.trans hγlt; let γ := harmonicTailIndex γ₁ γ₂; let FbarX := survivalFun (cdf μX)
  let ψ (s x : ℝ) := (1 + s * x) * ((1 + s * x) ^ (γ / γ₁) + s * x)
  have hψ_c (s : ℝ) : ContinuousAt (ψ s) 0 := by dsimp only [ψ]; fun_prop (disch := norm_num)
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp
    (((hψ_c 1).tendsto.eventually (Iio_mem_nhds (by simp [ψ, hε] : ψ 1 0 < 1 + ε))).and
      ((hψ_c (-1)).tendsto.eventually (Ioi_mem_nhds (by simp [ψ, hε] : 1 - ε < ψ (-1) 0))))
  let δ := min (r / 2) (1 / 4); have hδ0 : 0 < δ := lt_min (half_pos hr0) (by norm_num)
  have hδ_half : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨hu_lt, hl_gt⟩ := hr <| Metric.mem_ball.mpr (show dist δ 0 < r by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact (min_le_left _ _).trans_lt (by linarith))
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
  obtain ⟨K₀, hK₀, _, _, T₁, _, hbd_both⟩ :=
    integrableOn_Ioi_inv_riskSetProb_mul_both hX0 hY0 hγ₁ hγlt hrvX hrvY
  have h1_int (t : ℝ) : (survivalFun (cdf μX) t)⁻¹ * ∫ _ in Ioi t, (1 : ℝ) ∂μX = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf,
      ← survivalFun_apply, inv_mul_cancel₀ (survivalFun_cdf_pos_of_isRegularlyVarying
      (μ := μX) ‹_› hrvX t).ne']
  have h_den_lim {c : ℝ} (hc : 0 < c) : Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      |detSum μX μY X n (tQ μX μY ((↑n : ℝ) / (c * k n))) (fun _ ↦ 1) ω / FbarX (a n) -
        c ^ (γ / γ₁)|}) atTop (𝓝 0) := by
    simpa only [one_mul] using tendsto_prob_detSum_div_ratio_ge hX0 hY0 hγ₁ hγlt hrvX hrvY hmeas
      hindep hlaw hkn hk_top hkn_zero hc hδ0 (u₀ := 1) (φ := fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ measurable_const) (by simp_rw [h1_int]; exact tendsto_const_nhds) hK₀
      ((tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero hc).eventually_ge_atTop T₁
        |>.mono fun n hn ↦ (hbd_both _ hn).1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by simpa only
    [add_zero] using ((((h_br.add h_C).add h_F).add (h_den_lim (by linarith :
    (0 : ℝ) < 1 - δ))).add (h_den_lim (by linarith : (0 : ℝ) < 1 + δ))))
  filter_upwards [((tendsto_cdf_atTop μX).comp hq_lo_top).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hcdf_half
  let E₁ := {ω | ¬ (q_lo n ≤ thresholdOrderStat X n (k n) ω ∧
    thresholdOrderStat X n (k n) ω < q_hi n)}
  let E₂ := {ω | ∃ j ∈ Finset.range n, thresholdOrderStat X n (k n) ω < X j ω ∧
    δ / 4 ≤ |empiricalRiskSet X Y n (X j ω) ω / RSet μX μY (X j ω) - 1|}
  let E₃ := {ω | ∃ z : ℝ, thresholdOrderStat X n (k n) ω ≤ z ∧
    δ / 8 ≤ |productLimitEst X Y n z ω - cdf μX z|}
  let E₄ := {ω | δ ≤ |detSum μX μY X n (q_hi n) (fun _ ↦ 1) ω / FbarX (a n) - cB|}
  let E₅ := {ω | δ ≤ |detSum μX μY X n (q_lo n) (fun _ ↦ 1) ω / FbarX (a n) - cD|}
  have hsub : {ω | ε ≤ |hillDenom X Y n (k n) ω / FbarX (a n) - 1|} ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ := by
    intro ω hω; by_contra hnot; simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
    simp only [E₁, E₂, E₃, E₄, E₅, mem_ofPred_eq] at h1 h2 h3 h4 h5; push Not at h1 h2 h3 h4 h5
    have hsand := hillDenom_sandwich_of_good hX0 hY0 hp hrvY hδ0 hδ_half (t_lo := q_lo n)
      hcdf_half.le h1 h2 h3
    have hFa := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX (a n)
    rw [abs_lt] at h4 h5; rw [mem_ofPred_eq] at hω
    have hd_lo := (div_le_div_of_nonneg_right hsand.1 hFa.le).trans_eq' (mul_div_assoc _ _ _)
    have hd_hi := (div_le_div_of_nonneg_right hsand.2 hFa.le).trans_eq (mul_div_assoc _ _ _)
    simp only [ψ, neg_one_mul, one_mul, ← sub_eq_add_neg] at hl_gt hu_lt
    have hl' := hl_gt.trans ((mul_lt_mul_of_pos_left (by linarith [h4.1] : cB - δ <
      detSum μX μY X n (q_hi n) (fun _ ↦ 1) ω / FbarX (a n)) (by linarith)).trans_le hd_lo)
    have hu' := hd_hi.trans_lt ((mul_lt_mul_of_pos_left (by linarith [h5.2] : detSum μX μY X
      n (q_lo n) (fun _ ↦ 1) ω / FbarX (a n) < cD + δ) (by linarith)).trans hu_lt)
    exact not_lt_of_ge hω (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hU (A B : Set Ω) := measureReal_union_le (μ := P) A B
  simpa only [E₁, E₂, E₃, E₄, E₅, q_lo, q_hi, a, FbarX, cB, cD, γ, RSet] using
    (measureReal_mono hsub (measure_ne_top P _)).trans (by
      linarith [hU (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅, hU (E₁ ∪ E₂ ∪ E₃) E₄, hU (E₁ ∪ E₂) E₃, hU E₁ E₂])

private lemma inv_riskSetProb_le_two_cdf_div {C F : ℝ} (hC : 0 < C) (hF : (1 / 2 : ℝ) ≤ F) :
    C⁻¹ ≤ 2 * (F / C) := by rw [div_eq_mul_inv]; nlinarith [inv_nonneg.mpr hC.le]

private lemma log_div_add_nonneg {q z γ₁ : ℝ} (hq : 0 < q) (hγ₁ : 0 ≤ γ₁) (hz : q ≤ z) :
    0 ≤ Real.log (z / q) + γ₁ := add_nonneg (Real.log_nonneg ((one_le_div hq).mpr hz)) hγ₁

private lemma measurable_log_div_add (q γ₁ : ℝ) : Measurable (fun z ↦ Real.log (z / q) + γ₁) :=
  (Real.measurable_log.comp (measurable_id.div_const q)).add_const γ₁

section

variable {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ} {k : ℕ → ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X Y : ℕ → Ω → ℝ}

/-! ### 2. Tail Moment Bounds and `detSum` Tightness -/

private lemma lintegral_Ioi_rpow_riskSetProb_bounds [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγlt : γ₁ < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    ∃ K > 0, ∃ T > 0, ∀ t ≥ T, ∀ a ∈ Icc (0 : ℝ) 1,
      ∫⁻ z in Ioi t, ENNReal.ofReal ((RSet μX μY z) ^ (-a) * (Real.log (z / t) + γ₁)) ∂μX ≤
        ENNReal.ofReal (K * (RSet μX μY t) ^ (-a) * survivalFun (cdf μX) t) ∧
      ∫⁻ z in Ioi t, ENNReal.ofReal ((RSet μX μY z) ^ (-a)) ∂μX ≤
        ENNReal.ofReal (K * (RSet μX μY t) ^ (-a) * survivalFun (cdf μX) t) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let FbarX := survivalFun (cdf μX); have hC_meas := measurable_riskSetProb_r μX μY hX0 hY0
  obtain ⟨K₀, hK₀, K₂, hK₂, T₀, _, hbd_both⟩ :=
    integrableOn_Ioi_inv_riskSetProb_mul_both hX0 hY0 hγ₁ hγlt hrvX hrvY
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_inv_survivalFun_mul_integral_Ioi_log_div hγ₁
    hrvX).eventually (Ioo_mem_nhds (half_lt_self hγ₁) (by linarith : γ₁ < 2 * γ₁)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((tendsto_cdf_atTop μX).eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let K_log := 3 * γ₁ + (1 + γ₁) * K₀ + K₂; have hK_log : 0 < K_log := by positivity
  refine ⟨(1 + γ₁⁻¹) * K_log, by positivity, max (max T₀ T₁) (max T₂ 1),
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _)), fun t ht a ha ↦ ?_⟩
  simp only [max_le_iff] at ht; obtain ⟨⟨ht₀, ht₁⟩, ht₂, ht_one⟩ := ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_one
  have hF_pos := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX t
  have hCt_pos := riskSetProb_pos_of_cdf_pos_r hX0 hY0 hp hrvY (hT₂ t ht₂)
  obtain ⟨⟨hint0, hle0⟩, ⟨hint2, hle2⟩⟩ := hbd_both t ht₀
  obtain ⟨hlog_gt, hlog_lt⟩ := hT₁ t ht₁
  have hint_log : IntegrableOn (fun z ↦ Real.log (z / t)) (Ioi t) μX := by
    by_contra hnot; rw [integral_undef hnot, mul_zero] at hlog_gt; linarith
  have hle_log : ∫ z in Ioi t, Real.log (z / t) ∂μX ≤ 2 * γ₁ * FbarX t := by
    linarith [(inv_mul_le_iff₀ hF_pos).mp hlog_lt.le]
  have hle_c : ∫ _ in Ioi t, γ₁ ∂μX = γ₁ * FbarX t := by
    rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf,
      ← survivalFun_apply, mul_comm]
  let c₀ := (RSet μX μY t) ^ (-a); let c₁ := c₀ * (RSet μX μY t * (1 + γ₁))
  let c₂ := c₀ * RSet μX μY t; have hc₀_nn : 0 ≤ c₀ := Real.rpow_nonneg hCt_pos.le _
  let g : ℝ → ℝ := fun z ↦ c₀ * (Real.log (z / t) + γ₁) +
    c₁ * ((RSet μX μY z)⁻¹ * (1 : ℝ) ^ 2) + c₂ * ((RSet μX μY z)⁻¹ * (Real.log (z / t)) ^ 2)
  have hint_01 : IntegrableOn (fun z ↦ c₀ * (Real.log (z / t) + γ₁)) (Ioi t) μX :=
    (hint_log.add (integrable_const γ₁).integrableOn).const_mul c₀
  have hint_012 : IntegrableOn (fun z ↦ c₀ * (Real.log (z / t) + γ₁) +
      c₁ * ((RSet μX μY z)⁻¹ * (1 : ℝ) ^ 2)) (Ioi t) μX := hint_01.add (hint0.const_mul c₁)
  have hint_g : IntegrableOn g (Ioi t) μX := hint_012.add (hint2.const_mul c₂)
  have hle_g : ∫ z in Ioi t, g z ∂μX ≤ K_log * c₀ * FbarX t := by
    dsimp only [g]
    rw [integral_add hint_012 (hint2.const_mul c₂), integral_add hint_01 (hint0.const_mul c₁),
      integral_const_mul c₁, integral_const_mul c₂, integral_const_mul c₀,
      integral_add hint_log (integrable_const γ₁).integrableOn, hle_c]
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hle_log le_rfl) hc₀_nn)
      (mul_le_mul_of_nonneg_left hle0 (by positivity)))
      (mul_le_mul_of_nonneg_left hle2 (by positivity))).trans_eq ?_
    dsimp only [K_log, c₁, c₂]; field_simp [hCt_pos.ne']; ring
  have hpt : ∀ z ∈ Ioi t, 0 ≤ (RSet μX μY z) ^ (-a) * (Real.log (z / t) + γ₁) ∧
      (RSet μX μY z) ^ (-a) * (Real.log (z / t) + γ₁) ≤ g z := fun z hz ↦ by
    have hCz := riskSetProb_pos_of_cdf_pos_r (z := z) hX0 hY0 hp hrvY
      ((hT₂ t ht₂).trans_le (monotone_cdf μX hz.le))
    have hu := Real.log_nonneg ((one_le_div ht_pos).mpr hz.le)
    refine ⟨mul_nonneg (Real.rpow_nonneg hCz.le _) (by linarith), ?_⟩
    have hCa : (RSet μX μY z) ^ (-a) ≤ c₀ * (1 + RSet μX μY t * (RSet μX μY z)⁻¹) := by
      rw [show (RSet μX μY z) ^ (-a) = c₀ * (RSet μX μY t / RSet μX μY z) ^ a from by
        dsimp only [c₀]; rw [Real.div_rpow hCt_pos.le hCz.le, Real.rpow_neg hCt_pos.le,
          Real.rpow_neg hCz.le]
        field_simp [(Real.rpow_pos_of_pos hCt_pos a).ne', (Real.rpow_pos_of_pos hCz a).ne']]
      refine mul_le_mul_of_nonneg_left ?_ hc₀_nn
      rcases le_or_gt (RSet μX μY t / RSet μX μY z) 1 with hx1 | hx1
      · exact (Real.rpow_le_one (div_nonneg hCt_pos.le hCz.le) hx1 ha.1).trans
          (by linarith [mul_nonneg hCt_pos.le (inv_nonneg.mpr hCz.le)])
      · exact (Real.rpow_le_rpow_of_exponent_le hx1.le ha.2).trans
          (by rw [Real.rpow_one, div_eq_mul_inv]; linarith)
    have hlog_sq : Real.log (z / t) + γ₁ ≤ 1 + γ₁ + (Real.log (z / t)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (z / t) - 1)]
    have hmul := mul_le_mul_of_nonneg_left hlog_sq
      (by positivity : 0 ≤ c₀ * RSet μX μY t * (RSet μX μY z)⁻¹)
    refine ((mul_le_mul_of_nonneg_right hCa (by linarith)).trans_eq (by ring)).trans
      ((add_le_add_left hmul (c₀ * (Real.log (z / t) + γ₁))).trans_eq
        (by dsimp only [g, c₁, c₂]; ring))
  have hm_lhs : Measurable (fun z ↦ (RSet μX μY z) ^ (-a) * (Real.log (z / t) + γ₁)) :=
    (hC_meas.pow_const (-a)).mul (measurable_log_div_add t γ₁)
  have hint_lhs := hint_g.mono' hm_lhs.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpt z hz).1]; exact (hpt z hz).2)
  have h1 : ∫⁻ z in Ioi t, ENNReal.ofReal ((RSet μX μY z) ^ (-a) * (Real.log (z / t) + γ₁)) ∂μX ≤
      ENNReal.ofReal (K_log * c₀ * FbarX t) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ (hpt z hz).1)]
    exact ENNReal.ofReal_le_ofReal ((setIntegral_mono_on hint_lhs hint_g measurableSet_Ioi
      fun z hz ↦ (hpt z hz).2).trans hle_g)
  have h2_mul : ∫⁻ z in Ioi t, ENNReal.ofReal ((RSet μX μY z) ^ (-a)) ∂μX ≤
      ENNReal.ofReal γ₁⁻¹ * ∫⁻ z in Ioi t,
        ENNReal.ofReal ((RSet μX μY z) ^ (-a) * (Real.log (z / t) + γ₁)) ∂μX := by
    have hm_of : Measurable (fun z ↦ ENNReal.ofReal ((RSet μX μY z) ^ (-a) *
        (Real.log (z / t) + γ₁))) := ENNReal.measurable_ofReal.comp hm_lhs
    rw [← lintegral_const_mul _ hm_of]
    refine setLIntegral_mono' measurableSet_Ioi fun z hz ↦ ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hγ₁.le), mul_left_comm]
    refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right
      (Real.rpow_nonneg (riskSetProb_nonneg_r hX0 hY0 hp z) (-a)) ?_)
    have := Real.log_nonneg ((one_le_div ht_pos).mpr hz.le)
    rw [mul_add, inv_mul_cancel₀ hγ₁.ne']; exact le_add_of_nonneg_left (by positivity)
  have hcf : 0 ≤ K_log * c₀ * FbarX t := by positivity
  dsimp only [FbarX, c₀] at h1 hcf
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal (by nlinarith [inv_nonneg.mpr hγ₁.le])),
    (h2_mul.trans ((mul_le_mul_of_nonneg_left h1 zero_le).trans_eq (ENNReal.ofReal_mul
      (inv_nonneg.mpr hγ₁.le)).symm)).trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩

private lemma tendsto_prob_detSum_log_add_ge [IsProbabilityMeasure P] [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγlt : γ₁ < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    let q_lo : ℕ → ℝ := fun n ↦ tQ μX μY ((↑n : ℝ) / (2 * k n))
    let a : ℕ → ℝ := fun n ↦ tQ μX μY ((↑n : ℝ) / k n)
    let K_D := 2 * γ₁ * (2 : ℝ) ^ (harmonicTailIndex γ₁ γ₂ / γ₁) + 1
    Tendsto (fun n : ℕ ↦ P.real {ω | K_D ≤
        detSum μX μY X n (q_lo n) (fun z ↦ Real.log (z / q_lo n) + γ₁) ω /
          survivalFun (cdf μX) (a n)}) atTop (𝓝 0) := by
  intro q_lo a K_D
  obtain ⟨K₀, hK₀, K₂, hK₂, T₁, _, hbd_both⟩ :=
    integrableOn_Ioi_inv_riskSetProb_mul_both hX0 hY0 hγ₁ hγlt hrvX hrvY
  have hq_lo_top :=
    tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero (by norm_num : (0 : ℝ) < 2)
  have hlog_mean : Tendsto (fun n : ℕ ↦ (survivalFun (cdf μX) (q_lo n))⁻¹ *
      ∫ z in Ioi (q_lo n), (Real.log (z / q_lo n) + γ₁) ∂μX) atTop (𝓝 (2 * γ₁)) := by
    have hlog := (tendsto_inv_survivalFun_mul_integral_Ioi_log_div hγ₁ hrvX).comp hq_lo_top
    refine ((hlog.add_const γ₁).congr' ?_).trans_eq (by ring_nf)
    filter_upwards [hlog.eventually (Ioi_mem_nhds (half_lt_self hγ₁))] with n hn_pos
    have hF_pos := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX (q_lo n)
    have hint_log : IntegrableOn (fun z ↦ Real.log (z / q_lo n)) (Ioi (q_lo n)) μX := by
      by_contra hnot; dsimp only [Function.comp_apply] at hn_pos
      rw [integral_undef hnot, mul_zero] at hn_pos; linarith
    dsimp only [Function.comp_apply, q_lo] at hF_pos hint_log ⊢
    rw [integral_add hint_log (integrable_const γ₁).integrableOn, mul_add, setIntegral_const,
      smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_apply]
    field_simp [hF_pos.ne']
  let K := 2 * K₂ + 2 * γ₁ ^ 2 * K₀; have hK : 0 < K := by positivity
  have hL2 : ∀ᶠ n : ℕ in atTop, IntegrableOn (fun z ↦ (RSet μX μY z)⁻¹ *
      (Real.log (z / q_lo n) + γ₁) ^ 2) (Ioi (q_lo n)) μX ∧ ∫ z in Ioi (q_lo n),
      (RSet μX μY z)⁻¹ * (Real.log (z / q_lo n) + γ₁) ^ 2 ∂μX ≤
      K * (RSet μX μY (q_lo n))⁻¹ * survivalFun (cdf μX) (q_lo n) := by
    have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
    filter_upwards [hq_lo_top.eventually_ge_atTop T₁] with n hqT
    obtain ⟨⟨hint0, hle0⟩, ⟨hint2, hle2⟩⟩ := hbd_both (q_lo n) hqT
    have hmaj_int := (hint2.const_mul 2).add (hint0.const_mul (2 * γ₁ ^ 2))
    have hpt (z : ℝ) : (RSet μX μY z)⁻¹ * (Real.log (z / q_lo n) + γ₁) ^ 2 ≤ 2 * ((RSet μX μY z)⁻¹
        * (Real.log (z / q_lo n)) ^ 2) + (2 * γ₁ ^ 2) * ((RSet μX μY z)⁻¹ * (1 : ℝ) ^ 2) := by
      have := inv_nonneg.mpr (riskSetProb_nonneg_r hX0 hY0 hp z)
      nlinarith [mul_nonneg this (sq_nonneg (Real.log (z / q_lo n) - γ₁))]
    have hint_phi : IntegrableOn (fun z ↦ (RSet μX μY z)⁻¹ * (Real.log (z / q_lo n) + γ₁) ^ 2)
        (Ioi (q_lo n)) μX := hmaj_int.mono' ((measurable_riskSetProb_r μX μY hX0 hY0).inv.mul
      ((measurable_log_div_add (q_lo n) γ₁).pow_const 2)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun z _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (inv_nonneg.mpr (riskSetProb_nonneg_r hX0 hY0 hp z)) (sq_nonneg _))]; exact hpt z)
    refine ⟨hint_phi, (setIntegral_mono_on hint_phi hmaj_int measurableSet_Ioi fun z _ ↦
        hpt z).trans ?_⟩
    dsimp only [Pi.add_apply]
    rw [integral_add (hint2.const_mul 2) (hint0.const_mul (2 * γ₁ ^ 2)),
      integral_const_mul, integral_const_mul]; nlinarith [hle0, hle2]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono (fun ω hω ↦ by
      rw [mem_ofPred_eq] at hω ⊢
      exact (le_abs_self _).trans' (by dsimp only [K_D, q_lo, a, tQ] at hω ⊢; linarith))
      (measure_ne_top P _))
    (tendsto_prob_detSum_div_ratio_ge hX0 hY0 hγ₁ hγlt hrvX hrvY hmeas hindep hlaw hkn hk_top
      hkn_zero (by norm_num : (0 : ℝ) < 2) zero_lt_one
      (φ := fun n z ↦ Real.log (z / q_lo n) + γ₁) (fun n ↦ measurable_log_div_add (q_lo n) γ₁)
      hlog_mean hK hL2)

/-! ### 3. Deterministic Remainder Decomposition -/

omit [MeasurableSpace Ω] in
private lemma remainder_eq_sum_sub {n k : ℕ} (γ₁ : ℝ) (ω : Ω) :
    hillNum X Y n k ω - γ₁ * hillDenom X Y n k ω - linearNum μX μY X γ₁ n k ω =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, if thresholdOrderStat X n k ω < X j ω then
          (productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω -
            cdf μX (X j ω) / RSet μX μY (X j ω)) *
          (Real.log (X j ω / thresholdOrderStat X n k ω) - γ₁) else 0 := by
  simp only [hillNum_apply, hillDenom_apply, linearNum_apply, cor1Influence_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

omit [MeasurableSpace Ω] in
private lemma remainder_bound_of_good [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY) (hγ₁ : 0 < γ₁)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) {n : ℕ} (hn : 0 < n) {k : ℕ}
    {q_lo a : ℝ} (hq_pos : 0 < q_lo) (hcdf_half : (1 / 2 : ℝ) ≤ cdf μX q_lo) {ω : Ω}
    (hq_le : q_lo ≤ thresholdOrderStat X n k ω)
    (hC_good : ∀ j ∈ Finset.range n, thresholdOrderStat X n k ω < X j ω →
      |empiricalRiskSet X Y n (X j ω) ω / RSet μX μY (X j ω) - 1| < 1 / 2) :
    let Φ := fun z ↦ Real.log (z / q_lo) + γ₁
    |Real.sqrt k * (hillNum X Y n k ω - γ₁ * hillDenom X Y n k ω - linearNum μX μY X γ₁ n k ω) /
        survivalFun (cdf μX) a| ≤
      4 * (Real.sqrt k * remU μX μY X Y n q_lo ω) *
          (detSum μX μY X n q_lo Φ ω / survivalFun (cdf μX) a) +
        remB μX μY X Y γ₁ n k q_lo a ω + remA₂ μX μY X γ₁ n k q_lo a ω := by
  intro Φ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hFa := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX a
  have hsurvY := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY
  let T := thresholdOrderStat X n k ω; have hT_pos : 0 < T := hq_pos.trans_le hq_le
  let U := remU μX μY X Y n q_lo ω
  have hC_half {j : ℕ} (hj : j ∈ Finset.range n) (hXj : T < X j ω) :
      0 < RSet μX μY (X j ω) ∧ RSet μX μY (X j ω) / 2 < empiricalRiskSet X Y n (X j ω) ω := by
    have hCj := riskSetProb_pos_of_cdf_pos_r (z := X j ω) hX0 hY0 hp hrvY
      (by linarith [hcdf_half.trans (monotone_cdf μX (hq_le.trans hXj.le))])
    exact ⟨hCj, by linarith [(lt_div_iff₀ hCj).mp (by linarith [(abs_lt.mp
      (hC_good j hj hXj)).1] : (1 / 2 : ℝ) < empiricalRiskSet X Y n (X j ω) ω /
      RSet μX μY (X j ω))]⟩
  have hU_nn : 0 ≤ U := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by
    split_ifs; exacts [div_nonneg (abs_nonneg _) (sq_nonneg _), le_rfl])
  have hU_bd (j : ℕ) (hj : j ∈ Finset.range n) (hXj : T < X j ω) : |((n : ℝ)⁻¹ * ∑ i ∈
      Finset.range n, if X j ω < X i ω then (empiricalRiskSet X Y n (X i ω) ω)⁻¹ -
        (RSet μX μY (X i ω))⁻¹ else 0)| ≤ U := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hn_pos.le)).trans ?_
    dsimp only [U, remU]; rw [div_eq_mul_inv, mul_comm (2 : ℝ), mul_assoc]
    conv_rhs => rw [Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (inv_nonneg.mpr hn_pos.le)
    by_cases hXji : X j ω < X i ω
    · obtain ⟨hCi, hCn_gt⟩ := hC_half hi (hXj.trans hXji); have hCn := (half_pos hCi).trans hCn_gt
      simp only [hXji, hq_le.trans_lt (hXj.trans hXji), ↓reduceIte]
      rw [show (empiricalRiskSet X Y n (X i ω) ω)⁻¹ - (RSet μX μY (X i ω))⁻¹ =
          (RSet μX μY (X i ω) - empiricalRiskSet X Y n (X i ω) ω) / (empiricalRiskSet X Y n
            (X i ω) ω * RSet μX μY (X i ω)) by field_simp [hCn.ne', hCi.ne'], abs_div,
        abs_sub_comm, abs_of_pos (mul_pos hCn hCi)]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (half_pos hCi) hCi)
        (mul_le_mul_of_nonneg_right hCn_gt.le hCi.le)).trans_eq (by field_simp [hCi.ne'])
    · simp only [hXji, ↓reduceIte, abs_zero]; split_ifs <;> positivity
  let termU (j : ℕ) := if q_lo < X j ω then (cdf μX (X j ω) / RSet μX μY (X j ω)) *
    Φ (X j ω) else 0
  let termB (j : ℕ) := if q_lo < X j ω then (cdf μX (X j ω) / (RSet μX μY (X j ω)) ^ 2) *
    |empiricalRiskSet X Y n (X j ω) ω - RSet μX μY (X j ω)| * Φ (X j ω) else 0
  let termA (j : ℕ) := if q_lo < X j ω then
    (RSet μX μY (X j ω))⁻¹ * |cumHazErr μX μY X n (X j ω) ω| * Φ (X j ω) else 0
  have hterm : ∀ j ∈ Finset.range n,
      |(if T < X j ω then (productLimitEst X Y n (X j ω) ω / empiricalRiskSet X Y n (X j ω) ω -
          cdf μX (X j ω) / RSet μX μY (X j ω)) * (Real.log (X j ω / T) - γ₁) else 0)| ≤
      4 * U * termU j + 2 * termB j + 2 * termA j := by
    intro j hj; by_cases hXj : T < X j ω
    · have hqj := hq_le.trans_lt hXj; have hcdf_ge := hcdf_half.trans (monotone_cdf μX hqj.le)
      have hcdf_pos : 0 < cdf μX (X j ω) := by linarith
      obtain ⟨hCj, hCn_gt⟩ := hC_half hj hXj; have hCn := (half_pos hCj).trans hCn_gt
      let Fn := productLimitEst X Y n (X j ω) ω; let Cn := empiricalRiskSet X Y n (X j ω) ω
      let Cj := RSet μX μY (X j ω); let Fj := cdf μX (X j ω)
      have hCinv_le : Cn⁻¹ ≤ 2 * Cj⁻¹ :=
        (inv_anti₀ (half_pos hCj) hCn_gt.le).trans_eq (by rw [inv_div]; ring)
      have hPhi_nn := log_div_add_nonneg hq_pos hγ₁.le hqj.le
      have hlog_bd : |Real.log (X j ω / T) - γ₁| ≤ Φ (X j ω) := abs_le.mpr ⟨by
        dsimp only [Φ]; linarith [Real.log_nonneg ((one_le_div hT_pos).mpr hXj.le),
          Real.log_nonneg ((one_le_div hq_pos).mpr hqj.le)], by
        dsimp only [Φ]; linarith [Real.log_le_log (div_pos (hT_pos.trans hXj) hT_pos)
          (div_le_div_of_nonneg_left (hT_pos.trans hXj).le hq_pos hq_le)]⟩
      have hF_bd := abs_productLimitEst_sub_cdf_le X Y hX0 hY0 hp n hcdf_pos
        (fun w _ ↦ hsurvY w) ω
      rw [cumHazard_eq_neg_log_cdf hX0 hY0 hp hcdf_pos (fun w _ ↦ hsurvY w)] at hF_bd
      have hF_le : |Fn - Fj| ≤ U + |cumHazErr μX μY X n (X j ω) ω| := by
        refine hF_bd.trans ((le_of_eq (congrArg abs ?_)).trans
          ((abs_add_le _ _).trans (add_le_add (hU_bd j hj hXj) le_rfl)))
        dsimp only [Fn, Fj, cumHazErr]
        rw [← sub_add_sub_cancel _ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if X j ω < X i ω then (RSet μX μY (X i ω))⁻¹ else 0) (-Real.log Fj),
          ← mul_sub, ← Finset.sum_sub_distrib]
        congr 2; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      have hdiff_le : |Fn / Cn - Fj / Cj| ≤ (2 * Cj⁻¹) * (U + |cumHazErr μX μY X n (X j ω) ω|) +
          2 * ((Fj / Cj ^ 2) * |Cn - Cj|) := by
        rw [show Fn / Cn - Fj / Cj = (Fn - Fj) * Cn⁻¹ + Fj * (Cj - Cn) * (Cn⁻¹ * Cj⁻¹) by
          dsimp only [Fn, Cn, Cj, Fj]; field_simp [hCn.ne', hCj.ne']; ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (inv_pos.mpr hCn)]
          exact (mul_le_mul hF_le hCinv_le (inv_pos.mpr hCn).le (by positivity)).trans_eq
            (mul_comm _ _)
        · rw [abs_mul, abs_mul, abs_of_pos hcdf_pos, abs_sub_comm,
            abs_of_pos (mul_pos (inv_pos.mpr hCn) (inv_pos.mpr hCj))]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCinv_le
            (inv_nonneg.mpr hCj.le)) (mul_nonneg hcdf_pos.le (abs_nonneg _))).trans_eq
            (by dsimp only [Fn, Cn, Cj, Fj]; field_simp [hCj.ne'])
      have h1_le := inv_riskSetProb_le_two_cdf_div hCj hcdf_ge
      simp only [hXj, hqj, ↓reduceIte, termU, termB, termA]; rw [abs_mul]
      refine (mul_le_mul hdiff_le hlog_bd (abs_nonneg _) (by positivity)).trans ?_
      dsimp only [Fn, Cn, Cj, Fj] at h1_le hdiff_le ⊢
      nlinarith [mul_le_mul_of_nonneg_right h1_le (mul_nonneg hU_nn hPhi_nn)]
    · simp only [hXj, ↓reduceIte, abs_zero, termU, termB, termA]; split_ifs with hqj
      · have := riskSetProb_nonneg_r hX0 hY0 hp (X j ω); have := cdf_nonneg μX (X j ω)
        have := log_div_add_nonneg hq_pos hγ₁.le hqj.le; positivity
      · norm_num
  rw [remainder_eq_sum_sub, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hFa,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hsum_le := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq
    (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le
    (inv_nonneg.mpr hn_pos.le)) (Real.sqrt_nonneg k)) hFa.le).trans_eq ?_
  rw [detSum_apply]; dsimp only [U, remU, remB, remA₂, termU, termB, termA, Φ]
  field_simp [hn_pos.ne', hFa.ne']

/-! ### 4. Decoupling and `lintegral` Expectations -/

private lemma measurable_empiricalRiskSet_pair {Ω' : Type*} (X Y : ℕ → Ω' → ℝ)
    [MeasurableSpace Ω'] (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i)) (n : ℕ) :
    Measurable (fun p : ℝ × Ω' ↦ empiricalRiskSet X Y n p.1 p.2) := by
  rw [show (fun p : ℝ × Ω' ↦ empiricalRiskSet X Y n p.1 p.2) = fun p ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, if X i p.2 ≤ p.1 ∧ p.1 ≤ Y i p.2 then (1 : ℝ) else 0 from
      funext fun p ↦ empiricalRiskSet_apply X Y n p.1 p.2]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurableSet_le ((hmeas i).1.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst ((hmeas i).2.comp measurable_snd)))
    measurable_const measurable_const)

private lemma measurable_eta1 (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) : Measurable (fun p : ℝ × ℝ × ℝ ↦
      (if p.2.1 ≤ p.1 ∧ p.1 ≤ p.2.2 then (1 : ℝ) else 0) - RSet μX μY p.1) :=
  (Measurable.ite ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
    (measurableSet_le measurable_fst (measurable_snd.comp measurable_snd))) measurable_const
    measurable_const).sub ((measurable_riskSetProb_r μX μY hX0 hY0).comp measurable_fst)

private lemma measurable_eta2 (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) : Measurable (fun p : ℝ × ℝ × ℝ ↦
      (if p.1 < p.2.1 then (RSet μX μY p.2.1)⁻¹ else 0) - (-Real.log (cdf μX p.1))) :=
  (Measurable.ite (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
      ((measurable_riskSetProb_r μX μY hX0 hY0).comp (measurable_fst.comp measurable_snd)).inv
      measurable_const).sub (((monotone_cdf μX).measurable.comp measurable_fst).log.neg)

private lemma lintegral_sum_decouple_le [IsProbabilityMeasure P]
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {n : ℕ} (hn : 0 < n) (j : ℕ) (t : ℝ) {w b V : ℝ → ℝ} (hw_meas : Measurable w)
    (hb_meas : Measurable b) (hw_nn : ∀ z ∈ Ioi t, 0 ≤ w z) (hb_nn : ∀ z ∈ Ioi t, 0 ≤ b z)
    (hV_nn : ∀ z ∈ Ioi t, 0 ≤ V z) {η : ℝ → ℝ × ℝ → ℝ}
    (hη_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ η p.1 p.2))
    (hη_mem : ∀ z ∈ Ioi t, ∀ i ∈ (Finset.range n).erase j,
      MemLp (fun ω ↦ η z (X i ω, Y i ω)) 2 P)
    (hη_mean : ∀ z ∈ Ioi t, ∀ i ∈ (Finset.range n).erase j,
      ∫ ω, η z (X i ω, Y i ω) ∂P = 0)
    (hη_var : ∀ z ∈ Ioi t, ∀ i ∈ (Finset.range n).erase j,
      Var[fun ω ↦ η z (X i ω, Y i ω); P] ≤ V z) :
    ∫⁻ ω, ENNReal.ofReal (if t < X j ω then w (X j ω) * (b (X j ω) +
        |(n : ℝ)⁻¹ * ∑ i ∈ (Finset.range n).erase j, η (X j ω) (X i ω, Y i ω)|) else 0) ∂P ≤
      ∫⁻ z in Ioi t, ENNReal.ofReal (w z * (b z + Real.sqrt (V z / n)))
        ∂(observedXLaw μX μY) := by
  let S := (Finset.range n).erase j; let V_j : Ω → ↥S → ℝ × ℝ := fun ω i ↦ (X i.1 ω, Y i.1 ω)
  have hVj_meas : Measurable V_j := Measurable.of_eval fun i ↦ (hmeas i.1).1.prodMk (hmeas i.1).2
  let _ : IsProbabilityMeasure (P.map V_j) :=
    (Measure.isProbabilityMeasure_map_iff hVj_meas.aemeasurable).mpr inferInstance
  have hXj_Vj : IndepFun (X j) V_j P := (hindep.indepFun_finset {j} S
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j _))
    (fun i ↦ (hmeas i).1.prodMk (hmeas i).2)).comp (ψ := id)
    (φ := fun v : ↥({j} : Finset ℕ) → ℝ × ℝ ↦ (v ⟨j, Finset.mem_singleton_self j⟩).1)
    (measurable_fst.comp (measurable_pi_apply _)) measurable_id
  have hmap_prod : P.map (fun ω ↦ (X j ω, V_j ω)) = (observedXLaw μX μY).prod (P.map V_j) := by
    rw [hXj_Vj.map_prod_eq_prod_map_map (hmeas j).1.aemeasurable hVj_meas.aemeasurable,
      (hasLaw_X_r hmeas hlaw j).map_eq]
  let F : ℝ × (↥S → ℝ × ℝ) → ℝ := fun p ↦ if t < p.1 then
    w p.1 * (b p.1 + |(n : ℝ)⁻¹ * ∑ i : ↥S, η p.1 (p.2 i)|) else 0
  have hF_meas : Measurable F := Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((hw_meas.comp measurable_fst).mul ((hb_meas.comp measurable_fst).add
      (continuous_abs.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        hη_meas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))))))
    measurable_const
  have h_out : (fun z : ℝ ↦ ∫⁻ v, ENNReal.ofReal (F (z, v)) ∂(P.map V_j)) =
      (Ioi t).indicator (fun z : ℝ ↦ ∫⁻ ω, ENNReal.ofReal (F (z, V_j ω)) ∂P) := by
    ext z; by_cases hz : t < z
    · rw [Set.indicator_of_mem hz]; exact lintegral_map
        (ENNReal.measurable_ofReal.comp (hF_meas.comp (measurable_const.prodMk measurable_id)))
        hVj_meas
    · simp [F, hz]
  rw [show (fun ω ↦ ENNReal.ofReal (if t < X j ω then w (X j ω) * (b (X j ω) +
        |(n : ℝ)⁻¹ * ∑ i ∈ S, η (X j ω) (X i ω, Y i ω)|) else 0)) =
      fun ω ↦ (ENNReal.ofReal ∘ F) (X j ω, V_j ω) from funext fun ω ↦ by
        dsimp only [Function.comp_apply, F, V_j]; rw [← Finset.sum_coe_sort S],
    ← lintegral_map (ENNReal.measurable_ofReal.comp hF_meas) ((hmeas j).1.prodMk hVj_meas),
    hmap_prod, lintegral_prod _ (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
  simp only [Function.comp_apply]; rw [h_out, lintegral_indicator measurableSet_Ioi]
  refine setLIntegral_mono' measurableSet_Ioi fun z hz ↦ ?_
  have hwz := hw_nn z hz; have hbz := hb_nn z hz; have hVz := hV_nn z hz
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let T : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ S, η z (X i ω, Y i ω)
  have hηz_meas : Measurable (fun xy : ℝ × ℝ ↦ η z xy) :=
    hη_meas.comp (measurable_const.prodMk measurable_id)
  have hT_meas : Measurable T := measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ hηz_meas.comp ((hmeas i).1.prodMk (hmeas i).2))
  have hT_mem : MemLp T 2 P := (show T = (n : ℝ)⁻¹ • ∑ i ∈ S, fun ω ↦ η z (X i ω, Y i ω) by
    ext ω; simp [T, smul_eq_mul]) ▸ (memLp_finsetSum' S fun i hi ↦ hη_mem z hz i hi).const_smul _
  have hT_mean : P[T] = 0 := by
    dsimp only [T]; rw [integral_const_mul, integral_finsetSum _ fun i hi ↦
      (hη_mem z hz i hi).integrable one_le_two, Finset.sum_eq_zero fun i hi ↦ hη_mean z hz i hi,
      mul_zero]
  have hT_var : Var[T; P] ≤ V z / n := by
    rw [show T = fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ S, fun ω ↦ η z (X i ω, Y i ω)) ω by ext ω; simp [T],
      variance_const_mul, IndepFun.variance_sum (fun i hi ↦ hη_mem z hz i hi)
        (fun i _ i' _ hii' ↦ (hindep.comp (fun _ ↦ η z) (fun _ ↦ hηz_meas)).indepFun hii')]
    have hsum : ∑ i ∈ S, Var[fun ω ↦ η z (X i ω, Y i ω); P] ≤ (n : ℝ) * V z :=
      (Finset.sum_le_sum fun i hi ↦ hη_var z hz i hi).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_erase_le.trans_eq (Finset.card_range n)) hVz)
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])
  have hT_L1 : ∫⁻ ω, ENNReal.ofReal |T ω| ∂P ≤ ENNReal.ofReal (Real.sqrt (V z / n)) := by
    rw [show ∫⁻ ω, ENNReal.ofReal |T ω| ∂P = eLpNorm T 1 P by
      rw [eLpNorm_one_eq_lintegral_eNorm hT_meas.aestronglyMeasurable]
      exact lintegral_congr fun ω ↦ by rw [← ofReal_norm, Real.norm_eq_abs]]
    refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hT_meas.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, show (∫⁻ ω, ‖T ω‖ₑ ^ (2 : ℝ) ∂P) =
        ENNReal.ofReal Var[T; P] by
      rw [variance_eq_integral hT_meas.aemeasurable, hT_mean]; simp_rw [sub_zero]
      rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq
        hT_meas.aestronglyMeasurable).mp hT_mem) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun ω ↦ by rw [← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs],
      ENNReal.ofReal_rpow_of_nonneg (variance_nonneg _ _) (by norm_num), ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hT_var)
  have hm_add : Measurable (fun ω ↦ ENNReal.ofReal (b z) + ENNReal.ofReal |T ω|) :=
    measurable_const.add (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hT_meas))
  rw [show (fun ω ↦ ENNReal.ofReal (F (z, V_j ω))) = fun ω ↦ ENNReal.ofReal (w z) *
      (ENNReal.ofReal (b z) + ENNReal.ofReal |T ω|) from funext fun ω ↦ by
    dsimp only [F, V_j, T]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Ioi.mp hz) h), Finset.sum_coe_sort S
      (fun i ↦ η z (X i ω, Y i ω)), ENNReal.ofReal_mul hwz,
      ENNReal.ofReal_add hbz (abs_nonneg _)],
    lintegral_const_mul _ hm_add, lintegral_add_left (f := fun _ ↦ ENNReal.ofReal (b z))
      measurable_const, lintegral_const, measure_univ, mul_one]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT_L1) zero_le).trans_eq
    (by rw [← ENNReal.ofReal_add hbz (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hwz])

private lemma lintegral_sum_two_rpow_le [IsProbabilityMeasure P] [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {n : ℕ} (hn : 0 < n) {t c_out : ℝ} (hc_out : 0 ≤ c_out) (ht_cdf : 0 < cdf μX t)
    {term : ℕ → Ω → ℝ} (hterm_meas : ∀ j ∈ Finset.range n, Measurable (term j))
    (hterm_nn : ∀ j ∈ Finset.range n, ∀ ω, 0 ≤ term j ω) {w b V : ℝ → ℝ}
    (hw_meas : Measurable w) (hb_meas : Measurable b) (hw_nn : ∀ z ∈ Ioi t, 0 ≤ w z)
    (hb_nn : ∀ z ∈ Ioi t, 0 ≤ b z) (hV_nn : ∀ z ∈ Ioi t, 0 ≤ V z) {η : ℝ → ℝ × ℝ → ℝ}
    (hη_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ η p.1 p.2))
    (hη_mem : ∀ z ∈ Ioi t, ∀ i, MemLp (fun ω ↦ η z (X i ω, Y i ω)) 2 P)
    (hη_mean : ∀ z ∈ Ioi t, ∀ i, ∫ ω, η z (X i ω, Y i ω) ∂P = 0)
    (hη_var : ∀ z ∈ Ioi t, ∀ i, Var[fun ω ↦ η z (X i ω, Y i ω); P] ≤ V z)
    (h_term_le : ∀ j ∈ Finset.range n, ∀ ω, term j ω ≤ if t < X j ω then w (X j ω) * (b (X j ω) +
      |(n : ℝ)⁻¹ * ∑ i ∈ (Finset.range n).erase j, η (X j ω) (X i ω, Y i ω)|) else 0)
    {a₁ a₂ c₁ c₂ K : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hK : 0 ≤ K)
    (hF : 0 ≤ survivalFun (cdf μX) t) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nn : ∀ z ∈ Ioi t, 0 ≤ ψ z)
    (h_dom : ∀ z ∈ Ioi t, w z * (b z + Real.sqrt (V z / n)) ≤ (cdf μX z / RSet μX μY z) *
      (c₁ * (RSet μX μY z) ^ (-a₁) + c₂ * (RSet μX μY z) ^ (-a₂)) * ψ z)
    (h_int₁ : ∫⁻ z in Ioi t, ENNReal.ofReal ((RSet μX μY z) ^ (-a₁) * ψ z) ∂μX ≤
      ENNReal.ofReal (K * (RSet μX μY t) ^ (-a₁) * survivalFun (cdf μX) t))
    (h_int₂ : ∫⁻ z in Ioi t, ENNReal.ofReal ((RSet μX μY z) ^ (-a₂) * ψ z) ∂μX ≤
      ENNReal.ofReal (K * (RSet μX μY t) ^ (-a₂) * survivalFun (cdf μX) t)) :
    ∫⁻ ω, ENNReal.ofReal (c_out * ∑ j ∈ Finset.range n, term j ω) ∂P ≤ ENNReal.ofReal
      ((c_out * n) * K * (c₁ * (RSet μX μY t) ^ (-a₁) + c₂ * (RSet μX μY t) ^ (-a₂)) *
        survivalFun (cdf μX) t) := by
  have hm (j : ℕ) (hj : j ∈ Finset.range n) : Measurable (fun ω ↦ ENNReal.ofReal (term j ω)) :=
    ENNReal.measurable_ofReal.comp (hterm_meas j hj)
  rw [show (fun ω ↦ ENNReal.ofReal (c_out * ∑ j ∈ Finset.range n, term j ω)) =
      fun ω ↦ ENNReal.ofReal c_out * ∑ j ∈ Finset.range n, ENNReal.ofReal (term j ω) from
      funext fun ω ↦ by rw [ENNReal.ofReal_mul hc_out,
        ENNReal.ofReal_sum_of_nonneg (fun j hj ↦ hterm_nn j hj ω)],
    lintegral_const_mul _ (Finset.measurable_sum _ hm), lintegral_finsetSum _ hm]
  have hC_meas := measurable_riskSetProb_r μX μY hX0 hY0
  have hsurvY : ∀ z ≥ t, 0 < survivalFun (cdf μY) z := fun z _ ↦
    survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY z
  have := riskSetProb_nonneg_r hX0 hY0 hp t
  let g : ℝ → ℝ := fun z ↦ (c₁ * (RSet μX μY z) ^ (-a₁) + c₂ * (RSet μX μY z) ^ (-a₂)) * ψ z
  have hg_meas : Measurable g := ((measurable_const.mul (hC_meas.pow_const (-a₁))).add
    (measurable_const.mul (hC_meas.pow_const (-a₂)))).mul hψ_meas
  have hm_of (a : ℝ) : Measurable (fun z ↦ ENNReal.ofReal ((RSet μX μY z) ^ (-a) * ψ z)) :=
    ENNReal.measurable_ofReal.comp ((hC_meas.pow_const (-a)).mul hψ_meas)
  have h_obs : ∫⁻ z in Ioi t, ENNReal.ofReal ((cdf μX z / RSet μX μY z) * g z)
        ∂(observedXLaw μX μY) ≤ ENNReal.ofReal (K * (c₁ * (RSet μX μY t) ^ (-a₁) +
          c₂ * (RSet μX μY t) ^ (-a₂)) * survivalFun (cdf μX) t) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦
        ENNReal.ofReal_mul (div_nonneg (cdf_nonneg μX z) (riskSetProb_nonneg_r hX0 hY0 hp z)),
      setLIntegral_observedXLaw_mul_cdf_div_riskSetProb hX0 hY0 hp ht_cdf hsurvY
        (h := fun z ↦ ENNReal.ofReal (g z)) (ENNReal.measurable_ofReal.comp hg_meas),
      setLIntegral_congr_fun measurableSet_Ioi (fun z hz ↦ show ENNReal.ofReal (g z) =
          ENNReal.ofReal c₁ * ENNReal.ofReal ((RSet μX μY z) ^ (-a₁) * ψ z) +
          ENNReal.ofReal c₂ * ENNReal.ofReal ((RSet μX μY z) ^ (-a₂) * ψ z) by
        have hnn (a : ℝ) := mul_nonneg
          (Real.rpow_nonneg (riskSetProb_nonneg_r hX0 hY0 hp z) (-a)) (hψ_nn z hz)
        rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂, ← ENNReal.ofReal_add
          (mul_nonneg hc₁ (hnn a₁)) (mul_nonneg hc₂ (hnn a₂))]; congr 1; dsimp only [g]; ring),
      lintegral_add_left (f := fun z ↦ ENNReal.ofReal c₁ *
        ENNReal.ofReal ((RSet μX μY z) ^ (-a₁) * ψ z)) (measurable_const.mul (hm_of a₁)),
      lintegral_const_mul _ (hm_of a₁), lintegral_const_mul _ (hm_of a₂)]
    refine (add_le_add (mul_le_mul_of_nonneg_left h_int₁ zero_le)
      (mul_le_mul_of_nonneg_left h_int₂ zero_le)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have h_each (j : ℕ) (hj : j ∈ Finset.range n) : ∫⁻ ω, ENNReal.ofReal (term j ω) ∂P ≤
      ENNReal.ofReal (K * (c₁ * (RSet μX μY t) ^ (-a₁) + c₂ * (RSet μX μY t) ^ (-a₂)) *
        survivalFun (cdf μX) t) :=
    (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (h_term_le j hj ω)).trans
      ((lintegral_sum_decouple_le hmeas hindep hlaw hn j t hw_meas hb_meas hw_nn hb_nn
          hV_nn hη_meas (fun z hz i _ ↦ hη_mem z hz i) (fun z hz i _ ↦ hη_mean z hz i)
          (fun z hz i _ ↦ hη_var z hz i)).trans ((setLIntegral_mono' measurableSet_Ioi fun z hz ↦
            ENNReal.ofReal_le_ofReal (by simpa only [g, mul_assoc] using h_dom z hz)).trans
          (by simpa only [g, mul_assoc] using h_obs)))
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum h_each).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_mul hc_out]; congr 1; ring

private lemma tendsto_qlo_scalar_terms [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0)
    (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγlt : γ₁ < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    let q_lo : ℕ → ℝ := fun n ↦ tQ μX μY ((↑n : ℝ) / (2 * k n))
    let a : ℕ → ℝ := fun n ↦ tQ μX μY ((↑n : ℝ) / k n)
    let FbarX := survivalFun (cdf μX)
    Tendsto (fun n : ℕ ↦ FbarX (q_lo n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ FbarX (q_lo n) / FbarX (a n)) atTop
      (𝓝 ((2 : ℝ) ^ (harmonicTailIndex γ₁ γ₂ / γ₁))) ∧
    Tendsto (fun n : ℕ ↦ (Real.sqrt (k n) / n) * (RSet μX μY (q_lo n))⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt ((k n : ℝ) / n) * (RSet μX μY (q_lo n)) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt (k n) / n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
        Real.sqrt ((k n : ℝ) * FbarX (q_lo n) / (n * RSet μX μY (q_lo n)))) atTop (𝓝 0) := by
  intro q_lo a FbarX
  have hγ₂ := hγ₁.trans hγlt; let γ := harmonicTailIndex γ₁ γ₂
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hγ : 0 < γ := by dsimp only [γ]; rw [harmonicTailIndex_apply]; positivity
  have hq_lo_top :=
    tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero (by norm_num : (0 : ℝ) < 2)
  have h1 : Tendsto (fun n : ℕ ↦ FbarX (q_lo n)) atTop (𝓝 0) := by
    simpa only [FbarX, survivalFun_apply, sub_self, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_cdf_atTop μX).comp hq_lo_top)
  have h2 : Tendsto (fun n : ℕ ↦ FbarX (q_lo n) / FbarX (a n)) atTop (𝓝 ((2 : ℝ) ^ (γ / γ₁))) :=
    tendsto_survivalFun_tailQuantile_ratio hγ₁ hγ₂ hrvX hrvY hkn hkn_zero (by norm_num)
  have hcdf_pos : ∀ᶠ n in atTop, 0 < cdf μX (q_lo n) :=
    ((tendsto_cdf_atTop μX).comp hq_lo_top).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have h_inv_prod : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n * RSet μX μY (q_lo n))) atTop (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ (by simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_mul_riskSetProb_tailQuantile hX0 hY0 hγ₁ hγ₂ hrvX hrvY zero_lt_one
        le_rfl).comp (tendsto_scaled_ratio_atTop_r hkn hkn_zero
        (by norm_num : (0 : ℝ) < 2)))).const_mul (1 / 2 : ℝ))
    filter_upwards [hkn, hcdf_pos] with n hn hcn
    have hCq := riskSetProb_pos_of_cdf_pos_r (z := q_lo n) hX0 hY0 hp hrvY hcn
    dsimp only [Function.comp_apply, q_lo, tQ]; rw [div_one, Real.rpow_one]
    field_simp [(Nat.cast_pos.mpr (zero_lt_one.trans hn.1)).ne',
      (Nat.cast_pos.mpr ((zero_lt_one.trans hn.1).trans hn.2)).ne', hCq.ne']
  have h3 : Tendsto (fun n ↦ (Real.sqrt (k n) / n) * (RSet μX μY (q_lo n))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (Nat.cast_nonneg n)) (inv_nonneg.mpr (riskSetProb_nonneg_r hX0 hY0 hp _))) ?_ h_inv_prod
    filter_upwards [hkn, hcdf_pos] with n hn hcn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn.1).trans hn.2
    have hCq := riskSetProb_pos_of_cdf_pos_r (z := q_lo n) hX0 hY0 hp hrvY hcn
    have hsq : Real.sqrt (k n) ≤ k n := Real.sqrt_le_iff.mpr ⟨by positivity,
      le_self_pow₀ (by exact_mod_cast hn.1.le) two_ne_zero⟩
    rw [div_eq_mul_inv (Real.sqrt _), mul_assoc, div_eq_mul_inv (k n : ℝ), mul_inv, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hn_pos.le))
      (inv_nonneg.mpr hCq.le)).trans_eq (mul_assoc _ _ _)
  have h4 : Tendsto (fun n : ℕ ↦ Real.sqrt ((k n : ℝ) / n) *
      (RSet μX μY (q_lo n)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ (by simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp h_inv_prod)
    filter_upwards [hkn, hcdf_pos] with n hn hcn
    have hCq := riskSetProb_pos_of_cdf_pos_r (z := q_lo n) hX0 hY0 hp hrvY hcn
    dsimp only [Function.comp_apply]; rw [Real.rpow_neg hCq.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]; congr 1; ring
  have h5 : Tendsto (fun n : ℕ ↦ Real.sqrt (k n) / n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n)) ?_
      (by simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hkn_zero)
    filter_upwards [hkn] with n hn
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn.1).trans hn.2
    dsimp only [Function.comp_apply]; rw [Real.sqrt_div (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have h6 : Tendsto (fun n : ℕ ↦
      Real.sqrt ((k n : ℝ) * FbarX (q_lo n) / (n * RSet μX μY (q_lo n)))) atTop (𝓝 0) := by
    have hdiv := ((tendsto_cdf_atTop μX).const_mul (truncationProb μX μY)⁻¹).div
      (tendsto_observedXSurvival_div_mul hγ₁ hγ₂ hrvX hrvY)
      (mul_ne_zero (inv_ne_zero hp.ne') (div_pos hγ hγ₁).ne')
    rw [mul_one, show (truncationProb μX μY)⁻¹ / ((truncationProb μX μY)⁻¹ * (γ / γ₁)) =
      γ₁ / γ by field_simp [hp.ne', hγ.ne', hγ₁.ne']] at hdiv
    have hratio : Tendsto (fun x : ℝ ↦ (FbarX x * RSet μX μY x) / observedXSurvival μX μY x)
        atTop (𝓝 (γ₁ / γ)) := hdiv.congr' (eventually_atTop.mpr ⟨0, fun x _ ↦ by
      have hSX := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX x
      have hSY := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY x
      dsimp only [Pi.div_apply, FbarX]; rw [RSet, riskSetProb_eq_mul_survivalFun hX0 hY0 x]
      field_simp [hSX.ne', hSY.ne']⟩)
    have hinv := ((hratio.comp hq_lo_top).inv₀ (div_pos hγ₁ hγ).ne').const_mul (1 / 2 : ℝ)
      |>.mul (h1.pow 2)
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hinv
    refine Filter.Tendsto.congr' ?_ (by simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hinv)
    filter_upwards [hkn, hcdf_pos, (tendsto_scaled_ratio_atTop_r hkn hkn_zero
      (by norm_num : (0 : ℝ) < 2)).eventually_gt_atTop 1] with n hn hcn ht1
    have hCq := riskSetProb_pos_of_cdf_pos_r (z := q_lo n) hX0 hY0 hp hrvY hcn
    have hFq := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX (q_lo n)
    have hobs := observedXSurvival_tailQuantile_observedXLaw (μX := μX) (μY := μY) hp ht1
    dsimp only [Function.comp_apply, Pi.inv_apply, q_lo, tQ] at hobs ⊢; rw [hobs]; congr 1
    field_simp [(Nat.cast_pos.mpr (zero_lt_one.trans hn.1)).ne',
      (Nat.cast_pos.mpr ((zero_lt_one.trans hn.1).trans hn.2)).ne', hCq.ne', hFq.ne']
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma rpow_neg_half_eq_inv_mul_sqrt {c : ℝ} (hc : 0 < c) :
    c ^ (-(1 / 2 : ℝ)) = c⁻¹ * Real.sqrt c := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hc]; norm_num

private lemma abs_inv_card_sum_sub_le {n j : ℕ} (hn : 0 < n) (hj : j ∈ Finset.range n)
    (a : ℕ → ℝ) (c : ℝ) (hdiag : |a j - c| ≤ 1) :
    |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i - c| ≤
      (n : ℝ)⁻¹ + |(n : ℝ)⁻¹ * ∑ i ∈ (Finset.range n).erase j, (a i - c)| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i - c = (n : ℝ)⁻¹ * (a j - c) +
      (n : ℝ)⁻¹ * ∑ i ∈ (Finset.range n).erase j, (a i - c) by
    rw [← Finset.add_sum_erase _ a hj, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem hj, Finset.card_range, nsmul_eq_mul, Nat.cast_pred hn]
    field_simp [hn_pos.ne']; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  exact mul_le_of_le_one_right (inv_pos.mpr hn_pos).le hdiag

private lemma lintegral_remainder_bounds [IsProbabilityMeasure P] [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγlt : γ₁ < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    let q_lo : ℕ → ℝ := fun n ↦ tQ μX μY ((↑n : ℝ) / (2 * k n))
    let a : ℕ → ℝ := fun n ↦ tQ μX μY ((↑n : ℝ) / k n)
    ∃ M : ℕ → ℝ, (∀ᶠ n in atTop,
      Measurable (fun ω ↦ Real.sqrt (k n) * remU μX μY X Y n (q_lo n) ω) ∧
      Measurable (remB μX μY X Y γ₁ n (k n) (q_lo n) (a n)) ∧
      Measurable (remA₂ μX μY X γ₁ n (k n) (q_lo n) (a n)) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.sqrt (k n) * remU μX μY X Y n (q_lo n) ω) ∂P ≤
        ENNReal.ofReal (M n) ∧
      ∫⁻ ω, ENNReal.ofReal (remB μX μY X Y γ₁ n (k n) (q_lo n) (a n) ω) ∂P ≤
        ENNReal.ofReal (M n) ∧
      ∫⁻ ω, ENNReal.ofReal (remA₂ μX μY X γ₁ n (k n) (q_lo n) (a n) ω) ∂P ≤
        ENNReal.ofReal (M n)) ∧ Tendsto M atTop (𝓝 0) := by
  intro q_lo a
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let FbarX := survivalFun (cdf μX); have hC_meas := measurable_riskSetProb_r μX μY hX0 hY0
  have hq_lo_top :=
    tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero (by norm_num : (0 : ℝ) < 2)
  obtain ⟨K, hK, T₁, _, hbd⟩ := lintegral_Ioi_rpow_riskSetProb_bounds hX0 hY0 hγ₁ hγlt hrvX hrvY
  obtain ⟨K₀, hK₀, _, _, T₂, _, hbd_both⟩ :=
    integrableOn_Ioi_inv_riskSetProb_mul_both hX0 hY0 hγ₁ hγlt hrvX hrvY
  let η₁ : ℝ → ℝ × ℝ → ℝ := fun z xy ↦
    (if xy.1 ≤ z ∧ z ≤ xy.2 then (1 : ℝ) else 0) - RSet μX μY z
  have hη₁_meas := measurable_eta1 μX μY hX0 hY0
  have hη₁_bd (z : ℝ) (xy : ℝ × ℝ) : |η₁ z xy| ≤ 1 := by
    have := riskSetProb_nonneg_r hX0 hY0 hp z; have := riskSetProb_le_one_r hX0 hY0 hp z
    dsimp only [η₁]; rw [abs_le]; split_ifs <;> constructor <;> linarith
  have hη₁_mem (z : ℝ) (i : ℕ) : MemLp (fun ω ↦ η₁ z (X i ω, Y i ω)) 2 P := MemLp.of_bound
    (hη₁_meas.comp (measurable_const.prodMk
      ((hmeas i).1.prodMk (hmeas i).2))).aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hη₁_bd z _)
  have hη₁_mean (z : ℝ) (i : ℕ) : ∫ ω, η₁ z (X i ω, Y i ω) ∂P = 0 := by
    let _ := isProbabilityMeasure_truncatedLaw hp
    have hη₁z : Measurable (η₁ z) := hη₁_meas.comp (measurable_const.prodMk measurable_id)
    rw [show (fun ω ↦ η₁ z (X i ω, Y i ω)) = η₁ z ∘ fun ω ↦ (X i ω, Y i ω) from rfl,
      (hlaw i).integral_comp hη₁z.aestronglyMeasurable, show η₁ z = fun xy ↦
        (Iic z ×ˢ Ici z).indicator (fun _ ↦ 1) xy - RSet μX μY z from funext fun xy ↦ by
        simp only [η₁, Set.indicator_apply, mem_prod, mem_Iic, mem_Ici],
      integral_sub ((integrable_const (1 : ℝ)).indicator
        (measurableSet_Iic.prod measurableSet_Ici)) (integrable_const _), integral_const,
      smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_indicator (measurableSet_Iic.prod measurableSet_Ici), setIntegral_const,
      smul_eq_mul, mul_one, truncatedLaw_Iic_prod_Ici_eq_riskSetProb hX0 hY0 hp z, sub_self]
  have hη₁_var (z : ℝ) (i : ℕ) : Var[fun ω ↦ η₁ z (X i ω, Y i ω); P] ≤ RSet μX μY z := by
    let g : Ω → ℝ := fun ω ↦ if X i ω ≤ z ∧ z ≤ Y i ω then 1 else 0
    have hg_meas : Measurable g := Measurable.ite ((measurableSet_le (hmeas i).1
      measurable_const).inter (measurableSet_le measurable_const (hmeas i).2))
      measurable_const measurable_const
    have hg_bd : ∀ ω, g ω ∈ Icc (0 : ℝ) 1 := fun ω ↦ by dsimp only [g]; split_ifs <;> norm_num
    have hmean_g : P[g] = RSet μX μY z := by
      have hm := hη₁_mean z i
      rwa [show (fun ω ↦ η₁ z (X i ω, Y i ω)) = fun ω ↦ g ω - RSet μX μY z from rfl,
        integral_sub (Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable (Eventually.of_forall hg_bd))
          (integrable_const _), integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul, sub_eq_zero] at hm
    rw [show (fun ω ↦ η₁ z (X i ω, Y i ω)) = fun ω ↦ g ω - RSet μX μY z from rfl,
      variance_sub_const hg_meas.aestronglyMeasurable]
    refine (variance_le_sub_mul_sub (Eventually.of_forall hg_bd) hg_meas.aemeasurable).trans ?_
    have hC := riskSetProb_nonneg_r hX0 hY0 hp z
    rw [hmean_g, sub_zero]; exact mul_le_of_le_one_left hC (sub_le_self 1 hC)
  let η₂ : ℝ → ℝ × ℝ → ℝ := fun z xy ↦
    (if z < xy.1 then (RSet μX μY xy.1)⁻¹ else 0) - (-Real.log (cdf μX z))
  have hη₂_meas := measurable_eta2 μX μY hX0 hY0
  let M_U : ℕ → ℝ := fun n ↦ 4 * K * (Real.sqrt (k n) / n) * (RSet μX μY (q_lo n))⁻¹ *
    FbarX (q_lo n) + 4 * K * Real.sqrt ((k n : ℝ) / n) * (RSet μX μY (q_lo n)) ^ (-(1 / 2 : ℝ))
    * FbarX (q_lo n)
  let M_B : ℕ → ℝ := fun n ↦ 2 * K * (Real.sqrt (k n) / n) * (FbarX (q_lo n) / FbarX (a n)) *
    (RSet μX μY (q_lo n))⁻¹ + 2 * K * Real.sqrt ((k n : ℝ) / n) *
    (FbarX (q_lo n) / FbarX (a n)) * (RSet μX μY (q_lo n)) ^ (-(1 / 2 : ℝ))
  let M_A : ℕ → ℝ := fun n ↦ 4 * K * (Real.sqrt (k n) / n) * (FbarX (q_lo n) / FbarX (a n)) +
    4 * K * (FbarX (q_lo n) / FbarX (a n)) * (Real.sqrt (2 * K₀) *
      Real.sqrt ((k n : ℝ) * FbarX (q_lo n) / (n * RSet μX μY (q_lo n))))
  refine ⟨fun n ↦ M_U n + M_B n + M_A n, ?_, ?_⟩
  · filter_upwards [hkn, hq_lo_top.eventually_ge_atTop (max (max T₁ T₂) 1),
      ((tendsto_cdf_atTop μX).comp hq_lo_top).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hqT hcdf_half
    dsimp only [Function.comp_apply] at hcdf_half
    have ⟨hqT₁, hqT₂⟩ : T₁ ≤ q_lo n ∧ T₂ ≤ q_lo n := max_le_iff.mp ((le_max_left _ _).trans hqT)
    have hq_pos : 0 < q_lo n := zero_lt_one.trans_le ((le_max_right _ _).trans hqT)
    have hn_pos_nat := (zero_lt_one.trans hn.1).trans hn.2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
    have hct_pos : 0 < cdf μX (q_lo n) := by linarith
    have hFa_pos := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX (a n)
    have hFq_nn := (survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX (q_lo n)).le
    have hdiff_meas (j : ℕ) :
        Measurable (fun ω ↦ |empiricalRiskSet X Y n (X j ω) ω - RSet μX μY (X j ω)|) :=
      continuous_abs.measurable.comp (((measurable_empiricalRiskSet_pair X Y hmeas n).comp
        ((hmeas j).1.prodMk measurable_id)).sub (hC_meas.comp (hmeas j).1))
    have h_emp {c_out c_w : ℝ} (hc_out : 0 ≤ c_out) (hc_w : 0 ≤ c_w) {w₀ ψ : ℝ → ℝ}
        (hw₀_meas : Measurable w₀) (hψ_meas : Measurable ψ)
        (hw₀_nn : ∀ z ∈ Ioi (q_lo n), 0 ≤ w₀ z) (hψ_nn : ∀ z ∈ Ioi (q_lo n), 0 ≤ ψ z)
        (hw₀_le : ∀ z ∈ Ioi (q_lo n), w₀ z / (RSet μX μY z) ^ 2 ≤
          c_w * (cdf μX z / RSet μX μY z) * (RSet μX μY z)⁻¹)
        (hi₁ : ∫⁻ z in Ioi (q_lo n), ENNReal.ofReal ((RSet μX μY z) ^ (-1 : ℝ) * ψ z) ∂μX ≤
          ENNReal.ofReal (K * (RSet μX μY (q_lo n)) ^ (-1 : ℝ) * FbarX (q_lo n)))
        (hi₂ : ∫⁻ z in Ioi (q_lo n), ENNReal.ofReal ((RSet μX μY z) ^ (-(1 / 2 : ℝ)) * ψ z)
          ∂μX ≤ ENNReal.ofReal (K * (RSet μX μY (q_lo n)) ^ (-(1 / 2 : ℝ)) * FbarX (q_lo n))) :
        let tW := fun j ω ↦ if q_lo n < X j ω then (w₀ (X j ω) / (RSet μX μY (X j ω)) ^ 2) *
          |empiricalRiskSet X Y n (X j ω) ω - RSet μX μY (X j ω)| * ψ (X j ω) else 0
        Measurable (fun ω ↦ c_out * ∑ j ∈ Finset.range n, tW j ω) ∧
        ∫⁻ ω, ENNReal.ofReal (c_out * ∑ j ∈ Finset.range n, tW j ω) ∂P ≤ ENNReal.ofReal
          (c_out * n * K * (c_w * (n : ℝ)⁻¹ * (RSet μX μY (q_lo n))⁻¹ + c_w * (Real.sqrt n)⁻¹ *
            (RSet μX μY (q_lo n)) ^ (-(1 / 2 : ℝ))) * FbarX (q_lo n)) := by
      intro tW
      have htW_meas (j : ℕ) : Measurable (tW j) := Measurable.ite
        (measurableSet_lt measurable_const (hmeas j).1) ((((hw₀_meas.comp (hmeas j).1).div
          ((hC_meas.comp (hmeas j).1).pow_const 2)).mul (hdiff_meas j)).mul
          (hψ_meas.comp (hmeas j).1)) measurable_const
      have htW_nn (j : ℕ) (ω : Ω) : 0 ≤ tW j ω := by
        dsimp only [tW]; split_ifs with hqj; exacts [mul_nonneg (mul_nonneg (div_nonneg
          (hw₀_nn _ hqj) (sq_nonneg _)) (abs_nonneg _)) (hψ_nn _ hqj), le_rfl]
      have h_dom (z : ℝ) (hz : z ∈ Ioi (q_lo n)) :
          (w₀ z / (RSet μX μY z) ^ 2 * ψ z) * ((n : ℝ)⁻¹ + Real.sqrt (RSet μX μY z / n)) ≤
          (cdf μX z / RSet μX μY z) * (c_w * (n : ℝ)⁻¹ * (RSet μX μY z) ^ (-1 : ℝ) +
            c_w * (Real.sqrt n)⁻¹ * (RSet μX μY z) ^ (-(1 / 2 : ℝ))) * ψ z := by
        have hCz := riskSetProb_pos_of_cdf_pos_r (z := z) hX0 hY0 hp hrvY
          (hct_pos.trans_le (monotone_cdf μX hz.le))
        rw [Real.sqrt_div hCz.le, rpow_neg_half_eq_inv_mul_sqrt hCz, Real.rpow_neg_one]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw₀_le z hz)
          (hψ_nn z hz)) (by positivity)).trans_eq
          (by field_simp [hCz.ne', (Real.sqrt_pos.mpr hn_pos).ne'])
      refine ⟨measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ htW_meas j),
        (lintegral_sum_two_rpow_le hX0 hY0 hp hrvY hmeas hindep hlaw hn_pos_nat hc_out hct_pos
          (fun j _ ↦ htW_meas j) (fun j _ ↦ htW_nn j) ((hw₀_meas.div (hC_meas.pow_const 2)).mul
          hψ_meas) measurable_const (fun z hz ↦ mul_nonneg (div_nonneg (hw₀_nn z hz)
          (sq_nonneg _)) (hψ_nn z hz)) (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
          (fun z _ ↦ riskSetProb_nonneg_r hX0 hY0 hp z) hη₁_meas (fun z _ i ↦ hη₁_mem z i)
          (fun z _ i ↦ hη₁_mean z i) (fun z _ i ↦ hη₁_var z i) (fun j hj ω ↦ by
            dsimp only [tW]; split_ifs with hqj; swap; · exact le_rfl
            rw [mul_assoc, mul_comm |empiricalRiskSet X Y n (X j ω) ω - RSet μX μY (X j ω)| _,
              ← mul_assoc, empiricalRiskSet_apply]
            exact mul_le_mul_of_nonneg_left (abs_inv_card_sum_sub_le hn_pos_nat hj _ _
              (hη₁_bd (X j ω) (X j ω, Y j ω))) (mul_nonneg (div_nonneg (hw₀_nn _ hqj)
              (sq_nonneg _)) (hψ_nn _ hqj)))
          (a₁ := 1) (a₂ := 1 / 2) (c₁ := c_w * (n : ℝ)⁻¹) (c₂ := c_w * (Real.sqrt n)⁻¹) (K := K)
          (by positivity) (by positivity) hK.le hFq_nn hψ_meas hψ_nn h_dom hi₁ hi₂).trans_eq
          (by congr 1; dsimp only [FbarX]; rw [Real.rpow_neg_one])⟩
    have hU_eq (ω : Ω) : Real.sqrt (k n) * remU μX μY X Y n (q_lo n) ω =
        (2 * Real.sqrt (k n) / n) * ∑ j ∈ Finset.range n, if q_lo n < X j ω then
          ((1 : ℝ) / (RSet μX μY (X j ω)) ^ 2) *
            |empiricalRiskSet X Y n (X j ω) ω - RSet μX μY (X j ω)| * (1 : ℝ) else 0 := by
      dsimp only [remU]; rw [← mul_assoc, mul_div_assoc', mul_comm (Real.sqrt _)]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring)
    have hU := h_emp (by positivity : 0 ≤ 2 * Real.sqrt (k n) / n) zero_le_two measurable_const
      measurable_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun z hz ↦ by
        have hCz := riskSetProb_pos_of_cdf_pos_r (z := z) hX0 hY0 hp hrvY
          (hct_pos.trans_le (monotone_cdf μX hz.le))
        rw [one_div, sq, mul_inv]
        exact (mul_le_mul_of_nonneg_right (inv_riskSetProb_le_two_cdf_div hCz
          (hcdf_half.le.trans (monotone_cdf μX hz.le))) (inv_nonneg.mpr hCz.le)).trans_eq
          (by ring)) (by simpa only [mul_one] using (hbd (q_lo n) hqT₁ 1 (by norm_num)).2)
      (by simpa only [mul_one] using (hbd (q_lo n) hqT₁ (1 / 2) (by norm_num)).2)
    have hB := h_emp (by positivity : 0 ≤ 2 * Real.sqrt (k n) / (n * FbarX (a n))) zero_le_one
      (monotone_cdf μX).measurable (measurable_log_div_add (q_lo n) γ₁)
      (fun z _ ↦ cdf_nonneg μX z) (fun z hz ↦ log_div_add_nonneg hq_pos hγ₁.le hz.le)
      (fun z _ ↦ by rw [one_mul, div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring_nf; rfl)
      (hbd (q_lo n) hqT₁ 1 (by norm_num)).1 (hbd (q_lo n) hqT₁ (1 / 2) (by norm_num)).1
    obtain ⟨hint0', hle0'⟩ := (hbd_both (q_lo n) hqT₂).1
    simp only [one_pow, mul_one] at hint0' hle0'
    let V_n : ℝ := 2 * K₀ * (RSet μX μY (q_lo n))⁻¹ * FbarX (q_lo n)
    have hVn_nn : 0 ≤ V_n := mul_nonneg (mul_nonneg (by positivity)
      (inv_nonneg.mpr (riskSetProb_nonneg_r hX0 hY0 hp _))) hFq_nn
    have hη₂_prop (z : ℝ) (hz : z ∈ Ioi (q_lo n)) (i : ℕ) :
        MemLp (fun ω ↦ η₂ z (X i ω, Y i ω)) 2 P ∧ ∫ ω, η₂ z (X i ω, Y i ω) ∂P = 0 ∧
        Var[fun ω ↦ η₂ z (X i ω, Y i ω); P] ≤ V_n := by
      have hcz_ge := hcdf_half.le.trans (monotone_cdf μX hz.le)
      have hcz_pos : 0 < cdf μX z := by linarith
      have hsurvY_z : ∀ w ≥ z, 0 < survivalFun (cdf μY) w := fun w _ ↦
        survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY w
      let g₂ : ℝ → ℝ := (Ioi z).indicator (fun w ↦ (RSet μX μY w)⁻¹)
      have hg₂_meas : Measurable g₂ := hC_meas.inv.indicator measurableSet_Ioi
      have hint_obs := (integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff hX0 hY0 hp hcz_pos
        hsurvY_z (φ := fun w ↦ (RSet μX μY w)⁻¹) hC_meas.inv).mpr
        (hint0'.mono_set (Ioi_subset_Ioi hz.le))
      have hsq_pt (w : ℝ) (hw : w ∈ Ioi z) : (RSet μX μY w)⁻¹ ^ 2 ≤
          2 * ((cdf μX w / RSet μX μY w) * (RSet μX μY w)⁻¹) := by
        have hCw := riskSetProb_pos_of_cdf_pos_r (z := w) hX0 hY0 hp hrvY
          (by linarith [hcz_ge.trans (monotone_cdf μX hw.le)])
        rw [sq, div_eq_mul_inv]
        nlinarith [hcz_ge.trans (monotone_cdf μX hw.le), inv_nonneg.mpr hCw.le]
      have hg₂_sq : (fun w ↦ g₂ w ^ 2) = (Ioi z).indicator (fun w ↦ (RSet μX μY w)⁻¹ ^ 2) :=
        funext fun w ↦ by by_cases hw : w ∈ Ioi z <;> simp [g₂, hw]
      have hg₂_sq_int : IntegrableOn (fun w ↦ (RSet μX μY w)⁻¹ ^ 2) (Ioi z)
          (observedXLaw μX μY) := (hint_obs.const_mul 2).mono'
        (hC_meas.inv.pow_const 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono
          fun w hw ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_pt w hw)
      have hg₂_mem : MemLp (fun ω ↦ g₂ (X i ω)) 2 P :=
        (memLp_two_iff_integrable_sq (hg₂_meas.comp (hmeas i).1).aestronglyMeasurable).mpr
          ((integrable_map_measure (hg₂_meas.pow_const 2).aestronglyMeasurable
            (hmeas i).1.aemeasurable).mp (by rwa [(hasLaw_X_r hmeas hlaw i).map_eq,
              hg₂_sq, integrable_indicator_iff measurableSet_Ioi]))
      have hη₂_eq : (fun ω ↦ η₂ z (X i ω, Y i ω)) =
          fun ω ↦ g₂ (X i ω) - (-Real.log (cdf μX z)) := rfl
      refine ⟨hη₂_eq ▸ hg₂_mem.sub (memLp_const _), ?_, ?_⟩
      · rw [hη₂_eq, integral_sub (hg₂_mem.integrable one_le_two) (integrable_const _),
          integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
          one_mul, show ∫ ω, g₂ (X i ω) ∂P = ∫ ω, (g₂ ∘ X i) ω ∂P from rfl,
          (hasLaw_X_r hmeas hlaw i).integral_comp hg₂_meas.aestronglyMeasurable,
          integral_indicator measurableSet_Ioi, ← cumHazard_apply,
          cumHazard_eq_neg_log_cdf hX0 hY0 hp hcz_pos hsurvY_z, sub_self]
      · rw [hη₂_eq, variance_sub_const hg₂_mem.aestronglyMeasurable]
        refine (variance_le_expectation_sq hg₂_mem.aestronglyMeasurable).trans ?_
        change ∫ ω, ((fun w ↦ g₂ w ^ 2) ∘ X i) ω ∂P ≤ V_n
        rw [(hasLaw_X_r hmeas hlaw i).integral_comp (hg₂_meas.pow_const 2).aestronglyMeasurable,
          hg₂_sq, integral_indicator measurableSet_Ioi]
        refine (setIntegral_mono_on hg₂_sq_int (hint_obs.const_mul 2) measurableSet_Ioi
          hsq_pt).trans ?_
        rw [integral_const_mul, setIntegral_observedXLaw_mul_cdf_div_riskSetProb hX0 hY0 hp
          hcz_pos hsurvY_z (φ := fun w ↦ (RSet μX μY w)⁻¹) hC_meas.inv]
        exact (mul_le_mul_of_nonneg_left ((setIntegral_mono_set hint0'
          (Eventually.of_forall fun w ↦ inv_nonneg.mpr (riskSetProb_nonneg_r hX0 hY0 hp w))
          (Eventually.of_forall fun _ hw ↦ Ioi_subset_Ioi hz.le hw)).trans hle0')
          zero_le_two).trans_eq (by dsimp only [V_n]; ring)
    have hPhi_meas := measurable_log_div_add (q_lo n) γ₁
    let tA (j : ℕ) (ω : Ω) : ℝ := if q_lo n < X j ω then (RSet μX μY (X j ω))⁻¹ *
      |cumHazErr μX μY X n (X j ω) ω| * (Real.log (X j ω / q_lo n) + γ₁) else 0
    have htA_meas (j : ℕ) : Measurable (tA j) := Measurable.ite
      (measurableSet_lt measurable_const (hmeas j).1) (((hC_meas.comp (hmeas j).1).inv.mul
        (continuous_abs.measurable.comp ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          Measurable.ite (measurableSet_lt (hmeas j).1 (hmeas i).1) (hC_meas.comp
            (hmeas i).1).inv measurable_const)).sub (((monotone_cdf μX).measurable.comp
          (hmeas j).1).log.neg)))).mul (hPhi_meas.comp (hmeas j).1)) measurable_const
    have htA_nn (j : ℕ) (ω : Ω) : 0 ≤ tA j ω := by
      dsimp only [tA]; split_ifs with hqj; exacts [mul_nonneg (mul_nonneg (inv_nonneg.mpr
        (riskSetProb_nonneg_r hX0 hY0 hp _)) (abs_nonneg _))
        (log_div_add_nonneg hq_pos hγ₁.le hqj.le), le_rfl]
    have h_term_le (j : ℕ) (hj : j ∈ Finset.range n) (ω : Ω) : tA j ω ≤
        if q_lo n < X j ω then ((RSet μX μY (X j ω))⁻¹ * (Real.log (X j ω / q_lo n) + γ₁)) *
          ((n : ℝ)⁻¹ + |(n : ℝ)⁻¹ * ∑ i ∈ (Finset.range n).erase j,
            η₂ (X j ω) (X i ω, Y i ω)|) else 0 := by
      dsimp only [tA, cumHazErr]; split_ifs with hqj; swap; · exact le_rfl
      have hcz_ge := hcdf_half.le.trans (monotone_cdf μX hqj.le)
      have hcj_pos : 0 < cdf μX (X j ω) := by linarith
      have hdiag : |(if X j ω < X j ω then (RSet μX μY (X j ω))⁻¹ else 0) -
          (-Real.log (cdf μX (X j ω)))| ≤ 1 := by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _), zero_sub, abs_neg,
          abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hcj_pos.le (cdf_le_one μX _))),
          ← Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hcj_pos),
          (inv_le_iff_one_le_mul₀ hcj_pos).mpr (by linarith : 1 ≤ 2 * cdf μX (X j ω))]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (abs_inv_card_sum_sub_le hn_pos_nat hj _ _ hdiag)
        (mul_nonneg (inv_nonneg.mpr (riskSetProb_nonneg_r hX0 hY0 hp _))
          (log_div_add_nonneg hq_pos hγ₁.le hqj.le))
    have h_dom (z : ℝ) (hz : z ∈ Ioi (q_lo n)) :
        ((RSet μX μY z)⁻¹ * (Real.log (z / q_lo n) + γ₁)) * ((n : ℝ)⁻¹ + Real.sqrt (V_n / n)) ≤
        (cdf μX z / RSet μX μY z) * ((2 * (n : ℝ)⁻¹) * (RSet μX μY z) ^ (-0 : ℝ) +
          (2 * Real.sqrt (V_n / n)) * (RSet μX μY z) ^ (-0 : ℝ)) *
          (Real.log (z / q_lo n) + γ₁) := by
      have hCz := riskSetProb_pos_of_cdf_pos_r (z := z) hX0 hY0 hp hrvY
        (by linarith [hcdf_half.le.trans (monotone_cdf μX hz.le)])
      have h12 := inv_riskSetProb_le_two_cdf_div hCz (hcdf_half.le.trans (monotone_cdf μX hz.le))
      rw [neg_zero, Real.rpow_zero, mul_one, mul_one]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12
        (log_div_add_nonneg hq_pos hγ₁.le hz.le)) (by positivity)).trans_eq (by ring)
    have h_int0 := (hbd (q_lo n) hqT₁ 0 (by norm_num)).1
    have h_le := lintegral_sum_two_rpow_le hX0 hY0 hp hrvY hmeas hindep hlaw hn_pos_nat
      (by positivity : 0 ≤ 2 * Real.sqrt (k n) / (n * FbarX (a n))) hct_pos (fun j _ ↦ htA_meas j)
      (fun j _ ↦ htA_nn j) (hC_meas.inv.mul hPhi_meas) measurable_const (fun z hz ↦
        mul_nonneg (inv_nonneg.mpr (riskSetProb_nonneg_r hX0 hY0 hp z))
          (log_div_add_nonneg hq_pos hγ₁.le hz.le))
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (fun _ _ ↦ hVn_nn) hη₂_meas
      (fun z hz i ↦ (hη₂_prop z hz i).1) (fun z hz i ↦ (hη₂_prop z hz i).2.1)
      (fun z hz i ↦ (hη₂_prop z hz i).2.2) h_term_le (a₁ := 0) (a₂ := 0) (c₁ := 2 * (n : ℝ)⁻¹)
      (c₂ := 2 * Real.sqrt (V_n / n)) (K := K) (by positivity) (by positivity) hK.le hFq_nn
      hPhi_meas (fun z hz ↦ log_div_add_nonneg hq_pos hγ₁.le hz.le) h_dom h_int0 h_int0
    have hA_int : ∫⁻ ω, ENNReal.ofReal (remA₂ μX μY X γ₁ n (k n) (q_lo n) (a n) ω) ∂P ≤
        ENNReal.ofReal (M_A n) := h_le.trans_eq <| by
      have hsq_id : Real.sqrt (k n) * Real.sqrt (V_n / n) = Real.sqrt (2 * K₀) *
          Real.sqrt ((k n : ℝ) * FbarX (q_lo n) / (n * RSet μX μY (q_lo n))) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
        congr 1; dsimp only [V_n]; ring
      congr 1; dsimp only [M_A]; rw [neg_zero, Real.rpow_zero, mul_one, mul_one, ← hsq_id]
      dsimp only [V_n, FbarX]; field_simp [hn_pos.ne', hFa_pos.ne']; ring
    have := riskSetProb_nonneg_r hX0 hY0 hp (q_lo n)
    have hMU_nn : 0 ≤ M_U n := by dsimp only [M_U]; positivity
    have hMB_nn : 0 ≤ M_B n := by dsimp only [M_B]; positivity
    have hMA_nn : 0 ≤ M_A n := by dsimp only [M_A]; positivity
    simp_rw [← hU_eq] at hU
    have hU_int : ∫⁻ ω, ENNReal.ofReal (Real.sqrt (k n) * remU μX μY X Y n (q_lo n) ω) ∂P ≤
        ENNReal.ofReal (M_U n) := hU.2.trans_eq <| by
      congr 1; dsimp only [M_U, FbarX]; rw [Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp [hn_pos.ne', hFa_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; ring
    have hB_int : ∫⁻ ω, ENNReal.ofReal (remB μX μY X Y γ₁ n (k n) (q_lo n) (a n) ω) ∂P ≤
        ENNReal.ofReal (M_B n) := hB.2.trans_eq <| by
      congr 1; dsimp only [M_B, FbarX]; rw [Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp [hn_pos.ne', hFa_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    refine ⟨hU.1, hB.1, measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ htA_meas j),
      hU_int.trans (ENNReal.ofReal_le_ofReal (by linarith)),
      hB_int.trans (ENNReal.ofReal_le_ofReal (by linarith)),
      hA_int.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  · obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ :=
      tendsto_qlo_scalar_terms hX0 hY0 hγ₁ hγlt hrvX hrvY hkn hkn_zero
    simpa only [mul_zero, zero_mul, add_zero] using
      (((((hs3.const_mul (4 * K)).mul hs1).add ((hs4.const_mul (4 * K)).mul hs1)).congr
        fun n ↦ by dsimp only [M_U, FbarX]; ring).add
        ((((hs3.const_mul (2 * K)).mul hs2).add ((hs4.const_mul (2 * K)).mul hs2)).congr
          fun n ↦ by dsimp only [M_B, FbarX]; ring)).add
        (((hs5.const_mul (4 * K)).mul hs2).add
          ((hs2.const_mul (4 * K)).mul (hs6.const_mul (Real.sqrt (2 * K₀)))))

private lemma tendsto_prob_ge_of_lintegral_le
    {f : ℕ → Ω → ℝ} {M : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf_meas : ∀ᶠ n in atTop, Measurable (f n))
    (h_int : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P ≤ ENNReal.ofReal (M n))
    (hM : Tendsto M atTop (𝓝 0)) : Tendsto (fun n ↦ P.real {ω | η ≤ f n ω}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by simpa only
    [max_self, mul_zero] using (hM.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul η⁻¹)
  filter_upwards [hf_meas, h_int] with n hfm hn_int
  have hle : ENNReal.ofReal η * P {ω | η ≤ f n ω} ≤ ENNReal.ofReal (max (M n) 0) :=
    (mul_le_mul_of_nonneg_left (measure_mono fun _ hω ↦ ENNReal.ofReal_le_ofReal hω)
      (by positivity)).trans (((mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp
        hfm).aemeasurable (ENNReal.ofReal η)).trans hn_int).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le, ← Measure.real_def,
    ENNReal.toReal_ofReal (le_max_right _ _)] at hto; exact (le_inv_mul_iff₀ hη).mpr hto

end

/-! ### 5. Vanishing of the Linear Approximation Remainder -/

/-- Convergence in probability to `0` of the $\sqrt{k_n}$-scaled linear approximation remainder
for `hillNum - γ₁ * hillDenom` normalized by $\overline{\mathbf{F}}(a_n)$. -/
theorem tendsto_prob_hill_linearRemainder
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
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0))
    [IsProbabilityMeasure P]
    (hmeas : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
        |Real.sqrt (k n) *
          (hillNum X Y n (k n) ω - γ₁ * hillDenom X Y n (k n) ω -
            linearNum μX μY X γ₁ n (k n) ω) /
          survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) ((n : ℝ) / k n))|})
      atTop (𝓝 0) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hγ₂ := hγ₁.trans hγlt; let _ := isProbabilityMeasure_observedXLaw hp
  let FbarX := survivalFun (cdf μX); let q_lo (n : ℕ) := tQ μX μY ((↑n : ℝ) / (2 * k n))
  let a (n : ℕ) := tQ μX μY ((↑n : ℝ) / k n)
  let K_D := 2 * γ₁ * (2 : ℝ) ^ (harmonicTailIndex γ₁ γ₂ / γ₁) + 1
  have hKD : 0 < K_D := by positivity
  have hq_lo_top :=
    tendsto_tailQuantile_scaled_atTop hrvX hrvY hkn hkn_zero (by norm_num : (0 : ℝ) < 2)
  have h_br := tendsto_prob_not_bracket hrvY hmeas hindep hlaw hkn hk_top hkn_zero
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hE1 : Tendsto (fun n ↦ P.real {ω | ¬ (q_lo n ≤ thresholdOrderStat X n (k n) ω)})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_br
    have hIoo (x : ℝ) (hx : 1 < x) : 1 - 1 / x ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr ((div_lt_one (zero_lt_one.trans hx)).mpr hx), sub_lt_self 1 (by positivity)⟩
    filter_upwards [(tendsto_scaled_ratio_atTop_r hkn hkn_zero (by norm_num : (0 : ℝ) < 2))
        |>.eventually_gt_atTop 1, (tendsto_scaled_ratio_atTop_r hkn hkn_zero
        (by norm_num : (0 : ℝ) < 1 + 1 / 4)).eventually_gt_atTop 1, hkn] with n h2gt h5gt hn
    have hk_pos : (0 : ℝ) < k n := by exact_mod_cast zero_lt_one.trans hn.1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn.1).trans hn.2
    refine measureReal_mono (fun ω hω hbr ↦ hω (le_trans ?_ hbr.1)) (measure_ne_top P _)
    dsimp only [q_lo, tQ]; rw [tailQuantile_apply, tailQuantile_apply]
    exact Measure.monotoneOn_quantile _ (hIoo _ h2gt) (hIoo _ h5gt)
      (sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans h2gt)
        (div_le_div_of_nonneg_left hn_pos.le (mul_pos (by norm_num) hk_pos) (by linarith))) 1)
  have hE2 := tendsto_prob_exists_gt_thresh_abs_empiricalRiskSet_div_sub_ge hX0 hY0 hγ₁ hγ₂ hrvX
    hrvY hmeas hindep hlaw (k := k) (b := q_lo) hq_lo_top (tailQuantile_scaled_eventually_le hrvY
      hkn hk_top hkn_zero (by norm_num : (0 : ℝ) < 2)) (hE1.congr fun n ↦ by
      congr 2; ext ω; exact not_le) (by norm_num : (0 : ℝ) < 1 / 2)
  have hE3 := tendsto_prob_detSum_log_add_ge hX0 hY0 hγ₁ hγlt hrvX hrvY hmeas hindep hlaw hkn
    hk_top hkn_zero
  obtain ⟨M, hM, hM_lim⟩ :=
    lintegral_remainder_bounds hX0 hY0 hγ₁ hγlt hrvX hrvY hmeas hindep hlaw hkn hkn_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa only [add_zero] using ((((hE1.add hE2).add hE3).add (tendsto_prob_ge_of_lintegral_le
      (by positivity : 0 < ε / (12 * K_D)) (hM.mono fun _ h ↦ h.1) (hM.mono fun _ h ↦
        h.2.2.2.1) hM_lim)).add (tendsto_prob_ge_of_lintegral_le (by positivity : 0 < ε / 3)
      (hM.mono fun _ h ↦ h.2.1) (hM.mono fun _ h ↦ h.2.2.2.2.1) hM_lim)).add
      (tendsto_prob_ge_of_lintegral_le (by positivity : 0 < ε / 3) (hM.mono fun _ h ↦ h.2.2.1)
        (hM.mono fun _ h ↦ h.2.2.2.2.2) hM_lim))
  filter_upwards [hkn, hq_lo_top.eventually_gt_atTop 0, ((tendsto_cdf_atTop μX).comp hq_lo_top)
      |>.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hq_pos hcdf_half
  dsimp only [Function.comp_apply] at hcdf_half
  have hn_pos : 0 < n := (zero_lt_one.trans hn.1).trans hn.2
  have hFa_pos := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX (a n)
  let Φ (z : ℝ) := Real.log (z / q_lo n) + γ₁
  let E₁ := {ω | ¬ (q_lo n ≤ thresholdOrderStat X n (k n) ω)}
  let E₂ := {ω | ∃ j ∈ Finset.range n, thresholdOrderStat X n (k n) ω < X j ω ∧
    (1 / 2 : ℝ) ≤ |empiricalRiskSet X Y n (X j ω) ω / RSet μX μY (X j ω) - 1|}
  let E₃ := {ω | K_D ≤ detSum μX μY X n (q_lo n) Φ ω / FbarX (a n)}
  let E₄ := {ω | ε / (12 * K_D) ≤ Real.sqrt (k n) * remU μX μY X Y n (q_lo n) ω}
  let E₅ := {ω | ε / 3 ≤ remB μX μY X Y γ₁ n (k n) (q_lo n) (a n) ω}
  let E₆ := {ω | ε / 3 ≤ remA₂ μX μY X γ₁ n (k n) (q_lo n) (a n) ω}
  have hsub : {ω | ε ≤ |Real.sqrt (k n) * (hillNum X Y n (k n) ω - γ₁ * hillDenom X Y n (k n) ω -
        linearNum μX μY X γ₁ n (k n) ω) / FbarX (a n)|} ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ := by
    intro ω hω; by_contra hnot
    simp only [mem_union, not_or, E₁, E₂, E₃, E₄, E₅, E₆, mem_ofPred_eq] at hnot
    push Not at hnot; obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hnot
    have hbd := remainder_bound_of_good hX0 hY0 hp hγ₁ hrvX hrvY hn_pos hq_pos hcdf_half.le
      (a := a n) h1 h2
    have hD_nn : 0 ≤ detSum μX μY X n (q_lo n) Φ ω / FbarX (a n) := by
      rw [detSum_apply]; exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
        by split_ifs with hqj; exacts [mul_nonneg (div_nonneg (cdf_nonneg μX _)
          (riskSetProb_nonneg_r hX0 hY0 hp _)) (log_div_add_nonneg hq_pos hγ₁.le hqj.le),
          le_rfl])) hFa_pos.le
    have hterm1 : 4 * (Real.sqrt (k n) * remU μX μY X Y n (q_lo n) ω) *
        (detSum μX μY X n (q_lo n) Φ ω / FbarX (a n)) < ε / 3 :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4.le zero_le_four)
        hD_nn).trans_lt (mul_lt_mul_of_pos_left h3 (by positivity))).trans_eq
        (by field_simp [hKD.ne']; norm_num)
    rw [mem_ofPred_eq] at hω; linarith
  have hU (s t : Set Ω) := measureReal_union_le (μ := P) s t
  simpa only [E₁, E₂, E₃, E₄, E₅, E₆, Φ, q_lo, a, FbarX, K_D, RSet] using
    (measureReal_mono hsub (measure_ne_top P _)).trans (by
      linarith [hU (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) E₆, hU (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅,
        hU (E₁ ∪ E₂ ∪ E₃) E₄, hU (E₁ ∪ E₂) E₃, hU E₁ E₂])

end Papers.arxiv_1507_01548
