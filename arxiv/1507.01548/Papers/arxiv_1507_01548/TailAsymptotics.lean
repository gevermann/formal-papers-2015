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

public import Papers.arxiv_1507_01548.Model
public import PaperLib.Analysis.Asymptotics.SecondOrderVariation

import PaperLib.Analysis.Asymptotics.KaramataInverse
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Second-Order Tail Transfer, Observed Survival Asymptotics, and Appendix Lemmas 0–1

This module formalizes the tail-asymptotic transfer lemmas and Appendix Lemmas 0–1 of Benchaira,
Meraghni, and Necir (`arXiv:1507.01548`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): second-order regular variation transfer from the tail quantile
function to the survival function, first-order regular variation of the observed survival
functions $\overline{F}$, $\overline{G}$, risk-set probability $C$, and observed tail quantile
$\mathbb{U}_F$, and Appendix Lemmas 0–1 together with equation `(\ref{gamma})`.

## Main declarations

- `Papers.arxiv_1507_01548.survivalFun_pos_of_hasSecondOrderRegularVariation`,
  `Papers.arxiv_1507_01548.hasSecondOrderRegularVariation_survivalFun_of_tailQuantile`,
  `Papers.arxiv_1507_01548.isRegularlyVarying_survivalFun_of_tailQuantile`,
  `Papers.arxiv_1507_01548.exists_tendsto_survivalFun_div_rpow_of_tailQuantile`: second-order
  tail transfer from $\mathbb{U}_K$ to $\overline{K}$.
- `Papers.arxiv_1507_01548.tendsto_observedXSurvival_div_mul`,
  `Papers.arxiv_1507_01548.tendsto_observedYSurvival_div`,
  `Papers.arxiv_1507_01548.isRegularlyVarying_observedXSurvival`,
  `Papers.arxiv_1507_01548.isRegularlyVarying_observedYSurvival`,
  `Papers.arxiv_1507_01548.tendsto_riskSetProb_div_observedYSurvival`,
  `Papers.arxiv_1507_01548.isRegularlyVarying_riskSetProb`,
  `Papers.arxiv_1507_01548.tendsto_tailQuantile_observedXLaw_atTop`,
  `Papers.arxiv_1507_01548.observedXSurvival_tailQuantile_observedXLaw`,
  `Papers.arxiv_1507_01548.isRegularlyVarying_tailQuantile_observedXLaw`,
  `Papers.arxiv_1507_01548.tendsto_rpow_mul_riskSetProb_tailQuantile`: first-order tail
  asymptotics under `(\ref{RV-1})`.
- `Papers.arxiv_1507_01548.lemma0_observedSurvival_asymptotic_explicit`,
  `Papers.arxiv_1507_01548.lemma0_observedSurvival_asymptotic`,
  `Papers.arxiv_1507_01548.tendsto_tailQuantile_observedXLaw_div_rpow`,
  `Papers.arxiv_1507_01548.lemma1_i`, `Papers.arxiv_1507_01548.lemma1_ii`,
  `Papers.arxiv_1507_01548.tendsto_uniform_cumHazard_mul_riskSetProb`,
  `Papers.arxiv_1507_01548.bddAbove_lemma1_iii_unweighted`,
  `Papers.arxiv_1507_01548.lemma1_iii_unweighted`,
  `Papers.arxiv_1507_01548.bddAbove_lemma1_iii`, `Papers.arxiv_1507_01548.lemma1_iii`,
  `Papers.arxiv_1507_01548.bddAbove_equation_gamma`,
  `Papers.arxiv_1507_01548.equation_gamma`: Appendix Lemma 6.1, Lemma 6.2 (`(i)`, `(ii)`, `(iii)`),
  and uniform convergence `(\ref{gamma})`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1507.01548`):
- Section 1 (`main.tex:170-185`): first-order asymptotics of $\overline{F}$ and $\overline{G}$.
- Section 2 (`main.tex:300-321`) & Section 5 (`main.tex:659-666`): second-order conditions
  `(\ref{second-order})`–`(\ref{second-orderG})` and regular variation of $\mathbb{U}_F$.
- Appendix (`main.tex:1626-1787`): Lemma 6.1, Lemma 6.2 (`(i)`, `(ii)`, `(iii)`), and
  `(\ref{gamma})`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_1507_01548

/-! ### 1. Second-Order Tail Transfer from `tailQuantile` to `survivalFun` -/

private lemma measurable_survivalFun_cdf (μ : Measure ℝ) : Measurable (survivalFun (cdf μ)) := by
  rw [survivalFun_def]
  exact measurable_const.sub (monotone_cdf μ).measurable

private lemma measurable_tailQuantile (μ : Measure ℝ) : Measurable (tailQuantile μ) := by
  rw [tailQuantile_def]
  exact (Measure.measurable_quantile μ).comp
    (measurable_const.sub (measurable_const.div measurable_id))

private lemma harmonicTailIndex_pos {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    0 < harmonicTailIndex γ₁ γ₂ := by
  rw [harmonicTailIndex_apply]
  exact div_pos (mul_pos hγ₁ hγ₂) (add_pos hγ₁ hγ₂)

private lemma neg_inv_harmonicTailIndex {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    -1 / γ₁ + -1 / γ₂ = -1 / harmonicTailIndex γ₁ γ₂ := by
  rw [harmonicTailIndex_apply]
  field_simp [hγ₁.ne', hγ₂.ne', (add_pos hγ₁ hγ₂).ne']
  ring

/-- If $\mathbb{U}_\mu$ satisfies second-order regular variation with $\gamma > 0$ and $\tau < 0$,
then $\overline{F}_\mu(x) = 1 - F_\mu(x) > 0$ for every $x \in \mathbb{R}$. -/
theorem survivalFun_pos_of_hasSecondOrderRegularVariation
    {μ : Measure ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (hγ : 0 < γ) (hτ : τ < 0) (hA_meas : Measurable A)
    (h : HasSecondOrderRegularVariation (tailQuantile μ) γ τ A) (x : ℝ) :
    0 < survivalFun (cdf μ) x := by
  obtain ⟨c, hc, hlim⟩ := h.exists_tendsto_div_rpow hτ (measurable_tailQuantile μ) hA_meas
  have hU_top : Tendsto (tailQuantile μ) atTop atTop := by
    refine (Tendsto.pos_mul_atTop hc hlim (tendsto_rpow_atTop hγ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht γ).ne'
  by_contra hle
  rw [survivalFun_apply, not_lt, sub_nonpos] at hle
  obtain ⟨t, ht1, hxt⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and (hU_top.eventually_gt_atTop x)).exists
  have h0 : 0 < 1 - 1 / t := sub_pos.mpr (div_lt_one (zero_lt_one.trans ht1) |>.mpr ht1)
  have h1 : 1 - 1 / t < 1 := sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans ht1))
  rw [tailQuantile_apply, Measure.lt_quantile_iff μ h0 h1] at hxt
  linarith [cdf_le_one μ x]

/-- Sandwich transfer of second-order regular variation from $\mathbb{U}_\mu$ to
$\overline{F}_\mu = 1 - F_\mu$: if $\mathbb{U}_\mu$ has second-order regular variation with
indices $(\gamma, \tau)$ ($\gamma > 0$, $\tau < 0$), then $\overline{F}_\mu$ has second-order
regular variation with indices $(-1/\gamma, \tau/\gamma)$ and auxiliary function
$x \mapsto A(1/\overline{F}_\mu(x)) / \gamma^2$. -/
theorem hasSecondOrderRegularVariation_survivalFun_of_tailQuantile
    {μ : Measure ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (hγ : 0 < γ) (hτ : τ < 0) (hA_meas : Measurable A)
    (h : HasSecondOrderRegularVariation (tailQuantile μ) γ τ A) :
    HasSecondOrderRegularVariation (survivalFun (cdf μ)) (-1 / γ) (τ / γ)
      (fun x ↦ A (1 / survivalFun (cdf μ) x) / γ ^ 2) := by
  have hS_pos : ∀ᶠ x in atTop, 0 < survivalFun (cdf μ) x :=
    Eventually.of_forall (survivalFun_pos_of_hasSecondOrderRegularVariation hγ hτ hA_meas h)
  have hS_zero : Tendsto (survivalFun (cdf μ)) atTop (𝓝 0) := by
    rw [survivalFun_def]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop μ)
  have ht_top : Tendsto (fun x ↦ 1 / survivalFun (cdf μ) x) atTop atTop := by
    have hgt : Tendsto (survivalFun (cdf μ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hS_zero, hS_pos⟩
    refine (tendsto_inv_nhdsGT_zero.comp hgt).congr fun x ↦ by simp
  have hsand : ∀ᶠ x in atTop,
      tailQuantile μ (1 / survivalFun (cdf μ) x) ≤ x ∧
        x ≤ tailQuantile μ
          ((1 / survivalFun (cdf μ) x) * (1 + (A (1 / survivalFun (cdf μ) x)) ^ 2)) := by
    filter_upwards [(tendsto_cdf_atTop μ).eventually (lt_mem_nhds zero_lt_one),
      hS_pos, ht_top.eventually h.eventually_ne_zero] with x hcx hSx hAx
    have hSx_lt : survivalFun (cdf μ) x < 1 := by rw [survivalFun_apply]; linarith
    have ht_gt : 1 < 1 / survivalFun (cdf μ) x := (one_lt_div hSx).mpr hSx_lt
    have hw_gt : 1 < (1 / survivalFun (cdf μ) x) * (1 + (A (1 / survivalFun (cdf μ) x)) ^ 2) :=
      one_lt_mul_of_lt_of_le ht_gt (le_add_of_nonneg_right (sq_nonneg _))
    have h1w_lt : 1 / ((1 / survivalFun (cdf μ) x) *
        (1 + (A (1 / survivalFun (cdf μ) x)) ^ 2)) < survivalFun (cdf μ) x := by
      have hsq : 1 < 1 + (A (1 / survivalFun (cdf μ) x)) ^ 2 :=
        lt_add_of_pos_right 1 (sq_pos_iff.mpr hAx)
      calc 1 / ((1 / survivalFun (cdf μ) x) * (1 + (A (1 / survivalFun (cdf μ) x)) ^ 2))
          = survivalFun (cdf μ) x * (1 + (A (1 / survivalFun (cdf μ) x)) ^ 2)⁻¹ := by
            field_simp [hSx.ne', (zero_lt_one.trans hsq).ne']
        _ < survivalFun (cdf μ) x := mul_lt_of_lt_one_right hSx (inv_lt_one_of_one_lt₀ hsq)
    have hlo : tailQuantile μ (1 / survivalFun (cdf μ) x) ≤ x := by
      have h0 : 0 < 1 - 1 / (1 / survivalFun (cdf μ) x) := by
        rw [one_div_one_div, survivalFun_apply, sub_sub_cancel]; exact hcx
      have h1 : 1 - 1 / (1 / survivalFun (cdf μ) x) < 1 := by
        rw [one_div_one_div]; exact sub_lt_self 1 hSx
      rw [tailQuantile_apply, Measure.quantile_le_iff μ h0 h1, one_div_one_div, survivalFun_apply,
        sub_sub_cancel]
    have hhi : x ≤ tailQuantile μ
        ((1 / survivalFun (cdf μ) x) * (1 + (A (1 / survivalFun (cdf μ) x)) ^ 2)) := by
      set w := (1 / survivalFun (cdf μ) x) * (1 + (A (1 / survivalFun (cdf μ) x)) ^ 2)
      have h0 : 0 < 1 - 1 / w := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hw_gt)).mpr hw_gt)
      have h1 : 1 - 1 / w < 1 := sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans hw_gt))
      refine le_of_lt ?_
      rw [tailQuantile_apply, Measure.lt_quantile_iff μ h0 h1]
      rw [survivalFun_apply] at h1w_lt
      linarith
    exact ⟨hlo, hhi⟩
  exact h.inv_of_sandwich hγ hτ (measurable_tailQuantile μ) hA_meas hS_pos hS_zero hsand

/-- Second-order regular variation of $\mathbb{U}_\mu$ with $\gamma > 0$ and $\tau < 0$ implies
first-order regular variation of $\overline{F}_\mu = 1 - F_\mu$ with index $-1/\gamma$. -/
theorem isRegularlyVarying_survivalFun_of_tailQuantile
    {μ : Measure ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (hγ : 0 < γ) (hτ : τ < 0) (hA_meas : Measurable A)
    (h : HasSecondOrderRegularVariation (tailQuantile μ) γ τ A) :
    IsRegularlyVarying (survivalFun (cdf μ)) (-1 / γ) := by
  have hA_S_meas : Measurable (fun x ↦ A (1 / survivalFun (cdf μ) x) / γ ^ 2) :=
    (hA_meas.comp (measurable_const.div (measurable_survivalFun_cdf μ))).div_const _
  exact (hasSecondOrderRegularVariation_survivalFun_of_tailQuantile hγ hτ hA_meas
    h).isRegularlyVarying (div_neg_of_neg_of_pos hτ hγ) hA_S_meas

/-- Under second-order regular variation of $\mathbb{U}_\mu$ with $\gamma > 0$ and $\tau < 0$,
there exists $a > 0$ such that $\overline{F}_\mu(x) / x^{-1/\gamma} \to a$ as $x \to \infty$. -/
theorem exists_tendsto_survivalFun_div_rpow_of_tailQuantile
    {μ : Measure ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (hγ : 0 < γ) (hτ : τ < 0) (hA_meas : Measurable A)
    (h : HasSecondOrderRegularVariation (tailQuantile μ) γ τ A) :
    ∃ a > 0, Tendsto (fun x : ℝ ↦ survivalFun (cdf μ) x / x ^ (-1 / γ)) atTop (𝓝 a) := by
  have hA_S_meas : Measurable (fun x ↦ A (1 / survivalFun (cdf μ) x) / γ ^ 2) :=
    (hA_meas.comp (measurable_const.div (measurable_survivalFun_cdf μ))).div_const _
  exact (hasSecondOrderRegularVariation_survivalFun_of_tailQuantile hγ hτ hA_meas
    h).exists_tendsto_div_rpow (div_neg_of_neg_of_pos hτ hγ)
    (measurable_survivalFun_cdf μ) hA_S_meas

/-! ### 2. Observed Survival and Hazard Asymptotics under `(\ref{RV-1})` -/

private lemma tonelli_rpow_setIntegral_Ioi {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (hxS : 0 < survivalFun (cdf μX) x) :
    (survivalFun (cdf μX) x)⁻¹ * ∫ z in Ioi x, (z / x) ^ (-α) ∂μX =
      α * ∫ u in Ioi (1 : ℝ),
        u ^ (-α - 1) * (1 - survivalFun (cdf μX) (x * u) / survivalFun (cdf μX) x) := by
  let A : Set (ℝ × ℝ) := {q : ℝ × ℝ | x < q.1 ∧ q.1 ≤ q.2}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      (isClosed_le continuous_fst continuous_snd).measurableSet
  let F : ℝ × ℝ → ℝ≥0∞ := A.indicator fun q ↦ ENNReal.ofReal (q.2 ^ (-α - 1))
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (-α - 1))).indicator hA_meas
  have hton : ∫⁻ z, (∫⁻ w, F (z, w) ∂volume) ∂μX = ∫⁻ w, (∫⁻ z, F (z, w) ∂μX) ∂volume :=
    (lintegral_prod (μ := μX) (ν := volume) F hF_meas.aemeasurable).symm.trans
      (lintegral_prod_symm (μ := μX) (ν := volume) F hF_meas.aemeasurable)
  have hlhs : ∫⁻ z, (∫⁻ w, F (z, w) ∂volume) ∂μX =
      ENNReal.ofReal (∫ z in Ioi x, z ^ (-α) / α ∂μX) := by
    have hinner : (fun z ↦ ∫⁻ w, F (z, w) ∂volume) =
        (Ioi x).indicator fun z ↦ ENNReal.ofReal (z ^ (-α) / α) := by
      ext z
      by_cases hz : x < z
      · have hz0 : 0 < z := hx.trans hz
        have hslice : (fun w ↦ F (z, w)) =
            (Ici z).indicator fun w ↦ ENNReal.ofReal (w ^ (-α - 1)) := by
          ext w
          by_cases hw : z ≤ w
          · dsimp only [F]
            rw [Set.indicator_of_mem (show (z, w) ∈ A from ⟨hz, hw⟩), Set.indicator_of_mem hw]
          · dsimp only [F]
            rw [Set.indicator_of_notMem (fun h : (z, w) ∈ A ↦ hw h.2),
              Set.indicator_of_notMem hw]
        rw [hslice, lintegral_indicator measurableSet_Ici,
          Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := z)).symm,
          Set.indicator_of_mem hz]
        have hint : IntegrableOn (fun w : ℝ ↦ w ^ (-α - 1)) (Ioi z) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) hz0
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦
            Real.rpow_nonneg (hz0.trans hw).le _)]
        rw [integral_Ioi_rpow_of_lt (by linarith) hz0]
        congr 1
        have h_eq : -α - 1 + 1 = -α := by ring
        rw [h_eq, div_neg, neg_div, neg_neg]
      · have hslice : (fun w ↦ F (z, w)) = fun _ ↦ 0 := by
          ext w; dsimp only [F]; rw [Set.indicator_of_notMem (fun h : (z, w) ∈ A ↦ hz h.1)]
        rw [hslice, lintegral_zero, Set.indicator_of_notMem hz]
    rw [hinner, lintegral_indicator measurableSet_Ioi]
    have hint_z : IntegrableOn (fun z : ℝ ↦ z ^ (-α) / α) (Ioi x) μX := by
      refine Integrable.of_mem_Icc (0 : ℝ) (x ^ (-α) / α)
        (((measurable_id : Measurable fun z : ℝ ↦ z).pow_const (-α)).div_const α).aemeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ ⟨?_, ?_⟩)
      · exact div_nonneg (Real.rpow_nonneg (hx.trans hz).le _) hα.le
      · exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hx hz.le (neg_nonpos.mpr hα.le)) hα.le
    exact (ofReal_integral_eq_lintegral_ofReal hint_z
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦
        div_nonneg (Real.rpow_nonneg (hx.trans hz).le _) hα.le)).symm
  have hrhs : ∫⁻ w, (∫⁻ z, F (z, w) ∂μX) ∂volume =
      ENNReal.ofReal (∫ w in Ioi x, (survivalFun (cdf μX) x - survivalFun (cdf μX) w) *
        w ^ (-α - 1)) := by
    have hinner : (fun w ↦ ∫⁻ z, F (z, w) ∂μX) =
        (Ioi x).indicator fun w ↦
          ENNReal.ofReal ((survivalFun (cdf μX) x - survivalFun (cdf μX) w) * w ^ (-α - 1)) := by
      ext w
      by_cases hw : x < w
      · have hslice : (fun z ↦ F (z, w)) =
            (Ioc x w).indicator fun _ ↦ ENNReal.ofReal (w ^ (-α - 1)) := by
          ext z
          by_cases hz : z ∈ Ioc x w
          · dsimp only [F]
            rw [Set.indicator_of_mem (show (z, w) ∈ A from ⟨hz.1, hz.2⟩), Set.indicator_of_mem hz]
          · dsimp only [F]
            rw [Set.indicator_of_notMem (fun h : (z, w) ∈ A ↦ hz ⟨h.1, h.2⟩),
              Set.indicator_of_notMem hz]
        rw [hslice, lintegral_indicator measurableSet_Ioc, setLIntegral_const,
          Set.indicator_of_mem hw]
        have hmeas : μX (Ioc x w) =
            ENNReal.ofReal (survivalFun (cdf μX) x - survivalFun (cdf μX) w) := by
          have hreal : μX.real (Ioc x w) = survivalFun (cdf μX) x - survivalFun (cdf μX) w := by
            rw [Measure.measureReal_Ioc_eq_cdf_sub μX hw.le, survivalFun_apply, survivalFun_apply]
            ring
          rw [← hreal, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μX _)]
        have hnn_S : 0 ≤ survivalFun (cdf μX) x - survivalFun (cdf μX) w := by
          rw [survivalFun_apply, survivalFun_apply]
          linarith [monotone_cdf μX hw.le]
        rw [hmeas, mul_comm, ← ENNReal.ofReal_mul hnn_S]
      · have hslice : (fun z ↦ F (z, w)) = fun _ ↦ 0 := by
          ext z; dsimp only [F]
          rw [Set.indicator_of_notMem (fun h : (z, w) ∈ A ↦ hw (h.1.trans_le h.2))]
        rw [hslice, lintegral_zero, Set.indicator_of_notMem hw]
    rw [hinner, lintegral_indicator measurableSet_Ioi]
    have hint_w : IntegrableOn
        (fun w ↦ (survivalFun (cdf μX) x - survivalFun (cdf μX) w) * w ^ (-α - 1)) (Ioi x)
        volume := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hx).mono' ?_ ?_
      · exact ((measurable_const.sub (measurable_survivalFun_cdf μX)).mul
          ((measurable_id : Measurable fun w : ℝ ↦ w).pow_const (-α - 1))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        have h1 : 0 ≤ survivalFun (cdf μX) x - survivalFun (cdf μX) w := by
          rw [survivalFun_apply, survivalFun_apply]; linarith [monotone_cdf μX hw.le]
        have h2 : survivalFun (cdf μX) x - survivalFun (cdf μX) w ≤ 1 := by
          rw [survivalFun_apply, survivalFun_apply]
          linarith [cdf_nonneg μX x, cdf_le_one μX w]
        have hw0 : 0 < w := hx.trans hw
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (Real.rpow_nonneg hw0.le _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hw0.le _) h2
    exact (ofReal_integral_eq_lintegral_ofReal hint_w
      ((ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ mul_nonneg
        (by rw [survivalFun_apply, survivalFun_apply]; linarith [monotone_cdf μX hw.le])
        (Real.rpow_nonneg (hx.trans hw).le _))).symm
  rw [hlhs, hrhs] at hton
  have hnn_lhs : 0 ≤ ∫ z in Ioi x, z ^ (-α) / α ∂μX :=
    setIntegral_nonneg measurableSet_Ioi fun z hz ↦
      div_nonneg (Real.rpow_nonneg (hx.trans hz).le _) hα.le
  have hnn_rhs : 0 ≤ ∫ w in Ioi x, (survivalFun (cdf μX) x - survivalFun (cdf μX) w) *
      w ^ (-α - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun w hw ↦ mul_nonneg
      (by rw [survivalFun_apply, survivalFun_apply]; linarith [monotone_cdf μX hw.le])
      (Real.rpow_nonneg (hx.trans hw).le _)
  have heq : ∫ z in Ioi x, z ^ (-α) / α ∂μX =
      ∫ w in Ioi x, (survivalFun (cdf μX) x - survivalFun (cdf μX) w) * w ^ (-α - 1) := by
    have htr := congrArg ENNReal.toReal hton
    rwa [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal hnn_rhs] at htr
  have hLHS : (survivalFun (cdf μX) x)⁻¹ * ∫ z in Ioi x, (z / x) ^ (-α) ∂μX =
      (α * x ^ α / survivalFun (cdf μX) x) * ∫ z in Ioi x, z ^ (-α) / α ∂μX := by
    have hcongr : ∫ z in Ioi x, (z / x) ^ (-α) ∂μX =
        ∫ z in Ioi x, (α * x ^ α) * (z ^ (-α) / α) ∂μX := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      rw [Real.div_rpow (hx.trans hz).le hx.le, Real.rpow_neg hx.le, div_inv_eq_mul]
      field_simp [hα.ne']
    rw [hcongr, integral_const_mul]
    ring
  have hcomp := integral_comp_mul_left_Ioi'
    (g := fun w ↦ (survivalFun (cdf μX) x - survivalFun (cdf μX) w) * w ^ (-α - 1)) 1 hx
  rw [mul_one, smul_eq_mul] at hcomp
  have hRHS : (α * x ^ α / survivalFun (cdf μX) x) *
      (x * ∫ u in Ioi (1 : ℝ),
        (survivalFun (cdf μX) x - survivalFun (cdf μX) (x * u)) * (x * u) ^ (-α - 1)) =
      α * ∫ u in Ioi (1 : ℝ),
        u ^ (-α - 1) * (1 - survivalFun (cdf μX) (x * u) / survivalFun (cdf μX) x) := by
    have hcongr : ∫ u in Ioi (1 : ℝ),
        (survivalFun (cdf μX) x - survivalFun (cdf μX) (x * u)) * (x * u) ^ (-α - 1) =
        ∫ u in Ioi (1 : ℝ), (survivalFun (cdf μX) x * x ^ (-α - 1)) *
          (u ^ (-α - 1) * (1 - survivalFun (cdf μX) (x * u) / survivalFun (cdf μX) x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [Real.mul_rpow hx.le (zero_lt_one.trans hu).le]
      field_simp [hxS.ne']
    rw [hcongr, integral_const_mul]
    have hpow : x ^ α * x * x ^ (-α - 1) = 1 := by
      calc x ^ α * x * x ^ (-α - 1)
          = (x ^ α * x ^ (1 : ℝ)) * x ^ (-α - 1) := by rw [Real.rpow_one]
        _ = x ^ (α + 1 + (-α - 1)) := by
            rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        _ = 1 := by norm_num
    calc (α * x ^ α / survivalFun (cdf μX) x) *
          (x * (survivalFun (cdf μX) x * x ^ (-α - 1) * _))
        = α * (x ^ α * x * x ^ (-α - 1)) * (survivalFun (cdf μX) x / survivalFun (cdf μX) x) *
            ∫ u in Ioi (1 : ℝ),
              u ^ (-α - 1) * (1 - survivalFun (cdf μX) (x * u) / survivalFun (cdf μX) x) := by
          ring
      _ = α * ∫ u in Ioi (1 : ℝ),
            u ^ (-α - 1) * (1 - survivalFun (cdf μX) (x * u) / survivalFun (cdf μX) x) := by
          rw [hpow, div_self hxS.ne', mul_one, mul_one]
  rw [hLHS, heq, ← hcomp, hRHS]

private lemma tendsto_rpow_setIntegral_Ioi_div {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {γ₁ α : ℝ} (hγ₁ : 0 < γ₁) (hα : 0 < α)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁)) :
    Tendsto (fun x : ℝ ↦ (survivalFun (cdf μX) x)⁻¹ * ∫ z in Ioi x, (z / x) ^ (-α) ∂μX)
      atTop (𝓝 ((1 / γ₁) / (α + 1 / γ₁))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let F : ℝ → ℝ → ℝ := fun x u ↦
    u ^ (-α - 1) * (1 - survivalFun (cdf μX) (x * u) / survivalFun (cdf μX) x)
  let bound : ℝ → ℝ := fun u ↦ u ^ (-α - 1)
  have hbound : Integrable bound μ := integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hF_meas : ∀ᶠ x in atTop, AEStronglyMeasurable (F x) μ :=
    Eventually.of_forall fun x ↦ ((measurable_id.pow_const (-α - 1)).mul
      (measurable_const.sub (((measurable_survivalFun_cdf μX).comp
        (measurable_const.mul measurable_id)).div_const _))).aestronglyMeasurable
  have hF_le : ∀ᶠ x in atTop, ∀ᵐ u ∂μ, ‖F x u‖ ≤ bound u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxS := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX x
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hle : survivalFun (cdf μX) (x * u) ≤ survivalFun (cdf μX) x := by
      rw [survivalFun_apply, survivalFun_apply]
      linarith [monotone_cdf μX (le_mul_of_one_le_right hx.le hu.le)]
    have h01 : 0 ≤ 1 - survivalFun (cdf μX) (x * u) / survivalFun (cdf μX) x :=
      sub_nonneg.mpr ((div_le_one hxS).mpr hle)
    have h1 : 1 - survivalFun (cdf μX) (x * u) / survivalFun (cdf μX) x ≤ 1 :=
      sub_le_self 1 (div_nonneg (survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX _).le hxS.le)
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) h01)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) h1
  have hF_lim : ∀ᵐ u ∂μ, Tendsto (fun x ↦ F x u) atTop
      (𝓝 (u ^ (-α - 1) * (1 - u ^ (-1 / γ₁)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (hrvX.tendsto_div_mul_right (zero_lt_one.trans hu)))
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le hbound hF_lim
  have hint_eval : α * ∫ u, u ^ (-α - 1) * (1 - u ^ (-1 / γ₁)) ∂μ = (1 / γ₁) / (α + 1 / γ₁) := by
    have hi1 : IntegrableOn (fun u : ℝ ↦ u ^ (-α - 1)) (Ioi 1) volume := hbound
    have hi2 : IntegrableOn (fun u : ℝ ↦ u ^ (-α - 1 / γ₁ - 1)) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith [one_div_pos.mpr hγ₁]) zero_lt_one
    have hsub : ∫ u in Ioi (1 : ℝ), u ^ (-α - 1) * (1 - u ^ (-1 / γ₁)) =
        (∫ u in Ioi (1 : ℝ), u ^ (-α - 1)) - ∫ u in Ioi (1 : ℝ), u ^ (-α - 1 / γ₁ - 1) := by
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := zero_lt_one.trans hu
      rw [mul_sub, mul_one, ← Real.rpow_add hu0]
      congr 2; ring
    change α * ∫ u in Ioi (1 : ℝ), u ^ (-α - 1) * (1 - u ^ (-1 / γ₁)) = _
    have hpos : 0 < α + 1 / γ₁ := add_pos hα (one_div_pos.mpr hγ₁)
    rw [hsub, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
      integral_Ioi_rpow_of_lt (by linarith [one_div_pos.mpr hγ₁]) zero_lt_one, Real.one_rpow,
      Real.one_rpow, show -α - 1 + 1 = -α by ring,
      show -α - 1 / γ₁ - 1 + 1 = -(α + 1 / γ₁) by ring, div_neg, neg_div, neg_neg,
      div_neg, neg_div, neg_neg]
    field_simp [hα.ne', hγ₁.ne', hpos.ne']
    ring
  rw [← hint_eval]
  refine (hdct.const_mul α).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (tonelli_rpow_setIntegral_Ioi hα hx
    (survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX x)).symm

/-- Tail asymptotic for the observed $X$-survival function under first-order regular variation
`(\ref{RV-1})`: $\overline{F}(x) / (\overline{\mathbf{F}}(x)\overline{\mathbf{G}}(x)) \to
p^{-1} \gamma / \gamma_1$. -/
theorem tendsto_observedXSurvival_div_mul {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    Tendsto (fun x : ℝ ↦
        observedXSurvival μX μY x / (survivalFun (cdf μX) x * survivalFun (cdf μY) x))
      atTop (𝓝 ((truncationProb μX μY)⁻¹ * (harmonicTailIndex γ₁ γ₂ / γ₁))) := by
  have hratio : Tendsto (fun x : ℝ ↦
      (survivalFun (cdf μX) x)⁻¹ *
        ∫ z in Ioi x, survivalFun (cdf μY) z / survivalFun (cdf μY) x ∂μX)
      atTop (𝓝 (harmonicTailIndex γ₁ γ₂ / γ₁)) := by
    have hlim := tendsto_rpow_setIntegral_Ioi_div hγ₁ (one_div_pos.mpr hγ₂) hrvX
    have hval : (1 / γ₁) / (1 / γ₂ + 1 / γ₁) = harmonicTailIndex γ₁ γ₂ / γ₁ := by
      rw [harmonicTailIndex_apply]
      field_simp [hγ₁.ne', hγ₂.ne', (add_pos hγ₁ hγ₂).ne']
    rw [hval] at hlim
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := hlim (ε / 2) (half_pos hε)
    obtain ⟨T₂, hT₂_pos, _, hpot⟩ := hrvY.eventually_abs_div_sub_rpow_le
      (measurable_survivalFun_cdf μY) (half_pos hε) (div_pos one_pos (mul_pos two_pos hγ₂))
    refine ⟨max T₁ (max T₂ 1), fun x hx ↦ ?_⟩
    have hx₁ : T₁ ≤ x := (le_max_left _ _).trans hx
    have hx₂ : T₂ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hx0 : 0 < x := hT₂_pos.trans_le hx₂
    have hxSX : 0 < survivalFun (cdf μX) x :=
      survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX x
    have hxSY : 0 < survivalFun (cdf μY) x :=
      survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY x
    have hI₁ : IntegrableOn (fun z ↦ survivalFun (cdf μY) z / survivalFun (cdf μY) x)
        (Ioi x) μX := by
      refine Integrable.of_mem_Icc (0 : ℝ) 1
        (((measurable_survivalFun_cdf μY).div_const _).aemeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ ⟨?_, ?_⟩)
      · exact div_nonneg (survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY z).le hxSY.le
      · rw [div_le_one hxSY, survivalFun_apply, survivalFun_apply]
        linarith [monotone_cdf μY hz.le]
    have hI₂ : IntegrableOn (fun z ↦ (z / x) ^ (-1 / γ₂)) (Ioi x) μX := by
      refine Integrable.of_mem_Icc (0 : ℝ) 1
        (((measurable_id.div_const x).pow_const (-1 / γ₂)).aemeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ ⟨?_, ?_⟩)
      · exact Real.rpow_nonneg (div_pos (hx0.trans hz) hx0).le _
      · exact Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hx0).mpr hz.le)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hγ₂.le)
    have hdiff_le :
        |(survivalFun (cdf μX) x)⁻¹ *
            ∫ z in Ioi x, survivalFun (cdf μY) z / survivalFun (cdf μY) x ∂μX -
          (survivalFun (cdf μX) x)⁻¹ * ∫ z in Ioi x, (z / x) ^ (-1 / γ₂) ∂μX| ≤ ε / 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hxSX), ← integral_sub hI₁ hI₂]
      have hnorm_le : ‖∫ z in Ioi x,
          (survivalFun (cdf μY) z / survivalFun (cdf μY) x - (z / x) ^ (-1 / γ₂)) ∂μX‖ ≤
          ∫ z in Ioi x, (ε / 2 : ℝ) ∂μX := by
        refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          (hI₁.sub hI₂).norm (integrableOn_const (hs := measure_ne_top μX _))
          measurableSet_Ioi fun z hz ↦ ?_)
        have hzx_ge : 1 ≤ z / x := (one_le_div hx0).mpr hz.le
        have hpot_z := hpot x hx₂ (z / x)
          (by rw [div_mul_cancel₀ _ hx0.ne']; exact hx₂.trans hz.le)
        rw [div_mul_cancel₀ _ hx0.ne', max_rpow_eq_of_one_le hzx_ge
          (div_pos one_pos (mul_pos two_pos hγ₂))] at hpot_z
        have hpow_le : (z / x) ^ (-1 / γ₂) * (z / x) ^ (1 / (2 * γ₂)) ≤ 1 := by
          rw [← Real.rpow_add (div_pos (hx0.trans hz) hx0)]
          refine Real.rpow_le_one_of_one_le_of_nonpos hzx_ge ?_
          have : -1 / γ₂ + 1 / (2 * γ₂) = -(1 / (2 * γ₂)) := by field_simp [hγ₂.ne']; ring
          rw [this]
          exact neg_nonpos.mpr (div_nonneg zero_le_one (mul_pos two_pos hγ₂).le)
        rw [Real.norm_eq_abs]
        calc |survivalFun (cdf μY) z / survivalFun (cdf μY) x - (z / x) ^ (-1 / γ₂)|
            ≤ (ε / 2) * (z / x) ^ (-1 / γ₂) * (z / x) ^ (1 / (2 * γ₂)) := hpot_z
          _ = (ε / 2) * ((z / x) ^ (-1 / γ₂) * (z / x) ^ (1 / (2 * γ₂))) := by ring
          _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hpow_le (half_pos hε).le
          _ = ε / 2 := mul_one _
      have hconst_int : ∫ _ in Ioi x, (ε / 2 : ℝ) ∂μX = survivalFun (cdf μX) x * (ε / 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf,
          ← survivalFun_apply]
      rw [← Real.norm_eq_abs]
      calc (survivalFun (cdf μX) x)⁻¹ * ‖_‖
          ≤ (survivalFun (cdf μX) x)⁻¹ * (survivalFun (cdf μX) x * (ε / 2)) :=
            mul_le_mul_of_nonneg_left (hnorm_le.trans_eq hconst_int) (inv_pos.mpr hxSX).le
        _ = ε / 2 := by field_simp [hxSX.ne']
    have h1 := hT₁ x hx₁
    rw [Real.dist_eq, ← neg_div] at h1
    rw [Real.dist_eq]
    exact (abs_sub_le _ _ _).trans_lt
      ((add_lt_add_of_le_of_lt hdiff_le h1).trans_eq (add_halves ε))
  refine (hratio.const_mul (truncationProb μX μY)⁻¹).congr' ?_
  filter_upwards with x
  have hxSX := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX x
  have hxSY := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY x
  rw [observedXSurvival_apply]
  have hdiv_int : (∫ z in Ioi x, survivalFun (cdf μY) z ∂μX) / survivalFun (cdf μY) x =
      ∫ z in Ioi x, survivalFun (cdf μY) z / survivalFun (cdf μY) x ∂μX := by
    rw [div_eq_mul_inv, mul_comm, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ div_eq_inv_mul _ _ |>.symm
  rw [show (truncationProb μX μY)⁻¹ * (∫ z in Ioi x, survivalFun (cdf μY) z ∂μX) /
      (survivalFun (cdf μX) x * survivalFun (cdf μY) x) =
      (truncationProb μX μY)⁻¹ * ((survivalFun (cdf μX) x)⁻¹ *
        ((∫ z in Ioi x, survivalFun (cdf μY) z ∂μX) / survivalFun (cdf μY) x)) by
      field_simp [hxSX.ne', hxSY.ne'], hdiv_int]

/-- Tail asymptotic for the observed $Y$-survival function under first-order regular variation:
$\overline{G}(y) / \overline{\mathbf{G}}(y) \to p^{-1}$ as $y \to \infty$. -/
theorem tendsto_observedYSurvival_div {μX μY : Measure ℝ} {γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    Tendsto (fun y : ℝ ↦ observedYSurvival μX μY y / survivalFun (cdf μY) y)
      atTop (𝓝 (truncationProb μX μY)⁻¹) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hlow : Tendsto (fun y : ℝ ↦ (truncationProb μX μY)⁻¹ * cdf μX y)
      atTop (𝓝 ((truncationProb μX μY)⁻¹ * 1)) :=
    (tendsto_cdf_atTop μX).const_mul _
  rw [mul_one] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro y
    dsimp only
    have hySY := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY y
    have hint : IntegrableOn (cdf μX) (Ioi y) μY :=
      Integrable.of_mem_Icc (0 : ℝ) 1 (monotone_cdf μX).measurable.aemeasurable
        (Eventually.of_forall fun z ↦ ⟨cdf_nonneg μX z, cdf_le_one μX z⟩)
    have hconst : cdf μX y * survivalFun (cdf μY) y ≤ ∫ z in Ioi y, cdf μX z ∂μY := by
      have hc : ∫ _ in Ioi y, cdf μX y ∂μY = cdf μX y * survivalFun (cdf μY) y := by
        rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf,
          ← survivalFun_apply, mul_comm]
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μY _)) hint
        measurableSet_Ioi fun z hz ↦ monotone_cdf μX hz.le
    rw [observedYSurvival_apply, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hySY).mpr hconst) (inv_pos.mpr hp).le
  · intro y
    dsimp only
    have hySY := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY y
    have hint : IntegrableOn (cdf μX) (Ioi y) μY :=
      Integrable.of_mem_Icc (0 : ℝ) 1 (monotone_cdf μX).measurable.aemeasurable
        (Eventually.of_forall fun z ↦ ⟨cdf_nonneg μX z, cdf_le_one μX z⟩)
    have hconst : ∫ z in Ioi y, cdf μX z ∂μY ≤ survivalFun (cdf μY) y := by
      have hc : ∫ _ in Ioi y, (1 : ℝ) ∂μY = survivalFun (cdf μY) y := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf,
          ← survivalFun_apply]
      rw [← hc]
      exact setIntegral_mono_on hint (integrableOn_const (hs := measure_ne_top μY _))
        measurableSet_Ioi fun z _ ↦ cdf_le_one μX z
    rw [observedYSurvival_apply, mul_div_assoc]
    exact mul_le_of_le_one_right (inv_pos.mpr hp).le ((div_le_one hySY).mpr hconst)

/-- The observed $X$-survival function $\overline{F}$ is regularly varying of index $-1 / \gamma$
where $\gamma = \gamma_1 \gamma_2 / (\gamma_1 + \gamma_2)$. -/
theorem isRegularlyVarying_observedXSurvival {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    IsRegularlyVarying (observedXSurvival μX μY) (-1 / harmonicTailIndex γ₁ γ₂) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hγ := harmonicTailIndex_pos hγ₁ hγ₂
  have hc : 0 < (truncationProb μX μY)⁻¹ * (harmonicTailIndex γ₁ γ₂ / γ₁) :=
    mul_pos (inv_pos.mpr hp) (div_pos hγ hγ₁)
  have hprod : IsRegularlyVarying
      (fun x ↦ ((truncationProb μX μY)⁻¹ * (harmonicTailIndex γ₁ γ₂ / γ₁)) *
        (survivalFun (cdf μX) x * survivalFun (cdf μY) x))
      (-1 / harmonicTailIndex γ₁ γ₂) := by
    rw [← neg_inv_harmonicTailIndex hγ₁ hγ₂, ← zero_add (-1 / γ₁ + -1 / γ₂)]
    exact (isSlowlyVarying_const hc).isRegularlyVarying.mul (hrvX.mul hrvY)
  have heq : observedXSurvival μX μY ~[atTop]
      (fun x ↦ ((truncationProb μX μY)⁻¹ * (harmonicTailIndex γ₁ γ₂ / γ₁)) *
        (survivalFun (cdf μX) x * survivalFun (cdf μY) x)) := by
    refine isEquivalent_of_tendsto_one ?_
    have hdiv := (tendsto_observedXSurvival_div_mul hγ₁ hγ₂ hrvX hrvY).div_const
      ((truncationProb μX μY)⁻¹ * (harmonicTailIndex γ₁ γ₂ / γ₁))
    rw [div_self hc.ne'] at hdiv
    exact hdiv.congr fun x ↦ by
      dsimp only [Pi.div_apply]; rw [div_div, mul_comm _ (survivalFun _ x * _)]
  exact hprod.of_isEquivalent heq

/-- The observed $Y$-survival function $\overline{G}$ is regularly varying of index
$-1 / \gamma_2$. -/
theorem isRegularlyVarying_observedYSurvival {μX μY : Measure ℝ} {γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    IsRegularlyVarying (observedYSurvival μX μY) (-1 / γ₂) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hc : 0 < (truncationProb μX μY)⁻¹ := inv_pos.mpr hp
  have hprod : IsRegularlyVarying (fun y ↦ (truncationProb μX μY)⁻¹ * survivalFun (cdf μY) y)
      (-1 / γ₂) := by
    rw [← zero_add (-1 / γ₂)]
    exact (isSlowlyVarying_const hc).isRegularlyVarying.mul hrvY
  have heq : observedYSurvival μX μY ~[atTop]
      (fun y ↦ (truncationProb μX μY)⁻¹ * survivalFun (cdf μY) y) := by
    refine isEquivalent_of_tendsto_one ?_
    have hdiv :=
      (tendsto_observedYSurvival_div (μX := μX) hrvY).div_const (truncationProb μX μY)⁻¹
    rw [div_self hc.ne'] at hdiv
    exact hdiv.congr fun y ↦ by
      dsimp only [Pi.div_apply]; rw [div_div, mul_comm _ (survivalFun _ y)]
  exact hprod.of_isEquivalent heq

/-- Ratio limit $C(t) / \overline{G}(t) \to 1$ as $t \to \infty$ under regular variation of
$\overline{\mathbf{G}}$. -/
theorem tendsto_riskSetProb_div_observedYSurvival {μX μY : Measure ℝ} {γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    Tendsto (fun t : ℝ ↦
        riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) t / observedYSurvival μX μY t)
      atTop (𝓝 1) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hnum : Tendsto (fun t : ℝ ↦ (truncationProb μX μY)⁻¹ * cdf μX t)
      atTop (𝓝 (truncationProb μX μY)⁻¹) := by
    simpa only [mul_one] using (tendsto_cdf_atTop μX).const_mul (truncationProb μX μY)⁻¹
  have hdiv := hnum.div (tendsto_observedYSurvival_div (μX := μX) hrvY) (inv_pos.mpr hp).ne'
  rw [div_self (inv_pos.mpr hp).ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(tendsto_observedYSurvival_div (μX := μX) hrvY).eventually_ne
    (inv_pos.mpr hp).ne'] with t ht_ne
  have htSY := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY t
  have htG_ne : observedYSurvival μX μY t ≠ 0 := fun h0 ↦ ht_ne (by rw [h0, zero_div])
  dsimp only [Pi.div_apply]
  rw [riskSetProb_eq_mul_survivalFun hX0 hY0 t]
  field_simp [hp.ne', htSY.ne', htG_ne]

/-- The risk-set probability $C(t)$ is regularly varying of index $-1 / \gamma_2$. -/
theorem isRegularlyVarying_riskSetProb {μX μY : Measure ℝ} {γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    IsRegularlyVarying (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)) (-1 / γ₂) := by
  have hrvG := isRegularlyVarying_observedYSurvival (μX := μX) hrvY
  exact hrvG.of_isEquivalent (isEquivalent_of_tendsto_one
    (tendsto_riskSetProb_div_observedYSurvival hX0 hY0 hrvY))

private lemma observedXSurvival_pos_of_isRegularlyVarying {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) (x : ℝ) :
    0 < observedXSurvival μX μY x := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hint : IntegrableOn (survivalFun (cdf μY)) (Ioi x) μX :=
    Integrable.of_mem_Icc (0 : ℝ) 1 (measurable_survivalFun_cdf μY).aemeasurable
      (Eventually.of_forall fun z ↦
        ⟨(survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY z).le,
         by rw [survivalFun_apply]; linarith [cdf_nonneg μY z]⟩)
  have hpos_int : 0 < ∫ z in Ioi x, survivalFun (cdf μY) z ∂μX := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun z ↦
        (survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY z).le) hint).mpr ?_
    have hsupp : Function.support (survivalFun (cdf μY)) = univ :=
      Set.eq_univ_iff_forall.mpr fun z ↦
        (survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY z).ne'
    rw [hsupp, Measure.restrict_apply_univ]
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have hxSX := survivalFun_cdf_pos_of_isRegularlyVarying (μ := μX) ‹_› hrvX x
    rw [survivalFun_apply, ← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.real_def, h0,
      ENNReal.toReal_zero] at hxSX
    exact lt_irrefl 0 hxSX
  rw [observedXSurvival_apply]
  exact mul_pos (inv_pos.mpr hp) hpos_int

/-- The observed tail quantile $\mathbb{U}_F(t) \to \infty$ as $t \to \infty$. -/
theorem tendsto_tailQuantile_observedXLaw_atTop {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    Tendsto (tailQuantile (observedXLaw μX μY)) atTop atTop := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hlt : ∀ x : ℝ, cdf (observedXLaw μX μY) x < 1 := by
    intro x
    have hx := observedXSurvival_pos_of_isRegularlyVarying hrvX hrvY x
    rw [← survivalFun_observedXLaw_eq hp x, survivalFun_apply] at hx
    linarith
  have hq := EReal.tendsto_coe_nhds_top_iff.mp
    (Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one (observedXLaw μX μY) hlt)
  have harg : Tendsto (fun t : ℝ ↦ 1 - 1 / t) atTop (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact sub_lt_self 1 (one_div_pos.mpr ht)
  exact (hq.comp harg).congr fun t ↦ by dsimp only [Function.comp_apply]; rw [tailQuantile_apply]

/-- For $t > 1$, $\overline{F}(\mathbb{U}_F(t)) = 1 / t$ when $\mu_X$ and $\mu_Y$ are atomless. -/
theorem observedXSurvival_tailQuantile_observedXLaw {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hp : 0 < truncationProb μX μY) {t : ℝ} (ht : 1 < t) :
    observedXSurvival μX μY (tailQuantile (observedXLaw μX μY) t) = 1 / t := by
  have := isProbabilityMeasure_observedXLaw hp
  have := nullSingletonClass_observedXLaw (μX := μX) (μY := μY)
  have h0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht)).mpr ht)
  have h1 : 1 - 1 / t < 1 := sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans ht))
  rw [← survivalFun_observedXLaw_eq hp, survivalFun_apply, tailQuantile_apply,
    Measure.cdf_quantile_of_noAtoms (observedXLaw μX μY) h0 h1]
  ring

/-- The observed tail quantile $\mathbb{U}_F$ is regularly varying of index
$\gamma = \gamma_1 \gamma_2 / (\gamma_1 + \gamma_2)$. -/
theorem isRegularlyVarying_tailQuantile_observedXLaw {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    IsRegularlyVarying (tailQuantile (observedXLaw μX μY)) (harmonicTailIndex γ₁ γ₂) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hγ := harmonicTailIndex_pos hγ₁ hγ₂
  have hf_rv : IsRegularlyVarying (fun x ↦ (observedXSurvival μX μY x)⁻¹)
      (1 / harmonicTailIndex γ₁ γ₂) := by
    have hneg := (isRegularlyVarying_observedXSurvival hγ₁ hγ₂ hrvX hrvY).inv
    rwa [show -(-1 / harmonicTailIndex γ₁ γ₂) = 1 / harmonicTailIndex γ₁ γ₂ by ring] at hneg
  have hf_meas : Measurable (fun x ↦ (observedXSurvival μX μY x)⁻¹) := by
    have h_eq : observedXSurvival μX μY = fun x ↦ 1 - cdf (observedXLaw μX μY) x := by
      ext x; rw [← survivalFun_observedXLaw_eq hp x, survivalFun_apply]
    rw [h_eq]
    exact (measurable_const.sub (monotone_cdf _).measurable).inv
  have hinv : IsAsymptoticInverseAtTop (fun x ↦ (observedXSurvival μX μY x)⁻¹)
      (tailQuantile (observedXLaw μX μY)) := by
    refine ⟨tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY, isEquivalent_of_tendsto_one ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hgt0 : 0 < t := zero_lt_one.trans ht
    dsimp only [Pi.div_apply, id_eq]
    rw [observedXSurvival_tailQuantile_observedXLaw (μX := μX) (μY := μY) hp ht, one_div,
      inv_inv, div_self hgt0.ne']
  have hres := hf_rv.isRegularlyVarying_of_comp_isEquivalent_id hf_meas (one_div_pos.mpr hγ) hinv
  rwa [one_div_one_div] at hres

/-- For every $0 < \nu \le 1$, $t^{1/\nu} C(\mathbb{U}_F(t)) \to \infty$ as $t \to \infty$. -/
theorem tendsto_rpow_mul_riskSetProb_tailQuantile {μX μY : Measure ℝ} {γ₁ γ₂ ν : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) :
    Tendsto (fun t : ℝ ↦
        t ^ (1 / ν) *
          riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
            (tailQuantile (observedXLaw μX μY) t))
      atTop atTop := by
  let γ := harmonicTailIndex γ₁ γ₂
  have hγ : 0 < γ := harmonicTailIndex_pos hγ₁ hγ₂
  have hγ_lt : γ < γ₂ := by
    dsimp only [γ]; rw [harmonicTailIndex_apply, div_lt_iff₀ (add_pos hγ₁ hγ₂)]
    nlinarith
  have hratio_lt : γ / γ₂ < 1 / ν :=
    ((div_lt_one hγ₂).mpr hγ_lt).trans_le ((one_le_div hν₀).mpr hν₁)
  let δ : ℝ := min 1 ((1 / ν - γ / γ₂) / (2 * (γ + 1 / γ₂ + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (sub_pos.mpr hratio_lt) (by positivity))
  have hδ_mul : (1 / γ₂ + δ) * (γ + δ) < 1 / ν := by
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ * (γ + 1 / γ₂ + 1) ≤ (1 / ν - γ / γ₂) / 2 := by
      have hmin := min_le_right (1 : ℝ) ((1 / ν - γ / γ₂) / (2 * (γ + 1 / γ₂ + 1)))
      rw [le_div_iff₀ (by positivity)] at hmin
      linarith
    have hδsq : δ * δ ≤ δ := mul_le_of_le_one_right hδ.le hδ1
    have hexp : (1 / γ₂ + δ) * (γ + δ) = γ / γ₂ + δ * (γ + 1 / γ₂) + δ * δ := by ring
    linarith [sub_pos.mpr hratio_lt]
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  let UF := tailQuantile (observedXLaw μX μY)
  have hC_rv : IsRegularlyVarying C (-1 / γ₂) := isRegularlyVarying_riskSetProb hX0 hY0 hrvY
  have hU_rv : IsRegularlyVarying UF γ :=
    isRegularlyVarying_tailQuantile_observedXLaw hγ₁ hγ₂ hrvX hrvY
  have hC_meas : Measurable C := by
    have heq : C = fun z ↦ (truncationProb μX μY)⁻¹ * cdf μX z * survivalFun (cdf μY) z := by
      ext z; exact riskSetProb_eq_mul_survivalFun hX0 hY0 z
    rw [heq]
    exact (measurable_const.mul (monotone_cdf μX).measurable).mul (measurable_survivalFun_cdf μY)
  have hU_meas : Measurable UF := measurable_tailQuantile (observedXLaw μX μY)
  obtain ⟨A₁, hA₁, T₁, hT₁, hU_pos, hU_pot⟩ := hU_rv.hasPotterBound hU_meas δ hδ
  obtain ⟨A₂, hA₂, T₂, hT₂, hC_pos, hC_pot⟩ := hC_rv.hasPotterBound hC_meas δ hδ
  have hU_top := tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY
  let c₁ : ℝ := A₁ * UF T₁ * T₁ ^ (-(γ + δ))
  let c₂ : ℝ := (C T₂ / A₂) * T₂ ^ (1 / γ₂ + δ)
  let c₃ : ℝ := c₂ * c₁ ^ (-(1 / γ₂ + δ))
  have hc₁ : 0 < c₁ := mul_pos (mul_pos hA₁ (hU_pos T₁ le_rfl)) (Real.rpow_pos_of_pos hT₁ _)
  have hc₂ : 0 < c₂ := mul_pos (div_pos (hC_pos T₂ le_rfl) hA₂) (Real.rpow_pos_of_pos hT₂ _)
  have hc₃ : 0 < c₃ := mul_pos hc₂ (Real.rpow_pos_of_pos hc₁ _)
  let α : ℝ := 1 / ν - (1 / γ₂ + δ) * (γ + δ)
  have hα : 0 < α := sub_pos.mpr hδ_mul
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hα).const_mul_atTop hc₃)
  filter_upwards [eventually_ge_atTop (max T₁ 1), hU_top.eventually (eventually_ge_atTop T₂)]
    with t ht htU
  have ht₁ : T₁ ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := hT₁.trans_le ht₁
  have hUt_pos : 0 < UF t := hT₂.trans_le htU
  have hUp : UF t ≤ c₁ * t ^ (γ + δ) := by
    have hpot := hU_pot T₁ le_rfl t ht₁
    rw [max_rpow_eq_of_one_le ((one_le_div hT₁).mpr ht₁) hδ, mul_assoc,
      ← Real.rpow_add (div_pos ht_pos hT₁), Real.div_rpow ht_pos.le hT₁.le] at hpot
    have h1 := (div_le_iff₀ (hU_pos T₁ le_rfl)).mp hpot
    refine h1.trans_eq ?_
    dsimp only [c₁]
    rw [Real.rpow_neg hT₁.le, div_eq_mul_inv]
    ring
  have hCp : c₂ * (UF t) ^ (-(1 / γ₂ + δ)) ≤ C (UF t) := by
    have hpot := hC_pot (UF t) htU T₂ le_rfl
    have hratio_pos : 0 < T₂ / UF t := div_pos hT₂ hUt_pos
    rw [max_rpow_eq_of_le_one hratio_pos ((div_le_one hUt_pos).mpr htU) hδ, mul_assoc,
      ← Real.rpow_add hratio_pos, show -1 / γ₂ + -δ = -(1 / γ₂ + δ) by ring,
      Real.rpow_neg hratio_pos.le, ← Real.inv_rpow hratio_pos.le, inv_div,
      Real.div_rpow hUt_pos.le hT₂.le] at hpot
    have hCt : 0 < C (UF t) := hC_pos (UF t) htU
    have hT₂p : 0 < T₂ ^ (1 / γ₂ + δ) := Real.rpow_pos_of_pos hT₂ _
    have hUtp : 0 < (UF t) ^ (1 / γ₂ + δ) := Real.rpow_pos_of_pos hUt_pos _
    have hmul : C T₂ * T₂ ^ (1 / γ₂ + δ) ≤ C (UF t) * (A₂ * (UF t) ^ (1 / γ₂ + δ)) := by
      have h1 := (div_le_iff₀ hCt).mp hpot
      have h2 := mul_le_mul_of_nonneg_right h1 hT₂p.le
      calc C T₂ * T₂ ^ (1 / γ₂ + δ)
          ≤ (A₂ * ((UF t) ^ (1 / γ₂ + δ) / T₂ ^ (1 / γ₂ + δ)) * C (UF t)) *
              T₂ ^ (1 / γ₂ + δ) := h2
        _ = C (UF t) * (A₂ * (UF t) ^ (1 / γ₂ + δ)) := by field_simp [hT₂p.ne']
    dsimp only [c₂]
    rw [Real.rpow_neg hUt_pos.le]
    calc (C T₂ / A₂) * T₂ ^ (1 / γ₂ + δ) * ((UF t) ^ (1 / γ₂ + δ))⁻¹
        = (C T₂ * T₂ ^ (1 / γ₂ + δ)) / (A₂ * (UF t) ^ (1 / γ₂ + δ)) := by ring
      _ ≤ (C (UF t) * (A₂ * (UF t) ^ (1 / γ₂ + δ))) / (A₂ * (UF t) ^ (1 / γ₂ + δ)) :=
          div_le_div_of_nonneg_right hmul (mul_pos hA₂ hUtp).le
      _ = C (UF t) := mul_div_cancel_right₀ _ (mul_pos hA₂ hUtp).ne'
  have hpow_le : c₁ ^ (-(1 / γ₂ + δ)) * t ^ (-((1 / γ₂ + δ) * (γ + δ))) ≤
      (UF t) ^ (-(1 / γ₂ + δ)) := by
    have h1 : (c₁ * t ^ (γ + δ)) ^ (-(1 / γ₂ + δ)) ≤ (UF t) ^ (-(1 / γ₂ + δ)) :=
      Real.rpow_le_rpow_of_nonpos hUt_pos hUp (neg_nonpos.mpr (by positivity))
    refine le_trans (le_of_eq ?_) h1
    rw [Real.mul_rpow hc₁.le (Real.rpow_pos_of_pos ht_pos _).le, ← Real.rpow_mul ht_pos.le,
      mul_neg, mul_comm (γ + δ)]
  have hlow : c₃ * t ^ α ≤ t ^ (1 / ν) * C (UF t) := by
    calc c₃ * t ^ α
        = t ^ (1 / ν) * (c₂ * (c₁ ^ (-(1 / γ₂ + δ)) * t ^ (-((1 / γ₂ + δ) * (γ + δ))))) := by
          dsimp only [c₃, α]
          rw [show 1 / ν - (1 / γ₂ + δ) * (γ + δ) = 1 / ν + -((1 / γ₂ + δ) * (γ + δ)) by ring,
            Real.rpow_add ht_pos]
          ring
      _ ≤ t ^ (1 / ν) * (c₂ * (UF t) ^ (-(1 / γ₂ + δ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hc₂.le)
            (Real.rpow_pos_of_pos ht_pos _).le
      _ ≤ t ^ (1 / ν) * C (UF t) :=
          mul_le_mul_of_nonneg_left hCp (Real.rpow_pos_of_pos ht_pos _).le
  exact hlow

/-! ### 3. Appendix Lemma 0, Lemma 1, and Equation `(\ref{gamma})` -/

private lemma tendsto_neg_log_cdf_div_survivalFun {μ : Measure ℝ}
    (hsurv : ∀ x : ℝ, 0 < survivalFun (cdf μ) x) :
    Tendsto (fun z : ℝ ↦ -Real.log (cdf μ z) / survivalFun (cdf μ) z) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun u ↦ -Real.log (1 - u)
  have hd : HasDerivAt f 1 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - u)) (-((-1 : ℝ) / (1 - 0))) 0 :=
      (h1.log (by norm_num : (1 : ℝ) - 0 ≠ 0)).neg
    simpa only [f, neg_div, sub_zero, div_one, neg_neg] using h2
  have hslope : Tendsto (slope f 0) (𝓝[≠] 0) (𝓝 1) := hasDerivAt_iff_tendsto_slope.mp hd
  have hS0 : Tendsto (survivalFun (cdf μ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun z ↦ (hsurv z).ne'⟩
    rw [survivalFun_def]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop μ)
  refine (hslope.comp hS0).congr fun z ↦ ?_
  dsimp only [Function.comp_apply]
  rw [slope_def_field, sub_zero]
  dsimp only [f]
  rw [sub_zero, Real.log_one, neg_zero, sub_zero, survivalFun_apply, sub_sub_cancel]

private lemma min_rpow_nonneg {x : ℝ} (hx : 0 < x) (ε : ℝ) : 0 ≤ min (x ^ ε) (x ^ (-ε)) :=
  le_min (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)

private lemma min_rpow_le_one {x : ℝ} (hx : 0 < x) (ε : ℝ) : min (x ^ ε) (x ^ (-ε)) ≤ 1 := by
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  have hmul : (1 : ℝ) < x ^ ε * x ^ (-ε) := by
    simpa only [mul_one] using mul_lt_mul'' hlt.1 hlt.2 zero_le_one zero_le_one
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero] at hmul
  exact lt_irrefl 1 hmul

private lemma tendsto_sSup_Ici_zero {f : ℝ → ℝ → ℝ} {x₀ : ℝ}
    (hnonneg : ∀ t x, x₀ ≤ x → 0 ≤ f t x)
    (hunif : ∀ ε' > 0, ∀ᶠ t in atTop, ∀ x ≥ x₀, f t x ≤ ε') :
    (∀ᶠ t in atTop, BddAbove ((fun x ↦ f t x) '' Ici x₀)) ∧
      Tendsto (fun t : ℝ ↦ sSup ((fun x ↦ f t x) '' Ici x₀)) atTop (𝓝 0) := by
  have hbdd : ∀ᶠ t in atTop, BddAbove ((fun x ↦ f t x) '' Ici x₀) := by
    filter_upwards [hunif 1 zero_lt_one] with t ht
    refine ⟨1, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact ht x hx
  refine ⟨hbdd, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hunif (ε / 2) (half_pos hε)).and hbdd)
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_bd, ht_bdd⟩ := hT t ht
  have hne : ((fun x ↦ f t x) '' Ici x₀).Nonempty := ⟨f t x₀, x₀, mem_Ici.mpr le_rfl, rfl⟩
  have h0 : 0 ≤ sSup ((fun x ↦ f t x) '' Ici x₀) :=
    (hnonneg t x₀ le_rfl).trans (le_csSup ht_bdd ⟨x₀, mem_Ici.mpr le_rfl, rfl⟩)
  have hle : sSup ((fun x ↦ f t x) '' Ici x₀) ≤ ε / 2 :=
    csSup_le hne fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ ht_bd x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact hle.trans_lt (half_lt_self hε)

/-- Explicit constants in Appendix Lemma 0: under second-order regular variation
`(\ref{second-order})` and `(\ref{second-orderG})`, $\overline{\mathbf{F}}(x) \sim
a_1 x^{-1/\gamma_1}$, $\overline{\mathbf{G}}(x) \sim a_2 x^{-1/\gamma_2}$,
$\overline{F}(x) \sim p^{-1} a_1 a_2 (\gamma/\gamma_1) x^{-1/\gamma}$, and
$\overline{G}(x) \sim p^{-1} a_2 x^{-1/\gamma_2}$. -/
theorem lemma0_observedSurvival_asymptotic_explicit {μX μY : Measure ℝ}
    {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0)
    (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G) :
    ∃ a₁ > 0, ∃ a₂ > 0,
      Tendsto (fun x : ℝ ↦ survivalFun (cdf μX) x / x ^ (-1 / γ₁)) atTop (𝓝 a₁) ∧
      Tendsto (fun x : ℝ ↦ survivalFun (cdf μY) x / x ^ (-1 / γ₂)) atTop (𝓝 a₂) ∧
      Tendsto (fun x : ℝ ↦ observedXSurvival μX μY x / x ^ (-1 / harmonicTailIndex γ₁ γ₂))
        atTop (𝓝 ((truncationProb μX μY)⁻¹ * a₁ * a₂ * (harmonicTailIndex γ₁ γ₂ / γ₁))) ∧
      Tendsto (fun x : ℝ ↦ observedYSurvival μX μY x / x ^ (-1 / γ₂))
        atTop (𝓝 ((truncationProb μX μY)⁻¹ * a₂)) := by
  have hrvX := isRegularlyVarying_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  have hrvY := isRegularlyVarying_survivalFun_of_tailQuantile hγ₂ hτ₂ hAG_meas hG
  obtain ⟨a₁, ha₁, hlimX⟩ :=
    exists_tendsto_survivalFun_div_rpow_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  obtain ⟨a₂, ha₂, hlimY⟩ :=
    exists_tendsto_survivalFun_div_rpow_of_tailQuantile hγ₂ hτ₂ hAG_meas hG
  refine ⟨a₁, ha₁, a₂, ha₂, hlimX, hlimY, ?_, ?_⟩
  · have hmul := (tendsto_observedXSurvival_div_mul hγ₁ hγ₂ hrvX hrvY).mul (hlimX.mul hlimY)
    rw [show (truncationProb μX μY)⁻¹ * (harmonicTailIndex γ₁ γ₂ / γ₁) * (a₁ * a₂) =
        (truncationProb μX μY)⁻¹ * a₁ * a₂ * (harmonicTailIndex γ₁ γ₂ / γ₁) by ring] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hSX := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX x
    have hSY := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY x
    have hx1 : (0 : ℝ) < x ^ (-1 / γ₁) := Real.rpow_pos_of_pos hx _
    have hx2 : (0 : ℝ) < x ^ (-1 / γ₂) := Real.rpow_pos_of_pos hx _
    have hpow : x ^ (-1 / harmonicTailIndex γ₁ γ₂) = x ^ (-1 / γ₁) * x ^ (-1 / γ₂) := by
      rw [← Real.rpow_add hx, neg_inv_harmonicTailIndex hγ₁ hγ₂]
    rw [hpow]; field_simp [hSX.ne', hSY.ne', hx1.ne', hx2.ne']
  · refine ((tendsto_observedYSurvival_div (μX := μX) hrvY).mul hlimY).congr' ?_
    filter_upwards with x
    have hSY := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvY x
    field_simp [hSY.ne']

/-- Appendix Lemma 0: under second-order regular variation `(\ref{second-order})` and
`(\ref{second-orderG})`, there exist $d_1, d_2 > 0$ such that
$\overline{F}(x) \sim d_1 x^{-1/\gamma}$ and $\overline{G}(x) \sim d_2 x^{-1/\gamma_2}$ as
$x \to \infty$. -/
theorem lemma0_observedSurvival_asymptotic {μX μY : Measure ℝ}
    {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0)
    (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G) :
    ∃ d₁ > 0, ∃ d₂ > 0,
      Tendsto (fun x : ℝ ↦ observedXSurvival μX μY x / x ^ (-1 / harmonicTailIndex γ₁ γ₂))
        atTop (𝓝 d₁) ∧
      Tendsto (fun x : ℝ ↦ observedYSurvival μX μY x / x ^ (-1 / γ₂)) atTop (𝓝 d₂) := by
  have hrvY := isRegularlyVarying_survivalFun_of_tailQuantile hγ₂ hτ₂ hAG_meas hG
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hγ := harmonicTailIndex_pos hγ₁ hγ₂
  obtain ⟨a₁, ha₁, a₂, ha₂, _, _, hF_lim, hG_lim⟩ :=
    lemma0_observedSurvival_asymptotic_explicit hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas hAG_meas hF hG
  refine ⟨(truncationProb μX μY)⁻¹ * a₁ * a₂ * (harmonicTailIndex γ₁ γ₂ / γ₁),
    mul_pos (mul_pos (mul_pos (inv_pos.mpr hp) ha₁) ha₂) (div_pos hγ hγ₁),
    (truncationProb μX μY)⁻¹ * a₂, mul_pos (inv_pos.mpr hp) ha₂, hF_lim, hG_lim⟩

/-- Exact tail quantile power-law asymptotic: if $\overline{F}(x) / x^{-1/\gamma} \to d_1 > 0$,
then $\mathbb{U}_F(t) / t^\gamma \to d_1^\gamma$ as $t \to \infty$. -/
theorem tendsto_tailQuantile_observedXLaw_div_rpow {μX μY : Measure ℝ} {γ₁ γ₂ d₁ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) (hd₁ : 0 < d₁)
    (hlim : Tendsto (fun x : ℝ ↦ observedXSurvival μX μY x / x ^ (-1 / harmonicTailIndex γ₁ γ₂))
      atTop (𝓝 d₁)) :
    Tendsto (fun t : ℝ ↦ tailQuantile (observedXLaw μX μY) t / t ^ (harmonicTailIndex γ₁ γ₂))
      atTop (𝓝 (d₁ ^ (harmonicTailIndex γ₁ γ₂))) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hγ := harmonicTailIndex_pos hγ₁ hγ₂
  have hU_top := tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY
  have hpow : Tendsto (fun t : ℝ ↦
      (observedXSurvival μX μY (tailQuantile (observedXLaw μX μY) t) /
        (tailQuantile (observedXLaw μX μY) t) ^ (-1 / harmonicTailIndex γ₁ γ₂)) ^
          harmonicTailIndex γ₁ γ₂)
      atTop (𝓝 (d₁ ^ harmonicTailIndex γ₁ γ₂)) :=
    (hlim.comp hU_top).rpow_const (Or.inl hd₁.ne')
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hU_top.eventually_gt_atTop (0 : ℝ)] with t ht hUt
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [observedXSurvival_tailQuantile_observedXLaw (μX := μX) (μY := μY) hp ht,
    show (-1 : ℝ) / harmonicTailIndex γ₁ γ₂ = -(1 / harmonicTailIndex γ₁ γ₂) by ring,
    Real.rpow_neg hUt.le, div_inv_eq_mul, one_div_mul_eq_div,
    Real.div_rpow (Real.rpow_nonneg hUt.le _) ht0.le, ← Real.rpow_mul hUt.le,
    one_div_mul_cancel hγ.ne', Real.rpow_one]

/-- Appendix Lemma 1 `(i)`: $C(t) / \overline{G}(t) \to 1$ as $t \to \infty$ under
`(\ref{second-order})` and `(\ref{second-orderG})`. -/
theorem lemma1_i {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0)
    (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G) :
    Tendsto (fun t : ℝ ↦
        riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) t / observedYSurvival μX μY t)
      atTop (𝓝 1) := by
  obtain ⟨_, _, d₂, hd₂, hFlim, hGlim⟩ :=
    lemma0_observedSurvival_asymptotic hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas hAG_meas hF hG
  have hrvY := isRegularlyVarying_survivalFun_of_tailQuantile hγ₂ hτ₂ hAG_meas hG
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  have hexp : 1 / γ₂ - 1 / harmonicTailIndex γ₁ γ₂ = -(1 / γ₁) := by
    rw [harmonicTailIndex_apply]; field_simp [hγ₁.ne', hγ₂.ne', (add_pos hγ₁ hγ₂).ne']; ring
  have hpow0 : Tendsto (fun t : ℝ ↦ t ^ (1 / γ₂ - 1 / harmonicTailIndex γ₁ γ₂)) atTop (𝓝 0) := by
    rw [hexp]; exact tendsto_rpow_neg_atTop (one_div_pos.mpr hγ₁)
  have hratio0 : Tendsto (fun t : ℝ ↦ observedXSurvival μX μY t / observedYSurvival μX μY t)
      atTop (𝓝 0) := by
    have hmul := (hFlim.div hGlim hd₂.ne').mul hpow0
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hGlim.eventually_ne hd₂.ne'] with t ht htG_ne
    have hG_ne : observedYSurvival μX μY t ≠ 0 := fun h0 ↦ htG_ne (by rw [h0, zero_div])
    have htγ_pos : (0 : ℝ) < t ^ (1 / harmonicTailIndex γ₁ γ₂) := Real.rpow_pos_of_pos ht _
    have htγ₂_pos : (0 : ℝ) < t ^ (1 / γ₂) := Real.rpow_pos_of_pos ht _
    dsimp only [Pi.div_apply]
    rw [Real.rpow_sub ht, show (-1 : ℝ) / harmonicTailIndex γ₁ γ₂ =
        -(1 / harmonicTailIndex γ₁ γ₂) by ring,
      show (-1 : ℝ) / γ₂ = -(1 / γ₂) by ring, Real.rpow_neg ht.le, Real.rpow_neg ht.le]
    field_simp [hG_ne, htγ_pos.ne', htγ₂_pos.ne']
  have hsub1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hratio0
  rw [sub_zero] at hsub1
  refine hsub1.congr' ?_
  filter_upwards [hGlim.eventually_ne hd₂.ne'] with t htG_ne
  have hG_ne : observedYSurvival μX μY t ≠ 0 := fun h0 ↦ htG_ne (by rw [h0, zero_div])
  have hC : riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) t =
      observedYSurvival μX μY t - observedXSurvival μX μY t := by
    rw [riskSetProb_apply]
    linarith [observedXCdf_add_observedXSurvival hX0 hp t,
      observedYCdf_add_observedYSurvival hY0 hp t]
  rw [hC, sub_div, div_self hG_ne]

/-- Appendix Lemma 1 `(ii)`: for every $0 < \nu \le 1$, $t^{1/\nu} C(\mathbb{U}_F(t)) \to \infty$
as $t \to \infty$. -/
theorem lemma1_ii {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ τ₂ ν : ℝ} {A_F A_G : ℝ → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0)
    (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) :
    Tendsto (fun t : ℝ ↦
        t ^ (1 / ν) *
          riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
            (tailQuantile (observedXLaw μX μY) t))
      atTop atTop :=
  tendsto_rpow_mul_riskSetProb_tailQuantile hX0 hY0 hγ₁ hγ₂
    (isRegularlyVarying_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF)
    (isRegularlyVarying_survivalFun_of_tailQuantile hγ₂ hτ₂ hAG_meas hG) hν₀ hν₁

/-- Uniform convergence of the hazard-risk product $t \Lambda(x \mathbb{U}_F(t))
C(x \mathbb{U}_F(t))$ to $(\gamma_1 / \gamma) x^{-1/\gamma}$ on $[x_0, \infty)$ ($x_0 > 0$). -/
theorem tendsto_uniform_cumHazard_mul_riskSetProb {μX μY : Measure ℝ}
    {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ t in atTop, ∀ x ≥ x₀,
      x ^ (1 / harmonicTailIndex γ₁ γ₂) *
        |t * cumHazard (observedXLaw μX μY)
              (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
              (x * tailQuantile (observedXLaw μX μY) t) *
            riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
              (x * tailQuantile (observedXLaw μX μY) t) -
          (γ₁ / harmonicTailIndex γ₁ γ₂) * x ^ (-1 / harmonicTailIndex γ₁ γ₂)| ≤ ε' := by
  let γ := harmonicTailIndex γ₁ γ₂
  let p := truncationProb μX μY
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  let Λ := cumHazard (observedXLaw μX μY) C
  let UF := tailQuantile (observedXLaw μX μY)
  have hγ : 0 < γ := harmonicTailIndex_pos hγ₁ hγ₂
  have hrvX := isRegularlyVarying_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  have hrvY := isRegularlyVarying_survivalFun_of_tailQuantile hγ₂ hτ₂ hAG_meas hG
  have hp : 0 < p := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  obtain ⟨a₁, ha₁, a₂, ha₂, hSX_lim, hSY_lim, hF_lim, _⟩ :=
    lemma0_observedSurvival_asymptotic_explicit hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas hAG_meas hF hG
  let d₁ : ℝ := p⁻¹ * a₁ * a₂ * (γ / γ₁)
  have hd₁ : 0 < d₁ := mul_pos (mul_pos (mul_pos (inv_pos.mpr hp) ha₁) ha₂) (div_pos hγ hγ₁)
  let q₀ : ℝ := d₁⁻¹
  let r₀ : ℝ := p⁻¹ * a₁ * a₂
  have hq₀ : 0 < q₀ := inv_pos.mpr hd₁
  have hr₀ : 0 < r₀ := mul_pos (mul_pos (inv_pos.mpr hp) ha₁) ha₂
  have hqr : q₀ * r₀ = γ₁ / γ := by
    dsimp only [q₀, r₀, d₁]; field_simp [hp.ne', ha₁.ne', ha₂.ne', hγ.ne', hγ₁.ne']
  have hU_top := tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY
  let Q : ℝ → ℝ := fun t ↦ t * (UF t) ^ (-1 / γ)
  have hQ : Tendsto Q atTop (𝓝 q₀) := by
    refine ((hF_lim.comp hU_top).inv₀ hd₁.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hU_top.eventually_gt_atTop (0 : ℝ)] with t ht hUt
    dsimp only [Function.comp_apply, Q]
    rw [observedXSurvival_tailQuantile_observedXLaw (μX := μX) (μY := μY) hp ht, one_div, inv_div,
      div_inv_eq_mul]
    ring
  let R : ℝ → ℝ := fun z ↦ (-Real.log (cdf μX z) / survivalFun (cdf μX) z) *
    (survivalFun (cdf μX) z / z ^ (-1 / γ₁)) *
    (p⁻¹ * cdf μX z * (survivalFun (cdf μY) z / z ^ (-1 / γ₂)))
  have hR : Tendsto R atTop (𝓝 r₀) := by
    have hlog := tendsto_neg_log_cdf_div_survivalFun
      (survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX)
    have hlim := (hlog.mul hSX_lim).mul
      (((tendsto_const_nhds (x := p⁻¹)).mul (tendsto_cdf_atTop μX)).mul hSY_lim)
    rw [one_mul, mul_one, show a₁ * (p⁻¹ * a₂) = r₀ by dsimp only [r₀]; ring] at hlim
    exact hlim
  have hη₁ : 0 < min 1 (ε' / (2 * q₀)) := lt_min zero_lt_one (div_pos hε' (by positivity))
  have hη₂ : 0 < ε' / (2 * (r₀ + 1)) := div_pos hε' (by positivity)
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
    (((tendsto_cdf_atTop μX).eventually (lt_mem_nhds zero_lt_one)).and
      (eventually_atTop.mpr (Metric.tendsto_atTop.mp hR (min 1 (ε' / (2 * q₀))) hη₁))))
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (1 : ℝ)).and
    ((hU_top.eventually_gt_atTop (0 : ℝ)).and ((hU_top.eventually_ge_atTop (Z / x₀)).and
      (eventually_atTop.mpr (Metric.tendsto_atTop.mp hQ (ε' / (2 * (r₀ + 1))) hη₂)))))
  refine eventually_atTop.mpr ⟨T, fun t ht x hx ↦ ?_⟩
  obtain ⟨_, hUt_pos, hUt_ge, hQ_dist⟩ := hT t ht
  have hx_pos : 0 < x := hx₀.trans_le hx
  have hz_ge : Z ≤ x * UF t := (((div_le_iff₀ hx₀).mp hUt_ge).trans_eq (mul_comm _ _)).trans
    (mul_le_mul_of_nonneg_right hx hUt_pos.le)
  obtain ⟨hz_pos, hcz_pos, hR_dist⟩ := hZ (x * UF t) hz_ge
  rw [Real.dist_eq] at hQ_dist hR_dist
  have hSX_pos := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrvX (x * UF t)
  have hΛ : Λ (x * UF t) = -Real.log (cdf μX (x * UF t)) := cumHazard_eq_neg_log_cdf hX0 hY0 hp
    hcz_pos (fun w _ ↦ survivalFun_cdf_pos_of_isRegularlyVarying (μ := μY) ‹_› hrvY w)
  have hC : C (x * UF t) = p⁻¹ * cdf μX (x * UF t) * survivalFun (cdf μY) (x * UF t) :=
    riskSetProb_eq_mul_survivalFun hX0 hY0 (x * UF t)
  have hid : t * Λ (x * UF t) * C (x * UF t) = Q t * R (x * UF t) * x ^ (-1 / γ) := by
    rw [hΛ, hC]
    have h_den : (x * UF t) ^ (-1 / γ₁) * (x * UF t) ^ (-1 / γ₂) =
        x ^ (-1 / γ) * (UF t) ^ (-1 / γ) := by
      rw [← Real.rpow_add hz_pos, neg_inv_harmonicTailIndex hγ₁ hγ₂,
        ← Real.mul_rpow hx_pos.le hUt_pos.le]
    have h1_pos : (0 : ℝ) < x ^ (-1 / γ) * (UF t) ^ (-1 / γ) :=
      mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_pos_of_pos hUt_pos _)
    dsimp only [Q, R]
    calc t * (-Real.log (cdf μX (x * UF t))) *
          (p⁻¹ * cdf μX (x * UF t) * survivalFun (cdf μY) (x * UF t))
        = (t * (-Real.log (cdf μX (x * UF t))) *
            (p⁻¹ * cdf μX (x * UF t) * survivalFun (cdf μY) (x * UF t))) *
            (survivalFun (cdf μX) (x * UF t) / survivalFun (cdf μX) (x * UF t)) *
            ((x ^ (-1 / γ) * (UF t) ^ (-1 / γ)) /
              ((x * UF t) ^ (-1 / γ₁) * (x * UF t) ^ (-1 / γ₂))) := by
          rw [h_den, div_self hSX_pos.ne', div_self h1_pos.ne', mul_one, mul_one]
      _ = t * (UF t) ^ (-1 / γ) *
            ((-Real.log (cdf μX (x * UF t)) / survivalFun (cdf μX) (x * UF t)) *
              (survivalFun (cdf μX) (x * UF t) / (x * UF t) ^ (-1 / γ₁)) *
              (p⁻¹ * cdf μX (x * UF t) *
                (survivalFun (cdf μY) (x * UF t) / (x * UF t) ^ (-1 / γ₂)))) *
            x ^ (-1 / γ) := by ring
  have hx_mul : x ^ (1 / γ) * x ^ (-1 / γ) = 1 := by
    rw [← Real.rpow_add hx_pos, show 1 / γ + -1 / γ = 0 by ring, Real.rpow_zero]
  have hR_abs : |R (x * UF t)| ≤ r₀ + 1 := by
    have htri := abs_add_le (R (x * UF t) - r₀) r₀
    rw [sub_add_cancel, abs_of_pos hr₀] at htri
    linarith [hR_dist.le.trans (min_le_left (1 : ℝ) (ε' / (2 * q₀)))]
  have hprod_le : |Q t * R (x * UF t) - q₀ * r₀| ≤ ε' := by
    calc |Q t * R (x * UF t) - q₀ * r₀|
        = |(Q t - q₀) * R (x * UF t) + q₀ * (R (x * UF t) - r₀)| := by ring_nf
      _ ≤ |(Q t - q₀) * R (x * UF t)| + |q₀ * (R (x * UF t) - r₀)| := abs_add_le _ _
      _ = |Q t - q₀| * |R (x * UF t)| + q₀ * |R (x * UF t) - r₀| := by
          rw [abs_mul (Q t - q₀), abs_mul q₀, abs_of_pos hq₀]
      _ ≤ (ε' / (2 * (r₀ + 1))) * (r₀ + 1) + q₀ * (ε' / (2 * q₀)) := add_le_add
          (mul_le_mul hQ_dist.le hR_abs (abs_nonneg _) hη₂.le)
          (mul_le_mul_of_nonneg_left (hR_dist.le.trans (min_le_right _ _)) hq₀.le)
      _ = ε' := by
          have hr1 : r₀ + 1 ≠ 0 := by linarith
          field_simp [hr1, hq₀.ne']; ring
  change x ^ (1 / γ) * |t * Λ (x * UF t) * C (x * UF t) - (γ₁ / γ) * x ^ (-1 / γ)| ≤ ε'
  rw [hid, ← hqr, ← sub_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _), ← mul_assoc,
    mul_right_comm _ |Q t * R (x * UF t) - q₀ * r₀|, hx_mul, one_mul]
  exact hprod_le

private lemma equation_gamma_aux {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (ε : ℝ) :
    (∀ᶠ t in atTop, BddAbove ((fun x : ℝ ↦ x ^ (1 / harmonicTailIndex γ₁ γ₂) *
      min (x ^ ε) (x ^ (-ε)) * |t * cumHazard (observedXLaw μX μY)
        (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
        (x * tailQuantile (observedXLaw μX μY) t) * riskSetProb (observedXCdf μX μY)
        (observedYCdf μX μY) (x * tailQuantile (observedXLaw μX μY) t) -
        (γ₁ / harmonicTailIndex γ₁ γ₂) * x ^ (-1 / harmonicTailIndex γ₁ γ₂)|) '' Ici x₀)) ∧
      Tendsto (fun t : ℝ ↦ sSup ((fun x : ℝ ↦ x ^ (1 / harmonicTailIndex γ₁ γ₂) *
        min (x ^ ε) (x ^ (-ε)) * |t * cumHazard (observedXLaw μX μY)
          (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
          (x * tailQuantile (observedXLaw μX μY) t) * riskSetProb (observedXCdf μX μY)
          (observedYCdf μX μY) (x * tailQuantile (observedXLaw μX μY) t) -
          (γ₁ / harmonicTailIndex γ₁ γ₂) * x ^ (-1 / harmonicTailIndex γ₁ γ₂)|) '' Ici x₀))
        atTop (𝓝 0) := by
  refine tendsto_sSup_Ici_zero
    (fun _ x hx ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hx₀.trans_le hx).le _)
      (min_rpow_nonneg (hx₀.trans_le hx) ε)) (abs_nonneg _)) fun ε' hε' ↦ ?_
  filter_upwards [tendsto_uniform_cumHazard_mul_riskSetProb hX0 hY0 hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas
    hAG_meas hF hG hx₀ hε'] with t ht x hx
  have hx_pos := hx₀.trans_le hx
  calc x ^ (1 / harmonicTailIndex γ₁ γ₂) * min (x ^ ε) (x ^ (-ε)) * |_|
      = min (x ^ ε) (x ^ (-ε)) * (x ^ (1 / harmonicTailIndex γ₁ γ₂) * |_|) := by ring
    _ ≤ 1 * ε' := mul_le_mul (min_rpow_le_one hx_pos ε) (ht x hx)
        (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (abs_nonneg _)) zero_le_one
    _ = ε' := one_mul _

/-- Boundedness-above witness for the supremum in equation `(\ref{gamma})`. -/
theorem bddAbove_equation_gamma {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (ε : ℝ) :
    ∀ᶠ t in atTop, BddAbove ((fun x : ℝ ↦ x ^ (1 / harmonicTailIndex γ₁ γ₂) *
      min (x ^ ε) (x ^ (-ε)) * |t * cumHazard (observedXLaw μX μY)
        (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
        (x * tailQuantile (observedXLaw μX μY) t) * riskSetProb (observedXCdf μX μY)
        (observedYCdf μX μY) (x * tailQuantile (observedXLaw μX μY) t) -
        (γ₁ / harmonicTailIndex γ₁ γ₂) * x ^ (-1 / harmonicTailIndex γ₁ γ₂)|) '' Ici x₀) :=
  (equation_gamma_aux hX0 hY0 hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas hAG_meas hF hG hx₀ ε).1

/-- Equation `(\ref{gamma})` in Appendix Lemma 1: uniform convergence of
$x^{1/\gamma \mp \epsilon} |t \Lambda(x \mathbb{U}_F(t)) C(x \mathbb{U}_F(t)) -
(\gamma_1 / \gamma) x^{-1/\gamma}|$ over $x \ge x_0$ to $0$. -/
theorem equation_gamma {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (ε : ℝ) :
    Tendsto (fun t : ℝ ↦ sSup ((fun x : ℝ ↦ x ^ (1 / harmonicTailIndex γ₁ γ₂) *
      min (x ^ ε) (x ^ (-ε)) * |t * cumHazard (observedXLaw μX μY)
        (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
        (x * tailQuantile (observedXLaw μX μY) t) * riskSetProb (observedXCdf μX μY)
        (observedYCdf μX μY) (x * tailQuantile (observedXLaw μX μY) t) -
        (γ₁ / harmonicTailIndex γ₁ γ₂) * x ^ (-1 / harmonicTailIndex γ₁ γ₂)|) '' Ici x₀))
      atTop (𝓝 0) :=
  (equation_gamma_aux hX0 hY0 hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas hAG_meas hF hG hx₀ ε).2

private lemma lemma1_iii_unweighted_aux {μX μY : Measure ℝ}
    {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∀ ε' > 0, ∀ᶠ t in atTop, ∀ x ≥ x₀,
      x ^ (-1 / harmonicTailIndex γ₁ γ₂) *
        |(t * cumHazard (observedXLaw μX μY)
              (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
              (x * tailQuantile (observedXLaw μX μY) t) *
            riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
              (x * tailQuantile (observedXLaw μX μY) t))⁻¹ -
          (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (1 / harmonicTailIndex γ₁ γ₂)| ≤ ε' := by
  intro ε' hε'
  let γ := harmonicTailIndex γ₁ γ₂
  let y₀ : ℝ := γ₁ / γ
  have hγ : 0 < γ := harmonicTailIndex_pos hγ₁ hγ₂
  have hy₀ : 0 < y₀ := div_pos hγ₁ hγ
  let ε₁ : ℝ := min (y₀ / 2) (ε' * y₀ ^ 2 / 2)
  have hε₁ : 0 < ε₁ := lt_min (half_pos hy₀) (by positivity)
  filter_upwards [tendsto_uniform_cumHazard_mul_riskSetProb hX0 hY0 hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas
    hAG_meas hF hG hx₀ hε₁] with t ht x hx
  have hx_pos := hx₀.trans_le hx
  set A : ℝ := t * cumHazard (observedXLaw μX μY)
      (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
      (x * tailQuantile (observedXLaw μX μY) t) *
    riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
      (x * tailQuantile (observedXLaw μX μY) t)
  let y₁ : ℝ := x ^ (1 / γ) * A
  have hx_mul : x ^ (1 / γ) * x ^ (-1 / γ) = 1 := by
    rw [← Real.rpow_add hx_pos, show 1 / γ + -1 / γ = 0 by ring, Real.rpow_zero]
  have hdist_y : |y₁ - y₀| ≤ ε₁ := by
    have h1 := ht x hx
    change x ^ (1 / γ) * |A - y₀ * x ^ (-1 / γ)| ≤ ε₁ at h1
    rw [← abs_of_pos (Real.rpow_pos_of_pos hx_pos (1 / γ)), ← abs_mul, mul_sub,
      mul_left_comm (x ^ (1 / γ)) y₀, hx_mul, mul_one] at h1
    exact h1
  have hy₁_low : y₀ / 2 ≤ y₁ := by
    linarith [le_abs_self (y₀ - y₁), abs_sub_comm y₀ y₁, hdist_y.trans (min_le_left _ _)]
  have hy₁_pos : 0 < y₁ := (half_pos hy₀).trans_le hy₁_low
  have hrew : x ^ (-1 / γ) * |A⁻¹ - (γ / γ₁) * x ^ (1 / γ)| = |y₁⁻¹ - y₀⁻¹| := by
    have hxp : x ^ (-1 / γ) = (x ^ (1 / γ))⁻¹ := by
      rw [show (-1 : ℝ) / γ = -(1 / γ) by ring, Real.rpow_neg hx_pos.le]
    rw [← abs_of_pos (Real.rpow_pos_of_pos hx_pos (-1 / γ)), ← abs_mul, mul_sub]
    congr 1
    dsimp only [y₁, y₀]
    rw [inv_div, mul_inv_rev (x ^ (1 / γ)) A, ← hxp]
    calc x ^ (-1 / γ) * A⁻¹ - x ^ (-1 / γ) * (γ / γ₁ * x ^ (1 / γ))
        = A⁻¹ * x ^ (-1 / γ) - (γ / γ₁) * (x ^ (1 / γ) * x ^ (-1 / γ)) := by ring
      _ = A⁻¹ * x ^ (-1 / γ) - γ / γ₁ := by rw [hx_mul, mul_one]
  rw [hrew]
  have hdiff_inv : y₁⁻¹ - y₀⁻¹ = (y₀ - y₁) / (y₁ * y₀) := by field_simp [hy₁_pos.ne', hy₀.ne']
  rw [hdiff_inv, abs_div, abs_sub_comm y₀ y₁, abs_of_pos (mul_pos hy₁_pos hy₀)]
  calc |y₁ - y₀| / (y₁ * y₀)
      ≤ ε₁ / (y₁ * y₀) := div_le_div_of_nonneg_right hdist_y (mul_pos hy₁_pos hy₀).le
    _ ≤ ε₁ / ((y₀ / 2) * y₀) := div_le_div_of_nonneg_left hε₁.le (mul_pos (half_pos hy₀) hy₀)
        (mul_le_mul_of_nonneg_right hy₁_low hy₀.le)
    _ ≤ (ε' * y₀ ^ 2 / 2) / (y₀ ^ 2 / 2) := by
        rw [show (y₀ / 2) * y₀ = y₀ ^ 2 / 2 by ring]
        exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = ε' := by
        have hy2 : y₀ ^ 2 / 2 ≠ 0 := by positivity
        field_simp [hy2]

/-- Boundedness-above witness for the unweighted uniform inverse hazard-risk supremum. -/
theorem bddAbove_lemma1_iii_unweighted {μX μY : Measure ℝ}
    {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∀ᶠ t in atTop, BddAbove ((fun x : ℝ ↦ x ^ (-1 / harmonicTailIndex γ₁ γ₂) *
      |(t * cumHazard (observedXLaw μX μY)
          (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
          (x * tailQuantile (observedXLaw μX μY) t) * riskSetProb (observedXCdf μX μY)
          (observedYCdf μX μY) (x * tailQuantile (observedXLaw μX μY) t))⁻¹ -
        (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (1 / harmonicTailIndex γ₁ γ₂)|) '' Ici x₀) :=
  (tendsto_sSup_Ici_zero
    (fun _ _ hx ↦ mul_nonneg (Real.rpow_nonneg (hx₀.trans_le hx).le _) (abs_nonneg _))
    (lemma1_iii_unweighted_aux hX0 hY0 hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas hAG_meas hF hG hx₀)).1

/-- Sharp unweighted form of Appendix Lemma 1 `(iii)`: uniform convergence of
$x^{-1/\gamma} |(t \Lambda(x \mathbb{U}_F(t)) C(x \mathbb{U}_F(t)))^{-1} -
(\gamma / \gamma_1) x^{1/\gamma}|$ over $x \ge x_0$ to $0$. -/
theorem lemma1_iii_unweighted {μX μY : Measure ℝ}
    {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun t : ℝ ↦ sSup ((fun x : ℝ ↦ x ^ (-1 / harmonicTailIndex γ₁ γ₂) *
      |(t * cumHazard (observedXLaw μX μY)
          (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
          (x * tailQuantile (observedXLaw μX μY) t) * riskSetProb (observedXCdf μX μY)
          (observedYCdf μX μY) (x * tailQuantile (observedXLaw μX μY) t))⁻¹ -
        (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (1 / harmonicTailIndex γ₁ γ₂)|) '' Ici x₀))
      atTop (𝓝 0) :=
  (tendsto_sSup_Ici_zero
    (fun _ _ hx ↦ mul_nonneg (Real.rpow_nonneg (hx₀.trans_le hx).le _) (abs_nonneg _))
    (lemma1_iii_unweighted_aux hX0 hY0 hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas hAG_meas hF hG hx₀)).2

private lemma lemma1_iii_aux {μX μY : Measure ℝ}
    {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (ε : ℝ) :
    (∀ᶠ t in atTop, BddAbove ((fun x : ℝ ↦ x ^ (-1 / harmonicTailIndex γ₁ γ₂) *
      min (x ^ ε) (x ^ (-ε)) * |(t * cumHazard (observedXLaw μX μY)
        (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
        (x * tailQuantile (observedXLaw μX μY) t) * riskSetProb (observedXCdf μX μY)
        (observedYCdf μX μY) (x * tailQuantile (observedXLaw μX μY) t))⁻¹ -
        (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (1 / harmonicTailIndex γ₁ γ₂)|) '' Ici x₀)) ∧
      Tendsto (fun t : ℝ ↦ sSup ((fun x : ℝ ↦ x ^ (-1 / harmonicTailIndex γ₁ γ₂) *
        min (x ^ ε) (x ^ (-ε)) * |(t * cumHazard (observedXLaw μX μY)
          (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
          (x * tailQuantile (observedXLaw μX μY) t) * riskSetProb (observedXCdf μX μY)
          (observedYCdf μX μY) (x * tailQuantile (observedXLaw μX μY) t))⁻¹ -
          (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (1 / harmonicTailIndex γ₁ γ₂)|) '' Ici x₀))
        atTop (𝓝 0) := by
  refine tendsto_sSup_Ici_zero
    (fun _ x hx ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hx₀.trans_le hx).le _)
      (min_rpow_nonneg (hx₀.trans_le hx) ε)) (abs_nonneg _)) fun ε' hε' ↦ ?_
  filter_upwards [lemma1_iii_unweighted_aux hX0 hY0 hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas hAG_meas hF hG hx₀
    ε' hε'] with t ht x hx
  have hx_pos := hx₀.trans_le hx
  calc x ^ (-1 / harmonicTailIndex γ₁ γ₂) * min (x ^ ε) (x ^ (-ε)) * |_|
      = min (x ^ ε) (x ^ (-ε)) * (x ^ (-1 / harmonicTailIndex γ₁ γ₂) * |_|) := by ring
    _ ≤ 1 * ε' := mul_le_mul (min_rpow_le_one hx_pos ε) (ht x hx)
        (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (abs_nonneg _)) zero_le_one
    _ = ε' := one_mul _

/-- Boundedness-above witness for the supremum in Appendix Lemma 1 `(iii)`. -/
theorem bddAbove_lemma1_iii {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (ε : ℝ) :
    ∀ᶠ t in atTop, BddAbove ((fun x : ℝ ↦ x ^ (-1 / harmonicTailIndex γ₁ γ₂) *
      min (x ^ ε) (x ^ (-ε)) * |(t * cumHazard (observedXLaw μX μY)
        (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
        (x * tailQuantile (observedXLaw μX μY) t) * riskSetProb (observedXCdf μX μY)
        (observedYCdf μX μY) (x * tailQuantile (observedXLaw μX μY) t))⁻¹ -
        (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (1 / harmonicTailIndex γ₁ γ₂)|) '' Ici x₀) :=
  (lemma1_iii_aux hX0 hY0 hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas hAG_meas hF hG hx₀ ε).1

/-- Appendix Lemma 1 `(iii)`: uniform convergence of
$x^{-1/\gamma \pm \epsilon} |(t \Lambda(x \mathbb{U}_F(t)) C(x \mathbb{U}_F(t)))^{-1} -
(\gamma / \gamma_1) x^{1/\gamma}|$ over $x \ge x_0$ to $0$. -/
theorem lemma1_iii {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ τ₂ : ℝ} {A_F A_G : ℝ → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μX] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hτ₁ : τ₁ < 0) (hτ₂ : τ₂ < 0) (hAF_meas : Measurable A_F) (hAG_meas : Measurable A_G)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hG : HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (ε : ℝ) :
    Tendsto (fun t : ℝ ↦ sSup ((fun x : ℝ ↦ x ^ (-1 / harmonicTailIndex γ₁ γ₂) *
      min (x ^ ε) (x ^ (-ε)) * |(t * cumHazard (observedXLaw μX μY)
        (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY))
        (x * tailQuantile (observedXLaw μX μY) t) * riskSetProb (observedXCdf μX μY)
        (observedYCdf μX μY) (x * tailQuantile (observedXLaw μX μY) t))⁻¹ -
        (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (1 / harmonicTailIndex γ₁ γ₂)|) '' Ici x₀))
      atTop (𝓝 0) :=
  (lemma1_iii_aux hX0 hY0 hγ₁ hγ₂ hτ₁ hτ₂ hAF_meas hAG_meas hF hG hx₀ ε).2

end Papers.arxiv_1507_01548
