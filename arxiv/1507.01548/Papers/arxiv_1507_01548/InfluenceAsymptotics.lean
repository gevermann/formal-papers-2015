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
public import Papers.arxiv_1507_01548.LimitingGaussian

import PaperLib.Analysis.Asymptotics.DeHaan
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Influence-Function Moments, Bias, Limiting Variance, and Lyapunov Bound

Deterministic influence-function asymptotics for the truncated Hill estimator
$\widehat{\gamma}_1$ in Corollary 1 of Benchaira, Meraghni, and Necir (`arXiv:1507.01548`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- integrability, tail identity, and bias limits $1 / (1 - \tau_1)$ and $\lambda / (1 - \tau_1)$;
- square-integrability and convergence of the scaled second moment to `asymptoticVariance`;
- the $(2 + \delta)$-order Lyapunov bound for $\delta = \min(1, (\gamma_2 / \gamma_1 - 1) / 2)$.

## Main declarations

- `Papers.arxiv_1507_01548.cor1Influence`, `Papers.arxiv_1507_01548.cor1Influence_apply`,
  `Papers.arxiv_1507_01548.cor1Influence_def`,
  `Papers.arxiv_1507_01548.measurable_cor1Influence`,
  `Papers.arxiv_1507_01548.integrable_cor1Influence`,
  `Papers.arxiv_1507_01548.integral_cor1Influence_eq`,
  `Papers.arxiv_1507_01548.tendsto_bias_cor1Influence_div_AF`,
  `Papers.arxiv_1507_01548.tendsto_bias_cor1Influence`,
  `Papers.arxiv_1507_01548.integrable_sq_cor1Influence`,
  `Papers.arxiv_1507_01548.tendsto_var_cor1Influence`,
  `Papers.arxiv_1507_01548.lyapunov_moment_bound_cor1Influence`.

## Source correspondence

`main.tex` (`arXiv:1507.01548`), Section 3 (Corollary 3.1).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_1507_01548

/-! ### 1. Influence Function and Measurability -/

/-- Influence function
$\psi_a(z) := \mathbf{1}_{\{z > a\}} (\mathbf{F}(z) / C(z)) (\log(z / a) - \gamma_1)$
governing the linear expansion of $\sqrt{k}(\widehat{\gamma}_1 - \gamma_1)$. -/
noncomputable def cor1Influence (μX μY : Measure ℝ) (γ₁ a z : ℝ) : ℝ :=
  if a < z then (cdf μX z / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z) *
    (Real.log (z / a) - γ₁) else 0

/-- Pointwise evaluation of `cor1Influence`. -/
@[simp] lemma cor1Influence_apply (μX μY : Measure ℝ) (γ₁ a z : ℝ) :
    cor1Influence μX μY γ₁ a z = if a < z then
      (cdf μX z / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z) *
        (Real.log (z / a) - γ₁) else 0 := by rfl

/-- Function-level unfolding of `cor1Influence`. -/
lemma cor1Influence_def (μX μY : Measure ℝ) (γ₁ a : ℝ) :
    cor1Influence μX μY γ₁ a = fun z ↦ if a < z then
      (cdf μX z / riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z) *
        (Real.log (z / a) - γ₁) else 0 := by rfl

private lemma meas_surv (μ : Measure ℝ) : Measurable (survivalFun (cdf μ)) := by
  rw [survivalFun_def]; exact measurable_const.sub (monotone_cdf μ).measurable

private lemma meas_log_sub (a γ₁ : ℝ) : Measurable (fun z : ℝ ↦ Real.log (z / a) - γ₁) :=
  (Real.measurable_log.comp (measurable_id.div_const a)).sub_const γ₁

private lemma surv_nn {μ : Measure ℝ} (x : ℝ) :
    0 ≤ survivalFun (cdf μ) x := by rw [survivalFun_apply]; exact sub_nonneg.mpr (cdf_le_one μ x)

private lemma surv_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {ρ : ℝ}
    (hrv : IsRegularlyVarying (survivalFun (cdf μ)) ρ) (x : ℝ) :
    0 < survivalFun (cdf μ) x := survivalFun_cdf_pos_of_isRegularlyVarying ‹_› hrv x

private lemma surv_inv_rv {μ : Measure ℝ} {γ : ℝ}
    (hrv : IsRegularlyVarying (survivalFun (cdf μ)) (-1 / γ)) :
    IsRegularlyVarying (fun z ↦ (survivalFun (cdf μ) z)⁻¹) (1 / γ) := by
  simpa only [neg_div, neg_neg] using hrv.inv

private lemma setIntegral_Ioi_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℝ) :
    ∫ _ in Ioi t, (1 : ℝ) ∂μ = survivalFun (cdf μ) t := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf,
    ← survivalFun_apply]

private lemma meas_risk (μX μY : Measure ℝ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) :
    Measurable (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)) := by
  rw [show riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) =
      fun z ↦ (truncationProb μX μY)⁻¹ * cdf μX z * survivalFun (cdf μY) z from
    funext (riskSetProb_eq_mul_survivalFun hX0 hY0)]
  exact (measurable_const.mul (monotone_cdf μX).measurable).mul (meas_surv μY)

/-- Measurability of the influence function `cor1Influence μX μY γ₁ a`. -/
theorem measurable_cor1Influence {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (γ₁ a : ℝ) :
    Measurable (cor1Influence μX μY γ₁ a) := by
  rw [cor1Influence_def]
  exact Measurable.ite measurableSet_Ioi
    (((monotone_cdf μX).measurable.div (meas_risk μX μY hX0 hY0)).mul (meas_log_sub a γ₁))
    measurable_const

private lemma risk_pos {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) {z : ℝ} (hcz : 0 < cdf μX z)
    (hSz : 0 < survivalFun (cdf μY) z) :
    0 < riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z := by
  rw [riskSetProb_eq_mul_survivalFun hX0 hY0 z]; exact mul_pos (mul_pos (inv_pos.mpr hp) hcz) hSz

private lemma cdf_div_risk {μX μY : Measure ℝ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) {z : ℝ} (hcz : 0 < cdf μX z)
    (hSz : 0 < survivalFun (cdf μY) z) : cdf μX z / riskSetProb (observedXCdf μX μY)
      (observedYCdf μX μY) z = truncationProb μX μY * (survivalFun (cdf μY) z)⁻¹ := by
  rw [riskSetProb_eq_mul_survivalFun hX0 hY0 z]; field_simp [hp.ne', hcz.ne', hSz.ne']

/-! ### 2. Unified Tonelli, Potter, and Improper-Integral Tail Helpers -/

private lemma log_le_inv_mul_rpow {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    Real.log x ≤ δ⁻¹ * x ^ δ := by
  simpa only [div_eq_mul_inv, mul_comm _ δ⁻¹] using Real.log_le_rpow_div hx hδ

private lemma setLIntegral_enorm_eq_ofReal {μ : Measure ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∫⁻ x in s, ‖f x‖ₑ ∂μ = ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ := setLIntegral_congr_fun hs
  fun x hx ↦ by rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hf x hx)]

private lemma exists_rv_le_rpow {g : ℝ → ℝ} {ρ δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hg_m : Measurable g) (hg_p : ∀ x, 0 < g x) (hrv : IsRegularlyVarying g ρ)
    (hbd : ∀ M ≥ t, ∃ B > 0, ∀ z ∈ Ioc t M, g z ≤ B) :
    ∃ C > 0, ∀ z > t, g z ≤ C * (z / t) ^ (ρ + δ) := by
  obtain ⟨A, hA, T, _, _, hpot⟩ := hrv.hasPotterBound hg_m δ hδ
  let M := max t T; have hM0 : 0 < M := lt_of_lt_of_le ht (le_max_left t T)
  obtain ⟨B, hB, hgB⟩ := hbd M (le_max_left t T)
  let c₁ := g M * A * (t / M) ^ (ρ + δ); let c₂ := B * max 1 ((M / t) ^ (-(ρ + δ)))
  refine ⟨max c₁ c₂, lt_max_of_lt_left (mul_pos (mul_pos (hg_p M) hA)
    (Real.rpow_pos_of_pos (div_pos ht hM0) _)), fun z hz ↦ ?_⟩
  have hzt := div_pos (ht.trans hz) ht; have hupow := Real.rpow_nonneg hzt.le (ρ + δ)
  by_cases hzM : M ≤ z
  · have hp := hpot M (le_max_right t T) z ((le_max_right t T).trans hzM)
    rw [max_rpow_eq_of_one_le ((one_le_div hM0).mpr hzM) hδ, mul_assoc, ← Real.rpow_add
      (div_pos (hM0.trans_le hzM) hM0), show z / M = (t / M) * (z / t) by
        field_simp [ht.ne', hM0.ne'], Real.mul_rpow (div_pos ht hM0).le hzt.le] at hp
    exact ((div_le_iff₀ (hg_p M)).mp hp).trans ((le_of_eq (by dsimp only [c₁]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hupow))
  · have h1 : 1 ≤ max 1 ((M / t) ^ (-(ρ + δ))) * (z / t) ^ (ρ + δ) := by
      rcases le_total 0 (ρ + δ) with hex | hex
      · exact (Real.one_le_rpow ((one_le_div ht).mpr hz.le) hex).trans
          ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left 1 _) hupow))
      · have hMt0 := div_pos hM0 ht
        exact (by rw [← Real.rpow_add hMt0, neg_add_cancel, Real.rpow_zero] :
          (1 : ℝ) = (M / t) ^ (-(ρ + δ)) * (M / t) ^ (ρ + δ)).trans_le ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hzt (div_le_div_of_nonneg_right (not_le.mp hzM).le ht.le)
          hex) (Real.rpow_nonneg hMt0.le _)).trans (mul_le_mul_of_nonneg_right
          (le_max_right 1 _) hupow))
    exact (hgB z ⟨hz, (not_le.mp hzM).le⟩).trans (((mul_one B).symm.trans_le
      (mul_le_mul_of_nonneg_left h1 hB.le)).trans_eq (by dsimp only [c₂]; ring) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hupow))

private lemma exists_surv_mul_le_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ] {ρ δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hrv : IsRegularlyVarying (survivalFun (cdf μ)) ρ) :
    ∃ C > 0, ∀ u > 1, survivalFun (cdf μ) (t * u) ≤ C * u ^ (ρ + δ) := by
  obtain ⟨C, hC, hbd⟩ := exists_rv_le_rpow hδ ht (meas_surv μ) (surv_pos hrv) hrv
    fun M _ ↦ ⟨1, zero_lt_one, fun z _ ↦ by rw [survivalFun_apply]; linarith [cdf_nonneg μ z]⟩
  exact ⟨C, hC, fun u hu ↦ by
    simpa only [mul_div_cancel_left₀ _ ht.ne'] using hbd (t * u) (lt_mul_of_one_lt_right ht hu)⟩

private lemma exists_inv_surv_le_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ] {γ₂ δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hrv : IsRegularlyVarying (survivalFun (cdf μ)) (-1 / γ₂)) :
    ∃ C > 0, ∀ z > t, (survivalFun (cdf μ) z)⁻¹ ≤ C * (z / t) ^ (1 / γ₂ + δ) :=
  exists_rv_le_rpow hδ ht (meas_surv μ).inv (fun x ↦ inv_pos.mpr (surv_pos hrv x))
    (surv_inv_rv hrv) fun M _ ↦ ⟨(survivalFun (cdf μ) M)⁻¹, inv_pos.mpr (surv_pos hrv M),
      fun z hz ↦ (inv_le_inv₀ (surv_pos hrv z) (surv_pos hrv M)).mpr
        (by rw [survivalFun_apply, survivalFun_apply]; linarith [monotone_cdf μ hz.2])⟩

private lemma tonelli_tendsto_inv_surv_mul_setIntegral {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {ρ δ : ℝ} (hδ : 0 < δ) (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) ρ) {h d : ℝ → ℝ}
    (hh1 : h 1 = 0) (hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt h (d u) u) (hh_m : Measurable h)
    (hd_m : Measurable d) (hd_c : ContinuousOn d (Ici 1)) (hd_nn : ∀ u ∈ Ioi (1 : ℝ), 0 ≤ d u)
    (hd_dom : IntegrableOn (fun u : ℝ ↦ d u * u ^ (ρ + δ)) (Ioi 1) volume) :
    (∀ t > 0, IntegrableOn (fun z : ℝ ↦ h (z / t)) (Ioi t) μX ∧
      ∫ z in Ioi t, h (z / t) ∂μX = ∫ u in Ioi (1 : ℝ), d u * survivalFun (cdf μX) (t * u)) ∧
      Tendsto (fun t : ℝ ↦ (survivalFun (cdf μX) t)⁻¹ * ∫ z in Ioi t, h (z / t) ∂μX)
        atTop (𝓝 (∫ u in Ioi (1 : ℝ), d u * u ^ ρ)) := by
  let S := survivalFun (cdf μX)
  have hpart1 : ∀ t > 0, IntegrableOn (fun z : ℝ ↦ h (z / t)) (Ioi t) μX ∧
      ∫ z in Ioi t, h (z / t) ∂μX = ∫ u in Ioi (1 : ℝ), d u * S (t * u) := fun t ht ↦ by
    obtain ⟨C, _, hbd⟩ := exists_surv_mul_le_rpow hδ ht hrvX
    have hint_u : IntegrableOn (fun u : ℝ ↦ d u * S (t * u)) (Ioi 1) volume :=
      (hd_dom.const_mul C).mono' ((hd_m.mul ((meas_surv μX).comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd_nn u hu) (surv_nn _))]
          exact (mul_le_mul_of_nonneg_left (hbd u hu) (hd_nn u hu)).trans_eq (by ring))
    let F : ℝ × ℝ → ℝ≥0∞ :=
      {q : ℝ × ℝ | 1 < q.2 ∧ t * q.2 < q.1}.indicator fun q ↦ ENNReal.ofReal (d q.2)
    have hF_m : Measurable F := (ENNReal.measurable_ofReal.comp (hd_m.comp
      measurable_snd)).indicator ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isOpen_lt (continuous_const.mul continuous_snd) continuous_fst).measurableSet)
    have hton := (lintegral_prod (μ := μX) (ν := volume) F hF_m.aemeasurable).symm.trans
      (lintegral_prod_symm (μ := μX) (ν := volume) F hF_m.aemeasurable)
    have hh_eq : ∀ z > t, 0 ≤ h (z / t) ∧
        ENNReal.ofReal (h (z / t)) = ∫⁻ u in Ioo 1 (z / t), ENNReal.ofReal (d u) := fun z hz ↦ by
      have hz1 := (one_lt_div ht).mpr hz
      have hd_int : IntegrableOn d (Ioc 1 (z / t)) volume :=
        (hd_c.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hftc : ∫ u in (1 : ℝ)..(z / t), d u = h (z / t) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hderiv u
          (by rw [Set.uIcc_of_le hz1.le] at hu; exact hu.1))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz1.le).mpr hd_int), hh1, sub_zero]
      have hnonneg : 0 ≤ h (z / t) := by
        rw [← hftc, intervalIntegral.integral_of_le hz1.le]
        exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hd_nn u hu.1
      refine ⟨hnonneg, ?_⟩
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hd_int
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hd_nn u hu.1),
        ← intervalIntegral.integral_of_le hz1.le, hftc]
    have hlhs : ∫⁻ z, (∫⁻ u, F (z, u) ∂volume) ∂μX =
        ∫⁻ z in Ioi t, ENNReal.ofReal (h (z / t)) ∂μX := by
      rw [← lintegral_indicator measurableSet_Ioi]; congr 1; ext z; by_cases hz : t < z
      · rw [show (fun u ↦ F (z, u)) = (Ioo 1 (z / t)).indicator (fun u ↦ ENNReal.ofReal (d u))
            from funext fun u ↦ by
              simp only [F, indicator_apply, mem_ofPred_eq, mem_Ioo, lt_div_iff₀' ht],
          lintegral_indicator measurableSet_Ioo, indicator_of_mem hz, (hh_eq z hz).2.symm]
      · rw [show (fun u ↦ F (z, u)) = fun _ ↦ 0 from funext fun u ↦ by
            simp only [F, indicator_apply, mem_ofPred_eq, ite_eq_right_iff]
            exact fun ⟨h1, h2⟩ ↦ absurd ((lt_mul_of_one_lt_right ht h1).trans h2) hz,
          lintegral_zero, indicator_of_notMem hz]
    have hrhs : ∫⁻ u, (∫⁻ z, F (z, u) ∂μX) ∂volume =
        ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (d u * S (t * u)) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioi]; congr 1; ext u; by_cases hu : 1 < u
      · rw [show (fun z ↦ F (z, u)) = (Ioi (t * u)).indicator (fun _ ↦ ENNReal.ofReal (d u))
            from funext fun z ↦ by simp [F, indicator_apply, hu],
          lintegral_indicator measurableSet_Ioi, setLIntegral_const, indicator_of_mem hu,
          show μX (Ioi (t * u)) = ENNReal.ofReal (S (t * u)) by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μX _), ← Measure.real_def,
              Measure.measureReal_Ioi_eq_one_sub_cdf,
              show 1 - cdf μX (t * u) = S (t * u) from (survivalFun_apply _ _).symm],
          ← ENNReal.ofReal_mul (hd_nn u hu)]
      · rw [show (fun z ↦ F (z, u)) = fun _ ↦ 0 from funext fun z ↦ by simp [F, hu],
          lintegral_zero, indicator_of_notMem hu]
    rw [hlhs, hrhs] at hton
    have hR_nn : ∀ u ∈ Ioi (1 : ℝ), 0 ≤ d u * S (t * u) :=
      fun u hu ↦ mul_nonneg (hd_nn u hu) (surv_nn _)
    have hint_z : IntegrableOn (fun z : ℝ ↦ h (z / t)) (Ioi t) μX :=
      ⟨(hh_m.comp (measurable_id.div_const t)).aestronglyMeasurable, by
        change ∫⁻ z in Ioi t, ‖h (z / t)‖ₑ ∂μX < ⊤
        rw [setLIntegral_enorm_eq_ofReal measurableSet_Ioi fun z hz ↦ (hh_eq z hz).1, hton,
          ← setLIntegral_enorm_eq_ofReal measurableSet_Ioi hR_nn]; exact hint_u.2⟩
    have htr := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hint_z
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ (hh_eq z hz).1)).trans
      (hton.trans (ofReal_integral_eq_lintegral_ofReal hint_u
        ((ae_restrict_mem measurableSet_Ioi).mono hR_nn)).symm))
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun z hz ↦ (hh_eq z hz).1),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hR_nn)] at htr
    exact ⟨hint_z, htr⟩
  refine ⟨hpart1, ?_⟩
  obtain ⟨A, _, T, hT, _, hpot⟩ := hrvX.hasPotterBound (meas_surv μX) δ hδ
  have hF_le : ∀ᶠ t in atTop, ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))),
      ‖d u * (S (t * u) / S t)‖ ≤ A * (d u * u ^ (ρ + δ)) := by
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0] with t ht _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hp := hpot t ht (t * u) (ht.trans (le_mul_of_one_le_right (hT.trans_le ht).le hu.le))
    rw [mul_div_cancel_left₀ _ (hT.trans_le ht).ne', max_rpow_eq_of_one_le hu.le hδ, mul_assoc,
      ← Real.rpow_add (zero_lt_one.trans hu)] at hp
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd_nn u hu)
      (div_nonneg (surv_pos hrvX _).le (surv_pos hrvX _).le))]
    exact (mul_le_mul_of_nonneg_left hp (hd_nn u hu)).trans_eq (by ring)
  refine (tendsto_integral_filter_of_dominated_convergence (fun u ↦ A * (d u * u ^ (ρ + δ)))
    (Eventually.of_forall fun t ↦ (hd_m.mul (((meas_surv μX).comp
      (measurable_const.mul measurable_id)).div_const _)).aestronglyMeasurable) hF_le
    (hd_dom.const_mul A) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
      tendsto_const_nhds.mul (hrvX.tendsto_div_mul_right (zero_lt_one.trans hu)))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only; rw [(hpart1 t ht).2, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    simp only [Pi.mul_apply, Function.comp_apply, id_eq, div_eq_mul_inv]; ring

private lemma integrableOn_Ioi_rpow_neg_sub_one_mul_log_pow {α : ℝ} (hα : 0 < α) (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-α - 1) * (Real.log u) ^ k) (Ioi 1) volume := by
  let δ := α / (2 * ((k : ℝ) + 1)); have hδ : 0 < δ := by positivity
  have hkδ : (k : ℝ) * δ < α := by
    dsimp only [δ]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  refine ((integrableOn_Ioi_rpow_of_lt (a := -α - 1 + k * δ) (by linarith) zero_lt_one).const_mul
    (δ⁻¹ ^ k)).mono' (((measurable_id.pow_const (-α - 1)).mul
      (Real.measurable_log.pow_const k)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 1 < u) ↦ ?_)
  have hu0 := zero_lt_one.trans hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
    (pow_nonneg (Real.log_nonneg hu.le) _))]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hu.le)
    (log_le_inv_mul_rpow hδ hu0.le) k) (Real.rpow_nonneg hu0.le _)).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (u ^ δ) k, ← Real.rpow_mul hu0.le, ← mul_assoc,
    mul_comm _ (δ⁻¹ ^ k), mul_assoc, ← Real.rpow_add hu0]; congr 2; ring

private lemma integral_Ioi_rpow_neg_sub_one_mul_log_sq {α : ℝ} (hα : 0 < α) :
    ∫ u in Ioi (1 : ℝ), u ^ (-α - 1) * (Real.log u) ^ 2 = 2 / α ^ 3 := by
  let F : ℝ → ℝ :=
    fun u ↦ -(u ^ (-α)) * ((Real.log u) ^ 2 / α + 2 * Real.log u / α ^ 2 + 2 / α ^ 3)
  have hcont : ContinuousWithinAt F (Ici 1) 1 := ContinuousAt.continuousWithinAt <|
    ((Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).neg).mul
      (((((Real.continuousAt_log one_ne_zero).pow 2).div_const α).add
        (((Real.continuousAt_log one_ne_zero).const_mul 2).div_const (α ^ 2))).add
        continuousAt_const)
  have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivAt F (u ^ (-α - 1) * (Real.log u) ^ 2) u := by
    intro u hu; have hu0 := zero_lt_one.trans hu; have hlog := Real.hasDerivAt_log hu0.ne'
    have hlog2 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2) (2 * Real.log u * u⁻¹) u := by
      convert hlog.pow 2 using 1; ring
    refine (((Real.hasDerivAt_rpow_const (Or.inl hu0.ne') (p := -α)).neg).mul (((hlog2.div_const
      α).add ((hlog.const_mul 2).div_const (α ^ 2))).add_const (2 / α ^ 3))).congr_deriv ?_
    have hup : u ^ (-α) * u⁻¹ = u ^ (-α - 1) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0, sub_eq_add_neg]
    simp only [Pi.neg_apply, Pi.add_apply]; rw [← hup]; field_simp [hα.ne']; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hcomb := (((((isSlowlyVarying_log.tendsto_rpow_neg_mul_nhds_zero Real.measurable_log
      (half_pos hα)).pow 2).div_const α).add (((isSlowlyVarying_log.tendsto_rpow_neg_mul_nhds_zero
      Real.measurable_log hα).const_mul 2).div_const (α ^ 2))).add ((tendsto_rpow_neg_atTop
      hα).const_mul (2 / α ^ 3))).neg
    refine ((by simp : -((0 : ℝ) ^ 2 / α + 2 * 0 / α ^ 2 + 2 / α ^ 3 * 0) = 0) ▸ hcomb).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    have hsq : (u ^ (-(α / 2))) ^ 2 = u ^ (-α) := by
      rw [← Real.rpow_natCast (u ^ (-(α / 2))) 2, ← Real.rpow_mul hu.le]; congr 1; ring
    dsimp only [F]; rw [mul_pow, hsq]; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun u hu ↦ mul_nonneg (Real.rpow_nonneg
    (zero_lt_one.trans hu).le _) (sq_nonneg _)) hlim]; dsimp only [F]; simp

private lemma tendsto_inv_surv_mul_setIntegral_rpow {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {γ₁ c : ℝ} (hγ₁ : 0 < γ₁) (hc0 : 0 ≤ c) (hc1 : c < 1 / γ₁)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁)) :
    (∀ t > 0, IntegrableOn (fun z : ℝ ↦ (z / t) ^ c) (Ioi t) μX) ∧ Tendsto
      (fun t : ℝ ↦ (survivalFun (cdf μX) t)⁻¹ * ∫ z in Ioi t, (z / t) ^ c ∂μX)
      atTop (𝓝 ((1 / γ₁) / (1 / γ₁ - c))) := by
  let r := 1 / γ₁ - c; let δ := r / 2; have hr : 0 < r := sub_pos.mpr hc1
  have hton := tonelli_tendsto_inv_surv_mul_setIntegral (half_pos hr) hrvX
    (h := fun u : ℝ ↦ u ^ c - 1) (d := fun u : ℝ ↦ c * u ^ (c - 1))
    (by rw [Real.one_rpow, sub_self])
    (fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le hu).ne')).sub_const 1)
    ((measurable_id.pow_const c).sub_const 1) (measurable_const.mul (measurable_id.pow_const _))
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun u hu ↦ Or.inl (zero_lt_one.trans_le hu).ne'))
    (fun u hu ↦ mul_nonneg hc0 (Real.rpow_nonneg (zero_lt_one.trans hu).le _))
    (IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (a := -r / 2 - 1) (by linarith)
      zero_lt_one).const_mul c) (fun u (hu : 1 < u) ↦ by
      rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans hu)]; congr 2; dsimp only [δ, r]; ring)
      measurableSet_Ioi)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [show (fun z : ℝ ↦ (z / t) ^ c) = fun z ↦ ((z / t) ^ c - 1) + 1 by ext z; ring]
    exact (hton.1 t ht).1.add (integrableOn_const (hs := measure_ne_top μX _))
  · have heq : EqOn (fun u : ℝ ↦ c * u ^ (c - 1) * u ^ (-1 / γ₁))
        (fun u : ℝ ↦ c * u ^ (-r - 1)) (Ioi 1) := fun u hu ↦ by
      dsimp only; rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans hu)]
      congr 2; dsimp only [r]; ring
    have hval : (∫ u in Ioi (1 : ℝ), c * u ^ (c - 1) * u ^ (-1 / γ₁)) + 1 = (1 / γ₁) / r := by
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
      field_simp [hr.ne', hγ₁.ne']; dsimp only [r]; field_simp [hγ₁.ne']; ring
    refine (hval ▸ hton.2.add (tendsto_const_nhds (x := (1 : ℝ)))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have h_add : ∫ z in Ioi t, (z / t) ^ c ∂μX =
        (∫ z in Ioi t, ((z / t) ^ c - 1) ∂μX) + survivalFun (cdf μX) t := by
      rw [← setIntegral_Ioi_one (μ := μX) t,
        ← integral_add (hton.1 t ht).1 (integrableOn_const (hs := measure_ne_top μX _))]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
    dsimp only; rw [h_add, mul_add, inv_mul_cancel₀ (surv_pos hrvX t).ne']

/-! ### 3. First Moment and Bias Asymptotics (`Part D`) -/

private lemma cor1Influence_eq_ind (μX μY : Measure ℝ) (γ₁ a : ℝ) :
    cor1Influence μX μY γ₁ a = (Ioi a).indicator (fun z ↦ (cdf μX z /
      riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z) * (Real.log (z / a) - γ₁)) := by
  ext z; simp only [cor1Influence_apply, Set.indicator_apply, Set.mem_Ioi]

private lemma integrableOn_log_div_Ioi {μX : Measure ℝ} [IsProbabilityMeasure μX] {γ₁ : ℝ}
    (hγ₁ : 0 < γ₁) (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁)) {a : ℝ}
    (ha : 0 < a) : IntegrableOn (fun z : ℝ ↦ Real.log (z / a)) (Ioi a) μX := by
  let δ := 1 / (2 * γ₁); have hδ : 0 < δ := by positivity
  have hlt : δ < 1 / γ₁ := by
    rw [show δ = (1 / γ₁) / 2 by dsimp only [δ]; ring]; exact half_lt_self (one_div_pos.mpr hγ₁)
  refine ((tendsto_inv_surv_mul_setIntegral_rpow hγ₁ hδ.le hlt hrvX).1 a ha
    |>.const_mul δ⁻¹).mono' ((Real.measurable_log.comp
      (measurable_id.div_const a)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun z (hz : a < z) ↦ ?_)
  have hz1 : 1 ≤ z / a := (one_le_div ha).mpr hz.le; rw [Real.norm_eq_abs, abs_of_nonneg
    (Real.log_nonneg hz1)]; exact log_le_inv_mul_rpow hδ (zero_lt_one.trans_le hz1).le

/-- Integrability of `cor1Influence μX μY γ₁ a` under `observedXLaw μX μY`. -/
theorem integrable_cor1Influence {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {a : ℝ} (ha : 0 < a) (ha_cdf : 0 < cdf μX a) :
    Integrable (cor1Influence μX μY γ₁ a) (observedXLaw μX μY) := by
  rw [cor1Influence_eq_ind, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff hX0 hY0
    (truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY) ha_cdf (fun z _ ↦
    surv_pos hrvY z) (φ := fun z : ℝ ↦ Real.log (z / a) - γ₁) (meas_log_sub a γ₁)).mpr
    ((integrableOn_log_div_Ioi hγ₁ hrvX ha).sub (integrableOn_const (hs := measure_ne_top μX _)))

/-- Exact expectation formula:
$\mathbf{E}_F[\psi_a(X)] =
\int_a^\infty w^{-1} \overline{\mathbf{F}}(w)\, dw - \gamma_1 \overline{\mathbf{F}}(a)$. -/
theorem integral_cor1Influence_eq {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {a : ℝ} (ha : 0 < a) (ha_cdf : 0 < cdf μX a) :
    ∫ z, cor1Influence μX μY γ₁ a z ∂(observedXLaw μX μY) =
      (∫ w in Ioi a, w⁻¹ * survivalFun (cdf μX) w) - γ₁ * survivalFun (cdf μX) a := by
  rw [cor1Influence_eq_ind, integral_indicator measurableSet_Ioi,
    setIntegral_observedXLaw_mul_cdf_div_riskSetProb hX0 hY0
      (truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY) ha_cdf
      (fun z _ ↦ surv_pos hrvY z) (φ := fun z : ℝ ↦ Real.log (z / a) - γ₁)
      (meas_log_sub a γ₁), integral_sub (integrableOn_log_div_Ioi hγ₁ hrvX ha)
      (integrableOn_const (hs := measure_ne_top μX _)),
    setIntegral_Ioi_log_div_eq_setIntegral_inv_mul_survivalFun ha, setIntegral_const, smul_eq_mul,
    Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_apply, mul_comm γ₁]

/-- Bias asymptotic normalized by $A_F(1 / \overline{\mathbf{F}}(t))$:
$\bigl(\overline{\mathbf{F}}(t)^{-1} \mathbf{E}_F[\psi_t(X)]\bigr) /
A_F(1 / \overline{\mathbf{F}}(t)) \to 1 / (1 - \tau_1)$ as $t \to \infty$. -/
theorem tendsto_bias_cor1Influence_div_AF {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ : ℝ} {A_F : ℝ → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hγ₁ : 0 < γ₁) (hτ₁ : τ₁ < 0) (hAF_meas : Measurable A_F)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    Tendsto (fun t : ℝ ↦ ((survivalFun (cdf μX) t)⁻¹ * ∫ z, cor1Influence μX μY γ₁ t z
      ∂(observedXLaw μX μY)) / A_F (1 / survivalFun (cdf μX) t)) atTop (𝓝 (1 / (1 - τ₁))) := by
  let S := survivalFun (cdf μX); let A_S : ℝ → ℝ := fun x ↦ A_F (1 / S x) / γ₁ ^ 2
  have hS := hasSecondOrderRegularVariation_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  have hrvX := isRegularlyVarying_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  obtain ⟨A_S0, hA_eq, hA0_ne, hbound⟩ := hS.eventually_uniform_bound
    (div_neg_of_neg_of_pos hτ₁ hγ₁) (meas_surv μX)
    ((hAF_meas.comp (measurable_const.div (meas_surv μX))).div_const _)
  have hlim0 : Tendsto (fun t : ℝ ↦ ((S t)⁻¹ * ∫ z, cor1Influence μX μY γ₁ t z
      ∂(observedXLaw μX μY)) / A_S0 t) atTop (𝓝 (γ₁ ^ 2 / (1 - τ₁))) := by
    let δ := 1 / (2 * γ₁); let α₀ := δ - τ₁ / γ₁
    have hγ₁_inv : 0 < 1 / γ₁ := one_div_pos.mpr hγ₁
    have hτγ : τ₁ / γ₁ < 0 := div_neg_of_neg_of_pos hτ₁ hγ₁
    have hδ : 0 < δ := by positivity
    have hα₀ : 0 < α₀ := by dsimp only [α₀]; linarith
    let I_rhs : ℝ → ℝ := fun x ↦ x⁻¹ * (x ^ (-1 / γ₁) * ((x ^ (τ₁ / γ₁) - 1) / (τ₁ / γ₁)))
    have hlt1 : -1 - 1 / γ₁ + τ₁ / γ₁ < -1 := by linarith
    have hi1 := integrableOn_Ioi_rpow_of_lt hlt1 zero_lt_one
    have hi2 := integrableOn_Ioi_rpow_of_lt (a := -1 - 1 / γ₁) (by linarith) zero_lt_one
    have hI_rhs_pt : ∀ x > (1 : ℝ),
        I_rhs x = (γ₁ / τ₁) * (x ^ (-1 - 1 / γ₁ + τ₁ / γ₁) - x ^ (-1 - 1 / γ₁)) := fun x hx ↦ by
      have hx0 := zero_lt_one.trans hx; dsimp only [I_rhs]
      rw [← Real.rpow_neg_one x, ← mul_assoc, ← Real.rpow_add hx0, show (-1 : ℝ) + -1 / γ₁ =
        -1 - 1 / γ₁ by ring, sub_div, mul_sub, ← mul_div_assoc, ← Real.rpow_add hx0]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    have hi_rhs : IntegrableOn I_rhs (Ioi 1) volume := IntegrableOn.congr_fun
      ((hi1.sub hi2).const_mul (γ₁ / τ₁)) (fun x hx ↦ (hI_rhs_pt x hx).symm) measurableSet_Ioi
    have hI_rhs_val : ∫ x in Ioi (1 : ℝ), I_rhs x = γ₁ ^ 2 / (1 - τ₁) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hI_rhs_pt, integral_const_mul,
        integral_sub hi1 hi2, integral_Ioi_rpow_of_lt hlt1 zero_lt_one,
        integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow, Real.one_rpow,
        show -1 - 1 / γ₁ + τ₁ / γ₁ + 1 = -(1 - τ₁) / γ₁ by ring,
        show -1 - 1 / γ₁ + 1 = -1 / γ₁ by ring]
      field_simp [hγ₁.ne', hτ₁.ne, show 1 - τ₁ ≠ 0 by linarith]; ring
    rw [Metric.tendsto_atTop]; intro ε hε; let ε₁ := ε * α₀ / 2
    obtain ⟨T, hT_pos, hT_S, hT_bd⟩ := hbound ε₁ (by positivity) δ hδ
    obtain ⟨T_c, hT_c⟩ := eventually_atTop.mp
      ((tendsto_cdf_atTop μX).eventually (lt_mem_nhds zero_lt_one))
    refine ⟨max T T_c, fun t ht ↦ ?_⟩
    have ht_T := (le_max_left T T_c).trans ht; have ht_pos := hT_pos.trans_le ht_T
    obtain ⟨htS, htA0⟩ := hT_S t ht_T; obtain ⟨C, _, hC⟩ := exists_surv_mul_le_rpow hδ ht_pos hrvX
    have h_u_scaled : IntegrableOn (fun x : ℝ ↦ x⁻¹ * (S (x * t) / S t)) (Ioi 1) volume := by
      have hδ_lt : -1 - 1 / γ₁ + δ < -1 := by
        dsimp only [δ]; rw [show 1 / (2 * γ₁) = (1 / γ₁) / 2 by ring]; linarith
      refine (((integrableOn_Ioi_rpow_of_lt hδ_lt
        zero_lt_one).const_mul C).const_mul (S t)⁻¹).mono' ((measurable_id.inv.mul
        (((meas_surv μX).comp (measurable_id.mul_const t)).div_const _)).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 1 < x) ↦ ?_)
      have hx0 := zero_lt_one.trans hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx0.le)
        (div_nonneg (surv_nn _) (surv_pos hrvX t).le)), mul_comm x t]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hC x hx)
        (surv_pos hrvX t).le) (inv_nonneg.mpr hx0.le)).trans_eq ?_
      rw [← Real.rpow_neg_one x, div_eq_mul_inv, mul_comm C _, mul_assoc, ← mul_assoc _ (x ^ _),
        ← Real.rpow_add hx0, show (-1 : ℝ) + (-1 / γ₁ + δ) = -1 - 1 / γ₁ + δ by ring]
      dsimp only [S]; ring
    have hcomp : ∫ x in Ioi (1 : ℝ), x⁻¹ * (S (x * t) / S t) =
        (S t)⁻¹ * ∫ w in Ioi t, w⁻¹ * S w := by
      have hc := integral_comp_mul_left_Ioi' (fun w : ℝ ↦ w⁻¹ * S w) 1 ht_pos
      rw [mul_one, smul_eq_mul] at hc; rw [← hc, ← integral_const_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [mul_comm t x]; field_simp [ht_pos.ne', (zero_lt_one.trans hx).ne']
    let I_lhs : ℝ → ℝ := fun x ↦ x⁻¹ * ((S (x * t) / S t - x ^ (-1 / γ₁)) / A_S0 t)
    have hI_lhs_pt : ∀ x > (1 : ℝ),
        I_lhs x = (A_S0 t)⁻¹ * (x⁻¹ * (S (x * t) / S t) - x ^ (-1 - 1 / γ₁)) := fun x hx ↦ by
      rw [show x ^ (-1 - 1 / γ₁) = x⁻¹ * x ^ (-1 / γ₁) by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add (zero_lt_one.trans hx)]; congr 1; ring]
      dsimp only [I_lhs]; ring
    have hi_lhs : IntegrableOn I_lhs (Ioi 1) volume := IntegrableOn.congr_fun ((h_u_scaled.sub
      hi2).const_mul (A_S0 t)⁻¹) (fun x hx ↦ (hI_lhs_pt x hx).symm) measurableSet_Ioi
    have hI_lhs_val : ∫ x in Ioi (1 : ℝ), I_lhs x =
        ((S t)⁻¹ * ∫ z, cor1Influence μX μY γ₁ t z ∂(observedXLaw μX μY)) / A_S0 t := by
      have hi2_val : ∫ x in Ioi (1 : ℝ), x ^ (-1 - 1 / γ₁) = γ₁ := by
        rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
          show -1 - 1 / γ₁ + 1 = -1 / γ₁ by ring]; field_simp [hγ₁.ne']
      rw [setIntegral_congr_fun measurableSet_Ioi hI_lhs_pt, integral_const_mul, integral_sub
        h_u_scaled hi2, hcomp, hi2_val, integral_cor1Influence_eq hX0 hY0 hγ₁ hrvX hrvY ht_pos
        (hT_c t ((le_max_right T T_c).trans ht))]
      dsimp only [S] at htS ⊢; field_simp [htS.ne', htA0]
    have hnorm : ‖∫ x in Ioi (1 : ℝ), (I_lhs x - I_rhs x)‖ ≤ ε / 2 := by
      rw [← show ∫ x in Ioi (1 : ℝ), ε₁ * x ^ (-1 - α₀) = ε / 2 by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
          show -1 - α₀ + 1 = -α₀ by ring]; dsimp only [ε₁]; field_simp [hα₀.ne']]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hi_lhs.sub
        hi_rhs).norm ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul ε₁)
        measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_)
      have hx0 := zero_lt_one.trans hx
      have hp := hT_bd t ht_T x (ht_T.trans (le_mul_of_one_le_left ht_pos.le hx.le))
      rw [max_rpow_eq_of_one_le hx.le hδ] at hp
      rw [Real.norm_eq_abs, show I_lhs x - I_rhs x = x⁻¹ * ((S (x * t) / S t - x ^ (-1 / γ₁)) /
          A_S0 t - x ^ (-1 / γ₁) * ((x ^ (τ₁ / γ₁) - 1) / (τ₁ / γ₁))) by
          dsimp only [I_lhs, I_rhs]; ring, abs_mul, abs_of_pos (inv_pos.mpr hx0)]
      refine (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hx0.le)).trans_eq ?_
      rw [← Real.rpow_neg_one x, mul_comm (x ^ (-1 : ℝ)), mul_assoc, mul_assoc,
        ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 2; dsimp only [α₀, δ]; rw [neg_div]; field_simp [hγ₁.ne']; ring
    rw [Real.dist_eq, ← hI_lhs_val, ← hI_rhs_val, ← integral_sub hi_lhs hi_rhs]
    exact hnorm.trans_lt (half_lt_self hε)
  have hcomb := (hlim0.mul ((isEquivalent_iff_tendsto_one hS.eventually_ne_zero).mp
    hA_eq)).div_const (γ₁ ^ 2)
  rw [mul_one, div_div, mul_comm (1 - τ₁), ← div_div, div_self (pow_ne_zero 2 hγ₁.ne')] at hcomb
  refine hcomb.congr' ?_; filter_upwards [hA0_ne, hS.eventually_ne_zero] with t ht0 htS
  dsimp only [Pi.div_apply, A_S, S] at htS ⊢
  have htF : A_F (1 / survivalFun (cdf μX) t) ≠ 0 := fun h0 ↦ htS (by rw [h0, zero_div])
  field_simp [ht0, htF, hγ₁.ne', (surv_pos hrvX t).ne']

/-- Deterministic bias convergence along $a_n = \mathbb{U}_F(n / k_n)$:
$(\sqrt{k_n} / \overline{\mathbf{F}}(a_n)) \mathbf{E}_F[\psi_{a_n}(X)] \to$
$\lambda / (1 - \tau_1)$. -/
theorem tendsto_bias_cor1Influence {μX μY : Measure ℝ} {γ₁ γ₂ τ₁ : ℝ} {A_F : ℝ → ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hγ₁ : 0 < γ₁) (hτ₁ : τ₁ < 0) (hAF_meas : Measurable A_F)
    (hF : HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F)
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {k : ℕ → ℕ} (hkn : ∀ᶠ n in atTop, 1 < k n ∧ k n < n)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0))
    {A₀ : ℝ → ℝ} {lam : ℝ}
    (hA₀ : A₀ ~[atTop] fun t ↦
      A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t)))
    (hA₀_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n)) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        (Real.sqrt (k n) /
          survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) ((n : ℝ) / k n))) *
          ∫ z, cor1Influence μX μY γ₁
            (tailQuantile (observedXLaw μX μY) ((n : ℝ) / k n)) z ∂(observedXLaw μX μY))
      atTop (𝓝 (lam / (1 - τ₁))) := by
  let S := survivalFun (cdf μX)
  let a : ℕ → ℝ := fun n ↦ tailQuantile (observedXLaw μX μY) ((n : ℝ) / k n)
  have hrvX := isRegularlyVarying_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  have hS := hasSecondOrderRegularVariation_survivalFun_of_tailQuantile hγ₁ hτ₁ hAF_meas hF
  have hnk : Tendsto (fun n : ℕ ↦ (n : ℝ) / k n) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hkn_zero, hkn.mono fun n ⟨_, _⟩ ↦
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))⟩)).congr
      fun n ↦ by simp [inv_div]
  have ha_top : Tendsto a atTop atTop :=
    (tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY).comp hnk
  have hAF_ne : ∀ᶠ x in atTop, A_F (1 / S x) ≠ 0 :=
    hS.eventually_ne_zero.mono fun x hx h0 ↦ hx (by rw [h0, zero_div])
  have hAe := (isEquivalent_iff_tendsto_one
    ((tendsto_tailQuantile_observedXLaw_atTop hrvX hrvY).eventually hAF_ne)).mp hA₀
  have hratio_t : Tendsto (fun t : ℝ ↦
      A_F (1 / S (tailQuantile (observedXLaw μX μY) t)) / A₀ t) atTop (𝓝 1) := by
    have h1 := hAe.inv₀ one_ne_zero; rw [inv_one] at h1; exact h1.congr fun t ↦ by simp [inv_div]
  have hA0_ne : ∀ᶠ t in atTop, A₀ t ≠ 0 := (hAe.eventually (lt_mem_nhds zero_lt_one)).mono
    fun t hpos h0 ↦ by rw [Pi.div_apply, h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  have hcomb := (hA₀_lim.mul (hratio_t.comp hnk)).mul
    ((tendsto_bias_cor1Influence_div_AF hX0 hY0 hγ₁ hτ₁ hAF_meas hF hrvY).comp ha_top)
  rw [mul_one, mul_one_div] at hcomb; refine hcomb.congr' ?_
  filter_upwards [hnk.eventually hA0_ne, ha_top.eventually hAF_ne] with n hA0n hAFn
  dsimp only [Function.comp_apply, a, S] at hAFn ⊢
  rw [div_eq_mul_inv (Real.sqrt (k n)) (survivalFun (cdf μX) _)]; field_simp [hA0n, hAFn]

/-! ### 4. Second Moment and Limiting Variance (`Part B`) -/

private lemma tonelli_rpow_mul_log_succ {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {γ₁ c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / γ₁)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁)) (j : ℕ) :
    (∀ t > 0, IntegrableOn (fun z : ℝ ↦ (z / t) ^ c * (Real.log (z / t)) ^ (j + 1)) (Ioi t) μX) ∧
      Tendsto (fun t : ℝ ↦ (survivalFun (cdf μX) t)⁻¹ *
          ∫ z in Ioi t, (z / t) ^ c * (Real.log (z / t)) ^ (j + 1) ∂μX) atTop
        (𝓝 (∫ u in Ioi (1 : ℝ), c * (u ^ (-(1 / γ₁ - c) - 1) * (Real.log u) ^ (j + 1)) +
          ((j : ℝ) + 1) * (u ^ (-(1 / γ₁ - c) - 1) * (Real.log u) ^ j))) := by
  let r : ℝ := 1 / γ₁ - c; let δ : ℝ := r / 2
  have hr : 0 < r := sub_pos.mpr hc1; have hδ : 0 < δ := half_pos hr
  have hpow_c : ContinuousOn (fun u : ℝ ↦ u ^ (c - 1)) (Ici 1) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (zero_lt_one.trans_le hu).ne'
  have hlog_c : ContinuousOn Real.log (Ici 1) :=
    Real.continuousOn_log.mono fun u hu ↦ (zero_lt_one.trans_le hu).ne'
  have hpow_m : Measurable (fun u : ℝ ↦ u ^ (c - 1)) := measurable_id.pow_const _
  have hton := tonelli_tendsto_inv_surv_mul_setIntegral hδ hrvX
    (h := fun u : ℝ ↦ u ^ c * (Real.log u) ^ (j + 1))
    (d := fun u : ℝ ↦ c * u ^ (c - 1) * (Real.log u) ^ (j + 1) +
      ((j : ℝ) + 1) * u ^ (c - 1) * (Real.log u) ^ j) (by simp)
    (fun u hu ↦ by
      have hu0 := zero_lt_one.trans_le hu
      have hlogp : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ (j + 1))
          (((j : ℝ) + 1) * (Real.log u) ^ j * u⁻¹) u := by
        convert (Real.hasDerivAt_log hu0.ne').pow (j + 1) using 1; simp
      refine ((Real.hasDerivAt_rpow_const (Or.inl hu0.ne') (p := c)).mul hlogp).congr_deriv ?_
      rw [← show u ^ c * u⁻¹ = u ^ (c - 1) by
        rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0, sub_eq_add_neg]]; ring)
    ((measurable_id.pow_const c).mul (Real.measurable_log.pow_const _))
    (((measurable_const.mul hpow_m).mul (Real.measurable_log.pow_const _)).add
      ((measurable_const.mul hpow_m).mul (Real.measurable_log.pow_const _)))
    (((continuousOn_const.mul hpow_c).mul (hlog_c.pow _)).add
      ((continuousOn_const.mul hpow_c).mul (hlog_c.pow _)))
    (fun u hu ↦ add_nonneg (mul_nonneg (mul_nonneg hc0 (Real.rpow_nonneg
      (zero_lt_one.trans hu).le _)) (pow_nonneg (Real.log_nonneg hu.le) _))
      (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (zero_lt_one.trans hu).le _))
        (pow_nonneg (Real.log_nonneg hu.le) _)))
    (IntegrableOn.congr_fun (((integrableOn_Ioi_rpow_neg_sub_one_mul_log_pow hδ (j + 1)).const_mul
      c).add ((integrableOn_Ioi_rpow_neg_sub_one_mul_log_pow hδ j).const_mul ((j : ℝ) + 1)))
      (fun u (hu : 1 < u) ↦ by
        have hpδ : u ^ (c - 1) * u ^ (-1 / γ₁ + δ) = u ^ (-δ - 1) := by
          rw [← Real.rpow_add (zero_lt_one.trans hu)]; congr 1; dsimp only [δ, r]; ring
        dsimp only [Pi.add_apply]; rw [← hpδ]; ring) measurableSet_Ioi)
  have heq : EqOn (fun u : ℝ ↦ (c * u ^ (c - 1) * (Real.log u) ^ (j + 1) +
        ((j : ℝ) + 1) * u ^ (c - 1) * (Real.log u) ^ j) * u ^ (-1 / γ₁))
      (fun u : ℝ ↦ c * (u ^ (-r - 1) * (Real.log u) ^ (j + 1)) +
        ((j : ℝ) + 1) * (u ^ (-r - 1) * (Real.log u) ^ j)) (Ioi 1) := fun u hu ↦ by
    have hp0 : u ^ (c - 1) * u ^ (-1 / γ₁) = u ^ (-r - 1) := by
      rw [← Real.rpow_add (zero_lt_one.trans hu)]; congr 1; dsimp only [r]; ring
    dsimp only; rw [← hp0]; ring
  exact ⟨fun t ht ↦ (hton.1 t ht).1, (setIntegral_congr_fun measurableSet_Ioi heq) ▸ hton.2⟩

private lemma tendsto_inv_surv_mul_setIntegral_rpow_mul_log_sq_sub
    {μX : Measure ℝ} [IsProbabilityMeasure μX] {γ₁ c : ℝ} (hγ₁ : 0 < γ₁)
    (hc0 : 0 ≤ c) (hc1 : c < 1 / γ₁)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁)) :
    (∀ t > 0, IntegrableOn (fun z : ℝ ↦ (z / t) ^ c * (Real.log (z / t) - γ₁) ^ 2) (Ioi t) μX) ∧
      Tendsto (fun t : ℝ ↦ (survivalFun (cdf μX) t)⁻¹ *
          ∫ z in Ioi t, (z / t) ^ c * (Real.log (z / t) - γ₁) ^ 2 ∂μX)
        atTop (𝓝 ((1 / γ₁) * (2 / (1 / γ₁ - c) ^ 3 - 2 * γ₁ / (1 / γ₁ - c) ^ 2 +
          γ₁ ^ 2 / (1 / γ₁ - c)))) := by
  let r : ℝ := 1 / γ₁ - c; have hr : 0 < r := sub_pos.mpr hc1
  have h0 := tendsto_inv_surv_mul_setIntegral_rpow hγ₁ hc0 hc1 hrvX
  have h1 := tonelli_rpow_mul_log_succ hc0 hc1 hrvX 0
  have h2 := tonelli_rpow_mul_log_succ hc0 hc1 hrvX 1
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [show (fun z : ℝ ↦ (z / t) ^ c * (Real.log (z / t) - γ₁) ^ 2) = fun z ↦
        ((z / t) ^ c * (Real.log (z / t)) ^ (1 + 1) -
          2 * γ₁ * ((z / t) ^ c * (Real.log (z / t)) ^ (0 + 1))) + γ₁ ^ 2 * (z / t) ^ c by
        ext z; ring]
    exact ((h2.1 t ht).sub ((h1.1 t ht).const_mul _)).add ((h0.1 t ht).const_mul _)
  · have h1_val : ∫ u in Ioi (1 : ℝ), c * (u ^ (-r - 1) * (Real.log u) ^ (0 + 1)) +
        (((0 : ℕ) : ℝ) + 1) * (u ^ (-r - 1) * (Real.log u) ^ 0) = (1 / γ₁) / r ^ 2 := by
      simp only [zero_add, pow_one, Nat.cast_zero, pow_zero, mul_one, one_mul]
      rw [integral_add ((integrableOn_Ioi_rpow_neg_sub_one_mul_log hr).const_mul c)
        (integrableOn_Ioi_rpow_of_lt (a := -r - 1) (by linarith) zero_lt_one),
        integral_const_mul, integral_Ioi_rpow_neg_sub_one_mul_log hr,
        integral_Ioi_rpow_of_lt (a := -r - 1) (by linarith) zero_lt_one, Real.one_rpow]
      field_simp [hr.ne', hγ₁.ne']; dsimp only [r]; field_simp [hγ₁.ne']; ring
    have h2_val : ∫ u in Ioi (1 : ℝ), c * (u ^ (-r - 1) * (Real.log u) ^ (1 + 1)) +
        (((1 : ℕ) : ℝ) + 1) * (u ^ (-r - 1) * (Real.log u) ^ 1) = 2 * (1 / γ₁) / r ^ 3 := by
      simp only [Nat.cast_one, pow_one, show (1 : ℝ) + 1 = 2 by norm_num,
        show (1 + 1 : ℕ) = 2 by rfl]
      rw [integral_add ((integrableOn_Ioi_rpow_neg_sub_one_mul_log_pow hr 2).const_mul c)
        ((integrableOn_Ioi_rpow_neg_sub_one_mul_log hr).const_mul 2), integral_const_mul,
        integral_const_mul, integral_Ioi_rpow_neg_sub_one_mul_log_sq hr,
        integral_Ioi_rpow_neg_sub_one_mul_log hr]
      field_simp [hr.ne', hγ₁.ne']; dsimp only [r]; field_simp [hγ₁.ne']; ring
    have hlim := ((h2.2.sub (h1.2.const_mul (2 * γ₁))).add (h0.2.const_mul (γ₁ ^ 2)))
    rw [h2_val, h1_val, show 2 * (1 / γ₁) / r ^ 3 - 2 * γ₁ * ((1 / γ₁) / r ^ 2) +
      γ₁ ^ 2 * ((1 / γ₁) / r) = (1 / γ₁) * (2 / r ^ 3 - 2 * γ₁ / r ^ 2 + γ₁ ^ 2 / r) by ring]
      at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hexp : ∫ z in Ioi t, (z / t) ^ c * (Real.log (z / t) - γ₁) ^ 2 ∂μX =
        (∫ z in Ioi t, (z / t) ^ c * (Real.log (z / t)) ^ (1 + 1) ∂μX) -
          2 * γ₁ * (∫ z in Ioi t, (z / t) ^ c * (Real.log (z / t)) ^ (0 + 1) ∂μX) +
          γ₁ ^ 2 * ∫ z in Ioi t, (z / t) ^ c ∂μX := by
      have h12 : IntegrableOn (fun z : ℝ ↦ (z / t) ^ c * (Real.log (z / t)) ^ (1 + 1) -
          2 * γ₁ * ((z / t) ^ c * (Real.log (z / t)) ^ (0 + 1))) (Ioi t) μX :=
        (h2.1 t ht).sub ((h1.1 t ht).const_mul (2 * γ₁))
      rw [← integral_const_mul (2 * γ₁), ← integral_const_mul (γ₁ ^ 2),
        ← integral_sub (h2.1 t ht) ((h1.1 t ht).const_mul (2 * γ₁))]
      change _ = (∫ z in Ioi t, ((z / t) ^ c * (Real.log (z / t)) ^ (1 + 1) -
        2 * γ₁ * ((z / t) ^ c * (Real.log (z / t)) ^ (0 + 1))) ∂μX) +
        ∫ z in Ioi t, γ₁ ^ 2 * (z / t) ^ c ∂μX
      rw [← integral_add h12 ((h0.1 t ht).const_mul (γ₁ ^ 2))]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
    dsimp only; rw [hexp]; ring

/-- Second-moment integrability of `cor1Influence μX μY γ₁ a` under `observedXLaw μX μY` when
`0 < γ₁ < γ₂`. -/
theorem integrable_sq_cor1Influence {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂_lt : γ₁ < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂))
    {a : ℝ} (ha : 0 < a) (ha_cdf : 0 < cdf μX a) :
    Integrable (fun z ↦ (cor1Influence μX μY γ₁ a z) ^ 2) (observedXLaw μX μY) := by
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  have hφ_m : Measurable (fun z : ℝ ↦ (cdf μX z / C z) * (Real.log (z / a) - γ₁) ^ 2) :=
    ((monotone_cdf μX).measurable.div (meas_risk μX μY hX0 hY0)).mul
      (((Real.measurable_log.comp (measurable_id.div_const a)).sub_const γ₁).pow_const 2)
  rw [show (fun z ↦ (cor1Influence μX μY γ₁ a z) ^ 2) = (Ioi a).indicator
        (fun z ↦ (cdf μX z / C z) * ((cdf μX z / C z) * (Real.log (z / a) - γ₁) ^ 2)) by
      ext z; simp only [cor1Influence_apply, Set.indicator_apply, Set.mem_Ioi]; split_ifs <;> ring,
    integrable_indicator_iff measurableSet_Ioi,
    integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff hX0 hY0 hp ha_cdf
      (fun z _ ↦ surv_pos hrvY z) hφ_m]
  let δ : ℝ := (1 / γ₁ - 1 / γ₂) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hγ₁ hγ₂_lt))
  obtain ⟨M, _, hM⟩ := exists_inv_surv_le_rpow hδ ha hrvY
  have hbase := (tendsto_inv_surv_mul_setIntegral_rpow_mul_log_sq_sub hγ₁
    (add_nonneg (one_div_nonneg.mpr (hγ₁.trans hγ₂_lt).le) hδ.le)
    (by dsimp only [δ]; linarith [one_div_lt_one_div_of_lt hγ₁ hγ₂_lt]) hrvX).1 a ha
  refine (hbase.const_mul (truncationProb μX μY * M)).mono' hφ_m.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun z (hz : a < z) ↦ ?_)
  have hSz := surv_pos hrvY z
  rw [Real.norm_eq_abs, cdf_div_risk hX0 hY0 hp
      (lt_of_lt_of_le ha_cdf (monotone_cdf μX hz.le)) hSz,
    abs_of_nonneg (mul_nonneg (mul_nonneg hp.le (inv_pos.mpr hSz).le) (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM z hz) hp.le)
    (sq_nonneg _)).trans_eq (by ring)

/-- Scaled second-moment limit:
$(\overline{F}(t) / \overline{\mathbf{F}}(t)^2) \mathbf{E}_F[\psi_t(X)^2] \to
\mathrm{asymptoticVariance}(\gamma_1, \gamma_2)$ as $t \to \infty$. -/
theorem tendsto_var_cor1Influence {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂_lt : γ₁ < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    Tendsto (fun t : ℝ ↦
        (observedXSurvival μX μY t / (survivalFun (cdf μX) t) ^ 2) *
          ∫ z, (cor1Influence μX μY γ₁ t z) ^ 2 ∂(observedXLaw μX μY))
      atTop (𝓝 (asymptoticVariance γ₁ γ₂)) := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ₂_lt
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  let S_X := survivalFun (cdf μX); let S_Y := survivalFun (cdf μY)
  have h1 : Tendsto (fun t : ℝ ↦ truncationProb μX μY * observedXSurvival μX μY t /
      (S_X t * S_Y t)) atTop (𝓝 (harmonicTailIndex γ₁ γ₂ / γ₁)) := by
    have hlim := (tendsto_observedXSurvival_div_mul hγ₁ hγ₂ hrvX hrvY).const_mul
      (truncationProb μX μY)
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hlim; exact hlim.congr fun t ↦ by ring
  let δ : ℝ := (1 / γ₁ - 1 / γ₂) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith [one_div_lt_one_div_of_lt hγ₁ hγ₂_lt]
  let L : ℝ → ℝ := fun c ↦
    (1 / γ₁) * (2 / (1 / γ₁ - c) ^ 3 - 2 * γ₁ / (1 / γ₁ - c) ^ 2 + γ₁ ^ 2 / (1 / γ₁ - c))
  have hm := tendsto_inv_surv_mul_setIntegral_rpow_mul_log_sq_sub hγ₁
    (one_div_nonneg.mpr hγ₂.le) (one_div_lt_one_div_of_lt hγ₁ hγ₂_lt) hrvX
  have he := tendsto_inv_surv_mul_setIntegral_rpow_mul_log_sq_sub hγ₁
    (add_nonneg (one_div_nonneg.mpr hγ₂.le) hδ.le)
    (by dsimp only [δ]; linarith [one_div_lt_one_div_of_lt hγ₁ hγ₂_lt]) hrvX
  have h2 : Tendsto (fun t : ℝ ↦
      (S_X t)⁻¹ * ∫ z in Ioi t, (S_Y t / S_Y z) * (Real.log (z / t) - γ₁) ^ 2 ∂μX)
      atTop (𝓝 (L (1 / γ₂))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let B₂ : ℝ := |L (1 / γ₂ + δ)| + 1; let ε' : ℝ := ε / (2 * B₂)
    have hB₂ : 0 < B₂ := by positivity
    have hε' : 0 < ε' := by positivity
    obtain ⟨T, _, _, hpot⟩ := (surv_inv_rv hrvY).eventually_abs_div_sub_rpow_le
      (meas_surv μY).inv hε' hδ
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hm.2 (ε / 2) (half_pos hε)
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp he.2 1 zero_lt_one
    refine ⟨max (max T 1) (max T₁ T₂), fun t ht ↦ ?_⟩
    have htT := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have ht0 : 0 < t :=
      zero_lt_one.trans_le ((le_max_right _ _).trans ((le_max_left _ _).trans ht))
    have hSt_pos := surv_pos hrvX t; let g : ℝ → ℝ := fun z ↦ (Real.log (z / t) - γ₁) ^ 2
    have hpt : ∀ z ∈ Ioi t, |(S_Y t / S_Y z) - (z / t) ^ (1 / γ₂)| ≤
        ε' * (z / t) ^ (1 / γ₂ + δ) := fun z (hz : t < z) ↦ by
      have hx1 : 1 ≤ z / t := (one_le_div ht0).mpr hz.le
      have hpz := hpot t htT (z / t) (by rw [div_mul_cancel₀ _ ht0.ne']; exact htT.trans hz.le)
      rw [div_mul_cancel₀ _ ht0.ne', max_rpow_eq_of_one_le hx1 hδ, mul_assoc,
        ← Real.rpow_add (zero_lt_one.trans_le hx1)] at hpz
      simpa only [S_Y, div_inv_eq_mul, inv_inv, mul_comm (survivalFun (cdf μY) z)⁻¹,
        ← div_eq_mul_inv] using hpz
    have h_int_SY : IntegrableOn (fun z ↦ (S_Y t / S_Y z) * g z) (Ioi t) μX := by
      refine ((hm.1 t ht0).add ((he.1 t ht0).const_mul ε')).mono'
        (((measurable_const.div (meas_surv μY)).mul (((Real.measurable_log.comp
          (measurable_id.div_const t)).sub_const γ₁).pow_const 2)).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun z (hz : t < z) ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (div_nonneg (surv_pos hrvY t).le (surv_pos hrvY z).le) (sq_nonneg _))]
      exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp (abs_le.mp (hpt z hz)).2)
        (sq_nonneg _)).trans_eq (by dsimp only [Pi.add_apply]; ring)
    have herr_bd : (S_X t)⁻¹ * ∫ z in Ioi t, (z / t) ^ (1 / γ₂ + δ) * g z ∂μX ≤ B₂ := by
      have hdist := hT₂ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
      rw [Real.dist_eq] at hdist
      dsimp only [B₂]; linarith [(abs_lt.mp hdist).2, le_abs_self (L (1 / γ₂ + δ))]
    have hnorm_le : ‖∫ z in Ioi t, ((S_Y t / S_Y z) * g z - (z / t) ^ (1 / γ₂) * g z) ∂μX‖ ≤
        ε' * ∫ z in Ioi t, (z / t) ^ (1 / γ₂ + δ) * g z ∂μX := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (h_int_SY.sub (hm.1 t ht0)).norm ((he.1 t ht0).const_mul ε') measurableSet_Ioi
        fun z hz ↦ ?_)
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.log (z / t) - γ₁))]
      exact (mul_le_mul_of_nonneg_right (hpt z hz) (sq_nonneg _)).trans_eq (by ring)
    have hdiff_le : |(S_X t)⁻¹ * ∫ z in Ioi t, (S_Y t / S_Y z) * g z ∂μX -
        (S_X t)⁻¹ * ∫ z in Ioi t, (z / t) ^ (1 / γ₂) * g z ∂μX| ≤ ε / 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hSt_pos),
        ← integral_sub h_int_SY (hm.1 t ht0), ← Real.norm_eq_abs]
      exact ((mul_le_mul_of_nonneg_left hnorm_le (inv_pos.mpr hSt_pos).le).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_left herr_bd hε'.le).trans_eq
          (by dsimp only [ε']; field_simp [hB₂.ne']))
    have hmain_lt := hT₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
    rw [Real.dist_eq] at hmain_lt ⊢
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt hdiff_le hmain_lt).trans_eq
      (add_halves ε))
  have hprod_id : (harmonicTailIndex γ₁ γ₂ / γ₁) * L (1 / γ₂) = asymptoticVariance γ₁ γ₂ := by
    have hsum := (add_pos hγ₁ hγ₂).ne'; have hdiff := (sub_pos.mpr hγ₂_lt).ne'
    dsimp only [L]; rw [asymptoticVariance_apply, harmonicTailIndex_apply]
    field_simp [hγ₁.ne', hγ₂.ne', hsum, hdiff]; ring
  refine (hprod_id ▸ (h1.mul h2)).congr' ?_
  filter_upwards [(tendsto_cdf_atTop μX).eventually (lt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0 : ℝ)] with t hct _
  have hStX := surv_pos hrvX t; have hStY := surv_pos hrvY t
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  have h_sq_eq : ∫ z, (cor1Influence μX μY γ₁ t z) ^ 2 ∂(observedXLaw μX μY) =
      truncationProb μX μY * ∫ z in Ioi t, (S_Y z)⁻¹ * (Real.log (z / t) - γ₁) ^ 2 ∂μX := by
    rw [show (fun z ↦ (cor1Influence μX μY γ₁ t z) ^ 2) = (Ioi t).indicator (fun z ↦
          (cdf μX z / C z) * ((cdf μX z / C z) * (Real.log (z / t) - γ₁) ^ 2)) by
        ext z; simp only [cor1Influence_apply, Set.indicator_apply, Set.mem_Ioi]
        split_ifs <;> ring,
      integral_indicator measurableSet_Ioi, setIntegral_observedXLaw_mul_cdf_div_riskSetProb
        hX0 hY0 hp hct (fun z _ ↦ surv_pos hrvY z)
        (φ := fun z : ℝ ↦ (cdf μX z / C z) * (Real.log (z / t) - γ₁) ^ 2)
        (((monotone_cdf μX).measurable.div (meas_risk μX μY hX0 hY0)).mul
          (((Real.measurable_log.comp (measurable_id.div_const t)).sub_const γ₁).pow_const 2)),
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun z (hz : t < z) ↦ by
      rw [cdf_div_risk hX0 hY0 hp (lt_of_lt_of_le hct (monotone_cdf μX hz.le)) (surv_pos hrvY z)]
      ring
  have hpull : ∫ z in Ioi t, (S_Y t / S_Y z) * (Real.log (z / t) - γ₁) ^ 2 ∂μX =
      S_Y t * ∫ z in Ioi t, (S_Y z)⁻¹ * (Real.log (z / t) - γ₁) ^ 2 ∂μX := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [h_sq_eq, hpull]; dsimp only [S_X, S_Y]; field_simp [hStX.ne', hStY.ne']

/-! ### 5. Lyapunov $(2 + \delta)$-Moment Bound (`Part C`) -/

/-- Lyapunov $(2 + \delta)$-moment bound for `cor1Influence μX μY γ₁ t` with
$\delta = \min(1, (\gamma_2 / \gamma_1 - 1) / 2)$. -/
theorem lyapunov_moment_bound_cor1Influence {μX μY : Measure ℝ} {γ₁ γ₂ : ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hγ₁ : 0 < γ₁) (hγ₂_lt : γ₁ < γ₂)
    (hrvX : IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁))
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    let δ : ℝ := min 1 ((γ₂ / γ₁ - 1) / 2)
    ∃ K > 0, ∀ᶠ t in atTop,
      Integrable (fun z ↦ |cor1Influence μX μY γ₁ t z| ^ (2 + δ)) (observedXLaw μX μY) ∧
        ∫ z, |cor1Influence μX μY γ₁ t z| ^ (2 + δ) ∂(observedXLaw μX μY) ≤
          K * (survivalFun (cdf μX) t /
            riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) t ^ (1 + δ)) := by
  intro δ; have hγ₂ : 0 < γ₂ := hγ₁.trans hγ₂_lt
  have hδ : 0 < δ :=
    lt_min zero_lt_one (div_pos (sub_pos.mpr ((one_lt_div hγ₁).mpr hγ₂_lt)) two_pos)
  have hratio_lt : (1 + δ) / γ₂ < 1 / γ₁ := by
    rw [div_lt_div_iff₀ hγ₂ hγ₁, one_mul]
    exact (lt_div_iff₀ hγ₁).mp
      (by linarith [min_le_right 1 ((γ₂ / γ₁ - 1) / 2), (one_lt_div hγ₁).mpr hγ₂_lt])
  let ε₁ : ℝ := (1 / γ₁ - (1 + δ) / γ₂) / 4; have hε₁ : 0 < ε₁ := by dsimp only [ε₁]; linarith
  let α : ℝ := (1 + δ) / γ₂ + 2 * ε₁; have hα1 : α < 1 / γ₁ := by dsimp only [α, ε₁]; linarith
  let η : ℝ := ε₁ / (2 + δ); have hη : 0 < η := div_pos hε₁ (by positivity)
  let C₁ : ℝ := (η⁻¹ + γ₁) ^ (2 + δ)
  have hp := truncationProb_pos_of_isRegularlyVarying (μX := μX) ‹_› ‹_› hrvY
  obtain ⟨A_Y, hAY, T_Y, _, _, hpotY⟩ := (surv_inv_rv hrvY).hasPotterBound
    (meas_surv μY).inv (ε₁ / (1 + δ)) (div_pos hε₁ (by positivity))
  have hm := tendsto_inv_surv_mul_setIntegral_rpow hγ₁ (by positivity) hα1 hrvX
  let M₁ : ℝ := (1 / γ₁) / (1 / γ₁ - α) + 1; have hM₁ : 0 < M₁ := by positivity
  let K : ℝ := A_Y ^ (1 + δ) * C₁ * M₁
  have hK : 0 < K := mul_pos (mul_pos (Real.rpow_pos_of_pos hAY _)
    (Real.rpow_pos_of_pos (by positivity) _)) hM₁
  refine ⟨K, hK, ?_⟩
  filter_upwards [(tendsto_cdf_atTop μX).eventually (lt_mem_nhds zero_lt_one),
    eventually_ge_atTop (max T_Y 1),
    hm.2.eventually (gt_mem_nhds (lt_add_one ((1 / γ₁) / (1 / γ₁ - α))))]
    with t hct ht h_int_bd
  have ht_TY := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  have hStX := surv_pos hrvX t; have hStY := surv_pos hrvY t
  let C := riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)
  have hCt_pos : 0 < C t := risk_pos hX0 hY0 hp hct hStY
  let φ : ℝ → ℝ := fun z ↦ (cdf μX z / C z) ^ (1 + δ) * |Real.log (z / t) - γ₁| ^ (2 + δ)
  have hφ_m : Measurable φ :=
    (((monotone_cdf μX).measurable.div (meas_risk μX μY hX0 hY0)).pow_const _).mul
      ((continuous_abs.measurable.comp ((Real.measurable_log.comp
        (measurable_id.div_const t)).sub_const γ₁)).pow_const _)
  have hind : (fun z ↦ |cor1Influence μX μY γ₁ t z| ^ (2 + δ)) =
      (Ioi t).indicator (fun z ↦ (cdf μX z / C z) * φ z) := by
    ext z; simp only [cor1Influence_apply, Set.indicator_apply, Set.mem_Ioi]; split_ifs with hz
    · have hcz := lt_of_lt_of_le hct (monotone_cdf μX hz.le)
      have hCz := risk_pos hX0 hY0 hp hcz (surv_pos hrvY z)
      have hsp : (cdf μX z / C z) ^ (2 + δ) = (cdf μX z / C z) * (cdf μX z / C z) ^ (1 + δ) := by
        rw [show (2 + δ : ℝ) = 1 + (1 + δ) by ring, Real.rpow_add (div_pos hcz hCz),
          Real.rpow_one]
      rw [abs_mul, abs_of_nonneg (div_nonneg hcz.le hCz.le),
        Real.mul_rpow (div_nonneg hcz.le hCz.le) (abs_nonneg _), hsp]; dsimp only [φ]; ring
    · rw [abs_zero, Real.zero_rpow (by linarith)]
  have hpt : ∀ z ∈ Ioi t, 0 ≤ φ z ∧
      φ z ≤ K / M₁ * (C t)⁻¹ ^ (1 + δ) * (z / t) ^ α := fun z (hz : t < z) ↦ by
    have hcz := lt_of_lt_of_le hct (monotone_cdf μX hz.le)
    have hCz := risk_pos hX0 hY0 hp hcz (surv_pos hrvY z)
    have hzt_ge : 1 ≤ z / t := (one_le_div ht_pos).mpr hz.le
    have hzt_pos : 0 < z / t := zero_lt_one.trans_le hzt_ge
    have hpz := hpotY t ht_TY z (ht_TY.trans hz.le)
    rw [max_rpow_eq_of_one_le hzt_ge (div_pos hε₁ (by positivity)), mul_assoc,
      ← Real.rpow_add hzt_pos] at hpz
    have hCt_inv : truncationProb μX μY * (survivalFun (cdf μY) t)⁻¹ ≤ (C t)⁻¹ := by
      have hle : truncationProb μX μY * C t ≤ survivalFun (cdf μY) t := by
        dsimp only [C]; rw [riskSetProb_eq_mul_survivalFun hX0 hY0 t, mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ hp.ne', one_mul]
        exact mul_le_of_le_one_left hStY.le (cdf_le_one μX t)
      have h1 := mul_le_mul_of_nonneg_left ((inv_le_inv₀ hStY (mul_pos hp hCt_pos)).mpr hle) hp.le
      rwa [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h1
    have hSY_rpow : (cdf μX z / C z) ^ (1 + δ) ≤
        A_Y ^ (1 + δ) * (C t)⁻¹ ^ (1 + δ) * (z / t) ^ ((1 + δ) / γ₂ + ε₁) := by
      have hbd1 : cdf μX z / C z ≤ A_Y * (C t)⁻¹ * (z / t) ^ (1 / γ₂ + ε₁ / (1 + δ)) := by
        rw [cdf_div_risk hX0 hY0 hp hcz (surv_pos hrvY z)]
        exact ((mul_le_mul_of_nonneg_left ((div_le_iff₀ (inv_pos.mpr hStY)).mp hpz)
          hp.le).trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hCt_inv
          (mul_nonneg hAY.le (Real.rpow_nonneg hzt_pos.le _))).trans_eq (by ring))
      have hpow := Real.rpow_le_rpow (div_nonneg hcz.le hCz.le) hbd1 (by positivity : 0 ≤ 1 + δ)
      rw [Real.mul_rpow (mul_nonneg hAY.le (inv_pos.mpr hCt_pos).le)
          (Real.rpow_nonneg hzt_pos.le _), Real.mul_rpow hAY.le (inv_pos.mpr hCt_pos).le,
        ← Real.rpow_mul hzt_pos.le] at hpow
      refine hpow.trans_eq ?_; congr 2; field_simp [(by positivity : 1 + δ ≠ 0)]
    have hlog_bd : |Real.log (z / t) - γ₁| ^ (2 + δ) ≤ C₁ * (z / t) ^ ε₁ := by
      have habs_le : |Real.log (z / t) - γ₁| ≤ (η⁻¹ + γ₁) * (z / t) ^ η := (abs_sub _ _).trans
        (by rw [abs_of_nonneg (Real.log_nonneg hzt_ge), abs_of_pos hγ₁]
            nlinarith [log_le_inv_mul_rpow hη hzt_pos.le, Real.one_le_rpow hzt_ge hη.le])
      have hpow := Real.rpow_le_rpow (abs_nonneg _) habs_le (by positivity : 0 ≤ 2 + δ)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hzt_pos.le _),
        ← Real.rpow_mul hzt_pos.le] at hpow
      refine hpow.trans_eq ?_; dsimp only [C₁, η]; congr 2
      field_simp [(by positivity : 2 + δ ≠ 0)]
    refine ⟨mul_nonneg (Real.rpow_nonneg (div_nonneg hcz.le hCz.le) _)
      (Real.rpow_nonneg (abs_nonneg _) _), (mul_le_mul hSY_rpow hlog_bd
        (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)).trans_eq ?_⟩
    rw [show (z / t) ^ α = (z / t) ^ ((1 + δ) / γ₂ + ε₁) * (z / t) ^ ε₁ by
      rw [← Real.rpow_add hzt_pos]; congr 1; dsimp only [α]; ring]
    dsimp only [K]; field_simp [hM₁.ne']
  have hφ_int : IntegrableOn φ (Ioi t) μX :=
    ((hm.1 t ht_pos).const_mul (K / M₁ * (C t)⁻¹ ^ (1 + δ))).mono' hφ_m.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpt z hz).1]; exact (hpt z hz).2)
  refine ⟨by rwa [hind, integrable_indicator_iff measurableSet_Ioi,
      integrableOn_observedXLaw_mul_cdf_div_riskSetProb_iff hX0 hY0 hp hct
        (fun z _ ↦ surv_pos hrvY z) hφ_m], ?_⟩
  rw [hind, integral_indicator measurableSet_Ioi, setIntegral_observedXLaw_mul_cdf_div_riskSetProb
    hX0 hY0 hp hct (fun z _ ↦ surv_pos hrvY z) hφ_m]
  have hmono := (setIntegral_mono_on hφ_int
    ((hm.1 t ht_pos).const_mul (K / M₁ * (C t)⁻¹ ^ (1 + δ))) measurableSet_Ioi fun z hz ↦
    (hpt z hz).2).trans_eq (integral_const_mul _ _)
  have h_rpow_le : ∫ z in Ioi t, (z / t) ^ α ∂μX ≤ M₁ * survivalFun (cdf μX) t := by
    have h1 := mul_le_mul_of_nonneg_left h_int_bd.le hStX.le
    rwa [mul_inv_cancel_left₀ hStX.ne', mul_comm (survivalFun (cdf μX) t) M₁] at h1
  exact hmono.trans ((mul_le_mul_of_nonneg_left h_rpow_le
    (mul_nonneg (div_nonneg hK.le hM₁.le) (Real.rpow_nonneg (inv_pos.mpr hCt_pos).le _))).trans_eq
    (by rw [Real.inv_rpow hCt_pos.le]; dsimp only [C]; field_simp [hM₁.ne', hCt_pos.ne']))

end Papers.arxiv_1507_01548
