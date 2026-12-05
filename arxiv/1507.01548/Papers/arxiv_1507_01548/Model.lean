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

public import Papers.arxiv_1507_01548.Defs
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.BrownianMotion.Bridge
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Random Right-Truncation Model, Hazard Identities, and Remarks 1–3

This module formalizes Section 1 and Remarks 1–3 of Benchaira, Meraghni, and Necir
(`arXiv:1507.01548`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
regular-variation tail positivity and positive observation probability $p = \mathbf{P}(\mathbf{X}
\le \mathbf{Y})$, the conditional joint law and observed marginal laws under random
right-truncation, the risk-set and cumulative-hazard identities (`(\ref{FbarGbar})`, `(\ref{C})`,
`(\ref{int})`, `(\ref{df})`), empirical risk-set positivity, and Remarks 1–3 on the complete-data
limits ($\gamma_2 \to \infty$ and $\mathbf{X}_i \le \mathbf{Y}_j$).

## Main declarations

- `Papers.arxiv_1507_01548.survivalFun_cdf_pos_of_isRegularlyVarying`,
  `Papers.arxiv_1507_01548.truncationProb_pos_of_isRegularlyVarying`: tail positivity and
  positivity of the observation probability $p$.
- `Papers.arxiv_1507_01548.truncatedLaw`, `Papers.arxiv_1507_01548.observedXLaw`,
  `Papers.arxiv_1507_01548.observedYLaw`,
  `Papers.arxiv_1507_01548.cdf_observedXLaw_eq`,
  `Papers.arxiv_1507_01548.survivalFun_observedXLaw_eq`,
  `Papers.arxiv_1507_01548.cdf_observedYLaw_eq`,
  `Papers.arxiv_1507_01548.survivalFun_observedYLaw_eq`: conditional joint and observed marginal
  laws and their distribution and survival representations.
- `Papers.arxiv_1507_01548.riskSetProb_eq_mul_survivalFun`,
  `Papers.arxiv_1507_01548.truncatedLaw_Iic_prod_Ici_eq_riskSetProb`,
  `Papers.arxiv_1507_01548.observedXLaw_eq_withDensity`,
  `Papers.arxiv_1507_01548.withDensity_riskSetProb_eq_withDensity_cdf`,
  `Papers.arxiv_1507_01548.cumHazard_eq_neg_log_cdf`,
  `Papers.arxiv_1507_01548.cdf_eq_exp_neg_cumHazard`: risk-set identity, differential relation
  $C(x) d\mathbf{F}(x) = \mathbf{F}(x) dF(x)$, and reverse cumulative hazard representation.
- `Papers.arxiv_1507_01548.n_mul_empiricalRiskSet_ge_one`,
  `Papers.arxiv_1507_01548.empiricalRiskSet_pos`,
  `Papers.arxiv_1507_01548.remark1_limitingGaussianProcess_tendsto_of_bound`,
  `Papers.arxiv_1507_01548.remark1_limitingGaussianProcess_tendstoInMeasure`,
  `Papers.arxiv_1507_01548.remark2_complete_data_empiricalRiskSet_eq`,
  `Papers.arxiv_1507_01548.one_sub_empiricalCdf_orderedSample`,
  `Papers.arxiv_1507_01548.remark3_asymptoticVariance_tendsto`: empirical risk-set positivity
  and Remarks 2.1, 3.1, and 3.2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1507.01548`):
- Section 1 (`main.tex:120-255`, equations `(\ref{FbarGbar})`, `(\ref{int})`, `(\ref{C})`,
  `(\ref{df})`): positivity, conditional laws, risk-set and hazard identities.
- Remark 2.1 (`main.tex:359-373`): limit $\gamma_2 \to \infty$ of the limiting Gaussian process.
- Remark 3.1 (`main.tex:254, 427-431`): complete-data identity for $C_n$ and $F_n$.
- Remark 3.2 (`main.tex:469-477`): limit $\gamma_2 \to \infty$ of $\sigma^2$.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1507_01548

/-! ### 1. Regular-Variation Tail Positivity and Observation Probability -/

/-- A probability measure whose survival function $\overline{F} = 1 - F$ is regularly varying at
$+\infty$ has strictly positive survival probability everywhere on $\mathbb{R}$. -/
theorem survivalFun_cdf_pos_of_isRegularlyVarying {μ : Measure ℝ} {ρ : ℝ}
    (_hμ : IsProbabilityMeasure μ) (hrv : IsRegularlyVarying (survivalFun (cdf μ)) ρ)
    (x : ℝ) : 0 < survivalFun (cdf μ) x := by
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.mp hrv.eventually_pos
  have hle : x ≤ max x z₀ := le_max_left x z₀
  have hz : 0 < survivalFun (cdf μ) (max x z₀) := hz₀ (max x z₀) (le_max_right x z₀)
  have hc : cdf μ x ≤ cdf μ (max x z₀) := monotone_cdf μ hle
  rw [survivalFun_apply] at hz ⊢
  linarith

/-- If $\overline{\mathbf{G}}$ is regularly varying at $+\infty$, then the unconditional
observation probability $p = \mathbf{P}(\mathbf{X} \le \mathbf{Y})$ is strictly positive. -/
theorem truncationProb_pos_of_isRegularlyVarying {μX μY : Measure ℝ} {γ₂ : ℝ}
    (hX : IsProbabilityMeasure μX) (hY : IsProbabilityMeasure μY)
    (hrvY : IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂)) :
    0 < truncationProb μX μY := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop (μ := μX)).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hXM : 0 < μX.real (Iic M) := by
    rw [← cdf_eq_real]
    linarith [hM M le_rfl]
  have hYM : 0 < μY.real (Ioi M) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_apply]
    exact survivalFun_cdf_pos_of_isRegularlyVarying hY hrvY M
  have hsub : Iic M ×ˢ Ioi M ⊆ {q : ℝ × ℝ | q.1 ≤ q.2} := by
    intro q hq
    exact le_trans hq.1 (le_of_lt hq.2)
  have hprod_pos : 0 < (μX.prod μY).real (Iic M ×ˢ Ioi M) := by
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_pos hXM hYM
  rw [truncationProb_def]
  exact lt_of_lt_of_le hprod_pos (measureReal_mono hsub)

/-! ### 2. Truncated Joint Law and Observed Marginal Distributions -/

private lemma measurableSet_le_prod : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
  (isClosed_le continuous_fst continuous_snd).measurableSet

private lemma integrable_cdf (μ ν : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (cdf ν) μ := by
  refine Integrable.of_mem_Icc (0 : ℝ) 1
    (monotone_cdf ν).measurable.aemeasurable
    (Eventually.of_forall fun z ↦ ⟨cdf_nonneg ν z, cdf_le_one ν z⟩)

private lemma integrable_survivalFun_cdf (μ ν : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (survivalFun (cdf ν)) μ := by
  rw [survivalFun_def]
  exact (integrable_const (1 : ℝ)).sub (integrable_cdf μ ν)

private lemma survivalFun_cdf_nonneg (μ : Measure ℝ) (z : ℝ) :
    0 ≤ survivalFun (cdf μ) z := by
  rw [survivalFun_apply]
  exact sub_nonneg.mpr (cdf_le_one μ z)

private lemma measurable_survivalFun_cdf (μ : Measure ℝ) :
    Measurable (survivalFun (cdf μ)) := by
  rw [survivalFun_def]
  exact measurable_const.sub (monotone_cdf μ).measurable

private lemma prod_le_eq_ofReal_truncationProb (μX μY : Measure ℝ)
    [IsFiniteMeasure μX] [IsFiniteMeasure μY] :
    (μX.prod μY) {q : ℝ × ℝ | q.1 ≤ q.2} = ENNReal.ofReal (truncationProb μX μY) := by
  rw [truncationProb_def, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma measure_Ici_eq_ofReal_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (z : ℝ) :
    μ (Ici z) = ENNReal.ofReal (survivalFun (cdf μ) z) := by
  rw [measure_congr (Ioi_ae_eq_Ici (μ := μ) (a := z)).symm,
    ← ENNReal.ofReal_toReal (measure_ne_top μ (Ioi z)), ← Measure.real_def,
    Measure.measureReal_Ioi_eq_one_sub_cdf, survivalFun_apply]

private lemma lintegral_Iic_sub_prod {μX μY : Measure ℝ}
    [IsProbabilityMeasure μY] [NullSingletonClass μY] (s : Set ℝ) (hs : MeasurableSet s) :
    (μX.prod μY) ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ s ×ˢ univ) =
      ∫⁻ z in s, ENNReal.ofReal (survivalFun (cdf μY) z) ∂μX := by
  have hmeas : MeasurableSet ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ s ×ˢ univ) :=
    measurableSet_le_prod.inter (hs.prod MeasurableSet.univ)
  rw [Measure.prod_apply hmeas]
  have hfun : (fun z ↦ μY (Prod.mk z ⁻¹' ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ s ×ˢ univ))) =
      s.indicator (fun z ↦ ENNReal.ofReal (survivalFun (cdf μY) z)) := by
    ext z
    by_cases hz : z ∈ s
    · have hpre : Prod.mk z ⁻¹' ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ s ×ˢ univ) = Ici z := by
        ext y; simp [hz]
      rw [hpre, Set.indicator_of_mem hz, measure_Ici_eq_ofReal_survivalFun]
    · have hpre : Prod.mk z ⁻¹' ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ s ×ˢ univ) = ∅ := by
        ext y; simp [hz]
      rw [hpre, Set.indicator_of_notMem hz, measure_empty]
  rw [hfun, lintegral_indicator hs]

private lemma lintegral_Iic_sub_prod_snd {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (s : Set ℝ) (hs : MeasurableSet s) :
    (μX.prod μY) ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ univ ×ˢ s) =
      ∫⁻ y in s, ENNReal.ofReal (cdf μX y) ∂μY := by
  have hmeas : MeasurableSet ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ univ ×ˢ s) :=
    measurableSet_le_prod.inter (MeasurableSet.univ.prod hs)
  rw [Measure.prod_apply_symm hmeas]
  have hfun : (fun y ↦ μX ((fun x ↦ (x, y)) ⁻¹' ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ univ ×ˢ s))) =
      s.indicator (fun y ↦ ENNReal.ofReal (cdf μX y)) := by
    ext y
    by_cases hy : y ∈ s
    · have hpre : (fun x ↦ (x, y)) ⁻¹' ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ univ ×ˢ s) = Iic y := by
        ext x; simp [hy]
      rw [hpre, Set.indicator_of_mem hy, ofReal_cdf]
    · have hpre : (fun x ↦ (x, y)) ⁻¹' ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ univ ×ˢ s) = ∅ := by
        ext x; simp [hy]
      rw [hpre, Set.indicator_of_notMem hy, measure_empty]
  rw [hfun, lintegral_indicator hs]

/-- Conditional joint distribution of $(\mathbf{X}, \mathbf{Y})$ given
$\mathbf{X} \le \mathbf{Y}$. -/
noncomputable def truncatedLaw (μX μY : Measure ℝ) : Measure (ℝ × ℝ) :=
  cond (μX.prod μY) {q : ℝ × ℝ | q.1 ≤ q.2}

/-- Definitional unfolding of `truncatedLaw`. -/
lemma truncatedLaw_def (μX μY : Measure ℝ) :
    truncatedLaw μX μY = cond (μX.prod μY) {q : ℝ × ℝ | q.1 ≤ q.2} := by
  rfl

/-- Marginal distribution of the observed variable $X$ under random right-truncation. -/
noncomputable def observedXLaw (μX μY : Measure ℝ) : Measure ℝ :=
  (truncatedLaw μX μY).map Prod.fst

/-- Definitional unfolding of `observedXLaw`. -/
lemma observedXLaw_def (μX μY : Measure ℝ) :
    observedXLaw μX μY = (truncatedLaw μX μY).map Prod.fst := by
  rfl

/-- Marginal distribution of the observed truncation variable $Y$ under random
right-truncation. -/
noncomputable def observedYLaw (μX μY : Measure ℝ) : Measure ℝ :=
  (truncatedLaw μX μY).map Prod.snd

/-- Definitional unfolding of `observedYLaw`. -/
lemma observedYLaw_def (μX μY : Measure ℝ) :
    observedYLaw μX μY = (truncatedLaw μX μY).map Prod.snd := by
  rfl

/-- When $p > 0$, `truncatedLaw μX μY` is a probability measure. -/
theorem isProbabilityMeasure_truncatedLaw {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hp : 0 < truncationProb μX μY) : IsProbabilityMeasure (truncatedLaw μX μY) := by
  rw [truncatedLaw_def]
  refine cond_isProbabilityMeasure ?_
  intro h0
  rw [truncationProb_def, Measure.real_def, h0, ENNReal.toReal_zero] at hp
  exact lt_irrefl 0 hp

/-- When $p > 0$, `observedXLaw μX μY` is a probability measure. -/
theorem isProbabilityMeasure_observedXLaw {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hp : 0 < truncationProb μX μY) : IsProbabilityMeasure (observedXLaw μX μY) := by
  have := isProbabilityMeasure_truncatedLaw hp
  rw [observedXLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr this

/-- When $p > 0$, `observedYLaw μX μY` is a probability measure. -/
theorem isProbabilityMeasure_observedYLaw {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hp : 0 < truncationProb μX μY) : IsProbabilityMeasure (observedYLaw μX μY) := by
  have := isProbabilityMeasure_truncatedLaw hp
  rw [observedYLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr this

/-- If $\mu_X$ is atomless, then the observed marginal law `observedXLaw μX μY` is atomless. -/
theorem nullSingletonClass_observedXLaw {μX μY : Measure ℝ}
    [IsProbabilityMeasure μY] [NullSingletonClass μX] :
    NullSingletonClass (observedXLaw μX μY) := by
  refine ⟨fun x ↦ ?_⟩
  rw [observedXLaw_def, Measure.map_apply measurable_fst (measurableSet_singleton x),
    truncatedLaw_def]
  refine cond_absolutelyContinuous ?_
  have hpre : Prod.fst ⁻¹' ({x} : Set ℝ) = ({x} ×ˢ univ : Set (ℝ × ℝ)) := by ext q; simp
  rw [hpre, Measure.prod_prod, measure_singleton, zero_mul]

/-- If $\mu_Y$ is atomless, then the observed marginal law `observedYLaw μX μY` is atomless. -/
theorem nullSingletonClass_observedYLaw {μX μY : Measure ℝ}
    [IsProbabilityMeasure μY] [NullSingletonClass μY] :
    NullSingletonClass (observedYLaw μX μY) := by
  refine ⟨fun y ↦ ?_⟩
  rw [observedYLaw_def, Measure.map_apply measurable_snd (measurableSet_singleton y),
    truncatedLaw_def]
  refine cond_absolutelyContinuous ?_
  have hpre : Prod.snd ⁻¹' ({y} : Set ℝ) = (univ ×ˢ {y} : Set (ℝ × ℝ)) := by ext q; simp
  rw [hpre, Measure.prod_prod, measure_singleton, mul_zero]

/-- If $\mu_X((-\infty, 0]) = 0$, then `observedXLaw μX μY` assigns zero mass to
$(-\infty, 0]$. -/
theorem observedXLaw_Iic_zero {μX μY : Measure ℝ}
    [IsProbabilityMeasure μY] (hX0 : μX (Iic 0) = 0) :
    observedXLaw μX μY (Iic 0) = 0 := by
  rw [observedXLaw_def, Measure.map_apply measurable_fst measurableSet_Iic, truncatedLaw_def]
  refine cond_absolutelyContinuous ?_
  have hpre : Prod.fst ⁻¹' (Iic (0 : ℝ)) = (Iic 0 ×ˢ univ : Set (ℝ × ℝ)) := by ext q; simp
  rw [hpre, Measure.prod_prod, hX0, zero_mul]

/-- If $\mu_Y((-\infty, 0]) = 0$, then `observedYLaw μX μY` assigns zero mass to
$(-\infty, 0]$. -/
theorem observedYLaw_Iic_zero {μX μY : Measure ℝ}
    [IsProbabilityMeasure μY] (hY0 : μY (Iic 0) = 0) :
    observedYLaw μX μY (Iic 0) = 0 := by
  rw [observedYLaw_def, Measure.map_apply measurable_snd measurableSet_Iic, truncatedLaw_def]
  refine cond_absolutelyContinuous ?_
  have hpre : Prod.snd ⁻¹' (Iic (0 : ℝ)) = (univ ×ˢ Iic 0 : Set (ℝ × ℝ)) := by ext q; simp
  rw [hpre, Measure.prod_prod, hY0, mul_zero]

private lemma observedXLaw_real_apply {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hp : 0 < truncationProb μX μY) {s : Set ℝ} (hs : MeasurableSet s) :
    (observedXLaw μX μY).real s =
      (truncationProb μX μY)⁻¹ * ∫ z in s, survivalFun (cdf μY) z ∂μX := by
  rw [Measure.real_def, observedXLaw_def, Measure.map_apply measurable_fst hs, truncatedLaw_def]
  have hpre : Prod.fst ⁻¹' s = (s ×ˢ univ : Set (ℝ × ℝ)) := by ext q; simp
  rw [hpre, cond_apply measurableSet_le_prod, lintegral_Iic_sub_prod s hs]
  have hden := prod_le_eq_ofReal_truncationProb μX μY
  have hint : ∫⁻ z in s, ENNReal.ofReal (survivalFun (cdf μY) z) ∂μX =
      ENNReal.ofReal (∫ z in s, survivalFun (cdf μY) z ∂μX) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_survivalFun_cdf μX μY).integrableOn
      (Eventually.of_forall fun z ↦ survivalFun_cdf_nonneg μY z)).symm
  rw [hden, hint, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun z _ ↦ survivalFun_cdf_nonneg μY z)]

private lemma observedYLaw_real_apply {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (hp : 0 < truncationProb μX μY) {s : Set ℝ} (hs : MeasurableSet s) :
    (observedYLaw μX μY).real s = (truncationProb μX μY)⁻¹ * ∫ y in s, cdf μX y ∂μY := by
  rw [Measure.real_def, observedYLaw_def, Measure.map_apply measurable_snd hs, truncatedLaw_def]
  have hpre : Prod.snd ⁻¹' s = (univ ×ˢ s : Set (ℝ × ℝ)) := by ext q; simp
  rw [hpre, cond_apply measurableSet_le_prod, lintegral_Iic_sub_prod_snd s hs]
  have hden := prod_le_eq_ofReal_truncationProb μX μY
  have hint : ∫⁻ y in s, ENNReal.ofReal (cdf μX y) ∂μY =
      ENNReal.ofReal (∫ y in s, cdf μX y ∂μY) := by
    refine (ofReal_integral_eq_lintegral_ofReal (integrable_cdf μY μX).integrableOn ?_).symm
    exact Eventually.of_forall fun y ↦ cdf_nonneg μX y
  rw [hden, hint, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg hs fun y _ ↦ cdf_nonneg μX y

private lemma Iic_sdiff_Ioc_eq_Iic_zero {x : ℝ} (hx : 0 < x) :
    Iic x \ Ioc (0 : ℝ) x = Iic 0 := by
  ext z; constructor <;> intro hz
  · exact le_of_not_gt fun hz0 ↦ hz.2 ⟨hz0, hz.1⟩
  · exact ⟨le_trans hz hx.le, fun h ↦ not_le_of_gt h.1 hz⟩

private lemma setIntegral_Iic_eq_Ioc_of_Iic_zero {μ : Measure ℝ} (h0 : μ (Iic 0) = 0)
    (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ z in Iic x, f z ∂μ = ∫ z in Ioc 0 x, f z ∂μ :=
  setIntegral_congr_set <| ae_eq_set.mpr
    ⟨by rw [Iic_sdiff_Ioc_eq_Iic_zero hx, h0],
      by rw [Set.sdiff_eq_empty.mpr (fun _ (h : _ ∈ Ioc (0 : ℝ) x) ↦ h.2), measure_empty]⟩

private lemma measure_Ioc_zero_eq_ofReal_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iic 0) = 0) {z : ℝ} (hz : 0 < z) :
    μ (Ioc 0 z) = ENNReal.ofReal (cdf μ z) := by
  rw [ofReal_cdf]
  exact measure_eq_measure_of_null_sdiff (fun _ h ↦ h.2)
    (by rw [Iic_sdiff_Ioc_eq_Iic_zero hz, h0])

/-- Formula for the observed $X$-distribution function: $F(x) = p^{-1} \int_{(0, x]}
\overline{\mathbf{G}}(z)\, d\mathbf{F}(z)$. -/
theorem cdf_observedXLaw_eq {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hp : 0 < truncationProb μX μY) (x : ℝ) :
    cdf (observedXLaw μX μY) x = observedXCdf μX μY x := by
  have := isProbabilityMeasure_observedXLaw hp
  rw [cdf_eq_real, observedXLaw_real_apply hp measurableSet_Iic, observedXCdf_apply]
  rcases le_or_gt x 0 with hx | hx
  · have h0 : μX (Iic x) = 0 := measure_mono_null (Iic_subset_Iic.mpr hx) hX0
    have hIoc : Ioc (0 : ℝ) x = ∅ := Ioc_eq_empty (not_lt.mpr hx)
    rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure, hIoc, setIntegral_empty]
  · rw [setIntegral_Iic_eq_Ioc_of_Iic_zero hX0 _ hx]

/-- Formula `(\ref{FbarGbar})` for the observed $X$-survival function: $\overline{F}(x) =
p^{-1} \int_{(x, \infty)} \overline{\mathbf{G}}(z)\, d\mathbf{F}(z)$. -/
theorem survivalFun_observedXLaw_eq {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hp : 0 < truncationProb μX μY) (x : ℝ) :
    survivalFun (cdf (observedXLaw μX μY)) x = observedXSurvival μX μY x := by
  have := isProbabilityMeasure_observedXLaw hp
  rw [survivalFun_apply, ← Measure.measureReal_Ioi_eq_one_sub_cdf,
    observedXLaw_real_apply hp measurableSet_Ioi, observedXSurvival_apply]

/-- Formula for the observed $Y$-distribution function: $G(y) = p^{-1} \int_{(0, y]}
\mathbf{F}(z)\, d\mathbf{G}(z)$. -/
theorem cdf_observedYLaw_eq {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    (y : ℝ) : cdf (observedYLaw μX μY) y = observedYCdf μX μY y := by
  have := isProbabilityMeasure_observedYLaw hp
  rw [cdf_eq_real, observedYLaw_real_apply hp measurableSet_Iic, observedYCdf_apply]
  rcases le_or_gt y 0 with hy | hy
  · have h0 : μY (Iic y) = 0 := measure_mono_null (Iic_subset_Iic.mpr hy) hY0
    have hIoc : Ioc (0 : ℝ) y = ∅ := Ioc_eq_empty (not_lt.mpr hy)
    rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure, hIoc, setIntegral_empty]
  · rw [setIntegral_Iic_eq_Ioc_of_Iic_zero hY0 _ hy]

/-- Formula `(\ref{FbarGbar})` for the observed $Y$-survival function: $\overline{G}(y) =
p^{-1} \int_{(y, \infty)} \mathbf{F}(z)\, d\mathbf{G}(z)$. -/
theorem survivalFun_observedYLaw_eq {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (hp : 0 < truncationProb μX μY) (y : ℝ) :
    survivalFun (cdf (observedYLaw μX μY)) y = observedYSurvival μX μY y := by
  have := isProbabilityMeasure_observedYLaw hp
  rw [survivalFun_apply, ← Measure.measureReal_Ioi_eq_one_sub_cdf,
    observedYLaw_real_apply hp measurableSet_Ioi, observedYSurvival_apply]

/-- Sum identity $F(x) + \overline{F}(x) = 1$ for the observed $X$-marginal integrals. -/
theorem observedXCdf_add_observedXSurvival {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hp : 0 < truncationProb μX μY) (x : ℝ) :
    observedXCdf μX μY x + observedXSurvival μX μY x = 1 := by
  rw [← cdf_observedXLaw_eq hX0 hp x, ← survivalFun_observedXLaw_eq hp x, survivalFun_apply]
  ring

/-- Sum identity $G(y) + \overline{G}(y) = 1$ for the observed $Y$-marginal integrals. -/
theorem observedYCdf_add_observedYSurvival {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY)
    (y : ℝ) : observedYCdf μX μY y + observedYSurvival μX μY y = 1 := by
  rw [← cdf_observedYLaw_eq hY0 hp y, ← survivalFun_observedYLaw_eq hp y, survivalFun_apply]
  ring

/-! ### 3. Risk-Set and Cumulative-Hazard Identities -/

/-- Tonelli/Fubini factorization for the risk-set function:
$C(z) = F(z) - G(z) = p^{-1} \mathbf{F}(z) \overline{\mathbf{G}}(z)$. -/
theorem riskSetProb_eq_mul_survivalFun {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (z : ℝ) :
    riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z =
      (truncationProb μX μY)⁻¹ * cdf μX z * survivalFun (cdf μY) z := by
  rw [riskSetProb_apply, observedXCdf_apply, observedYCdf_apply]
  rcases le_or_gt z 0 with hz | hz
  · have hIoc : Ioc (0 : ℝ) z = ∅ := Ioc_eq_empty (not_lt.mpr hz)
    have hcz : cdf μX z = 0 := by
      rw [cdf_eq_real, Measure.real_def, measure_mono_null (Iic_subset_Iic.mpr hz) hX0,
        ENNReal.toReal_zero]
    simp only [hIoc, setIntegral_empty, mul_zero, sub_self, hcz, zero_mul]
  · have hXIoc : μX (Ioc 0 z) = ENNReal.ofReal (cdf μX z) :=
      measure_Ioc_zero_eq_ofReal_cdf hX0 hz
    have hYIoc : μY (Ioc 0 z) = ENNReal.ofReal (cdf μY z) :=
      measure_Ioc_zero_eq_ofReal_cdf hY0 hz
    let S₁ : Set (ℝ × ℝ) := {q ∈ Ioc (0 : ℝ) z ×ˢ Ioc (0 : ℝ) z | q.1 ≤ q.2}
    let S₂ : Set (ℝ × ℝ) := {q ∈ Ioc (0 : ℝ) z ×ˢ Ioc (0 : ℝ) z | q.2 < q.1}
    have hS_union : Ioc (0 : ℝ) z ×ˢ Ioc (0 : ℝ) z = S₁ ∪ S₂ := by
      ext q; simp only [S₁, S₂, mem_union, mem_ofPred_eq]
      constructor
      · intro hq
        rcases le_or_gt q.1 q.2 with h | h <;> [exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, h⟩]
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      intro q h1 h2
      exact not_le_of_gt h2.2 h1.2
    have hS₁_meas : MeasurableSet S₁ :=
      (measurableSet_Ioc.prod measurableSet_Ioc).inter measurableSet_le_prod
    have hS₂_meas : MeasurableSet S₂ :=
      (measurableSet_Ioc.prod measurableSet_Ioc).inter
        (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hprod_S₁ : (μX.prod μY) S₁ = ENNReal.ofReal (∫ y in Ioc 0 z, cdf μX y ∂μY) := by
      rw [Measure.prod_apply_symm hS₁_meas]
      have hfun : (fun y ↦ μX ((fun x ↦ (x, y)) ⁻¹' S₁)) =
          (Ioc (0 : ℝ) z).indicator (fun y ↦ ENNReal.ofReal (cdf μX y)) := by
        ext y
        by_cases hy : y ∈ Ioc (0 : ℝ) z
        · have hpre : (fun x ↦ (x, y)) ⁻¹' S₁ = Ioc 0 y := by
            ext x; simp only [S₁, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioc]
            exact ⟨fun ⟨⟨hx, _⟩, hxy⟩ ↦ ⟨hx.1, hxy⟩,
              fun ⟨hx0, hxy⟩ ↦ ⟨⟨⟨hx0, hxy.trans hy.2⟩, hy⟩, hxy⟩⟩
          rw [hpre, Set.indicator_of_mem hy, measure_Ioc_zero_eq_ofReal_cdf hX0 hy.1]
        · have hpre : (fun x ↦ (x, y)) ⁻¹' S₁ = ∅ := by
            ext x; simp only [S₁, mem_preimage, mem_ofPred_eq, mem_prod, mem_empty_iff_false,
              iff_false]
            intro h; exact hy h.1.2
          rw [hpre, Set.indicator_of_notMem hy, measure_empty]
      rw [hfun, lintegral_indicator measurableSet_Ioc]
      exact (ofReal_integral_eq_lintegral_ofReal (integrable_cdf μY μX).integrableOn
        (Eventually.of_forall fun _ ↦ cdf_nonneg μX _)).symm
    have hprod_S₂ : (μX.prod μY) S₂ = ENNReal.ofReal (∫ x in Ioc 0 z, cdf μY x ∂μX) := by
      rw [Measure.prod_apply hS₂_meas]
      have hfun : (fun x ↦ μY (Prod.mk x ⁻¹' S₂)) =
          (Ioc (0 : ℝ) z).indicator (fun x ↦ ENNReal.ofReal (cdf μY x)) := by
        ext x
        by_cases hx : x ∈ Ioc (0 : ℝ) z
        · have hpre : Prod.mk x ⁻¹' S₂ = Ioo 0 x := by
            ext y; simp only [S₂, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioc, mem_Ioo]
            exact ⟨fun ⟨⟨_, hy⟩, hyx⟩ ↦ ⟨hy.1, hyx⟩,
              fun ⟨hy0, hyx⟩ ↦ ⟨⟨hx, ⟨hy0, hyx.le.trans hx.2⟩⟩, hyx⟩⟩
          have hIoo_x : μY (Ioo 0 x) = ENNReal.ofReal (cdf μY x) := by
            rw [ofReal_cdf]
            have hdiff : Iic x \ Ioo (0 : ℝ) x ⊆ Iic 0 ∪ {x} := by
              intro t ht
              rcases le_or_gt t 0 with ht0 | ht0
              · exact Or.inl ht0
              · rcases lt_or_eq_of_le ht.1 with htx | rfl
                · exact absurd ⟨ht0, htx⟩ ht.2
                · exact Or.inr rfl
            have hnull : μY (Iic x \ Ioo (0 : ℝ) x) = 0 :=
              measure_mono_null hdiff (by rw [measure_union_null hY0 (measure_singleton x)])
            exact measure_eq_measure_of_null_sdiff (fun _ h ↦ h.2.le) hnull
          rw [hpre, Set.indicator_of_mem hx, hIoo_x]
        · have hpre : Prod.mk x ⁻¹' S₂ = ∅ := by
            ext y; simp only [S₂, mem_preimage, mem_ofPred_eq, mem_prod, mem_empty_iff_false,
              iff_false]
            intro h; exact hx h.1.1
          rw [hpre, Set.indicator_of_notMem hx, measure_empty]
      rw [hfun, lintegral_indicator measurableSet_Ioc]
      exact (ofReal_integral_eq_lintegral_ofReal (integrable_cdf μX μY).integrableOn
        (Eventually.of_forall fun _ ↦ cdf_nonneg μY _)).symm
    have hprod_tot : (μX.prod μY).real (Ioc (0 : ℝ) z ×ˢ Ioc (0 : ℝ) z) =
        cdf μX z * cdf μY z := by
      rw [Measure.real_def, Measure.prod_prod, hXIoc, hYIoc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (cdf_nonneg μX z), ENNReal.toReal_ofReal (cdf_nonneg μY z)]
    have hprod_split : (μX.prod μY).real (Ioc (0 : ℝ) z ×ˢ Ioc (0 : ℝ) z) =
        (∫ y in Ioc 0 z, cdf μX y ∂μY) + ∫ x in Ioc 0 z, cdf μY x ∂μX := by
      rw [Measure.real_def, hS_union, measure_union hS_disj hS₂_meas, hprod_S₁, hprod_S₂,
        ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ cdf_nonneg μX _),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ cdf_nonneg μY _)]
    have hsum : (∫ y in Ioc 0 z, cdf μX y ∂μY) + ∫ x in Ioc 0 z, cdf μY x ∂μX =
        cdf μX z * cdf μY z := hprod_split.symm.trans hprod_tot
    have hsurv_int : ∫ x in Ioc 0 z, survivalFun (cdf μY) x ∂μX =
        cdf μX z - ∫ x in Ioc 0 z, cdf μY x ∂μX := by
      simp only [survivalFun_def]
      rw [integral_sub (integrable_const (1 : ℝ)).integrableOn
        (integrable_cdf μX μY).integrableOn]
      have h1 : ∫ _ in Ioc (0 : ℝ) z, (1 : ℝ) ∂μX = cdf μX z := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hXIoc,
          ENNReal.toReal_ofReal (cdf_nonneg μX z)]
      rw [h1]
    rw [hsurv_int, survivalFun_apply]
    linear_combination -(truncationProb μX μY)⁻¹ * hsum

/-- Identity `(\ref{C})`: `(truncatedLaw μX μY).real (Iic z ×ˢ Ici z) = riskSetProb F G z`. -/
theorem truncatedLaw_Iic_prod_Ici_eq_riskSetProb {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY) (z : ℝ) :
    (truncatedLaw μX μY).real (Iic z ×ˢ Ici z) =
      riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z := by
  rw [riskSetProb_eq_mul_survivalFun hX0 hY0 z, Measure.real_def, truncatedLaw_def,
    cond_apply measurableSet_le_prod]
  have hinter : {q : ℝ × ℝ | q.1 ≤ q.2} ∩ Iic z ×ˢ Ici z = Iic z ×ˢ Ici z := by
    ext q; constructor
    · intro hq; exact hq.2
    · intro hq; exact ⟨le_trans hq.1 hq.2, hq⟩
  have hden := prod_le_eq_ofReal_truncationProb μX μY
  rw [hinter, hden, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
    Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← cdf_eq_real,
    Measure.real_def, measure_Ici_eq_ofReal_survivalFun, ENNReal.toReal_ofReal]
  · ring
  · exact survivalFun_cdf_nonneg μY z

/-- Radon–Nikodym density representation of `observedXLaw μX μY` with respect to $\mu_X$:
$dF(z) = p^{-1} \overline{\mathbf{G}}(z)\, d\mathbf{F}(z)$. -/
theorem observedXLaw_eq_withDensity {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hp : 0 < truncationProb μX μY) :
    observedXLaw μX μY =
      μX.withDensity
        (fun z ↦ ENNReal.ofReal ((truncationProb μX μY)⁻¹ * survivalFun (cdf μY) z)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [observedXLaw_def, Measure.map_apply measurable_fst hs, truncatedLaw_def]
  have hpre : Prod.fst ⁻¹' s = (s ×ˢ univ : Set (ℝ × ℝ)) := by ext q; simp
  rw [hpre, cond_apply measurableSet_le_prod, lintegral_Iic_sub_prod s hs]
  have hden := prod_le_eq_ofReal_truncationProb μX μY
  rw [hden, ← ENNReal.ofReal_inv_of_pos hp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    withDensity_apply _ hs]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]

/-- Differential relation `(\ref{df})`: $C(z)\, d\mathbf{F}(z) = \mathbf{F}(z)\, dF(z)$
expressed as an equality of `withDensity` measures. -/
theorem withDensity_riskSetProb_eq_withDensity_cdf {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μY]
    (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0) (hp : 0 < truncationProb μX μY) :
    μX.withDensity
        (fun z ↦ ENNReal.ofReal (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z)) =
      (observedXLaw μX μY).withDensity (fun z ↦ ENNReal.ofReal (cdf μX z)) := by
  have hm₁ : Measurable
      (fun z ↦ ENNReal.ofReal ((truncationProb μX μY)⁻¹ * survivalFun (cdf μY) z)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_survivalFun_cdf μY))
  have hm₂ : Measurable (fun z ↦ ENNReal.ofReal (cdf μX z)) :=
    ENNReal.measurable_ofReal.comp (monotone_cdf μX).measurable
  rw [observedXLaw_eq_withDensity hp, ← withDensity_mul μX hm₁ hm₂]
  congr 1
  ext z
  have hnonneg : 0 ≤ (truncationProb μX μY)⁻¹ * survivalFun (cdf μY) z :=
    mul_nonneg (inv_nonneg.mpr hp.le) (survivalFun_cdf_nonneg μY z)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hnonneg, riskSetProb_eq_mul_survivalFun hX0 hY0 z]
  congr 1
  ring

/-- Reverse cumulative hazard identity `(\ref{int})`:
$\Lambda(x) = \int_{(x, \infty)} C(z)^{-1}\, dF(z) = -\log \mathbf{F}(x)$. -/
theorem cumHazard_eq_neg_log_cdf {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μX]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) {x : ℝ} (hx : 0 < cdf μX x)
    (hsurv : ∀ z ≥ x, 0 < survivalFun (cdf μY) z) :
    cumHazard (observedXLaw μX μY)
      (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)) x = -Real.log (cdf μX x) := by
  rw [cumHazard_apply, observedXLaw_eq_withDensity hp]
  have hm : Measurable
      (fun z ↦ ENNReal.ofReal ((truncationProb μX μY)⁻¹ * survivalFun (cdf μY) z)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_survivalFun_cdf μY))
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
  have hcongr : ∫ z in Ioi x,
      (ENNReal.ofReal ((truncationProb μX μY)⁻¹ * survivalFun (cdf μY) z)).toReal •
        (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY) z)⁻¹ ∂μX =
      ∫ z in Ioi x, (cdf μX z)⁻¹ ∂μX := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hzx : x < z := hz
    have hcz_pos : 0 < cdf μX z := lt_of_lt_of_le hx (monotone_cdf μX hzx.le)
    have hsz_pos : 0 < survivalFun (cdf μY) z := hsurv z hzx.le
    have hnn : 0 ≤ (truncationProb μX μY)⁻¹ * survivalFun (cdf μY) z :=
      mul_nonneg (inv_nonneg.mpr hp.le) hsz_pos.le
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, riskSetProb_eq_mul_survivalFun hX0 hY0 z]
    field_simp [hp.ne', hcz_pos.ne', hsz_pos.ne']
  rw [hcongr]
  have hset_eq : Ioi x =ᵐ[μX] (cdf μX ⁻¹' Ioi (cdf μX x)) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : Ioi x \ (cdf μX ⁻¹' Ioi (cdf μX x)) ⊆
          {z | x < z ∧ cdf μX x = cdf μX z} := by
        intro z hz
        refine ⟨hz.1, ?_⟩
        have hle : cdf μX x ≤ cdf μX z := monotone_cdf μX hz.1.le
        have hge : cdf μX z ≤ cdf μX x := by
          simpa only [mem_preimage, mem_Ioi, not_lt] using hz.2
        exact le_antisymm hle hge
      exact measure_mono_null hsub (Measure.measure_plateau_eq_zero (ν := μX) (y := x))
    · have hsub : (cdf μX ⁻¹' Ioi (cdf μX x)) ⊆ Ioi x := by
        intro z hz
        by_contra hle
        exact not_le_of_gt hz (monotone_cdf μX (not_lt.mp hle))
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  rw [setIntegral_congr_set hset_eq]
  have hmap : ∫ z in cdf μX ⁻¹' Ioi (cdf μX x), (cdf μX z)⁻¹ ∂μX =
      ∫ u in Ioi (cdf μX x), u⁻¹ ∂(μX.map (cdf μX)) := by
    refine (setIntegral_map measurableSet_Ioi ?_
      (monotone_cdf μX).measurable.aemeasurable).symm
    exact measurable_id.inv.aestronglyMeasurable
  rw [hmap, Measure.cdf_map_eq_volume_restrict μX,
    Measure.restrict_restrict measurableSet_Ioi]
  have hinter : Ioi (cdf μX x) ∩ Icc (0 : ℝ) 1 = Ioc (cdf μX x) 1 := by
    ext u; constructor <;> intro hu
    · exact ⟨hu.1, hu.2.2⟩
    · exact ⟨hu.1, ⟨hx.le.trans hu.1.le, hu.2⟩⟩
  rw [hinter, ← intervalIntegral.integral_of_le (cdf_le_one μX x), integral_inv]
  · rw [one_div, Real.log_inv]
  · intro h0
    rw [Set.uIcc_of_le (cdf_le_one μX x)] at h0
    exact not_lt_of_ge h0.1 hx

/-- Exponential solution `main.tex:223`:
$\mathbf{F}(x) = \exp(-\Lambda(x))$. -/
theorem cdf_eq_exp_neg_cumHazard {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [NullSingletonClass μX]
    [NullSingletonClass μY] (hX0 : μX (Iic 0) = 0) (hY0 : μY (Iic 0) = 0)
    (hp : 0 < truncationProb μX μY) {x : ℝ} (hx : 0 < cdf μX x)
    (hsurv : ∀ z ≥ x, 0 < survivalFun (cdf μY) z) :
    cdf μX x = Real.exp (-cumHazard (observedXLaw μX μY)
      (riskSetProb (observedXCdf μX μY) (observedYCdf μX μY)) x) := by
  rw [cumHazard_eq_neg_log_cdf hX0 hY0 hp hx hsurv, neg_neg, Real.exp_log hx]

/-! ### 4. Empirical Risk-Set Positivity and Remarks 1–3 -/

/-- For every observed pair $X_i \le Y_i$ ($i < n$), $n C_n(X_i) \ge 1$. -/
theorem n_mul_empiricalRiskSet_ge_one {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n i : ℕ} {ω : Ω}
    (hi : i < n) (hXY : X i ω ≤ Y i ω) :
    1 ≤ (n : ℝ) * empiricalRiskSet X Y n (X i ω) ω := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [empiricalRiskSet_apply, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hi_mem : i ∈ Finset.range n := Finset.mem_range.mpr hi
  have hterm : (if X i ω ≤ X i ω ∧ X i ω ≤ Y i ω then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, hXY⟩ h
  calc (1 : ℝ) = if X i ω ≤ X i ω ∧ X i ω ≤ Y i ω then (1 : ℝ) else 0 := hterm.symm
    _ ≤ ∑ j ∈ Finset.range n, if X j ω ≤ X i ω ∧ X i ω ≤ Y j ω then (1 : ℝ) else 0 :=
      Finset.single_le_sum
        (f := fun j ↦ if X j ω ≤ X i ω ∧ X i ω ≤ Y j ω then (1 : ℝ) else 0)
        (fun j _ ↦ by split_ifs <;> norm_num) hi_mem

/-- For every observed pair $X_i \le Y_i$ ($i < n$), $C_n(X_i) > 0$. -/
theorem empiricalRiskSet_pos {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n i : ℕ} {ω : Ω}
    (hi : i < n) (hXY : X i ω ≤ Y i ω) :
    0 < empiricalRiskSet X Y n (X i ω) ω := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h1 : (0 : ℝ) < (n : ℝ) * empiricalRiskSet X Y n (X i ω) ω :=
    lt_of_lt_of_le zero_lt_one (n_mul_empiricalRiskSet_ge_one X Y hi hXY)
  exact pos_of_mul_pos_right h1 hn.le

private lemma harmonicTailIndex_pos {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    0 < harmonicTailIndex γ₁ γ₂ := by
  rw [harmonicTailIndex_apply]
  exact div_pos (mul_pos hγ₁ hγ₂) (add_pos hγ₁ hγ₂)

private lemma harmonicTailIndex_ge_half {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : γ₁ ≤ γ₂) :
    γ₁ / 2 ≤ harmonicTailIndex γ₁ γ₂ := by
  have hγ₂_pos : 0 < γ₂ := lt_of_lt_of_le hγ₁ hγ₂
  rw [harmonicTailIndex_apply, div_le_div_iff₀ zero_lt_two (add_pos hγ₁ hγ₂_pos)]
  nlinarith

private lemma harmonicTailIndex_div_le_third {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 2 * γ₁ ≤ γ₂) :
    harmonicTailIndex γ₁ γ₂ / γ₂ ≤ 1 / 3 := by
  have hγ₂_pos : 0 < γ₂ := by linarith
  rw [harmonicTailIndex_apply]
  have h1 : γ₁ * γ₂ / (γ₁ + γ₂) / γ₂ = γ₁ / (γ₁ + γ₂) := by field_simp [hγ₂_pos.ne']
  rw [h1, div_le_div_iff₀ (add_pos hγ₁ hγ₂_pos) (by norm_num : (0 : ℝ) < 3)]
  linarith

private lemma tendsto_harmonicTailIndex_atTop {γ₁ : ℝ} (hγ₁ : 0 < γ₁) :
    Tendsto (fun γ₂ : ℝ ↦ harmonicTailIndex γ₁ γ₂) atTop (𝓝 γ₁) := by
  have hdiv : Tendsto (fun γ₂ : ℝ ↦ γ₁ / γ₂) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun γ₂ : ℝ ↦ γ₁ / (γ₁ / γ₂ + 1)) atTop (𝓝 (γ₁ / (0 + 1))) :=
    tendsto_const_nhds.div (hdiv.add tendsto_const_nhds) (by norm_num)
  rw [zero_add, div_one] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun γ₂ hγ₂ ↦ ?_)
  dsimp only
  rw [harmonicTailIndex_apply]
  have hsum : γ₁ + γ₂ ≠ 0 := (add_pos hγ₁ hγ₂).ne'
  have hden : γ₁ / γ₂ + 1 ≠ 0 := (add_pos (div_pos hγ₁ hγ₂) zero_lt_one).ne'
  field_simp [hγ₂.ne', hsum, hden]

private lemma tendsto_harmonicTailIndex_div_atTop {γ₁ : ℝ} :
    Tendsto (fun γ₂ : ℝ ↦ harmonicTailIndex γ₁ γ₂ / γ₂) atTop (𝓝 0) := by
  have hlim : Tendsto (fun γ₂ : ℝ ↦ γ₁ / (γ₁ + γ₂)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
  refine hlim.congr' ((eventually_gt_atTop (max 0 (-γ₁))).mono fun γ₂ hγ₂ ↦ ?_)
  have hγ₂_pos : 0 < γ₂ := lt_of_le_of_lt (le_max_left 0 (-γ₁)) hγ₂
  have hsum : γ₁ + γ₂ ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 (-γ₁)) hγ₂]
  dsimp only
  rw [harmonicTailIndex_apply]
  field_simp [hγ₂_pos.ne', hsum]

private lemma tendsto_harmonicTailIndex_div_sum_atTop {γ₁ : ℝ} :
    Tendsto (fun γ₂ : ℝ ↦ harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun γ₂ : ℝ ↦ (γ₁ / (γ₁ + γ₂)) * (γ₂ / (γ₁ + γ₂))) atTop (𝓝 (0 * 1)) := by
    have h1 : Tendsto (fun γ₂ : ℝ ↦ γ₁ / (γ₁ + γ₂)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
    have h2 : Tendsto (fun γ₂ : ℝ ↦ 1 / (γ₁ / γ₂ + 1)) atTop (𝓝 (1 / (0 + 1))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds)
        (by norm_num)
    rw [zero_add, div_one] at h2
    have h2' : Tendsto (fun γ₂ : ℝ ↦ γ₂ / (γ₁ + γ₂)) atTop (𝓝 1) := by
      refine h2.congr' ((eventually_gt_atTop (max 0 (-γ₁))).mono fun γ₂ hγ₂ ↦ ?_)
      have hγ₂_pos : 0 < γ₂ := lt_of_le_of_lt (le_max_left 0 (-γ₁)) hγ₂
      have hsum : γ₁ + γ₂ ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 (-γ₁)) hγ₂]
      field_simp [hγ₂_pos.ne', hsum]
    exact h1.mul h2'
  rw [zero_mul] at hlim
  refine hlim.congr' ((eventually_gt_atTop (max 0 (-γ₁))).mono fun γ₂ hγ₂ ↦ ?_)
  dsimp only
  rw [harmonicTailIndex_apply]
  ring

private lemma tendsto_limitingGaussianProcess_first_term {Ω : Type*} {γ₁ x : ℝ}
    (hγ₁ : 0 < γ₁) (hx : 0 < x) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun t : ℝ≥0 ↦ W t ω)) :
    Tendsto (fun γ₂ : ℝ ↦
      (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹) *
        (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
          W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹))) ω - W 1 ω))
      atTop (𝓝 (W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - x ^ (-γ₁⁻¹) * W 1 ω)) := by
  have hγ : Tendsto (fun γ₂ : ℝ ↦ harmonicTailIndex γ₁ γ₂) atTop (𝓝 γ₁) :=
    tendsto_harmonicTailIndex_atTop hγ₁
  have hinv : Tendsto (fun γ₂ : ℝ ↦ (harmonicTailIndex γ₁ γ₂)⁻¹) atTop (𝓝 γ₁⁻¹) :=
    hγ.inv₀ hγ₁.ne'
  have hratio : Tendsto (fun γ₂ : ℝ ↦ harmonicTailIndex γ₁ γ₂ / γ₁) atTop (𝓝 1) := by
    simpa [div_self hγ₁.ne'] using hγ.div_const γ₁
  have hxp : Tendsto (fun γ₂ : ℝ ↦ x ^ (harmonicTailIndex γ₁ γ₂)⁻¹) atTop (𝓝 (x ^ γ₁⁻¹)) :=
    (Real.continuousAt_const_rpow hx.ne').tendsto.comp hinv
  have hxm : Tendsto (fun γ₂ : ℝ ↦ x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹)) atTop (𝓝 (x ^ (-γ₁⁻¹))) :=
    (Real.continuousAt_const_rpow hx.ne').tendsto.comp hinv.neg
  have hW : Tendsto (fun γ₂ : ℝ ↦ W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹))) ω)
      atTop (𝓝 (W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω)) :=
    (hcont.comp continuous_real_toNNReal).continuousAt.tendsto.comp hxm
  have hlim : Tendsto (fun γ₂ : ℝ ↦
      (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹) *
        (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
          W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹))) ω - W 1 ω))
      atTop (𝓝 (1 * x ^ (-γ₁⁻¹) * (x ^ γ₁⁻¹ * W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - W 1 ω))) :=
    (hratio.mul tendsto_const_nhds).mul ((hxp.mul hW).sub tendsto_const_nhds)
  have heq : 1 * x ^ (-γ₁⁻¹) * (x ^ γ₁⁻¹ * W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - W 1 ω) =
      W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - x ^ (-γ₁⁻¹) * W 1 ω := by
    rw [one_mul, mul_sub, ← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero,
      one_mul]
  rwa [heq] at hlim

/-- Remark 1 (`main.tex:359-373`), deterministic pathwise form: for a sample path
$W(\cdot, \omega)$ continuous on $\mathbb{R}_{\ge 0}$ and locally Hölder-bounded near $0$ on
$[0, \max(1, x^{-2/\gamma_1})]$, the limiting Gaussian process
$\mathbf{\Gamma}(x; \mathbf{W})$ converges as $\gamma_2 \to \infty$ to the complete-data limit
$W(x^{-1/\gamma_1}) - x^{-1/\gamma_1} W(1)$. -/
theorem remark1_limitingGaussianProcess_tendsto_of_bound {Ω : Type*} {γ₁ x : ℝ}
    (hγ₁ : 0 < γ₁) (hx : 0 < x) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun t : ℝ≥0 ↦ W t ω))
    (hbound : ∃ C ≥ (0 : ℝ), ∃ β > (0 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) (max 1 (x ^ (-2 * γ₁⁻¹))), |W (Real.toNNReal s) ω| ≤ C * s ^ β) :
    Tendsto (fun γ₂ : ℝ ↦ limitingGaussianProcess γ₁ γ₂ W x ω) atTop
      (𝓝 (W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - x ^ (-γ₁⁻¹) * W 1 ω)) := by
  obtain ⟨C, hC, β, hβ, hb⟩ := hbound
  have h1 := tendsto_limitingGaussianProcess_first_term hγ₁ hx hcont
  let M : ℝ := max 1 (x ^ (-2 * γ₁⁻¹))
  let M' : ℝ := max 1 (x ^ (2 * γ₁⁻¹))
  let K : ℝ := C * (M' * M ^ β + 1)
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_left 1 _)
  have hM'_nonneg : 0 ≤ M' := le_trans zero_le_one (le_max_left 1 _)
  have hK_nonneg : 0 ≤ K :=
    mul_nonneg hC (add_nonneg (mul_nonneg hM'_nonneg (Real.rpow_nonneg hM_nonneg β)) zero_le_one)
  have hint_bound : IntegrableOn (fun s : ℝ ↦ K * s ^ (β / 2 - 1)) (Ioc 0 1) volume := by
    have hr := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := β / 2 - 1) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hr
    exact hr.const_mul K
  let J : ℝ := ∫ s in Ioc (0 : ℝ) 1, K * s ^ (β / 2 - 1)
  have h2_bound : ∀ᶠ γ₂ : ℝ in atTop,
      ‖(harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) *
        ∫ s in Ioc (0 : ℝ) 1,
          s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) *
            (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
              W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹) * s)) ω -
              W (Real.toNNReal s) ω)‖ ≤
      |harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)| * x ^ (-γ₁⁻¹) * J := by
    filter_upwards [eventually_ge_atTop γ₁,
      tendsto_harmonicTailIndex_div_atTop (γ₁ := γ₁) |>.eventually (Iio_mem_nhds (half_pos hβ))]
      with γ₂ hγ₂_ge hα_lt
    set γ := harmonicTailIndex γ₁ γ₂
    have hγ₂_pos : 0 < γ₂ := lt_of_lt_of_le hγ₁ hγ₂_ge
    have hγ_pos : 0 < γ := harmonicTailIndex_pos hγ₁ hγ₂_pos
    have hγ_ge : γ₁ / 2 ≤ γ := harmonicTailIndex_ge_half hγ₁ hγ₂_ge
    have hγ_inv_le : γ⁻¹ ≤ 2 * γ₁⁻¹ := by
      rw [show 2 * γ₁⁻¹ = (γ₁ / 2)⁻¹ by ring]
      exact inv_anti₀ (half_pos hγ₁) hγ_ge
    have hxneg_le : x ^ (-γ⁻¹) ≤ M := by
      rcases le_or_gt x 1 with hx1 | hx1
      · refine le_trans ?_ (le_max_right 1 _)
        exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
      · refine le_trans ?_ (le_max_left 1 _)
        exact Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith [inv_pos.mpr hγ_pos])
    have hxpos_le : x ^ γ⁻¹ ≤ M' := by
      rcases le_or_gt x 1 with hx1 | hx1
      · refine le_trans ?_ (le_max_left 1 _)
        exact Real.rpow_le_one hx.le hx1 (inv_nonneg.mpr hγ_pos.le)
      · refine le_trans ?_ (le_max_right 1 _)
        exact Real.rpow_le_rpow_of_exponent_le hx1.le hγ_inv_le
    let f : ℝ → ℝ := fun s ↦
      s ^ (-γ / γ₂ - 1) *
        (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω - W (Real.toNNReal s) ω)
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hc : ContinuousOn f (Ioc (0 : ℝ) 1) := by
        dsimp only [f]
        refine (ContinuousOn.rpow_const continuousOn_id
          fun (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) ↦ Or.inl hs.1.ne').mul ?_
        refine ((continuous_const.mul (hcont.comp (continuous_real_toNNReal.comp
          (continuous_const.mul continuous_id)))).sub
          (hcont.comp continuous_real_toNNReal)).continuousOn
      exact hc.aestronglyMeasurable measurableSet_Ioc
    have hf_bound : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), ‖f s‖ ≤ K * s ^ (β / 2 - 1) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      have hs_pos : 0 < s := hs.1
      have hs_le : s ≤ 1 := hs.2
      have harg1 : x ^ (-γ⁻¹) * s ∈ Icc (0 : ℝ) M :=
        ⟨mul_nonneg (Real.rpow_nonneg hx.le _) hs_pos.le,
          by nlinarith [hxneg_le, Real.rpow_nonneg hx.le (-γ⁻¹)]⟩
      have harg2 : s ∈ Icc (0 : ℝ) M := ⟨hs_pos.le, hs_le.trans (le_max_left 1 _)⟩
      have hb1 : |W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω| ≤ C * (x ^ (-γ⁻¹) * s) ^ β := hb _ harg1
      have hb2 : |W (Real.toNNReal s) ω| ≤ C * s ^ β := hb _ harg2
      have hpow_le : s ^ (-γ / γ₂ - 1) ≤ s ^ (-β / 2 - 1) := by
        refine Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le ?_
        rw [neg_div, neg_div]
        linarith
      have hmul_pow : (x ^ (-γ⁻¹) * s) ^ β = (x ^ (-γ⁻¹)) ^ β * s ^ β :=
        Real.mul_rpow (Real.rpow_nonneg hx.le _) hs_pos.le
      have hxm_pow : (x ^ (-γ⁻¹)) ^ β ≤ M ^ β :=
        Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hxneg_le hβ.le
      have hdiff_le : |x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω - W (Real.toNNReal s) ω| ≤
          K * s ^ β := by
        calc |x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω - W (Real.toNNReal s) ω|
            ≤ |x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω| + |W (Real.toNNReal s) ω| :=
              abs_sub _ _
          _ = x ^ γ⁻¹ * |W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω| + |W (Real.toNNReal s) ω| := by
              rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
          _ ≤ x ^ γ⁻¹ * (C * (x ^ (-γ⁻¹) * s) ^ β) + C * s ^ β := by gcongr
          _ = C * (x ^ γ⁻¹ * (x ^ (-γ⁻¹)) ^ β + 1) * s ^ β := by rw [hmul_pow]; ring
          _ ≤ K * s ^ β := by
              dsimp only [K]
              gcongr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
      calc s ^ (-γ / γ₂ - 1) *
              |x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω - W (Real.toNNReal s) ω|
          ≤ s ^ (-β / 2 - 1) * (K * s ^ β) :=
            mul_le_mul hpow_le hdiff_le (abs_nonneg _) (Real.rpow_pos_of_pos hs_pos _).le
        _ = K * (s ^ (-β / 2 - 1) * s ^ β) := by ring
        _ = K * s ^ (β / 2 - 1) := by
            rw [← Real.rpow_add hs_pos]
            congr 2; ring
    have hf_int : IntegrableOn f (Ioc 0 1) volume :=
      hint_bound.mono' hf_meas hf_bound
    have hnorm_int : ‖∫ s in Ioc (0 : ℝ) 1, f s‖ ≤ J := by
      refine (norm_integral_le_integral_norm f).trans ?_
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hint_bound hf_bound
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx (-γ₁⁻¹))]
    exact mul_le_mul_of_nonneg_left hnorm_int
      (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hx (-γ₁⁻¹)).le)
  have h2_lim : Tendsto (fun γ₂ : ℝ ↦
      (harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) *
        ∫ s in Ioc (0 : ℝ) 1,
          s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) *
            (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
              W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹) * s)) ω -
              W (Real.toNNReal s) ω)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' h2_bound ?_
    have hzero : Tendsto (fun γ₂ : ℝ ↦ |harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)| * x ^ (-γ₁⁻¹) * J)
        atTop (𝓝 (|0| * x ^ (-γ₁⁻¹) * J)) :=
      ((tendsto_harmonicTailIndex_div_sum_atTop (γ₁ := γ₁)).abs.mul tendsto_const_nhds).mul
        tendsto_const_nhds
    simpa using hzero
  have htot := h1.add h2_lim
  rw [add_zero] at htot
  refine htot.congr fun γ₂ ↦ ?_
  rw [limitingGaussianProcess_apply]

private lemma integral_abs_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (hmean : P[X] = 0) :
    ∫ ω, |X ω| ∂P ≤ √(Var[X; P]) := by
  let m : ℝ := ∫ ω, |X ω| ∂P
  have hX1 : Integrable X P := hX.integrable (by norm_num)
  have hXabs : Integrable (fun ω ↦ |X ω|) P := hX1.abs
  have hXsq : Integrable (fun ω ↦ (X ω) ^ 2) P := hX.integrable_sq
  have hsub_int : Integrable (fun ω ↦ (X ω) ^ 2 - (2 * m) * |X ω|) P := by
    simpa only [Pi.sub_def] using hXsq.sub (hXabs.const_mul (2 * m))
  have hint_nonneg : 0 ≤ ∫ ω, (|X ω| - m) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hint_eq : ∫ ω, (|X ω| - m) ^ 2 ∂P = (∫ ω, (X ω) ^ 2 ∂P) - m ^ 2 := by
    have heq : (fun ω ↦ (|X ω| - m) ^ 2) =
        fun ω ↦ ((X ω) ^ 2 - (2 * m) * |X ω|) + m ^ 2 := by
      ext ω; rw [sub_sq, sq_abs]; ring
    rw [heq, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hXsq (hXabs.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, (X ω) ^ 2 ∂P) - 2 * m * m + m ^ 2 = (∫ ω, (X ω) ^ 2 ∂P) - m ^ 2
    ring
  have hm_sq : m ^ 2 ≤ ∫ ω, (X ω) ^ 2 ∂P := by linarith
  have hvar : Var[X; P] = ∫ ω, (X ω) ^ 2 ∂P :=
    variance_of_integral_eq_zero hX.aestronglyMeasurable.aemeasurable hmean
  rw [hvar]
  exact Real.le_sqrt_of_sq_le hm_sq

private lemma integral_abs_brownian_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (t : ℝ≥0) :
    ∫ ω, |W t ω| ∂P ≤ √(t : ℝ) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h2 : MemLp (W t) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hle := integral_abs_le_sqrt_variance h2 (hW.integral_eval t)
  rwa [← covariance_self (hW.aemeasurable t), hW.covariance_eval, min_self] at hle

private lemma integral_abs_brownian_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (s t : ℝ≥0) :
    ∫ ω, |W s ω - W t ω| ∂P ≤ √|(s : ℝ) - (t : ℝ)| := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hs2 : MemLp (W s) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have ht2 : MemLp (W t) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hsub2 : MemLp (W s - W t) 2 P := hs2.sub ht2
  have hmean : P[W s - W t] = 0 := by
    rw [Pi.sub_def, integral_sub (hW.integrable_eval s) (hW.integrable_eval t),
      hW.integral_eval, hW.integral_eval, sub_self]
  have hvar : Var[W s - W t; P] = |(s : ℝ) - (t : ℝ)| := by
    rw [variance_sub hs2 ht2, ← covariance_self (hW.aemeasurable s),
      ← covariance_self (hW.aemeasurable t), hW.covariance_eval, hW.covariance_eval,
      hW.covariance_eval, min_self, min_self]
    rcases le_total s t with hst | hts
    · have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
      rw [min_eq_left hst, abs_of_nonpos (sub_nonpos.mpr hst')]; ring
    · have hts' : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hts
      rw [min_eq_right hts, abs_of_nonneg (sub_nonneg.mpr hts')]; ring
  have hle := integral_abs_le_sqrt_variance hsub2 hmean
  simpa only [Pi.sub_apply, hvar] using hle

private lemma aestronglyMeasurable_comp_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {μ : Measure ℝ}
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    AEStronglyMeasurable (fun q : ℝ × Ω ↦ W (Real.toNNReal (φ q.1)) q.2) (μ.prod P) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  let tGrid : ℕ → ℤ → ℝ≥0 := fun n k ↦ Real.toNNReal ((k : ℝ) / ((n : ℝ) + 1))
  have hex : ∀ n k, ∃ g : Ω → ℝ, StronglyMeasurable g ∧ W (tGrid n k) =ᵐ[P] g := fun n k ↦
    ⟨_, (hPB.integrable_eval (tGrid n k)).aestronglyMeasurable.stronglyMeasurable_mk,
      (hPB.integrable_eval (tGrid n k)).aestronglyMeasurable.ae_eq_mk⟩
  choose u hu_sm hu_ae using hex
  have hf_sm : ∀ n, StronglyMeasurable (fun q : ℝ × Ω ↦ u n ⌊((n : ℝ) + 1) * φ q.1⌋ q.2) :=
    fun n ↦ (stronglyMeasurable_uncurry_of_countable (hu_sm n)).comp_measurable
      (((Int.measurable_floor.comp (measurable_const.mul hφ.measurable)).comp
        measurable_fst).prodMk measurable_snd)
  have hae_all : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ W t ω) ∧
      ∀ n k, u n k ω = W (tGrid n k) ω :=
    hW.cont.and (ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ (hu_ae n k).symm)
  obtain ⟨N, hN_sub, _hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_all)
  have hprod_null : (μ.prod P) (univ ×ˢ N) = 0 := by rw [Measure.prod_prod, hN_zero, mul_zero]
  have hlim : ∀ᵐ q ∂(μ.prod P), Tendsto (fun n ↦ u n ⌊((n : ℝ) + 1) * φ q.1⌋ q.2)
      atTop (𝓝 (W (Real.toNNReal (φ q.1)) q.2)) := by
    have hcompl : ∀ᵐ q ∂(μ.prod P), q ∈ (univ ×ˢ N)ᶜ := by
      rw [ae_iff, show {a : ℝ × Ω | a ∉ (univ ×ˢ N)ᶜ} = univ ×ˢ N by ext q; simp]
      exact hprod_null
    refine hcompl.mono fun q hq ↦ ?_
    have hgood : Continuous (fun t : ℝ≥0 ↦ W t q.2) ∧ ∀ n k, u n k q.2 = W (tGrid n k) q.2 := by
      by_contra hbad; exact hq ⟨mem_univ q.1, hN_sub hbad⟩
    have htend_arg : Tendsto (fun n : ℕ ↦ ((⌊((n : ℝ) + 1) * φ q.1⌋ : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 (φ q.1)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfl1 := Int.floor_le (((n : ℝ) + 1) * φ q.1)
      have hfl2 : ((n : ℝ) + 1) * φ q.1 - 1 < (⌊((n : ℝ) + 1) * φ q.1⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one (((n : ℝ) + 1) * φ q.1)]
      have h1 := (div_lt_div_iff_of_pos_right hn1).mpr hfl2
      rw [sub_div, mul_div_cancel_left₀ _ hn1.ne'] at h1
      have h2 := (div_le_div_iff_of_pos_right hn1).mpr hfl1
      rw [mul_div_cancel_left₀ _ hn1.ne'] at h2
      have hpos : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hn1
      have hdist : |((⌊((n : ℝ) + 1) * φ q.1⌋ : ℝ) / ((n : ℝ) + 1)) - φ q.1| <
          1 / ((n : ℝ) + 1) := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [Real.dist_eq]
      exact hdist.trans_le ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hN₀.le)
    exact ((hgood.1.comp continuous_real_toNNReal).continuousAt.tendsto.comp htend_arg).congr
      fun n ↦ (hgood.2 n ⌊((n : ℝ) + 1) * φ q.1⌋).symm
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf_sm n).aestronglyMeasurable) hlim

private lemma integrable_lgp_slice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hPB : IsPreBrownianReal W P) (c₁ c₂ : ℝ) (t₁ t₂ : ℝ≥0) :
    Integrable (fun ω ↦ c₁ * (c₂ * W t₁ ω - W t₂ ω)) P := by
  simpa only [Pi.sub_apply] using
    (((hPB.integrable_eval t₁).const_mul c₂).sub (hPB.integrable_eval t₂)).const_mul c₁

private lemma integrable_lgp_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hPB : IsPreBrownianReal W P) (γ₁ x : ℝ) :
    Integrable (fun ω ↦ W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - x ^ (-γ₁⁻¹) * W 1 ω) P := by
  simpa only [Pi.sub_def] using
    (hPB.integrable_eval (Real.toNNReal (x ^ (-γ₁⁻¹)))).sub
      ((hPB.integrable_eval 1).const_mul (x ^ (-γ₁⁻¹)))

private lemma integrable_lgpIntegrand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {γ₁ γ₂ x : ℝ} (hγ₁ : 0 < γ₁) (hx : 0 < x) (hγ₂ : 2 * γ₁ ≤ γ₂) :
    Integrable (fun q : ℝ × Ω ↦
      q.1 ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) *
        (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
          W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹) * q.1)) q.2 -
          W (Real.toNNReal q.1) q.2)) ((volume.restrict (Ioc (0 : ℝ) 1)).prod P) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1,
        ∫ ω, |s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) *
          (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
            W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹) * s)) ω -
            W (Real.toNNReal s) ω)| ∂P ≤
          (x ^ ((harmonicTailIndex γ₁ γ₂)⁻¹ / 2) + 1) *
            s ^ (1 / 2 - harmonicTailIndex γ₁ γ₂ / γ₂ - 1)) ∧
      IntegrableOn (fun s : ℝ ↦
        (x ^ ((harmonicTailIndex γ₁ γ₂)⁻¹ / 2) + 1) *
          s ^ (1 / 2 - harmonicTailIndex γ₁ γ₂ / γ₂ - 1)) (Ioc 0 1) volume := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  set γ := harmonicTailIndex γ₁ γ₂
  have hγ₂_pos : 0 < γ₂ := by linarith
  have hγ_pos : 0 < γ := harmonicTailIndex_pos hγ₁ hγ₂_pos
  have hα_le : γ / γ₂ ≤ 1 / 3 := harmonicTailIndex_div_le_third hγ₁ hγ₂
  let μs : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μs := ⟨by simp [μs]⟩
  let F : ℝ × Ω → ℝ := fun q ↦
    q.1 ^ (-γ / γ₂ - 1) *
      (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * q.1)) q.2 - W (Real.toNNReal q.1) q.2)
  have hF_meas : AEStronglyMeasurable F (μs.prod P) := by
    have hm1 := aestronglyMeasurable_comp_brownian hW (μ := μs)
      (φ := fun s : ℝ ↦ x ^ (-γ⁻¹) * s) (continuous_const.mul continuous_id)
    have hm2 := aestronglyMeasurable_comp_brownian hW (μ := μs) continuous_id
    have hm0 : AEStronglyMeasurable (fun q : ℝ × Ω ↦ q.1 ^ (-γ / γ₂ - 1)) (μs.prod P) :=
      (measurable_fst.pow_const _).aestronglyMeasurable
    exact hm0.mul ((hm1.const_mul _).sub hm2)
  have hF_slice : ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫ ω, |F (s, ω)| ∂P ≤ (x ^ (γ⁻¹ / 2) + 1) * s ^ (1 / 2 - γ / γ₂ - 1) := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hpt : ∀ ω, |F (s, ω)| ≤ s ^ (-γ / γ₂ - 1) *
        (x ^ γ⁻¹ * |W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω| + |W (Real.toNNReal s) ω|) := by
      intro ω; dsimp only [F]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hs_pos _).le
      calc |x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω - W (Real.toNNReal s) ω|
          ≤ |x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω| + |W (Real.toNNReal s) ω| :=
            abs_sub _ _
        _ = x ^ γ⁻¹ * |W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω| + |W (Real.toNNReal s) ω| := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
    have hi_F : Integrable (fun ω ↦ |F (s, ω)|) P :=
      (integrable_lgp_slice hPB (s ^ (-γ / γ₂ - 1)) (x ^ γ⁻¹)
        (Real.toNNReal (x ^ (-γ⁻¹) * s)) (Real.toNNReal s)).abs
    have hi_1 : Integrable (fun ω ↦ x ^ γ⁻¹ * |W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω|) P :=
      (hPB.integrable_eval _).abs.const_mul _
    have hi_2 : Integrable (fun ω ↦ |W (Real.toNNReal s) ω|) P := (hPB.integrable_eval _).abs
    have hi_12 : Integrable (fun ω ↦
        x ^ γ⁻¹ * |W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω| + |W (Real.toNNReal s) ω|) P := by
      simpa only [Pi.add_def] using hi_1.add hi_2
    refine (integral_mono hi_F (hi_12.const_mul _) hpt).trans ?_
    rw [integral_const_mul, integral_add hi_1 hi_2, integral_const_mul]
    have hb1 := integral_abs_brownian_le hPB (Real.toNNReal (x ^ (-γ⁻¹) * s))
    have hb2 := integral_abs_brownian_le hPB (Real.toNNReal s)
    rw [Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg hx.le _) hs_pos.le)] at hb1
    rw [Real.coe_toNNReal _ hs_pos.le] at hb2
    have hsqrt1 : x ^ γ⁻¹ * √(x ^ (-γ⁻¹) * s) = x ^ (γ⁻¹ / 2) * s ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (Real.rpow_nonneg hx.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hx.le, ← mul_assoc, ← Real.rpow_add hx]
      congr 1; congr 1; ring
    have hsqrt2 : √s = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s
    calc s ^ (-γ / γ₂ - 1) *
          (x ^ γ⁻¹ * (∫ ω, |W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω| ∂P) +
            ∫ ω, |W (Real.toNNReal s) ω| ∂P)
        ≤ s ^ (-γ / γ₂ - 1) * (x ^ γ⁻¹ * √(x ^ (-γ⁻¹) * s) + √s) := by gcongr
      _ = (x ^ (γ⁻¹ / 2) + 1) * (s ^ (-γ / γ₂ - 1) * s ^ (1 / 2 : ℝ)) := by
          rw [hsqrt1, hsqrt2]; ring
      _ = (x ^ (γ⁻¹ / 2) + 1) * s ^ (1 / 2 - γ / γ₂ - 1) := by
          rw [← Real.rpow_add hs_pos]; congr 2; ring
  have hbound_dom : IntegrableOn (fun s : ℝ ↦ (x ^ (γ⁻¹ / 2) + 1) * s ^ (1 / 2 - γ / γ₂ - 1))
      (Ioc 0 1) volume := by
    have hr := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := 1 / 2 - γ / γ₂ - 1) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hr
    exact hr.const_mul _
  have hF_int : Integrable F (μs.prod P) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦
        integrable_lgp_slice hPB (s ^ (-γ / γ₂ - 1)) (x ^ γ⁻¹)
          (Real.toNNReal (x ^ (-γ⁻¹) * s)) (Real.toNNReal s),
      hbound_dom.mono' hF_meas.norm.integral_prod_right' ?_⟩
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using hF_slice s hs
  exact ⟨hF_int, hF_slice, hbound_dom⟩

private lemma integrable_lgp_sub_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {γ₁ γ₂ x : ℝ} (hγ₁ : 0 < γ₁) (hx : 0 < x)
    (hγ₂ : 2 * γ₁ ≤ γ₂) :
    Integrable (fun ω ↦ |limitingGaussianProcess γ₁ γ₂ W x ω -
      (W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - x ^ (-γ₁⁻¹) * W 1 ω)|) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  obtain ⟨hF_int, _, _⟩ := integrable_lgpIntegrand hW hγ₁ hx hγ₂
  set γ := harmonicTailIndex γ₁ γ₂
  let L : Ω → ℝ := fun ω ↦ W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - x ^ (-γ₁⁻¹) * W 1 ω
  have heq : (fun ω ↦ |limitingGaussianProcess γ₁ γ₂ W x ω - L ω|) = fun ω ↦
      |(γ / γ₁) * x ^ (-γ₁⁻¹) * (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹))) ω - W 1 ω) - L ω +
        (γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) * ∫ s in Ioc (0 : ℝ) 1, s ^ (-γ / γ₂ - 1) *
          (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω - W (Real.toNNReal s) ω)| := by
    ext ω; rw [limitingGaussianProcess_apply]; congr 1; ring
  rw [heq]
  have hi1 := integrable_lgp_slice hPB ((γ / γ₁) * x ^ (-γ₁⁻¹)) (x ^ γ⁻¹)
    (Real.toNNReal (x ^ (-γ⁻¹))) 1
  have hi1L : Integrable (fun ω ↦ (γ / γ₁) * x ^ (-γ₁⁻¹) *
      (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹))) ω - W 1 ω) - L ω) P := by
    simpa only [L, Pi.sub_def] using hi1.sub (integrable_lgp_limit hPB γ₁ x)
  have hi2 := hF_int.integral_prod_right.const_mul ((γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹))
  have htot : Integrable (fun ω ↦ ((γ / γ₁) * x ^ (-γ₁⁻¹) *
      (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹))) ω - W 1 ω) - L ω) +
      (γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) * ∫ s in Ioc (0 : ℝ) 1, s ^ (-γ / γ₂ - 1) *
        (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω - W (Real.toNNReal s) ω)) P := by
    simpa only [Pi.add_def] using hi1L.add hi2
  exact htot.abs

private lemma tendsto_lgp_first_L1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {γ₁ x : ℝ} (hγ₁ : 0 < γ₁) (hx : 0 < x) :
    Tendsto (fun γ₂ : ℝ ↦
      ∫ ω, |(harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹) *
        (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
          W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹))) ω - W 1 ω) -
        (W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - x ^ (-γ₁⁻¹) * W 1 ω)| ∂P) atTop (𝓝 0) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  let L : Ω → ℝ := fun ω ↦ W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - x ^ (-γ₁⁻¹) * W 1 ω
  let t₀ : ℝ≥0 := Real.toNNReal (x ^ (-γ₁⁻¹))
  let a : ℝ → ℝ := fun γ₂ ↦
    (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹) * x ^ (harmonicTailIndex γ₁ γ₂)⁻¹
  let b : ℝ → ℝ := fun γ₂ ↦ (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹)
  have hγ := tendsto_harmonicTailIndex_atTop hγ₁
  have hinv := hγ.inv₀ hγ₁.ne'
  have hb_lim : Tendsto b atTop (𝓝 (x ^ (-γ₁⁻¹))) := by
    have h : Tendsto (fun γ₂ ↦ (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹))
        atTop (𝓝 (1 * x ^ (-γ₁⁻¹))) :=
      ((by simpa [div_self hγ₁.ne'] using hγ.div_const γ₁ :
        Tendsto (fun γ₂ ↦ harmonicTailIndex γ₁ γ₂ / γ₁) atTop (𝓝 1))).mul tendsto_const_nhds
    rwa [one_mul] at h
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    have hxp : Tendsto (fun γ₂ ↦ x ^ (harmonicTailIndex γ₁ γ₂)⁻¹) atTop (𝓝 (x ^ γ₁⁻¹)) :=
      (Real.continuousAt_const_rpow hx.ne').tendsto.comp hinv
    have hmul : x ^ (-γ₁⁻¹) * x ^ γ₁⁻¹ = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    have ha_eq : a = fun γ₂ ↦ b γ₂ * x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ := rfl
    rw [ha_eq, ← hmul]; exact hb_lim.mul hxp
  have ht_lim : Tendsto (fun γ₂ : ℝ ↦ Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹)))
      atTop (𝓝 t₀) :=
    continuous_real_toNNReal.continuousAt.tendsto.comp
      ((Real.continuousAt_const_rpow hx.ne').tendsto.comp hinv.neg)
  have hbound : ∀ γ₂ : ℝ,
      ‖∫ ω, |(harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹) *
        (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
          W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹))) ω - W 1 ω) - L ω| ∂P‖ ≤
        |a γ₂ - 1| * √(t₀ : ℝ) +
          |a γ₂| * √|((Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹)) : ℝ) - (t₀ : ℝ))| +
          |b γ₂ - x ^ (-γ₁⁻¹)| * √(1 : ℝ) := by
    intro γ₂
    set t := Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹))
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hpt : ∀ ω, |(harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹) *
        (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ * W t ω - W 1 ω) - L ω| ≤
        |a γ₂ - 1| * |W t₀ ω| + |a γ₂| * |W t ω - W t₀ ω| + |b γ₂ - x ^ (-γ₁⁻¹)| * |W 1 ω| :=
      fun ω ↦ by
        have hid : (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹) *
            (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ * W t ω - W 1 ω) - L ω =
            (a γ₂ - 1) * W t₀ ω + a γ₂ * (W t ω - W t₀ ω) -
              (b γ₂ - x ^ (-γ₁⁻¹)) * W 1 ω := by dsimp only [a, b, L]; ring
        rw [hid]
        calc |(a γ₂ - 1) * W t₀ ω + a γ₂ * (W t ω - W t₀ ω) - (b γ₂ - x ^ (-γ₁⁻¹)) * W 1 ω|
            ≤ |(a γ₂ - 1) * W t₀ ω + a γ₂ * (W t ω - W t₀ ω)| +
                |(b γ₂ - x ^ (-γ₁⁻¹)) * W 1 ω| := abs_sub _ _
          _ ≤ |(a γ₂ - 1) * W t₀ ω| + |a γ₂ * (W t ω - W t₀ ω)| +
                |(b γ₂ - x ^ (-γ₁⁻¹)) * W 1 ω| := by gcongr; exact abs_add_le _ _
          _ = |a γ₂ - 1| * |W t₀ ω| + |a γ₂| * |W t ω - W t₀ ω| +
                |b γ₂ - x ^ (-γ₁⁻¹)| * |W 1 ω| := by
              rw [abs_mul (a γ₂ - 1), abs_mul (a γ₂), abs_mul (b γ₂ - x ^ (-γ₁⁻¹))]
    have h1 := integrable_lgp_slice hPB ((harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹))
      (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹) t 1
    have h1L : Integrable (fun ω ↦ (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹) *
        (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ * W t ω - W 1 ω) - L ω) P := by
      simpa only [L, Pi.sub_def] using h1.sub (integrable_lgp_limit hPB γ₁ x)
    have hi_1 : Integrable (fun ω ↦ |a γ₂ - 1| * |W t₀ ω|) P :=
      (hPB.integrable_eval t₀).abs.const_mul _
    have hi_2 : Integrable (fun ω ↦ |a γ₂| * |W t ω - W t₀ ω|) P := by
      simpa only [Pi.sub_def] using
        ((hPB.integrable_eval t).sub (hPB.integrable_eval t₀)).abs.const_mul _
    have hi_3 : Integrable (fun ω ↦ |b γ₂ - x ^ (-γ₁⁻¹)| * |W 1 ω|) P :=
      (hPB.integrable_eval 1).abs.const_mul _
    have hi_12 : Integrable (fun ω ↦ |a γ₂ - 1| * |W t₀ ω| + |a γ₂| * |W t ω - W t₀ ω|) P := by
      simpa only [Pi.add_def] using hi_1.add hi_2
    have hi_rhs : Integrable (fun ω ↦ |a γ₂ - 1| * |W t₀ ω| + |a γ₂| * |W t ω - W t₀ ω| +
        |b γ₂ - x ^ (-γ₁⁻¹)| * |W 1 ω|) P := by
      simpa only [Pi.add_def] using hi_12.add hi_3
    refine (integral_mono h1L.abs hi_rhs hpt).trans ?_
    rw [integral_add hi_12 hi_3, integral_add hi_1 hi_2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hi1 := integral_abs_brownian_le hPB t₀
    have hi2 := integral_abs_brownian_sub_le hPB t t₀
    have hi3 := integral_abs_brownian_le hPB 1
    rw [NNReal.coe_one] at hi3
    gcongr
  refine squeeze_zero_norm hbound ?_
  have ht_coe : Tendsto (fun γ₂ : ℝ ↦
      |(Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹)) : ℝ) - (t₀ : ℝ)|) atTop (𝓝 0) := by
    simpa [abs_zero] using ((NNReal.continuous_coe.continuousAt.tendsto.comp ht_lim).sub
      (tendsto_const_nhds (x := (t₀ : ℝ)))).abs
  have hterm1 : Tendsto (fun γ₂ ↦ |a γ₂ - 1| * √(t₀ : ℝ)) atTop (𝓝 0) := by
    simpa using (ha_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul
      (tendsto_const_nhds (x := √(t₀ : ℝ)))
  have hterm2 : Tendsto (fun γ₂ ↦ |a γ₂| *
      √|(Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹)) : ℝ) - (t₀ : ℝ)|) atTop (𝓝 0) := by
    simpa using ha_lim.abs.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ht_coe)
  have hterm3 : Tendsto (fun γ₂ ↦ |b γ₂ - x ^ (-γ₁⁻¹)| * √(1 : ℝ)) atTop (𝓝 0) := by
    simpa using (hb_lim.sub (tendsto_const_nhds (x := x ^ (-γ₁⁻¹)))).abs.mul
      (tendsto_const_nhds (x := √(1 : ℝ)))
  simpa using (hterm1.add hterm2).add hterm3

private lemma tendsto_lgp_tail_L1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {γ₁ x : ℝ} (hγ₁ : 0 < γ₁) (hx : 0 < x) :
    Tendsto (fun γ₂ : ℝ ↦
      ∫ ω, |(harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) *
        ∫ s in Ioc (0 : ℝ) 1,
          s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) *
            (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
              W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹) * s)) ω -
              W (Real.toNNReal s) ω)| ∂P) atTop (𝓝 0) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hbound : ∀ᶠ γ₂ : ℝ in atTop,
      ‖∫ ω, |(harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) *
        ∫ s in Ioc (0 : ℝ) 1,
          s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) *
            (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
              W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹) * s)) ω -
              W (Real.toNNReal s) ω)| ∂P‖ ≤
        |harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)| * x ^ (-γ₁⁻¹) *
          ((x ^ ((harmonicTailIndex γ₁ γ₂)⁻¹ / 2) + 1) * 6) := by
    filter_upwards [eventually_ge_atTop (2 * γ₁)] with γ₂ hγ₂_ge
    obtain ⟨hF_int, hF_slice, hbound_dom⟩ := integrable_lgpIntegrand hW hγ₁ hx hγ₂_ge
    set γ := harmonicTailIndex γ₁ γ₂
    have hγ₂_pos : 0 < γ₂ := by linarith
    have hα_le : γ / γ₂ ≤ 1 / 3 := harmonicTailIndex_div_le_third hγ₁ hγ₂_ge
    let F : ℝ × Ω → ℝ := fun q ↦
      q.1 ^ (-γ / γ₂ - 1) *
        (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * q.1)) q.2 - W (Real.toNNReal q.1) q.2)
    have hnorm_le : ∫ ω, |∫ s in Ioc (0 : ℝ) 1, F (s, ω)| ∂P ≤
        ∫ s in Ioc (0 : ℝ) 1, ∫ ω, |F (s, ω)| ∂P := by
      have h1 : ∫ ω, |∫ s in Ioc (0 : ℝ) 1, F (s, ω)| ∂P ≤
          ∫ ω, (∫ s in Ioc (0 : ℝ) 1, |F (s, ω)|) ∂P := by
        refine integral_mono (hF_int.integral_prod_right).abs hF_int.norm.integral_prod_right
          fun ω ↦ ?_
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ F (s, ω))
      exact h1.trans_eq ((integral_prod_symm (fun q ↦ |F q|) hF_int.norm).symm.trans
        (integral_prod (fun q ↦ |F q|) hF_int.norm))
    have hJ_le : ∫ s in Ioc (0 : ℝ) 1, ∫ ω, |F (s, ω)| ∂P ≤ (x ^ (γ⁻¹ / 2) + 1) * 6 := by
      have hmono := integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        hbound_dom ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hF_slice s hs)
      have heval : ∫ s in Ioc (0 : ℝ) 1, (x ^ (γ⁻¹ / 2) + 1) * s ^ (1 / 2 - γ / γ₂ - 1) =
          (x ^ (γ⁻¹ / 2) + 1) * (1 / 2 - γ / γ₂)⁻¹ := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by linarith))]
        have hpos_exp : (1 / 2 - γ / γ₂ - 1 + 1 : ℝ) ≠ 0 := by linarith
        rw [Real.one_rpow, Real.zero_rpow hpos_exp, sub_zero,
          show (1 / 2 - γ / γ₂ - 1 + 1 : ℝ) = 1 / 2 - γ / γ₂ by ring, one_div]
      have hinv_le : (1 / 2 - γ / γ₂)⁻¹ ≤ 6 := by
        have hge : (1 / 6 : ℝ) ≤ 1 / 2 - γ / γ₂ := by linarith
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 6) hge
        norm_num at this; exact this
      exact hmono.trans (heval ▸ mul_le_mul_of_nonneg_left hinv_le (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hfactor : (fun ω ↦ |(γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) *
        ∫ s in Ioc (0 : ℝ) 1, F (s, ω)|) =
        fun ω ↦ |γ / (γ₁ + γ₂)| * x ^ (-γ₁⁻¹) * |∫ s in Ioc (0 : ℝ) 1, F (s, ω)| := by
      ext ω; rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx (-γ₁⁻¹))]
    rw [hfactor, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hnorm_le.trans hJ_le)
      (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hx (-γ₁⁻¹)).le)
  refine squeeze_zero_norm' hbound ?_
  have hγ := tendsto_harmonicTailIndex_atTop hγ₁
  have hxp : Tendsto (fun γ₂ : ℝ ↦ x ^ ((harmonicTailIndex γ₁ γ₂)⁻¹ / 2)) atTop
      (𝓝 (x ^ (γ₁⁻¹ / 2))) :=
    (Real.continuousAt_const_rpow hx.ne').tendsto.comp ((hγ.inv₀ hγ₁.ne').div_const 2)
  have hlim : Tendsto (fun γ₂ ↦ |harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)| * x ^ (-γ₁⁻¹) *
      ((x ^ ((harmonicTailIndex γ₁ γ₂)⁻¹ / 2) + 1) * 6))
      atTop (𝓝 (|0| * x ^ (-γ₁⁻¹) * ((x ^ (γ₁⁻¹ / 2) + 1) * 6))) :=
    ((tendsto_harmonicTailIndex_div_sum_atTop (γ₁ := γ₁)).abs.mul
      tendsto_const_nhds).mul ((hxp.add tendsto_const_nhds).mul tendsto_const_nhds)
  simpa using hlim

/-- Remark 1 (`main.tex:359-373`), convergence in probability form: for any Brownian motion $W$ on
$(\Omega, \mathcal{A}, \mathbf{P})$ (`IsBrownianReal W P`) and any $x > 0, \gamma_1 > 0$,
$\mathbf{\Gamma}(x; \mathbf{W}) \to W(x^{-1/\gamma_1}) - x^{-1/\gamma_1} W(1)$ in probability
(`TendstoInMeasure`) as $\gamma_2 \to \infty$. -/
theorem remark1_limitingGaussianProcess_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {γ₁ x : ℝ}
    (hW : IsBrownianReal W P) (hγ₁ : 0 < γ₁) (hx : 0 < x) :
    TendstoInMeasure P (fun γ₂ : ℝ ↦ limitingGaussianProcess γ₁ γ₂ W x) atTop
      (fun ω ↦ W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - x ^ (-γ₁⁻¹) * W 1 ω) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  let L : Ω → ℝ := fun ω ↦ W (Real.toNNReal (x ^ (-γ₁⁻¹))) ω - x ^ (-γ₁⁻¹) * W 1 ω
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hL1 : Tendsto (fun γ₂ : ℝ ↦ ∫ ω, |limitingGaussianProcess γ₁ γ₂ W x ω - L ω| ∂P)
      atTop (𝓝 0) := by
    have hT1 := tendsto_lgp_first_L1 hW hγ₁ hx
    have hT2 := tendsto_lgp_tail_L1 hW hγ₁ hx
    have hsum_bound : ∀ᶠ γ₂ : ℝ in atTop,
        ‖∫ ω, |limitingGaussianProcess γ₁ γ₂ W x ω - L ω| ∂P‖ ≤
          (∫ ω, |(harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹) *
            (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
              W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹))) ω - W 1 ω) - L ω| ∂P) +
          (∫ ω, |(harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) *
            ∫ s in Ioc (0 : ℝ) 1,
              s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) *
                (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
                  W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹) * s)) ω -
                  W (Real.toNNReal s) ω)| ∂P) := by
      filter_upwards [eventually_ge_atTop (2 * γ₁)] with γ₂ hγ₂_ge
      obtain ⟨hF_int, _, _⟩ := integrable_lgpIntegrand hW hγ₁ hx hγ₂_ge
      set γ := harmonicTailIndex γ₁ γ₂
      let F : ℝ × Ω → ℝ := fun q ↦
        q.1 ^ (-γ / γ₂ - 1) *
          (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * q.1)) q.2 - W (Real.toNNReal q.1) q.2)
      have ha := integrable_lgp_slice hPB ((γ / γ₁) * x ^ (-γ₁⁻¹)) (x ^ γ⁻¹)
        (Real.toNNReal (x ^ (-γ⁻¹))) 1
      have haL : Integrable (fun ω ↦ (γ / γ₁) * x ^ (-γ₁⁻¹) *
          (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹))) ω - W 1 ω) - L ω) P := by
        simpa only [L, Pi.sub_def] using ha.sub (integrable_lgp_limit hPB γ₁ x)
      have hi1 := haL.abs
      have hi2 : Integrable (fun ω ↦ |(γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) *
          ∫ s in Ioc (0 : ℝ) 1, F (s, ω)|) P := (hF_int.integral_prod_right.const_mul _).abs
      have hi12 : Integrable (fun ω ↦ |(γ / γ₁) * x ^ (-γ₁⁻¹) *
          (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹))) ω - W 1 ω) - L ω| +
          |(γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) * ∫ s in Ioc (0 : ℝ) 1, F (s, ω)|) P := by
        simpa only [Pi.add_def] using hi1.add hi2
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
        ← integral_add hi1 hi2]
      refine integral_mono (integrable_lgp_sub_limit hW hγ₁ hx hγ₂_ge) hi12 fun ω ↦ ?_
      rw [limitingGaussianProcess_apply,
        show (γ / γ₁ * x ^ (-γ₁⁻¹) * (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹))) ω - W 1 ω) +
            γ / (γ₁ + γ₂) * x ^ (-γ₁⁻¹) * ∫ s in Ioc 0 1, F (s, ω)) - L ω =
          (γ / γ₁ * x ^ (-γ₁⁻¹) * (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹))) ω - W 1 ω) - L ω) +
            γ / (γ₁ + γ₂) * x ^ (-γ₁⁻¹) * ∫ s in Ioc 0 1, F (s, ω) by ring]
      exact abs_add_le _ _
    exact squeeze_zero_norm' hsum_bound (by simpa using hT1.add hT2)
  have hmarkov : ∀ᶠ γ₂ : ℝ in atTop,
      P {ω | ε ≤ ‖limitingGaussianProcess γ₁ γ₂ W x ω - L ω‖} ≤
        ENNReal.ofReal ((∫ ω, |limitingGaussianProcess γ₁ γ₂ W x ω - L ω| ∂P) / ε) := by
    filter_upwards [eventually_ge_atTop (2 * γ₁)] with γ₂ hγ₂_ge
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_lgp_sub_limit hW hγ₁ hx hγ₂_ge) ε
    have hle : P.real {ω | ε ≤ ‖limitingGaussianProcess γ₁ γ₂ W x ω - L ω‖} ≤
        (∫ ω, |limitingGaussianProcess γ₁ γ₂ W x ω - L ω| ∂P) / ε := by
      rw [le_div_iff₀ hε, mul_comm]; simpa only [Real.norm_eq_abs] using hm
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
    exact ENNReal.ofReal_le_ofReal hle
  have hzero : Tendsto (fun γ₂ : ℝ ↦
      ENNReal.ofReal ((∫ ω, |limitingGaussianProcess γ₁ γ₂ W x ω - L ω| ∂P) / ε))
      atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal (by simpa using hL1.div_const ε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ zero_le) hmarkov

/-- Remark 2 (`main.tex:254, 427-431`): in the complete-data case where every observation
satisfies $X_m \le Y_j$, the empirical risk-set function agrees with $F_n$ at each sample point
$X_i$. -/
theorem remark2_complete_data_empiricalRiskSet_eq {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    {n i : ℕ} {ω : Ω} (hi : i < n) (hXY : ∀ j < n, ∀ m < n, X m ω ≤ Y j ω) :
    empiricalRiskSet X Y n (X i ω) ω = empiricalCdf X n (X i ω) ω := by
  rw [empiricalRiskSet_apply, empiricalCdf_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [if_congr (and_iff_left (hXY j (Finset.mem_range.mp hj) i hi)) rfl rfl]

/-- Complete-data empirical tail identity (`main.tex:254`): when the sample observations
$X_0, \dots, X_{n-1}$ are distinct and $k < n$, $1 - F_n(X_{n-k:n}) = k / n$. -/
theorem one_sub_empiricalCdf_orderedSample {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hk : k < n) (ω : Ω) (hinj : Function.Injective (fun j : Fin n ↦ X j.val ω)) :
    1 - empiricalCdf X n (orderedSample X n ⟨n - 1 - k, by omega⟩ ω) ω = (k : ℝ) / (n : ℝ) := by
  let x : Fin n → ℝ := fun j ↦ X j.val ω
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  let j₀ : Fin n := ⟨n - 1 - k, by omega⟩
  have hmono : Monotone (x ∘ σ) := Tuple.monotone_sort x
  have hstrict : StrictMono (x ∘ σ) := hmono.strictMono_of_injective (hinj.comp σ.injective)
  have hord : orderedSample X n j₀ ω = x (σ j₀) := by
    rw [orderedSample_apply, TauCeti.orderStatistic_def]
  have hsum_range : ∑ i ∈ Finset.range n, (if X i ω ≤ x (σ j₀) then (1 : ℝ) else 0) =
      ∑ i : Fin n, if x i ≤ x (σ j₀) then (1 : ℝ) else 0 := by
    simpa [x] using (Fin.sum_univ_eq_sum_range (fun i ↦ if X i ω ≤ x (σ j₀) then (1 : ℝ) else 0)
      n).symm
  have hsum_perm : (∑ i : Fin n, if x i ≤ x (σ j₀) then (1 : ℝ) else 0) =
      ∑ m : Fin n, if x (σ m) ≤ x (σ j₀) then (1 : ℝ) else 0 :=
    (Equiv.sum_comp σ (fun i ↦ if x i ≤ x (σ j₀) then (1 : ℝ) else 0)).symm
  have hsum_filter : (∑ m : Fin n, if x (σ m) ≤ x (σ j₀) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun m : Fin n ↦ m ≤ j₀)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hle : x (σ m) ≤ x (σ j₀) ↔ m ≤ j₀ := hstrict.le_iff_le
    simp only [hle]
    split_ifs <;> norm_num
  have hcard : (Finset.univ.filter (fun m : Fin n ↦ m ≤ j₀)).card = n - k := by
    have heq : Finset.univ.filter (fun m : Fin n ↦ m ≤ j₀) = Finset.Iic j₀ := by
      ext m; simp
    rw [heq, Fin.card_Iic]
    dsimp only [j₀]; omega
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empiricalCdf_apply, hord, hsum_range, hsum_perm, hsum_filter, hcard, Nat.cast_sub hk.le]
  field_simp [hn]
  ring

/-- Remark 3 (`main.tex:469-477`): as $\gamma_2 \to \infty$, the asymptotic variance $\sigma^2$ of
$\sqrt{k}(\widehat{\gamma}_1 - \gamma_1)$ converges to the classical Hill variance
$\gamma_1^2$. -/
theorem remark3_asymptoticVariance_tendsto {γ₁ : ℝ} (hγ₁ : 0 < γ₁) :
    Tendsto (fun γ₂ : ℝ ↦ asymptoticVariance γ₁ γ₂) atTop (𝓝 (γ₁ ^ 2)) := by
  have hγ : Tendsto (fun γ₂ : ℝ ↦ harmonicTailIndex γ₁ γ₂) atTop (𝓝 γ₁) :=
    tendsto_harmonicTailIndex_atTop hγ₁
  have hratio : Tendsto (fun γ₂ : ℝ ↦ γ₁ / γ₂) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hnum : Tendsto (fun γ₂ : ℝ ↦
      (harmonicTailIndex γ₁ γ₂) ^ 2 * (1 + γ₁ / γ₂) * (1 + (γ₁ / γ₂) ^ 2)) atTop
      (𝓝 (γ₁ ^ 2 * (1 + 0) * (1 + 0 ^ 2))) :=
    ((hγ.pow 2).mul (tendsto_const_nhds.add hratio)).mul
      (tendsto_const_nhds.add (hratio.pow 2))
  have hden : Tendsto (fun γ₂ : ℝ ↦ (1 - γ₁ / γ₂) ^ 3) atTop (𝓝 ((1 - 0) ^ 3)) :=
    (tendsto_const_nhds.sub hratio).pow 3
  have hlim : Tendsto (fun γ₂ : ℝ ↦
      (harmonicTailIndex γ₁ γ₂) ^ 2 * (1 + γ₁ / γ₂) * (1 + (γ₁ / γ₂) ^ 2) /
        (1 - γ₁ / γ₂) ^ 3) atTop
      (𝓝 (γ₁ ^ 2 * (1 + 0) * (1 + 0 ^ 2) / (1 - 0) ^ 3)) :=
    hnum.div hden (by norm_num)
  have hlim' : Tendsto (fun γ₂ : ℝ ↦
      (harmonicTailIndex γ₁ γ₂) ^ 2 * (1 + γ₁ / γ₂) * (1 + (γ₁ / γ₂) ^ 2) /
        (1 - γ₁ / γ₂) ^ 3) atTop (𝓝 (γ₁ ^ 2)) := by
    simpa using hlim
  exact hlim'.congr fun γ₂ ↦ (asymptoticVariance_apply γ₁ γ₂).symm

end Papers.arxiv_1507_01548
