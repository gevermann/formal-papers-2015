module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. El-Damcese, Abdelfattah Mustafa, B.
   S. El-Desouky, M. E. Mustafa, "The Odd Generalized Exponential Gompertz Distribution",
   arXiv:1507.06400, https://arxiv.org/abs/1507.06400. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1507_06400.Basic
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Cdf

/-!
# The Odd Generalized Exponential Gompertz Distribution: Quantiles, Median, and Mode

This module formalizes Sections 3.1 and 3.2 of El-Damcese, Mustafa, El-Desouky, and Mustafa
(`arXiv:1507.06400`), establishing the quantile function, median, measure-theoretic generalized
inverse bridge, density derivative, log-density derivative, tail limits, and existence of an
interior mode for the Odd Generalized Exponential Gompertz ($\mathrm{OGE\text{-}G}$)
distribution.

## Main definitions

* `Papers.arxiv_1507_06400.ogeGMedian` — the median of the
  $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution;
* `Papers.arxiv_1507_06400.ogeGModeEq` — the nonlinear mode equation obtained by differentiating
  the $\mathrm{OGE\text{-}G}$ probability density function.

## Main results

* `Papers.arxiv_1507_06400.ogeGMedian_pos` and
  `Papers.arxiv_1507_06400.ogeGCDF_ogeGMedian` — positivity and exact half-mass property of
  `ogeGMedian`;
* `Papers.arxiv_1507_06400.quantile_ogeGMeasure`, `Papers.arxiv_1507_06400.median_ogeGMeasure`,
  `Papers.arxiv_1507_06400.strictMonoOn_quantile_ogeGMeasure`,
  `Papers.arxiv_1507_06400.continuousOn_quantile_ogeGMeasure`,
  `Papers.arxiv_1507_06400.tendsto_quantile_ogeGMeasure_nhdsGT_zero`, and
  `Papers.arxiv_1507_06400.tendsto_quantile_ogeGMeasure_nhdsLT_one` — identification of
  `(ogeGMeasure α lam c β).quantile` with `ogeGQuantile` on `(0, 1)`, strict monotonicity,
  continuity, and boundary limits `0` and `⊤` in `EReal`;
* `Papers.arxiv_1507_06400.hasDerivAt_ogeGPDFReal`,
  `Papers.arxiv_1507_06400.deriv_ogeGPDFReal_eq_zero_iff`, and
  `Papers.arxiv_1507_06400.hasDerivAt_log_ogeGPDFReal` — derivative and log-derivative of the
  $\mathrm{OGE\text{-}G}$ density on $(0, \infty)$ and equivalence of critical points with
  roots of `ogeGModeEq`;
* `Papers.arxiv_1507_06400.tendsto_ogeGPDFReal_nhdsGT_zero`,
  `Papers.arxiv_1507_06400.tendsto_ogeGPDFReal_atTop`,
  `Papers.arxiv_1507_06400.exists_isMaxOn_ogeGPDFReal`,
  `Papers.arxiv_1507_06400.exists_mode_of_one_lt_beta`, and
  `Papers.arxiv_1507_06400.exists_isMaxOn_ogeGPDFReal_benchmark` — vanishing of the density
  at `0⁺` (for `1 < β`) and `+∞`, global maximization on `[0, ∞)`, and existence of a strictly
  positive mode solving `ogeGModeEq`.

## Source correspondence

* Section 3.1, Eqs. (`quan`), (`7`), (`8`): `ogeGMedian`, `ogeGMedian_pos`, `ogeGCDF_ogeGMedian`,
  `quantile_ogeGMeasure`, `median_ogeGMeasure`, `strictMonoOn_quantile_ogeGMeasure`,
  `continuousOn_quantile_ogeGMeasure`, `tendsto_quantile_ogeGMeasure_nhdsGT_zero`,
  `tendsto_quantile_ogeGMeasure_nhdsLT_one`.
* Section 3.2, Eq. (`9`): `ogeGModeEq`, `hasDerivAt_ogeGPDFReal`, `deriv_ogeGPDFReal_eq_zero_iff`,
  `hasDerivAt_log_ogeGPDFReal`, `tendsto_ogeGPDFReal_nhdsGT_zero`, `tendsto_ogeGPDFReal_atTop`,
  `exists_isMaxOn_ogeGPDFReal`, `exists_mode_of_one_lt_beta`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology

namespace Papers.arxiv_1507_06400

/-! ### Quantile Function and Median -/

/-- Median of the $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution, defined as the
quantile at probability level `1 / 2`. -/
@[expose] def ogeGMedian (α lam c β : ℝ) : ℝ :=
  ogeGQuantile α lam c β (1 / 2)

/-- Unfolding lemma for `ogeGMedian`. -/
theorem ogeGMedian_def (α lam c β : ℝ) :
    ogeGMedian α lam c β = ogeGQuantile α lam c β (1 / 2) := rfl

/-- At positive parameters, `ogeGMedian` is strictly positive. -/
theorem ogeGMedian_pos {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) : 0 < ogeGMedian α lam c β :=
  ogeGQuantile_pos hα hlam hc hβ (by norm_num)

/-- At positive parameters, evaluating `ogeGCDF` at `ogeGMedian` equals `1 / 2`. -/
theorem ogeGCDF_ogeGMedian {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) : ogeGCDF α lam c β (ogeGMedian α lam c β) = 1 / 2 :=
  ogeGCDF_ogeGQuantile hα hlam hc hβ (by norm_num)

/-- At positive parameters and interior probability level `q ∈ (0, 1)`, TauCeti's generalized
inverse `(ogeGMeasure α lam c β).quantile q` equals `ogeGQuantile α lam c β q`. -/
@[simp]
theorem quantile_ogeGMeasure {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) {q : ℝ} (hq : q ∈ Ioo 0 1) :
    (ogeGMeasure α lam c β).quantile q = ogeGQuantile α lam c β q := by
  let _ := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  have hae : ∀ᵐ y ∂ogeGMeasure α lam c β, y ∈ Ici (0 : ℝ) :=
    (ae_pos_ogeGMeasure α lam c β).mono fun _ hy ↦ hy.le
  have hcont : Continuous (ProbabilityTheory.cdf (ogeGMeasure α lam c β)) := by
    rw [funext (cdf_ogeGMeasure_eq hα hlam hc hβ)]
    exact continuous_ogeGCDF α lam c β
  have hmono : StrictMonoOn (ProbabilityTheory.cdf (ogeGMeasure α lam c β)) (Ici 0) :=
    (strictMonoOn_ogeGCDF hα hlam hc hβ).congr fun y _ ↦
      (cdf_ogeGMeasure_eq hα hlam hc hβ y).symm
  refine (Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn (ogeGMeasure α lam c β)
    ordConnected_Ici hae hcont hmono hq).mpr ⟨(ogeGQuantile_pos hα hlam hc hβ hq).le, ?_⟩
  rw [cdf_ogeGMeasure_eq hα hlam hc hβ, ogeGCDF_ogeGQuantile hα hlam hc hβ hq]

/-- At positive parameters, `(ogeGMeasure α lam c β).quantile (1 / 2)` equals
`ogeGMedian α lam c β`. -/
theorem median_ogeGMeasure {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) :
    (ogeGMeasure α lam c β).quantile (1 / 2) = ogeGMedian α lam c β := by
  rw [quantile_ogeGMeasure hα hlam hc hβ (by norm_num), ogeGMedian_def]

/-- At positive parameters, `(ogeGMeasure α lam c β).quantile` is strictly increasing on
`(0, 1)`. -/
theorem strictMonoOn_quantile_ogeGMeasure {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) :
    StrictMonoOn (ogeGMeasure α lam c β).quantile (Ioo 0 1) := by
  let _ := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  exact Measure.strictMonoOn_quantile_of_noAtoms _

/-- At positive parameters, `(ogeGMeasure α lam c β).quantile` is continuous on `(0, 1)`. -/
theorem continuousOn_quantile_ogeGMeasure {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) :
    ContinuousOn (ogeGMeasure α lam c β).quantile (Ioo 0 1) := by
  have hmono : StrictMonoOn (ProbabilityTheory.cdf (ogeGMeasure α lam c β)) (Ici 0) :=
    (strictMonoOn_ogeGCDF hα hlam hc hβ).congr fun y _ ↦
      (cdf_ogeGMeasure_eq hα hlam hc hβ y).symm
  refine Measure.continuousOn_quantile_of_strictMonoOn (ogeGMeasure α lam c β)
    ordConnected_Ici hmono fun q hq ↦ ?_
  rw [mem_Ici, quantile_ogeGMeasure hα hlam hc hβ hq]
  exact (ogeGQuantile_pos hα hlam hc hβ hq).le

/-- At positive parameters, `(ogeGMeasure α lam c β).quantile q` tends to `0` in `EReal` as
`q → 0⁺`. -/
theorem tendsto_quantile_ogeGMeasure_nhdsGT_zero {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (fun q ↦ ((ogeGMeasure α lam c β).quantile q : EReal)) (𝓝[>] 0) (𝓝 0) := by
  let _ := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  refine Measure.tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos (ogeGMeasure α lam c β)
    ((ae_pos_ogeGMeasure α lam c β).mono fun _ hx ↦ hx.le) fun x hx ↦ ?_
  rw [cdf_ogeGMeasure_eq hα hlam hc hβ]
  exact ogeGCDF_pos hα hlam hc hβ hx

/-- At positive parameters, `(ogeGMeasure α lam c β).quantile q` tends to `⊤` in `EReal` as
`q → 1⁻`. -/
theorem tendsto_quantile_ogeGMeasure_nhdsLT_one {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (fun q ↦ ((ogeGMeasure α lam c β).quantile q : EReal)) (𝓝[<] 1) (𝓝 ⊤) := by
  refine Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one (ogeGMeasure α lam c β) fun x ↦ ?_
  rw [cdf_ogeGMeasure_eq hα hlam hc hβ]
  exact ogeGCDF_lt_one α lam c β x

/-- At positive parameters, `ogeGQuantile α lam c β q` tends to `0` as `q → 0⁺`. -/
theorem tendsto_ogeGQuantile_nhdsGT_zero {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (ogeGQuantile α lam c β) (𝓝[>] 0) (𝓝 0) := by
  have hlim := EReal.tendsto_coe.1 (tendsto_quantile_ogeGMeasure_nhdsGT_zero hα hlam hc hβ)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  exact quantile_ogeGMeasure hα hlam hc hβ hq

/-- At positive parameters, `ogeGQuantile α lam c β q` tends to `+∞` as `q → 1⁻`. -/
theorem tendsto_ogeGQuantile_nhdsLT_one {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (ogeGQuantile α lam c β) (𝓝[<] 1) atTop := by
  have hlim := EReal.tendsto_coe_nhds_top_iff.1
    (tendsto_quantile_ogeGMeasure_nhdsLT_one hα hlam hc hβ)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact quantile_ogeGMeasure hα hlam hc hβ hq

/-! ### Mode Equation, Density Derivatives, and Existence of the Mode -/

/-- Left-hand side of the nonlinear mode equation for the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution. -/
@[expose] def ogeGModeEq (α lam c β x : ℝ) : ℝ :=
  (c + lam * Real.exp (c * x) -
      α * lam * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1))) *
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) +
  α * lam * (β - 1) * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
    Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))

/-- Unfolding lemma for `ogeGModeEq`. -/
theorem ogeGModeEq_def (α lam c β x : ℝ) : ogeGModeEq α lam c β x =
    (c + lam * Real.exp (c * x) -
        α * lam * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1))) *
      (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) +
    α * lam * (β - 1) * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
      Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) := rfl

private lemma one_sub_exp_ogeG_pos {α lam c x : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hx : 0 < x) :
    0 < 1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) := by
  have hin : 0 < α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1) :=
    mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (div_pos hlam hc) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hx))))))
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

private def ogeGPDFRealRaw (α lam c β x : ℝ) : ℝ :=
  α * β * lam * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
    Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) *
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) ^ (β - 1)

private lemma hasDerivAt_ogeGPDFRealRaw {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ogeGPDFRealRaw α lam c β)
      ((ogeGPDFReal α lam c β x /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)))) *
        ogeGModeEq α lam c β x) x := by
  set A : ℝ := Real.exp (c * x)
  set B : ℝ := Real.exp ((lam / c) * (Real.exp (c * x) - 1))
  set E : ℝ := Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))
  set U : ℝ := 1 - E
  have hU : 0 < U := one_sub_exp_ogeG_pos hα hlam hc hx
  have hA : HasDerivAt (fun y : ℝ ↦ Real.exp (c * y)) (c * A) x := by
    simpa [A, mul_comm] using ((hasDerivAt_id x).const_mul c).exp
  have hB : HasDerivAt (fun y : ℝ ↦ Real.exp ((lam / c) * (Real.exp (c * y) - 1)))
      (lam * A * B) x := by
    refine ((hA.sub_const 1).const_mul (lam / c)).exp.congr_deriv ?_
    dsimp [A, B]; field_simp [hc.ne']
  have hE : HasDerivAt
      (fun y : ℝ ↦ Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * y) - 1)) - 1)))
      (-α * lam * A * B * E) x := by
    refine ((hB.sub_const 1).const_mul (-α)).exp.congr_deriv ?_
    dsimp [A, B, E]; ring
  have hU_deriv : HasDerivAt
      (fun y : ℝ ↦ 1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * y) - 1)) - 1)))
      (α * lam * A * B * E) x := by
    refine hE.const_sub 1 |>.congr_deriv ?_
    ring
  have hUrpow : HasDerivAt
      (fun y : ℝ ↦ (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * y) - 1)) - 1))) ^
        (β - 1))
      ((β - 1) * U ^ (β - 2) * (α * lam * A * B * E)) x := by
    refine (hU_deriv.rpow_const (p := β - 1) (Or.inl hU.ne')).congr_deriv ?_
    dsimp [U, E]; ring_nf
  have hprod := (((hA.mul hB).mul hE).mul hUrpow).const_mul (α * β * lam)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · unfold ogeGPDFRealRaw; simp only [Pi.mul_apply]; ring
  · rw [ogeGPDFReal_of_pos hα hlam hc hβ hx, ogeGModeEq_def]
    change (α * β * lam) * ((((c * A) * B + A * (lam * A * B)) * E +
        (A * B) * (-α * lam * A * B * E)) * U ^ (β - 1) +
        ((A * B) * E) * ((β - 1) * U ^ (β - 2) * (α * lam * A * B * E))) =
      ((α * β * lam * A * B * E * U ^ (β - 1)) / U) *
        ((c + lam * A - α * lam * A * B) * U + α * lam * (β - 1) * A * B * E)
    have hpow : U ^ (β - 2) = U ^ (β - 1) / U := by
      rw [show β - 2 = (β - 1) - 1 by ring, Real.rpow_sub_one hU.ne']
    rw [hpow]
    field_simp [hU.ne']
    ring

/-- At positive parameters and positive argument, `ogeGPDFReal` is differentiable with derivative
expressed via `ogeGModeEq`. -/
theorem hasDerivAt_ogeGPDFReal {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ogeGPDFReal α lam c β)
      ((ogeGPDFReal α lam c β x /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)))) *
        ogeGModeEq α lam c β x) x := by
  refine (hasDerivAt_ogeGPDFRealRaw hα hlam hc hβ hx).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [ogeGPDFReal_of_pos hα hlam hc hβ hy, ogeGPDFRealRaw]

/-- At positive parameters and positive argument, the derivative of `ogeGPDFReal` vanishes if and
only if `ogeGModeEq` vanishes. -/
theorem deriv_ogeGPDFReal_eq_zero_iff {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) {x : ℝ} (hx : 0 < x) :
    deriv (ogeGPDFReal α lam c β) x = 0 ↔ ogeGModeEq α lam c β x = 0 := by
  rw [(hasDerivAt_ogeGPDFReal hα hlam hc hβ hx).deriv, mul_eq_zero]
  have hpre : ogeGPDFReal α lam c β x /
      (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) ≠ 0 :=
    (div_pos (ogeGPDFReal_pos hα hlam hc hβ hx) (one_sub_exp_ogeG_pos hα hlam hc hx)).ne'
  exact or_iff_right hpre

/-- At positive parameters and positive argument, `Real.log ∘ ogeGPDFReal` is differentiable with
derivative `ogeGModeEq / (1 - exp (-α * (exp ((lam / c) * (exp (c * x) - 1)) - 1)))`. -/
theorem hasDerivAt_log_ogeGPDFReal {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (ogeGPDFReal α lam c β t))
      (ogeGModeEq α lam c β x /
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)))) x := by
  have hf := hasDerivAt_ogeGPDFReal hα hlam hc hβ hx
  have hfne : ogeGPDFReal α lam c β x ≠ 0 := (ogeGPDFReal_pos hα hlam hc hβ hx).ne'
  have hUne : 1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) ≠ 0 :=
    (one_sub_exp_ogeG_pos hα hlam hc hx).ne'
  refine (hf.log hfne).congr_deriv ?_
  field_simp [hfne, hUne]

private lemma continuous_ogeGPDFRealRaw {α lam c β : ℝ} (hβ : 1 < β) :
    Continuous (ogeGPDFRealRaw α lam c β) := by
  unfold ogeGPDFRealRaw
  fun_prop (disch := linarith)

private lemma ogeGPDFRealRaw_zero {α lam c β : ℝ} (hβ : 1 < β) :
    ogeGPDFRealRaw α lam c β 0 = 0 := by
  unfold ogeGPDFRealRaw
  simp [Real.zero_rpow (by linarith : β - 1 ≠ 0)]

/-- When `1 < β`, `ogeGPDFReal` tends to `0` as `x → 0⁺`. -/
theorem tendsto_ogeGPDFReal_nhdsGT_zero {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 1 < β) :
    Tendsto (ogeGPDFReal α lam c β) (𝓝[>] 0) (𝓝 0) := by
  have hraw : Tendsto (ogeGPDFRealRaw α lam c β) (𝓝[>] 0) (𝓝 0) := by
    have hcont :=
      (continuous_ogeGPDFRealRaw (α := α) (lam := lam) (c := c) hβ).continuousAt (x := 0)
    rw [ContinuousAt, ogeGPDFRealRaw_zero hβ] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  refine hraw.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [ogeGPDFReal_of_pos hα hlam hc (one_pos.trans hβ) hx, ogeGPDFRealRaw]

/-- At positive parameters, `ogeGPDFReal` tends to `0` at `+∞`. -/
theorem tendsto_ogeGPDFReal_atTop {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (ogeGPDFReal α lam c β) atTop (𝓝 0) := by
  let u : ℝ → ℝ := fun x ↦ (lam / c) * (Real.exp (c * x) - 1)
  let z : ℝ → ℝ := fun x ↦ Real.exp (u x)
  have hu_top : Tendsto u atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.exp (c * x) - 1) atTop atTop := by
      simpa [sub_eq_neg_add] using (tendsto_const_nhds (x := (-1 : ℝ))).add_atTop
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc))
    exact h1.const_mul_atTop (div_pos hlam hc)
  have hz_top : Tendsto z atTop atTop := Real.tendsto_exp_atTop.comp hu_top
  have hdecay : Tendsto (fun x : ℝ ↦ z x ^ 2 * Real.exp (-α * z x)) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (hz_top.const_mul_atTop hα)
    have h1 := (tendsto_const_nhds (x := (1 / α ^ 2))).mul h0
    simp only [mul_zero] at h1
    refine h1.congr fun x ↦ ?_
    dsimp only [Function.comp_def]
    rw [neg_mul]
    field_simp [hα.ne']
  have hpow1 : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-α * (z x - 1))) ^ (β - 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun x : ℝ ↦ -α * (z x - 1)) atTop atBot := by
      have hz1 : Tendsto (fun x : ℝ ↦ z x - 1) atTop atTop := by
        simpa [sub_eq_neg_add] using (tendsto_const_nhds (x := (-1 : ℝ))).add_atTop hz_top
      simpa only [Function.comp_def, neg_mul] using
        tendsto_neg_atTop_atBot.comp (hz1.const_mul_atTop hα)
    have hbase : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-α * (z x - 1))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hsub)
    have hrpow : ContinuousAt (fun t : ℝ ↦ t ^ (β - 1)) 1 :=
      Real.continuousAt_rpow_const 1 (β - 1) (Or.inl one_ne_zero)
    simpa [Function.comp_def, Real.one_rpow] using hrpow.tendsto.comp hbase
  set C : ℝ := α * β * lam * (c / lam + 1) * Real.exp α
  have hupper : Tendsto
      (fun x : ℝ ↦ C * (z x ^ 2 * Real.exp (-α * z x)) *
        (1 - Real.exp (-α * (z x - 1))) ^ (β - 1)) atTop (𝓝 0) := by
    simpa [C] using ((tendsto_const_nhds (x := C)).mul hdecay).mul hpow1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (ogeGPDFReal_nonneg α lam c β)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [ogeGPDFReal_of_pos hα hlam hc hβ hx]
  have hu_pos : 0 < u x :=
    mul_pos (div_pos hlam hc) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hx)))
  have hz_pos : 0 < z x := Real.exp_pos (u x)
  have huz : u x ≤ z x := by linarith [Real.add_one_le_exp (u x)]
  have h1z : 1 ≤ z x := (Real.one_lt_exp_iff.mpr hu_pos).le
  have hexp_cx : Real.exp (c * x) ≤ (c / lam + 1) * z x := by
    have hcx_eq : Real.exp (c * x) = (c / lam) * u x + 1 := by
      dsimp [u]; field_simp [hc.ne', hlam.ne']; ring
    have hcl_pos : 0 < c / lam := div_pos hc hlam
    nlinarith
  have hexp_alpha : Real.exp (-α * (z x - 1)) = Real.exp α * Real.exp (-α * z x) := by
    rw [← Real.exp_add]; ring_nf
  have hU_nonneg : 0 ≤ (1 - Real.exp (-α * (z x - 1))) ^ (β - 1) :=
    Real.rpow_nonneg (one_sub_exp_ogeG_pos hα hlam hc hx).le _
  have hE_pos : 0 < Real.exp (-α * z x) := Real.exp_pos _
  have hpre_nonneg : 0 ≤ α * β * lam := by positivity
  calc α * β * lam * Real.exp (c * x) * z x * Real.exp (-α * (z x - 1)) *
        (1 - Real.exp (-α * (z x - 1))) ^ (β - 1)
      = (α * β * lam) * (Real.exp (c * x) * z x) * (Real.exp α * Real.exp (-α * z x)) *
          (1 - Real.exp (-α * (z x - 1))) ^ (β - 1) := by
        rw [hexp_alpha]; ring
    _ ≤ (α * β * lam) * (((c / lam + 1) * z x) * z x) * (Real.exp α * Real.exp (-α * z x)) *
          (1 - Real.exp (-α * (z x - 1))) ^ (β - 1) := by
        gcongr
    _ = C * (z x ^ 2 * Real.exp (-α * z x)) * (1 - Real.exp (-α * (z x - 1))) ^ (β - 1) := by
        dsimp [C]; ring

/-- When `1 < β`, `ogeGPDFReal` attains a global maximum on `[0, ∞)` at a strictly positive point
`x₀`, and `x₀` satisfies the nonlinear mode equation `ogeGModeEq α lam c β x₀ = 0`. -/
theorem exists_isMaxOn_ogeGPDFReal {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 1 < β) :
    ∃ x₀ ∈ Ioi (0 : ℝ),
      IsMaxOn (ogeGPDFReal α lam c β) (Ici 0) x₀ ∧ ogeGModeEq α lam c β x₀ = 0 := by
  have hβ0 : 0 < β := one_pos.trans hβ
  have hf1 : 0 < ogeGPDFReal α lam c β 1 := ogeGPDFReal_pos hα hlam hc hβ0 one_pos
  obtain ⟨M₀, hM₀⟩ :=
    eventually_atTop.mp ((tendsto_ogeGPDFReal_atTop hα hlam hc hβ0).eventually_lt_const hf1)
  set M : ℝ := max M₀ 1
  have h1M : 1 ≤ M := le_max_right M₀ 1
  have hM0M : M₀ ≤ M := le_max_left M₀ 1
  have hcont_Ici : ContinuousOn (ogeGPDFReal α lam c β) (Ici 0) := by
    refine (continuous_ogeGPDFRealRaw (α := α) (lam := lam) (c := c) hβ).continuousOn.congr ?_
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx'
    · rw [ogeGPDFReal_of_nonpos le_rfl, ogeGPDFRealRaw_zero hβ]
    · rw [ogeGPDFReal_of_pos hα hlam hc hβ0 hx', ogeGPDFRealRaw]
  have hne : (Icc (0 : ℝ) M).Nonempty := ⟨1, zero_le_one, h1M⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (hcont_Ici.mono Icc_subset_Ici_self)
  have h1_mem : (1 : ℝ) ∈ Icc 0 M := ⟨zero_le_one, h1M⟩
  have hfx₀_pos : 0 < ogeGPDFReal α lam c β x₀ := hf1.trans_le (hx₀_max h1_mem)
  have hx₀_pos : x₀ ∈ Ioi (0 : ℝ) := by
    rcases eq_or_lt_of_le hx₀_mem.1 with h0 | hx₀'
    · rw [← h0, ogeGPDFReal_of_nonpos le_rfl] at hfx₀_pos
      exact absurd hfx₀_pos (lt_irrefl 0)
    · exact hx₀'
  have hx₀_global : IsMaxOn (ogeGPDFReal α lam c β) (Ici 0) x₀ := by
    intro x hx
    rcases le_or_gt x M with hxM | hxM
    · exact hx₀_max ⟨hx, hxM⟩
    · exact (hM₀ x (hM0M.trans hxM.le)).le.trans (hx₀_max h1_mem)
  have hloc : IsLocalMax (ogeGPDFReal α lam c β) x₀ :=
    IsMaxOn.isLocalMax (fun y hy ↦ hx₀_global (Ioi_subset_Ici_self hy))
      (isOpen_Ioi.mem_nhds hx₀_pos)
  exact ⟨x₀, hx₀_pos, hx₀_global,
    (deriv_ogeGPDFReal_eq_zero_iff hα hlam hc hβ0 hx₀_pos).mp hloc.deriv_eq_zero⟩

/-- When `1 < β`, the nonlinear mode equation `ogeGModeEq α lam c β x₀ = 0` admits at least one
strictly positive solution. -/
theorem exists_mode_of_one_lt_beta {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 1 < β) :
    ∃ x₀ ∈ Ioi (0 : ℝ), ogeGModeEq α lam c β x₀ = 0 := by
  obtain ⟨x₀, hx₀, _, hmode⟩ := exists_isMaxOn_ogeGPDFReal hα hlam hc hβ
  exact ⟨x₀, hx₀, hmode⟩

/-- Concrete intended-domain non-vacuity witness: for unit scale parameters and shape `2`,
`ogeGPDFReal` attains a global maximum on `[0, ∞)` at a strictly positive mode solving
`ogeGModeEq`. -/
theorem exists_isMaxOn_ogeGPDFReal_benchmark :
    ∃ x₀ ∈ Ioi (0 : ℝ),
      IsMaxOn (ogeGPDFReal 1 1 1 2) (Ici 0) x₀ ∧ ogeGModeEq 1 1 1 2 x₀ = 0 :=
  exists_isMaxOn_ogeGPDFReal one_pos one_pos one_pos one_lt_two

end Papers.arxiv_1507_06400
