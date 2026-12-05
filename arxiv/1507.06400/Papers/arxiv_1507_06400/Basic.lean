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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gompertz.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Hazard

/-!
# The Odd Generalized Exponential Gompertz Distribution: Foundations

This module formalizes the foundational definitions and distributional theory of the Odd
Generalized Exponential Gompertz ($\mathrm{OGE\text{-}G}$) distribution introduced by
El-Damcese, Mustafa, El-Desouky, and Mustafa (`arXiv:1507.06400`).

Applying the Odd Generalized Exponential ($\mathrm{OGE}$) generator with positive parameters
$\alpha, \beta > 0$ to a baseline Gompertz cumulative distribution function with parameters
$\lambda / c > 0$ and $c > 0$ yields a four-parameter lifetime distribution on $(0, \infty)$ with
cumulative distribution function
$$F(x) = \left(1 - \exp\!\left(-\alpha \left(\exp\!\left(\frac{\lambda}{c}(e^{cx} - 1)\right)
  - 1\right)\right)\right)^\beta, \qquad x > 0.$$

## Main definitions

* `Papers.arxiv_1507_06400.geCDF` and `Papers.arxiv_1507_06400.oddGenExpCDF` — cumulative
  distribution functions of the generalized exponential ($\mathrm{GE}$) and odd generalized
  exponential ($\mathrm{OGE}$) families;
* `Papers.arxiv_1507_06400.ogeGCDF`, `Papers.arxiv_1507_06400.ogeGPDFReal`,
  `Papers.arxiv_1507_06400.ogeGPDF`, `Papers.arxiv_1507_06400.ogeGMeasure` — the
  $\mathrm{OGE\text{-}G}$ cumulative distribution function, real and extended densities, and
  probability measure, totalized to zero outside the positive parameter octant;
* `Papers.arxiv_1507_06400.ogeGSurvival`, `Papers.arxiv_1507_06400.ogeGHazard`,
  `Papers.arxiv_1507_06400.ogeGQuantile` — the survival function, hazard rate function, and
  quantile function.

## Main results

* `Papers.arxiv_1507_06400.oddGenExpCDF_gompertz_eq_ogeGCDF` — identifies `ogeGCDF` as the
  $\mathrm{OGE}$ transform of `TauCeti.Probability.gompertzMeasure (lam / c) c`;
* `Papers.arxiv_1507_06400.hasDerivAt_ogeGCDF` and `Papers.arxiv_1507_06400.continuous_ogeGCDF`
  — differentiability on $(0, \infty)$ and global continuity of `ogeGCDF`;
* `Papers.arxiv_1507_06400.ogeGMeasure_eq_map_uniformMeasure` — realizes `ogeGMeasure` as the
  pushforward of `TauCeti.Probability.uniformMeasure 0 1` under `ogeGQuantile`;
* `Papers.arxiv_1507_06400.isProbabilityMeasure_ogeGMeasure_iff`,
  `Papers.arxiv_1507_06400.cdf_ogeGMeasure_eq`, `Papers.arxiv_1507_06400.support_ogeGMeasure`,
  and `Papers.arxiv_1507_06400.one_sub_cdf_ogeGMeasure_eq_exp_neg_integral_hazard` —
  normalization, closed-form CDF, topological support $[0, \infty)$, and hazard reconstruction.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_1507_06400

variable {α lam c β q x : ℝ} {G : ℝ → ℝ}

/-! ### Generalized Exponential and Odd Generalized Exponential Families -/

/-- Cumulative distribution function of the generalized exponential ($\mathrm{GE}$) distribution
with scale $\alpha$ and shape $\beta$, vanishing on $(-\infty, 0]$. -/
@[expose] def geCDF (α β x : ℝ) : ℝ :=
  if 0 < x then (1 - Real.exp (-α * x)) ^ β else 0

/-- Unfolding lemma for `geCDF`. -/
theorem geCDF_def (α β x : ℝ) :
    geCDF α β x = if 0 < x then (1 - Real.exp (-α * x)) ^ β else 0 := rfl

/-- On $(0, \infty)$, the generalized exponential CDF equals `(1 - exp (-α * x)) ^ β`. -/
@[simp]
theorem geCDF_of_pos {x : ℝ} (hx : 0 < x) (α β : ℝ) :
    geCDF α β x = (1 - Real.exp (-α * x)) ^ β :=
  ite_eq_left hx

/-- On $(-\infty, 0]$, the generalized exponential CDF vanishes. -/
@[simp]
theorem geCDF_of_nonpos {x : ℝ} (hx : x ≤ 0) (α β : ℝ) : geCDF α β x = 0 :=
  ite_eq_right (not_lt.mpr hx)

/-- Cumulative distribution function of the odd generalized exponential ($\mathrm{OGE}$) family
generated from baseline function `G` with parameters `α` and `β`. -/
@[expose] def oddGenExpCDF (G : ℝ → ℝ) (α β x : ℝ) : ℝ :=
  if G x ≤ 0 then 0
  else if G x < 1 then (1 - Real.exp (-α * (G x / (1 - G x)))) ^ β else 1

/-- Unfolding lemma for `oddGenExpCDF`. -/
theorem oddGenExpCDF_def (G : ℝ → ℝ) (α β x : ℝ) :
    oddGenExpCDF G α β x = if G x ≤ 0 then 0
      else if G x < 1 then (1 - Real.exp (-α * (G x / (1 - G x)))) ^ β else 1 := rfl

/-- When `G x ≤ 0`, the odd generalized exponential CDF vanishes. -/
@[simp]
theorem oddGenExpCDF_of_nonpos {G : ℝ → ℝ} {x : ℝ} (hx : G x ≤ 0) (α β : ℝ) :
    oddGenExpCDF G α β x = 0 :=
  ite_eq_left hx

/-- When `0 < G x < 1`, the odd generalized exponential CDF has its exponential-power form. -/
@[simp]
theorem oddGenExpCDF_of_mem_Ioo {G : ℝ → ℝ} {x : ℝ} (hx : G x ∈ Ioo 0 1) (α β : ℝ) :
    oddGenExpCDF G α β x = (1 - Real.exp (-α * (G x / (1 - G x)))) ^ β := by
  rw [oddGenExpCDF, ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2]

/-- When `1 ≤ G x`, the odd generalized exponential CDF equals `1`. -/
@[simp]
theorem oddGenExpCDF_of_one_le {G : ℝ → ℝ} {x : ℝ} (hx : 1 ≤ G x) (α β : ℝ) :
    oddGenExpCDF G α β x = 1 := by
  rw [oddGenExpCDF, ite_eq_right (not_le.mpr (zero_lt_one.trans_le hx)),
    ite_eq_right (not_lt.mpr hx)]

private lemma one_sub_exp_odds_mem_Ioo {α u : ℝ} (hα : 0 < α) (hu : u ∈ Ioo 0 1) :
    1 - Real.exp (-α * (u / (1 - u))) ∈ Ioo 0 1 := by
  have hpos : 0 < α * (u / (1 - u)) := mul_pos hα (div_pos hu.1 (sub_pos.mpr hu.2))
  have hexp : Real.exp (-α * (u / (1 - u))) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  exact ⟨sub_pos.mpr hexp.2, sub_lt_self 1 hexp.1⟩

/-- For `0 < α`, the odd generalized exponential CDF is everywhere nonnegative. -/
theorem oddGenExpCDF_nonneg {α : ℝ} (hα : 0 < α) (G : ℝ → ℝ) (β x : ℝ) :
    0 ≤ oddGenExpCDF G α β x := by
  rcases le_or_gt (G x) 0 with hx₀ | hx₀
  · rw [oddGenExpCDF_of_nonpos hx₀]
  · rcases lt_or_ge (G x) 1 with hx₁ | hx₁
    · rw [oddGenExpCDF_of_mem_Ioo ⟨hx₀, hx₁⟩]
      exact Real.rpow_nonneg (one_sub_exp_odds_mem_Ioo hα ⟨hx₀, hx₁⟩).1.le β
    · rw [oddGenExpCDF_of_one_le hx₁]
      exact zero_le_one

/-- For `0 < α` and `0 < β`, the odd generalized exponential CDF is everywhere at most `1`. -/
theorem oddGenExpCDF_le_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (G : ℝ → ℝ) (x : ℝ) :
    oddGenExpCDF G α β x ≤ 1 := by
  rcases le_or_gt (G x) 0 with hx₀ | hx₀
  · rw [oddGenExpCDF_of_nonpos hx₀]
    exact zero_le_one
  · rcases lt_or_ge (G x) 1 with hx₁ | hx₁
    · rw [oddGenExpCDF_of_mem_Ioo ⟨hx₀, hx₁⟩]
      have hm := one_sub_exp_odds_mem_Ioo hα ⟨hx₀, hx₁⟩
      exact Real.rpow_le_one hm.1.le hm.2.le hβ.le
    · rw [oddGenExpCDF_of_one_le hx₁]

/-- For `0 < G x < 1`, `oddGenExpCDF G α β x` is the generalized exponential CDF evaluated at the
odds `G x / (1 - G x)`. -/
theorem oddGenExpCDF_eq_geCDF_comp {G : ℝ → ℝ} {x : ℝ} (hx : G x ∈ Ioo 0 1) (α β : ℝ) :
    oddGenExpCDF G α β x = geCDF α β (G x / (1 - G x)) := by
  rw [oddGenExpCDF_of_mem_Ioo hx, geCDF_of_pos (div_pos hx.1 (sub_pos.mpr hx.2))]

/-! ### The OGE-G Distribution: Definitions and Basic API -/

/-- Cumulative distribution function of the $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$
distribution, totalized to `0` outside `{0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β ∧ 0 < x}`. -/
@[expose] def ogeGCDF (α lam c β x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β ∧ 0 < x then
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) ^ β
  else 0

/-- Unfolding lemma for `ogeGCDF`. -/
theorem ogeGCDF_def (α lam c β x : ℝ) : ogeGCDF α lam c β x =
    if 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β ∧ 0 < x then
      (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) ^ β
    else 0 := rfl

/-- Real-valued density function of the $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$
distribution, totalized to `0` outside `{0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β ∧ 0 < x}`. -/
@[expose] def ogeGPDFReal (α lam c β x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β ∧ 0 < x then
    α * β * lam * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
      Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) *
      (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) ^ (β - 1)
  else 0

/-- Unfolding lemma for `ogeGPDFReal`. -/
theorem ogeGPDFReal_def (α lam c β x : ℝ) : ogeGPDFReal α lam c β x =
    if 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β ∧ 0 < x then
      α * β * lam * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
        Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) *
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) ^ (β - 1)
    else 0 := rfl

/-- Extended-nonnegative probability density function of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution. -/
@[expose] def ogeGPDF (α lam c β x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ogeGPDFReal α lam c β x)

/-- Coercion relation between `ogeGPDF` and `ogeGPDFReal`. -/
theorem ogeGPDF_eq_ofReal (α lam c β x : ℝ) :
    ogeGPDF α lam c β x = ENNReal.ofReal (ogeGPDFReal α lam c β x) := rfl

/-- Probability measure of the $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution,
defined as Lebesgue measure weighted by `ogeGPDF α lam c β`. -/
@[expose] def ogeGMeasure (α lam c β : ℝ) : Measure ℝ :=
  volume.withDensity (ogeGPDF α lam c β)

/-- Unfolding lemma for `ogeGMeasure`. -/
theorem ogeGMeasure_def (α lam c β : ℝ) :
    ogeGMeasure α lam c β = volume.withDensity (ogeGPDF α lam c β) := rfl

/-- Survival function of the $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution. -/
@[expose] def ogeGSurvival (α lam c β x : ℝ) : ℝ := 1 - ogeGCDF α lam c β x

/-- Unfolding lemma for `ogeGSurvival`. -/
theorem ogeGSurvival_def (α lam c β x : ℝ) :
    ogeGSurvival α lam c β x = 1 - ogeGCDF α lam c β x := rfl

/-- Hazard rate function of the $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution. -/
@[expose] def ogeGHazard (α lam c β x : ℝ) : ℝ :=
  ogeGPDFReal α lam c β x / ogeGSurvival α lam c β x

/-- Unfolding lemma for `ogeGHazard`. -/
theorem ogeGHazard_def (α lam c β x : ℝ) :
    ogeGHazard α lam c β x = ogeGPDFReal α lam c β x / ogeGSurvival α lam c β x := rfl

/-- Quantile function of the $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution at
probability level `q`. -/
@[expose] def ogeGQuantile (α lam c β q : ℝ) : ℝ :=
  (1 / c) * Real.log (1 + (c / lam) * Real.log (1 - (1 / α) * Real.log (1 - q ^ (1 / β))))

/-- Unfolding lemma for `ogeGQuantile`. -/
theorem ogeGQuantile_def (α lam c β q : ℝ) : ogeGQuantile α lam c β q =
    (1 / c) * Real.log (1 + (c / lam) * Real.log (1 - (1 / α) * Real.log (1 - q ^ (1 / β)))) :=
  rfl

/-- At positive parameters and positive argument, `ogeGCDF` has its closed-form formula. -/
@[simp]
theorem ogeGCDF_of_pos (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : 0 < x) :
    ogeGCDF α lam c β x =
      (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) ^ β :=
  ite_eq_left ⟨hα, hlam, hc, hβ, hx⟩

/-- On the nonpositive half-line, `ogeGCDF` vanishes. -/
@[simp] theorem ogeGCDF_of_nonpos {x : ℝ} (hx : x ≤ 0) (α lam c β : ℝ) :
    ogeGCDF α lam c β x = 0 :=
  ite_eq_right fun h ↦ hx.not_gt h.2.2.2.2

/-- Outside the positive parameter octant, `ogeGCDF` vanishes. -/
@[simp] theorem ogeGCDF_of_not_pos (h : ¬ (0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β)) (x : ℝ) :
    ogeGCDF α lam c β x = 0 :=
  ite_eq_right fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩

/-- At positive parameters and positive argument, `ogeGPDFReal` has its closed-form formula. -/
@[simp]
theorem ogeGPDFReal_of_pos (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : 0 < x) :
    ogeGPDFReal α lam c β x =
      α * β * lam * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
        Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) *
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) ^ (β - 1) :=
  ite_eq_left ⟨hα, hlam, hc, hβ, hx⟩

/-- On the nonpositive half-line, `ogeGPDFReal` vanishes. -/
@[simp] theorem ogeGPDFReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (α lam c β : ℝ) :
    ogeGPDFReal α lam c β x = 0 :=
  ite_eq_right fun h ↦ hx.not_gt h.2.2.2.2

/-- Outside the positive parameter octant, `ogeGPDFReal` vanishes. -/
@[simp] theorem ogeGPDFReal_of_not_pos (h : ¬ (0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β)) (x : ℝ) :
    ogeGPDFReal α lam c β x = 0 :=
  ite_eq_right fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩

/-- At positive parameters and positive argument, `ogeGPDF` has its closed-form formula. -/
@[simp]
theorem ogeGPDF_of_pos (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : 0 < x) :
    ogeGPDF α lam c β x = ENNReal.ofReal
      (α * β * lam * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
        Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) *
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) ^ (β - 1)) := by
  rw [ogeGPDF_eq_ofReal, ogeGPDFReal_of_pos hα hlam hc hβ hx]

/-- On the nonpositive half-line, `ogeGPDF` vanishes. -/
@[simp] theorem ogeGPDF_of_nonpos {x : ℝ} (hx : x ≤ 0) (α lam c β : ℝ) :
    ogeGPDF α lam c β x = 0 := by
  rw [ogeGPDF_eq_ofReal, ogeGPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- Outside the positive parameter octant, `ogeGPDF` vanishes. -/
@[simp] theorem ogeGPDF_of_not_pos (h : ¬ (0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β)) (x : ℝ) :
    ogeGPDF α lam c β x = 0 := by
  rw [ogeGPDF_eq_ofReal, ogeGPDFReal_of_not_pos h, ENNReal.ofReal_zero]

/-- Outside the positive parameter octant, `ogeGMeasure` is the zero measure. -/
@[simp] theorem ogeGMeasure_of_not_pos (h : ¬ (0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β)) :
    ogeGMeasure α lam c β = 0 := by
  have hpdf : ogeGPDF α lam c β = 0 := funext (ogeGPDF_of_not_pos h)
  rw [ogeGMeasure_def, hpdf, withDensity_zero]

/-! ### Bridge to the Gompertz Baseline -/

/-- The $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ CDF equals the odd generalized
exponential transform of TauCeti's Gompertz CDF with shape `lam / c` and rate `c`. -/
theorem oddGenExpCDF_gompertz_eq_ogeGCDF (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) (x : ℝ) :
    oddGenExpCDF (ProbabilityTheory.cdf (TauCeti.Probability.gompertzMeasure (lam / c) c)) α β x =
      ogeGCDF α lam c β x := by
  rw [oddGenExpCDF_def, TauCeti.Probability.cdf_gompertzMeasure_eq (div_pos hlam hc) hc]
  rcases le_or_gt x 0 with hx | hx
  · rw [ite_eq_left hx, ite_eq_left le_rfl, ogeGCDF_of_nonpos hx]
  · have hu : 0 < (lam / c) * (Real.exp (c * x) - 1) :=
      mul_pos (div_pos hlam hc) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hx)))
    have hexp : Real.exp (-(lam / c) * (Real.exp (c * x) - 1)) ∈ Ioo 0 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    have hmem : 1 - Real.exp (-(lam / c) * (Real.exp (c * x) - 1)) ∈ Ioo 0 1 :=
      ⟨sub_pos.mpr hexp.2, sub_lt_self 1 hexp.1⟩
    rw [ite_eq_right (not_le.mpr hx), ite_eq_right (not_le.mpr hmem.1), ite_eq_left hmem.2,
      ogeGCDF_of_pos hα hlam hc hβ hx]
    have hne : Real.exp (-(lam / c) * (Real.exp (c * x) - 1)) ≠ 0 := (Real.exp_pos _).ne'
    have hneg : -(lam / c) * (Real.exp (c * x) - 1) = -((lam / c) * (Real.exp (c * x) - 1)) :=
      neg_mul _ _
    rw [sub_sub_cancel, div_sub_same hne, hneg, Real.exp_neg, one_div, inv_inv]

/-! ### Positivity, Bounds, and Measurability -/

private lemma one_sub_exp_ogeG_mem_Ioo {α lam c x : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hx : 0 < x) :
    1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) ∈ Ioo 0 1 := by
  have hin : 0 < α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1) :=
    mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (div_pos hlam hc) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hx))))))
  have hexp : Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  exact ⟨sub_pos.mpr hexp.2, sub_lt_self 1 hexp.1⟩

/-- At positive parameters and positive argument, `ogeGPDFReal` is strictly positive. -/
theorem ogeGPDFReal_pos (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : 0 < x) :
    0 < ogeGPDFReal α lam c β x := by
  rw [ogeGPDFReal_of_pos hα hlam hc hβ hx]
  have hbase := (one_sub_exp_ogeG_mem_Ioo hα hlam hc hx).1
  positivity

/-- At positive parameters, `ogeGPDFReal` is strictly positive iff the argument is positive. -/
theorem ogeGPDFReal_pos_iff (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) :
    0 < ogeGPDFReal α lam c β x ↔ 0 < x := by
  refine ⟨fun h ↦ ?_, ogeGPDFReal_pos hα hlam hc hβ⟩
  by_contra hx
  rw [ogeGPDFReal_of_nonpos (le_of_not_gt hx)] at h
  exact lt_irrefl 0 h

/-- The real density `ogeGPDFReal` is everywhere nonnegative. -/
theorem ogeGPDFReal_nonneg (α lam c β x : ℝ) : 0 ≤ ogeGPDFReal α lam c β x := by
  by_cases h : 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β ∧ 0 < x
  · exact (ogeGPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).le
  · rw [ogeGPDFReal_def, ite_eq_right h]

/-- Converting `ogeGPDF` to `ℝ` recovers `ogeGPDFReal`. -/
@[simp] theorem toReal_ogeGPDF (α lam c β x : ℝ) :
    (ogeGPDF α lam c β x).toReal = ogeGPDFReal α lam c β x :=
  ENNReal.toReal_ofReal (ogeGPDFReal_nonneg α lam c β x)

/-- At positive parameters and positive argument, `ogeGCDF` is strictly positive. -/
theorem ogeGCDF_pos (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : 0 < x) :
    0 < ogeGCDF α lam c β x := by
  rw [ogeGCDF_of_pos hα hlam hc hβ hx]
  exact Real.rpow_pos_of_pos (one_sub_exp_ogeG_mem_Ioo hα hlam hc hx).1 β

/-- Everywhere, `ogeGCDF` is strictly less than `1`. -/
theorem ogeGCDF_lt_one (α lam c β x : ℝ) : ogeGCDF α lam c β x < 1 := by
  by_cases h : 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β ∧ 0 < x
  · rw [ogeGCDF_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2]
    have hm := one_sub_exp_ogeG_mem_Ioo h.1 h.2.1 h.2.2.1 h.2.2.2.2
    exact Real.rpow_lt_one hm.1.le hm.2 h.2.2.2.1
  · rw [ogeGCDF_def, ite_eq_right h]
    exact zero_lt_one

/-- Everywhere, `ogeGCDF` is nonnegative. -/
theorem ogeGCDF_nonneg (α lam c β x : ℝ) : 0 ≤ ogeGCDF α lam c β x := by
  by_cases h : 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β ∧ 0 < x
  · exact (ogeGCDF_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).le
  · rw [ogeGCDF_def, ite_eq_right h]

/-- Everywhere, `ogeGCDF` is at most `1`. -/
theorem ogeGCDF_le_one (α lam c β x : ℝ) : ogeGCDF α lam c β x ≤ 1 :=
  (ogeGCDF_lt_one α lam c β x).le

/-- Everywhere, `ogeGSurvival` is strictly positive. -/
theorem ogeGSurvival_pos (α lam c β x : ℝ) : 0 < ogeGSurvival α lam c β x :=
  sub_pos.mpr (ogeGCDF_lt_one α lam c β x)

/-- At positive parameters and positive argument, `ogeGHazard` is strictly positive. -/
theorem ogeGHazard_pos (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : 0 < x) :
    0 < ogeGHazard α lam c β x :=
  div_pos (ogeGPDFReal_pos hα hlam hc hβ hx) (ogeGSurvival_pos α lam c β x)

/-- The real density `ogeGPDFReal` is jointly measurable in all parameters and the argument. -/
@[fun_prop] theorem measurable_uncurry_ogeGPDFReal :
    Measurable fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ ↦
      ogeGPDFReal p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 := by
  unfold ogeGPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- The extended density `ogeGPDF` is jointly measurable in all parameters and the argument. -/
@[fun_prop] theorem measurable_uncurry_ogeGPDF :
    Measurable fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ ↦
      ogeGPDF p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 :=
  measurable_uncurry_ogeGPDFReal.ennreal_ofReal

/-- The real density `ogeGPDFReal` is measurable in its sample point. -/
@[fun_prop] theorem measurable_ogeGPDFReal (α lam c β : ℝ) : Measurable (ogeGPDFReal α lam c β) :=
  measurable_uncurry_ogeGPDFReal.comp (measurable_prodMk_left (x := (((α, lam), c), β)))

/-- The extended density `ogeGPDF` is measurable in its sample point. -/
@[fun_prop] theorem measurable_ogeGPDF (α lam c β : ℝ) : Measurable (ogeGPDF α lam c β) :=
  (measurable_ogeGPDFReal α lam c β).ennreal_ofReal

/-- The measure `ogeGMeasure` is jointly measurable in all four parameters. -/
@[fun_prop] theorem measurable_ogeGMeasure :
    Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ ogeGMeasure p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  simpa only [ogeGMeasure_def] using
    measurable_withDensity (μ := volume) measurable_uncurry_ogeGPDF

/-- The quantile function `ogeGQuantile` is measurable in the probability level. -/
@[fun_prop]
theorem measurable_ogeGQuantile (α lam c β : ℝ) : Measurable (ogeGQuantile α lam c β) := by
  unfold ogeGQuantile; fun_prop

/-! ### Differentiability, Continuity, Monotonicity, and Limits of the CDF -/

private def ogeGCDFRaw (α lam c β x : ℝ) : ℝ :=
  (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))) ^ β

private lemma hasDerivAt_ogeGCDFRaw (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ogeGCDFRaw α lam c β) (ogeGPDFReal α lam c β x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (c * y) - 1) (Real.exp (c * x) * c) x := by
    simpa using ((hasDerivAt_id x).const_mul c).exp.sub_const 1
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp ((lam / c) * (Real.exp (c * y) - 1)) - 1)
      (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) * ((lam / c) * (Real.exp (c * x) * c))) x :=
    (h1.const_mul (lam / c)).exp.sub_const 1
  have h3 : HasDerivAt
      (fun y : ℝ ↦ 1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * y) - 1)) - 1)))
      (-(Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) *
        (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
          ((lam / c) * (Real.exp (c * x) * c)))))) x :=
    (h2.const_mul (-α)).exp.const_sub 1
  have hbase : 1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) ≠ 0 :=
    (one_sub_exp_ogeG_mem_Ioo hα hlam hc hx).1.ne'
  refine (h3.rpow_const (p := β) (Or.inl hbase)).congr_deriv ?_
  rw [ogeGPDFReal_of_pos hα hlam hc hβ hx]; field_simp [hc.ne']

/-- At positive parameters and positive argument, `ogeGCDF` has derivative `ogeGPDFReal`. -/
theorem hasDerivAt_ogeGCDF (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ogeGCDF α lam c β) (ogeGPDFReal α lam c β x) x := by
  refine (hasDerivAt_ogeGCDFRaw hα hlam hc hβ hx).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy; exact ogeGCDF_of_pos hα hlam hc hβ hy

/-- At every parameter tuple, `ogeGCDF` is right-continuous at `0`. -/
theorem continuousWithinAt_ogeGCDF_zero (α lam c β : ℝ) :
    ContinuousWithinAt (ogeGCDF α lam c β) (Ici 0) 0 := by
  by_cases h : 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β
  · obtain ⟨hα, hlam, hc, hβ⟩ := h
    have hcont : Continuous (ogeGCDFRaw α lam c β) := by
      unfold ogeGCDFRaw; fun_prop (disch := exact hβ.le)
    refine hcont.continuousAt.continuousWithinAt.congr (fun y hy ↦ ?_)
      (by simp [ogeGCDFRaw, hβ.ne'])
    rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy'
    · simp [ogeGCDFRaw, hβ.ne']
    · exact ogeGCDF_of_pos hα hlam hc hβ hy'
  · rw [funext (ogeGCDF_of_not_pos h)]; exact continuousWithinAt_const

/-- At every parameter tuple, `ogeGCDF` is globally continuous on `ℝ`. -/
theorem continuous_ogeGCDF (α lam c β : ℝ) : Continuous (ogeGCDF α lam c β) := by
  by_cases h : 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β
  · obtain ⟨hα, hlam, hc, hβ⟩ := h
    rw [continuous_iff_continuousAt]; intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact (ogeGCDF_of_nonpos hy.le α lam c β).symm
    · have hleft : ContinuousWithinAt (ogeGCDF α lam c β) (Iic 0) 0 :=
        continuousWithinAt_const.congr (fun y hy ↦ ogeGCDF_of_nonpos hy α lam c β)
          (ogeGCDF_of_nonpos le_rfl α lam c β)
      rw [← continuousWithinAt_univ, ← Iic_union_Ici]
      exact hleft.union (continuousWithinAt_ogeGCDF_zero α lam c β)
    · exact (hasDerivAt_ogeGCDF hα hlam hc hβ hx).continuousAt
  · rw [funext (ogeGCDF_of_not_pos h)]; exact continuous_const

/-- At positive parameters, `ogeGCDF` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_ogeGCDF (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) :
    StrictMonoOn (ogeGCDF α lam c β) (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx'
  · rw [ogeGCDF_of_nonpos le_rfl]; exact ogeGCDF_pos hα hlam hc hβ hxy
  · have hy' : 0 < y := hx'.trans hxy
    rw [ogeGCDF_of_pos hα hlam hc hβ hx', ogeGCDF_of_pos hα hlam hc hβ hy']
    have hexp1 : Real.exp (c * x) < Real.exp (c * y) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hc)
    have hexp2 : Real.exp ((lam / c) * (Real.exp (c * x) - 1)) <
        Real.exp ((lam / c) * (Real.exp (c * y) - 1)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hexp1 1) (div_pos hlam hc))
    have hexp3 : Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * y) - 1)) - 1)) <
        Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact Real.rpow_lt_rpow (one_sub_exp_ogeG_mem_Ioo hα hlam hc hx').1.le
      (sub_lt_sub_left hexp3 1) hβ

/-- At every parameter tuple, `ogeGCDF` is globally monotone on `ℝ`. -/
theorem monotone_ogeGCDF (α lam c β : ℝ) : Monotone (ogeGCDF α lam c β) := by
  by_cases h : 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β
  · obtain ⟨hα, hlam, hc, hβ⟩ := h
    intro x y hxy
    rcases le_or_gt y 0 with hy | hy
    · rw [ogeGCDF_of_nonpos (hxy.trans hy), ogeGCDF_of_nonpos hy]
    · rcases le_or_gt x 0 with hx | hx
      · rw [ogeGCDF_of_nonpos hx]; exact ogeGCDF_nonneg α lam c β y
      · exact (strictMonoOn_ogeGCDF hα hlam hc hβ).monotoneOn hx.le hy.le hxy
  · rw [funext (ogeGCDF_of_not_pos h)]; exact monotone_const

/-- At positive parameters, `ogeGCDF` tends to `1` at `+∞`. -/
theorem tendsto_ogeGCDF_atTop (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (ogeGCDF α lam c β) atTop (𝓝 1) := by
  have hexp1 : Tendsto (fun x : ℝ ↦ Real.exp (c * x) - 1) atTop atTop := by
    simpa [sub_eq_neg_add] using (tendsto_const_nhds (x := (-1 : ℝ))).add_atTop
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc))
  have hexp2 : Tendsto (fun x : ℝ ↦ Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)
      atTop atTop := by
    simpa [sub_eq_neg_add] using (tendsto_const_nhds (x := (-1 : ℝ))).add_atTop
      (Real.tendsto_exp_atTop.comp (hexp1.const_mul_atTop (div_pos hlam hc)))
  have h2' : Tendsto (fun x : ℝ ↦ -(α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)))
      atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hexp2.const_mul_atTop hα)
  have h2 : Tendsto (fun x : ℝ ↦ -α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))
      atTop atBot := by
    simpa only [neg_mul] using h2'
  have hbase : Tendsto
      (fun x : ℝ ↦ 1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp h2)
  have h3 : Tendsto (ogeGCDFRaw α lam c β) atTop (𝓝 1) := by
    have hrpow : ContinuousAt (fun t : ℝ ↦ t ^ β) 1 :=
      Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)
    have hcomp := hrpow.tendsto.comp hbase
    rw [Real.one_rpow] at hcomp; exact hcomp
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (ogeGCDF_of_pos hα hlam hc hβ hx).symm

/-- At every parameter tuple, `ogeGCDF` tends to `0` at `-∞`. -/
theorem tendsto_ogeGCDF_atBot (α lam c β : ℝ) :
    Tendsto (ogeGCDF α lam c β) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  exact (ogeGCDF_of_nonpos hx α lam c β).symm

/-! ### Quantiles, Change-of-Variables Pushforward, and Measure Properties -/

private lemma ogeGQuantile_aux_bounds {α lam c β q : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (hq : q ∈ Ioo 0 1) :
    1 - q ^ (1 / β) ∈ Ioo 0 1 ∧
      1 < 1 - (1 / α) * Real.log (1 - q ^ (1 / β)) ∧
      1 < 1 + (c / lam) * Real.log (1 - (1 / α) * Real.log (1 - q ^ (1 / β))) := by
  have hqβ : q ^ (1 / β) ∈ Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos hq.1 _, Real.rpow_lt_one hq.1.le hq.2 (one_div_pos.mpr hβ)⟩
  have hu : 1 - q ^ (1 / β) ∈ Ioo 0 1 := ⟨sub_pos.mpr hqβ.2, sub_lt_self 1 hqβ.1⟩
  have hlogu : Real.log (1 - q ^ (1 / β)) < 0 := Real.log_neg hu.1 hu.2
  have hv : 1 < 1 - (1 / α) * Real.log (1 - q ^ (1 / β)) := by nlinarith [one_div_pos.mpr hα]
  have hlogv : 0 < Real.log (1 - (1 / α) * Real.log (1 - q ^ (1 / β))) := Real.log_pos hv
  have hw : 1 < 1 + (c / lam) * Real.log (1 - (1 / α) * Real.log (1 - q ^ (1 / β))) := by
    nlinarith [div_pos hc hlam]
  exact ⟨hu, hv, hw⟩

/-- On `(0, 1)`, `ogeGQuantile` takes strictly positive values. -/
theorem ogeGQuantile_pos (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {q : ℝ} (hq : q ∈ Ioo 0 1) :
    0 < ogeGQuantile α lam c β q :=
  mul_pos (one_div_pos.mpr hc) (Real.log_pos (ogeGQuantile_aux_bounds hα hlam hc hβ hq).2.2)

private lemma ogeG_exp_quantile_eqs (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {q : ℝ} (hq : q ∈ Ioo 0 1) :
    let U := 1 - q ^ (1 / β)
    let V := 1 - (1 / α) * Real.log U
    let W := 1 + (c / lam) * Real.log V
    Real.exp (c * ogeGQuantile α lam c β q) = W ∧
      Real.exp ((lam / c) * (Real.exp (c * ogeGQuantile α lam c β q) - 1)) = V ∧
      Real.exp (-α * (Real.exp ((lam / c) *
        (Real.exp (c * ogeGQuantile α lam c β q) - 1)) - 1)) = U := by
  obtain ⟨hu, hv, hw⟩ := ogeGQuantile_aux_bounds hα hlam hc hβ hq
  set U : ℝ := 1 - q ^ (1 / β)
  set V : ℝ := 1 - (1 / α) * Real.log U
  set W : ℝ := 1 + (c / lam) * Real.log V
  have hcx : Real.exp (c * ogeGQuantile α lam c β q) = W := by
    rw [ogeGQuantile_def, show c * ((1 / c) * Real.log W) = Real.log W by field_simp [hc.ne'],
      Real.exp_log (zero_lt_one.trans hw)]
  have hlamc : Real.exp ((lam / c) * (Real.exp (c * ogeGQuantile α lam c β q) - 1)) = V := by
    rw [hcx, show (lam / c) * (W - 1) = Real.log V by
        dsimp [W]; field_simp [hc.ne', hlam.ne']; ring,
      Real.exp_log (zero_lt_one.trans hv)]
  have halpha : Real.exp (-α * (Real.exp ((lam / c) *
      (Real.exp (c * ogeGQuantile α lam c β q) - 1)) - 1)) = U := by
    rw [hlamc, show -α * (V - 1) = Real.log U by dsimp [V]; field_simp [hα.ne']; ring,
      Real.exp_log hu.1]
  exact ⟨hcx, hlamc, halpha⟩

/-- On `(0, 1)`, `ogeGCDF` is the left inverse of `ogeGQuantile`. -/
theorem ogeGCDF_ogeGQuantile (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {q : ℝ} (hq : q ∈ Ioo 0 1) :
    ogeGCDF α lam c β (ogeGQuantile α lam c β q) = q := by
  obtain ⟨_, _, halpha⟩ := ogeG_exp_quantile_eqs hα hlam hc hβ hq
  rw [ogeGCDF_of_pos hα hlam hc hβ (ogeGQuantile_pos hα hlam hc hβ hq), halpha, sub_sub_cancel,
    ← Real.rpow_mul hq.1.le, one_div_mul_cancel hβ.ne', Real.rpow_one]

/-- On `(0, ∞)`, `ogeGQuantile` is the left inverse of `ogeGCDF`. -/
theorem ogeGQuantile_ogeGCDF (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {x : ℝ} (hx : 0 < x) :
    ogeGQuantile α lam c β (ogeGCDF α lam c β x) = x := by
  have hmem := one_sub_exp_ogeG_mem_Ioo hα hlam hc hx
  rw [ogeGCDF_of_pos hα hlam hc hβ hx, ogeGQuantile_def, ← Real.rpow_mul hmem.1.le,
    mul_one_div_cancel hβ.ne', Real.rpow_one, sub_sub_cancel, Real.log_exp]
  rw [show 1 - (1 / α) * (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) =
      Real.exp ((lam / c) * (Real.exp (c * x) - 1)) by field_simp [hα.ne']; ring,
    Real.log_exp,
    show 1 + (c / lam) * ((lam / c) * (Real.exp (c * x) - 1)) = Real.exp (c * x) by
      field_simp [hc.ne', hlam.ne']; ring,
    Real.log_exp]
  field_simp [hc.ne']

/-- On `(0, 1) × (0, ∞)`, `ogeGQuantile α lam c β q ≤ x` iff `q ≤ ogeGCDF α lam c β x`. -/
theorem ogeGQuantile_le_iff (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {q x : ℝ} (hq : q ∈ Ioo 0 1) (hx : 0 < x) :
    ogeGQuantile α lam c β q ≤ x ↔ q ≤ ogeGCDF α lam c β x := by
  have hy : 0 < ogeGQuantile α lam c β q := ogeGQuantile_pos hα hlam hc hβ hq
  have hleft := ogeGCDF_ogeGQuantile hα hlam hc hβ hq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc q = ogeGCDF α lam c β (ogeGQuantile α lam c β q) := hleft.symm
      _ ≤ ogeGCDF α lam c β x :=
        (strictMonoOn_ogeGCDF hα hlam hc hβ).monotoneOn hy.le hx.le h
  · rw [← hleft] at h
    exact (strictMonoOn_ogeGCDF hα hlam hc hβ).le_iff_le hy.le hx.le |>.mp h

private lemma ogeGQuantile_image_Ioo (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) :
    ogeGQuantile α lam c β '' Ioo 0 1 = Ioi 0 := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact ogeGQuantile_pos hα hlam hc hβ hq
  · exact ⟨ogeGCDF α lam c β x, ⟨ogeGCDF_pos hα hlam hc hβ hx, ogeGCDF_lt_one α lam c β x⟩,
      ogeGQuantile_ogeGCDF hα hlam hc hβ hx⟩

private lemma injOn_ogeGQuantile (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) :
    InjOn (ogeGQuantile α lam c β) (Ioo 0 1) := by
  intro q₁ hq₁ q₂ hq₂ h
  have := congrArg (ogeGCDF α lam c β) h
  rwa [ogeGCDF_ogeGQuantile hα hlam hc hβ hq₁, ogeGCDF_ogeGQuantile hα hlam hc hβ hq₂] at this

private def ogeGQuantileDeriv (α lam c β q : ℝ) : ℝ :=
  q ^ (1 / β - 1) / (α * β * lam * (1 - q ^ (1 / β)) *
    (1 - (1 / α) * Real.log (1 - q ^ (1 / β))) *
    (1 + (c / lam) * Real.log (1 - (1 / α) * Real.log (1 - q ^ (1 / β)))))

private lemma ogeGQuantileDeriv_pos (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {q : ℝ} (hq : q ∈ Ioo 0 1) :
    0 < ogeGQuantileDeriv α lam c β q := by
  obtain ⟨hu, hv, hw⟩ := ogeGQuantile_aux_bounds hα hlam hc hβ hq
  rw [ogeGQuantileDeriv]
  have h1 : 0 < q ^ (1 / β - 1) := Real.rpow_pos_of_pos hq.1 _
  have h2 : 0 < 1 - q ^ (1 / β) := hu.1
  have h3 : 0 < 1 - (1 / α) * Real.log (1 - q ^ (1 / β)) := zero_lt_one.trans hv
  have h4 : 0 < 1 + (c / lam) * Real.log (1 - (1 / α) * Real.log (1 - q ^ (1 / β))) :=
    zero_lt_one.trans hw
  positivity

private lemma hasDerivAt_ogeGQuantile (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {q : ℝ} (hq : q ∈ Ioo 0 1) :
    HasDerivAt (ogeGQuantile α lam c β) (ogeGQuantileDeriv α lam c β q) q := by
  obtain ⟨hu, hv, hw⟩ := ogeGQuantile_aux_bounds hα hlam hc hβ hq
  have hu_ne : 1 - q ^ (1 / β) ≠ 0 := hu.1.ne'
  have hv_ne : 1 - (1 / α) * Real.log (1 - q ^ (1 / β)) ≠ 0 := (zero_lt_one.trans hv).ne'
  have hw_ne : 1 + (c / lam) * Real.log (1 - (1 / α) * Real.log (1 - q ^ (1 / β))) ≠ 0 :=
    (zero_lt_one.trans hw).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ (1 / β)) (-(1 / β * q ^ (1 / β - 1))) q :=
    (Real.hasDerivAt_rpow_const (Or.inl hq.1.ne')).const_sub 1
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - (1 / α) * Real.log (1 - y ^ (1 / β)))
      (-((1 / α) * (-(1 / β * q ^ (1 / β - 1)) / (1 - q ^ (1 / β))))) q :=
    ((h1.log hu_ne).const_mul (1 / α)).const_sub 1
  have h3 : HasDerivAt
      (fun y : ℝ ↦ 1 + (c / lam) * Real.log (1 - (1 / α) * Real.log (1 - y ^ (1 / β))))
      ((c / lam) * (-((1 / α) * (-(1 / β * q ^ (1 / β - 1)) / (1 - q ^ (1 / β)))) /
        (1 - (1 / α) * Real.log (1 - q ^ (1 / β))))) q :=
    ((h2.log hv_ne).const_mul (c / lam)).const_add 1
  refine ((h3.log hw_ne).const_mul (1 / c)).congr_deriv ?_
  rw [ogeGQuantileDeriv]
  field_simp [hc.ne', hlam.ne', hα.ne', hβ.ne', hu_ne, hv_ne, hw_ne]

private lemma ogeGPDF_mul_abs_deriv_quantile (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) {q : ℝ} (hq : q ∈ Ioo 0 1) :
    ENNReal.ofReal |ogeGQuantileDeriv α lam c β q| *
        ogeGPDF α lam c β (ogeGQuantile α lam c β q) = 1 := by
  obtain ⟨hu, hv, hw⟩ := ogeGQuantile_aux_bounds hα hlam hc hβ hq
  obtain ⟨hcx, hlamc, halpha⟩ := ogeG_exp_quantile_eqs hα hlam hc hβ hq
  have hx : 0 < ogeGQuantile α lam c β q := ogeGQuantile_pos hα hlam hc hβ hq
  have hd : 0 < ogeGQuantileDeriv α lam c β q := ogeGQuantileDeriv_pos hα hlam hc hβ hq
  rw [ogeGPDF_of_pos hα hlam hc hβ hx, abs_of_pos hd, ← ENNReal.ofReal_mul hd.le]
  set U : ℝ := 1 - q ^ (1 / β)
  set V : ℝ := 1 - (1 / α) * Real.log U
  set W : ℝ := 1 + (c / lam) * Real.log V
  rw [halpha, hlamc, hcx, show 1 - U = q ^ (1 / β) by simp [U], ogeGQuantileDeriv]
  have hU : U ≠ 0 := hu.1.ne'
  have hV : V ≠ 0 := (zero_lt_one.trans hv).ne'
  have hW : W ≠ 0 := (zero_lt_one.trans hw).ne'
  have hcancel : q ^ (1 / β - 1) / (α * β * lam * U * V * W) *
      (α * β * lam * W * V * U * (q ^ (1 / β)) ^ (β - 1)) =
      q ^ (1 / β - 1) * (q ^ (1 / β)) ^ (β - 1) := by
    field_simp [hα.ne', hβ.ne', hlam.ne', hU, hV, hW]
  have hrpow : q ^ (1 / β - 1) * (q ^ (1 / β)) ^ (β - 1) = 1 := by
    rw [← Real.rpow_mul hq.1.le, ← Real.rpow_add hq.1]
    have hexp : (1 / β - 1) + (1 / β) * (β - 1) = 0 := by field_simp [hβ.ne']; ring
    rw [hexp, Real.rpow_zero]
  rw [hcancel, hrpow, ENNReal.ofReal_one]

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm

/-- At positive parameters, `ogeGMeasure` is the pushforward of `uniformMeasure 0 1` along
`ogeGQuantile`. -/
theorem ogeGMeasure_eq_map_uniformMeasure (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) :
    (TauCeti.Probability.uniformMeasure 0 1).map (ogeGQuantile α lam c β) =
      ogeGMeasure α lam c β := by
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (s := Ioo (0 : ℝ) 1) (φ := ogeGQuantile α lam c β) (φ' := ogeGQuantileDeriv α lam c β)
    (f := ogeGPDF α lam c β) measurableSet_Ioo
    (fun q hq ↦ (hasDerivAt_ogeGQuantile hα hlam hc hβ hq).hasDerivWithinAt)
    (injOn_ogeGQuantile hα hlam hc hβ)
  have hw : (fun q : ℝ ↦ ENNReal.ofReal |ogeGQuantileDeriv α lam c β q| *
      ogeGPDF α lam c β (ogeGQuantile α lam c β q)) =ᵐ[volume.restrict (Ioo 0 1)] 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    exact ogeGPDF_mul_abs_deriv_quantile hα hlam hc hβ hq
  rw [withDensity_congr_ae hw, withDensity_one, ← uniformMeasure_zero_one_eq_restrict_Ioo,
    ogeGQuantile_image_Ioo hα hlam hc hβ] at hmap
  rw [hmap, ogeGMeasure_def, ← withDensity_indicator measurableSet_Ioi]
  congr 1
  ext x
  by_cases hx : 0 < x
  · simp [hx]
  · simp [hx, ogeGPDF_of_nonpos (le_of_not_gt hx)]

/-- At positive parameters, `ogeGMeasure` is a probability measure. -/
theorem isProbabilityMeasure_ogeGMeasure (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) :
    IsProbabilityMeasure (ogeGMeasure α lam c β) := by
  rw [← ogeGMeasure_eq_map_uniformMeasure hα hlam hc hβ]
  have : AEMeasurable (ogeGQuantile α lam c β) (TauCeti.Probability.uniformMeasure 0 1) :=
    (measurable_ogeGQuantile α lam c β).aemeasurable
  infer_instance

/-- `ogeGMeasure` is a probability measure if and only if all four parameters are positive. -/
@[simp] theorem isProbabilityMeasure_ogeGMeasure_iff :
    IsProbabilityMeasure (ogeGMeasure α lam c β) ↔ 0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_ogeGMeasure h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  by_contra hnot
  rw [ogeGMeasure_of_not_pos hnot] at h
  exact not_isProbabilityMeasure_zero h

/-- At positive parameters, the Lebesgue integral of `ogeGPDF` equals `1`. -/
theorem lintegral_ogeGPDF_eq_one (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) :
    ∫⁻ x, ogeGPDF α lam c β x = 1 := by
  have hprob := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← ogeGMeasure_def,
    measure_univ]

/-- At positive parameters, the Bochner integral of `ogeGPDFReal` equals `1`. -/
theorem integral_ogeGPDFReal (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) :
    ∫ x, ogeGPDFReal α lam c β x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (ogeGPDFReal_nonneg α lam c β))
    (measurable_ogeGPDFReal α lam c β).aestronglyMeasurable]
  simp only [← ogeGPDF_eq_ofReal, lintegral_ogeGPDF_eq_one hα hlam hc hβ, ENNReal.toReal_one]

/-- At all parameters, `ogeGMeasure` assigns zero mass to `(-∞, 0]`. -/
@[simp] theorem ogeGMeasure_Iic_zero (α lam c β : ℝ) : ogeGMeasure α lam c β (Iic 0) = 0 := by
  rw [ogeGMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  simpa only [Pi.zero_apply] using ogeGPDF_of_nonpos hx α lam c β

/-- At all parameters, samples from `ogeGMeasure` are almost surely strictly positive. -/
theorem ae_pos_ogeGMeasure (α lam c β : ℝ) : ∀ᵐ x ∂ogeGMeasure α lam c β, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using ogeGMeasure_Iic_zero α lam c β

/-- At all parameters, `ogeGMeasure` has no atoms. -/
instance nullSingletonClass_ogeGMeasure (α lam c β : ℝ) :
    NullSingletonClass (ogeGMeasure α lam c β) := by
  rw [ogeGMeasure_def]; infer_instance

/-- At positive parameters, the topological support of `ogeGMeasure` is `[0, ∞)`. -/
@[simp] theorem support_ogeGMeasure (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) :
    (ogeGMeasure α lam c β).support = Ici 0 := by
  have hsupp : Function.support (ogeGPDF α lam c β) = Ioi 0 := by
    ext x
    rw [Function.mem_support, ogeGPDF_eq_ofReal, ne_eq, ENNReal.ofReal_eq_zero, not_le, mem_Ioi]
    exact ogeGPDFReal_pos_iff hα hlam hc hβ
  rw [ogeGMeasure_def,
    Measure.support_withDensity_eq_closure (measurable_ogeGPDF α lam c β) isOpen_Ioi hsupp,
    closure_Ioi]

/-- At positive parameters, the CDF of `ogeGMeasure` equals `ogeGCDF`. -/
@[simp] theorem cdf_ogeGMeasure_eq (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    (x : ℝ) :
    ProbabilityTheory.cdf (ogeGMeasure α lam c β) x = ogeGCDF α lam c β x := by
  let _ := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  rcases le_or_gt x 0 with hx | hx
  · rw [ogeGCDF_of_nonpos hx, cdf_eq_real, measureReal_def,
      measure_mono_null (Iic_subset_Iic.mpr hx) (ogeGMeasure_Iic_zero α lam c β),
      ENNReal.toReal_zero]
  · have hae : ∀ᵐ q ∂TauCeti.Probability.uniformMeasure 0 1, q ∈ Ioo (0 : ℝ) 1 := by
      rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact ae_restrict_mem measurableSet_Ioo
    have heq : ogeGQuantile α lam c β ⁻¹' Iic x =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
        Iic (ogeGCDF α lam c β x) := by
      filter_upwards [hae] with q hq; exact ogeGQuantile_le_iff hα hlam hc hβ hq hx
    rw [← ogeGMeasure_eq_map_uniformMeasure hα hlam hc hβ,
      Measure.cdf_map (TauCeti.Probability.uniformMeasure 0 1) (ogeGQuantile α lam c β)
        (measurable_ogeGQuantile α lam c β).aemeasurable,
      measureReal_congr heq, ← cdf_eq_real,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
      ite_eq_right (not_le.mpr (ogeGCDF_pos hα hlam hc hβ hx)),
      ite_eq_right (not_le.mpr (ogeGCDF_lt_one α lam c β x)), sub_zero, sub_zero, div_one]

/-- At positive parameters, `1 - cdf (ogeGMeasure α lam c β) x` equals
`ogeGSurvival α lam c β x`. -/
theorem one_sub_cdf_ogeGMeasure (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (x : ℝ) :
    1 - ProbabilityTheory.cdf (ogeGMeasure α lam c β) x = ogeGSurvival α lam c β x := by
  rw [cdf_ogeGMeasure_eq hα hlam hc hβ x, ogeGSurvival_def]

/-- A random variable distributed according to `ogeGMeasure` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_ogeGMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (ogeGMeasure α lam c β) P) : HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_ogeGPDF α lam c β).aemeasurable hX

/-- The Lebesgue density of a random variable with law `ogeGMeasure` equals `ogeGPDF` almost
everywhere. -/
theorem pdf_eq_ogeGPDF_of_hasLaw_ogeGMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (ogeGMeasure α lam c β) P) :
    pdf X P volume =ᵐ[volume] ogeGPDF α lam c β :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_ogeGPDF α lam c β).aemeasurable hX

/-- Integrability with respect to `ogeGMeasure` reduces to Lebesgue integrability weighted by
`ogeGPDFReal`. -/
theorem integrable_ogeGMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α lam c β : ℝ) {g : ℝ → E} :
    Integrable g (ogeGMeasure α lam c β) ↔ Integrable (fun x ↦ ogeGPDFReal α lam c β x • g x) := by
  rw [ogeGMeasure_def, funext (ogeGPDF_eq_ofReal α lam c β)]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_ogeGPDFReal α lam c β).aemeasurable
    (ae_of_all _ (ogeGPDFReal_nonneg α lam c β))

/-- Bochner integrals against `ogeGMeasure` equal Lebesgue integrals weighted by `ogeGPDFReal`. -/
theorem integral_ogeGMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α lam c β : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂ogeGMeasure α lam c β = ∫ x, ogeGPDFReal α lam c β x • g x := by
  rw [ogeGMeasure_def, funext (ogeGPDF_eq_ofReal α lam c β)]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_ogeGPDFReal α lam c β).aemeasurable
    (ae_of_all _ (ogeGPDFReal_nonneg α lam c β)) g

/-- At positive parameters, the survival function is the exponential of minus the integrated
hazard rate from `0` to `x`. -/
theorem one_sub_cdf_ogeGMeasure_eq_exp_neg_integral_hazard (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (x : ℝ) :
    1 - ProbabilityTheory.cdf (ogeGMeasure α lam c β) x =
      Real.exp (-∫ t in (0 : ℝ)..x, ogeGHazard α lam c β t) := by
  let _ := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  have h0 : ogeGMeasure α lam c β (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (ogeGMeasure_Iic_zero α lam c β)
  have hSx : ProbabilityTheory.cdf (ogeGMeasure α lam c β) x < 1 := by
    rw [cdf_ogeGMeasure_eq hα hlam hc hβ x]; exact ogeGCDF_lt_one α lam c β x
  have hrec := TauCeti.Probability.one_sub_cdf_eq_exp_neg_integral_of_eq_withDensity
    (ogeGMeasure_def α lam c β) (measurable_ogeGPDFReal α lam c β).aemeasurable
    (ae_of_all _ (ogeGPDFReal_nonneg α lam c β)) h0 hSx
  refine hrec.trans ?_
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [cdf_ogeGMeasure_eq hα hlam hc hβ t, ← ogeGSurvival_def, ← ogeGHazard_def]

/-- Concrete intended-domain non-vacuity witness: `ogeGMeasure 1 1 1 1` is a probability
measure. -/
theorem isProbabilityMeasure_ogeGMeasure_one : IsProbabilityMeasure (ogeGMeasure 1 1 1 1) :=
  isProbabilityMeasure_ogeGMeasure one_pos one_pos one_pos one_pos

end Papers.arxiv_1507_06400
