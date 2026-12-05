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
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Moments of the Odd Generalized Exponential Gompertz Distribution

This module formalizes Section 3.3 of El-Damcese, Mustafa, El-Desouky, and Mustafa
(`arXiv:1507.06400`), establishing finite exponential and natural moments of all orders for the Odd
Generalized Exponential Gompertz ($\mathrm{OGE\text{-}G}$) distribution, quantile and exponential
integral representations for the $r$-th raw moment $\mu_r'$, a valid convergent series expansion
for $\mu_r'$, and a counterexample to the 5-fold series stated in Theorem 1 of the source.

## Main definitions

* `Papers.arxiv_1507_06400.ogeGMoment` — the $r$-th raw moment
  $\mu_r' = \int x^r \, d\mathrm{ogeGMeasure}(\alpha, \lambda, c, \beta)$;
* `Papers.arxiv_1507_06400.ogeGPaperMomentTerm` and
  `Papers.arxiv_1507_06400.ogeGPaperMomentSeries` — the general term and 5-fold series printed
  in Theorem 1 of the source paper.

## Main results

* `Papers.arxiv_1507_06400.integrable_exp_mul_id_ogeGMeasure`,
  `Papers.arxiv_1507_06400.integrableExpSet_id_ogeGMeasure`, and
  `Papers.arxiv_1507_06400.integrable_pow_ogeGMeasure` — global exponential integrability
  ($\mathrm{integrableExpSet} = \mathbb{R}$) and existence of all natural moments;
* `Papers.arxiv_1507_06400.ogeGMoment_zero`,
  `Papers.arxiv_1507_06400.ogeGMoment_eq_integral_Ioi`,
  `Papers.arxiv_1507_06400.ogeGMoment_eq_integral_quantile`, and
  `Papers.arxiv_1507_06400.ogeGMoment_eq_integral_exp` — zeroth moment and density, quantile,
  and transformed exponential integral representations;
* `Papers.arxiv_1507_06400.hasSum_ogeGMoment` — valid convergent series representation of
  `ogeGMoment α lam c β r` across all positive parameters $\alpha, \lambda, c, \beta > 0$ and
  all orders $r \in \mathbb{N}$;
* `Papers.arxiv_1507_06400.not_integrableOn_paper_moment_integrand`,
  `Papers.arxiv_1507_06400.ogeGPaperMomentSeries_one_zero_eq`,
  `Papers.arxiv_1507_06400.ogeGPaperMomentSeries_one_zero_lt_one`, and
  `Papers.arxiv_1507_06400.ogeGPaperMomentSeries_ne_ogeGMoment` — divergence of the source's
  termwise integrals and explicit evaluation at $(\alpha, \lambda, c, \beta) = (1, 1, 1, 1)$ and
  $r = 0$ showing that the 5-fold series converges to $\int_0^1 e^{1 - t - e^{-t}}\,dt < 1$,
  disagreeing with $\mu_0' = 1$.

## Source correspondence and errata

* Section 3.3, Theorem 1: `hasSum_ogeGMoment` supplies a valid convergent series expansion obtained
  by expanding $(1 - e^{-y})^{\beta - 1}$ via the binomial series and integrating termwise.
* Source Theorem 1 (5-fold series): expanding both nested exponentials and interchanging summation
  with integration over $(0, \infty)$ yields divergent integrals
  $\int_0^\infty x^r e^{c(\ell - m + 1)x}\,dx$ (`not_integrableOn_paper_moment_integrand`).
  Evaluating those integrals using a sign-inverted Gamma formula $\Gamma(z) = x^z \int_0^\infty
  e^{tx} t^{z-1}\,dt$ produces `ogeGPaperMomentSeries`, which at unit parameters and $r = 0$ sums
  to $e^{1 - e^{-1}} - 1 < 1$ (`ogeGPaperMomentSeries_one_zero_eq`,
  `ogeGPaperMomentSeries_one_zero_lt_one`) rather than `ogeGMoment 1 1 1 1 0 = 1`
  (`ogeGPaperMomentSeries_ne_ogeGMoment`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_1507_06400

variable {α lam c β : ℝ}

/-! ### Exponential and Natural Moment Integrability -/

private lemma integrable_ogeGPDFReal_aux (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) :
    Integrable (ogeGPDFReal α lam c β) := by
  let _ := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ogeGMeasure α lam c β) := integrable_const 1
  rw [integrable_ogeGMeasure_iff] at h1
  simpa using h1

private lemma integrableOn_Iic_ogeGPDFReal_mul_exp (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ogeGPDFReal α lam c β x * Real.exp (t * x)) (Iic 1) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp |t| * ogeGPDFReal α lam c β x)
      (Iic 1) volume :=
    ((integrable_ogeGPDFReal_aux hα hlam hc hβ).const_mul (Real.exp |t|)).integrableOn
  refine hdom.mono'
    ((measurable_ogeGPDFReal α lam c β).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hx1 : x ≤ 1 := hx
  have hpdf_nn : 0 ≤ ogeGPDFReal α lam c β x := ogeGPDFReal_nonneg α lam c β x
  rw [Real.norm_of_nonneg (mul_nonneg hpdf_nn (Real.exp_pos _).le)]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [ogeGPDFReal_of_nonpos hx0, zero_mul, mul_zero]
  · have htx : t * x ≤ |t| := by
      calc t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := abs_mul t x
        _ = |t| * x := by rw [abs_of_pos hx0]
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg t)
        _ = |t| := mul_one _
    simpa only [mul_comm (Real.exp |t|)] using
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htx) hpdf_nn

private lemma integrableOn_Ioi_ogeGPDFReal_mul_exp (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ogeGPDFReal α lam c β x * Real.exp (t * x)) (Ioi 1) volume := by
  set u₁ : ℝ := (lam / c) * (Real.exp c - 1)
  have hu₁ : 0 < u₁ := mul_pos (div_pos hlam hc) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hc))
  have hexp_u₁ : Real.exp (-α * (Real.exp u₁ - 1)) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Real.one_lt_exp_iff.mpr hu₁])⟩
  set b₁ : ℝ := 1 - Real.exp (-α * (Real.exp u₁ - 1))
  have hb₁ : b₁ ∈ Ioo 0 1 := ⟨sub_pos.mpr hexp_u₁.2, sub_lt_self 1 hexp_u₁.1⟩
  set B : ℝ := max 1 (b₁ ^ (β - 1))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  set κ : ℝ := α * lam ^ 2 / 4
  have hκ : 0 < κ := by positivity
  set μ₀ : ℝ := (t + c) / (2 * κ)
  set C : ℝ :=
    (α * β * lam * Real.exp α * B) * (2 / α) * Real.exp ((t + c) ^ 2 / (4 * κ))
  have hgauss : IntegrableOn (fun x : ℝ ↦ C * Real.exp (-(κ * (x - μ₀) ^ 2)))
      (Ioi 1) volume := by
    simpa only [neg_mul] using
      ((integrable_exp_neg_mul_sq hκ).comp_sub_right μ₀ |>.const_mul C).integrableOn
  refine hgauss.mono'
    ((measurable_ogeGPDFReal α lam c β).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : 0 < x := one_pos.trans hx1
  rw [ogeGPDFReal_of_pos hα hlam hc hβ hx0]
  set u : ℝ := (lam / c) * (Real.exp (c * x) - 1)
  have hu : 0 < u :=
    mul_pos (div_pos hlam hc) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hx0)))
  have hexp_u : Real.exp (-α * (Real.exp u - 1)) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Real.one_lt_exp_iff.mpr hu])⟩
  set b : ℝ := 1 - Real.exp (-α * (Real.exp u - 1))
  have hb : b ∈ Ioo 0 1 := ⟨sub_pos.mpr hexp_u.2, sub_lt_self 1 hexp_u.1⟩
  have hb_pow : b ^ (β - 1) ≤ B := by
    rcases le_or_gt β 1 with hβ1 | hβ1
    · have hu1u : u₁ < u := by
        have hcx : c < c * x := lt_mul_of_one_lt_right hc hx1
        exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr hcx) 1)
          (div_pos hlam hc)
      have hbb₁ : b₁ ≤ b := by
        have hle : -α * (Real.exp u - 1) ≤ -α * (Real.exp u₁ - 1) := by
          nlinarith [Real.exp_lt_exp.mpr hu1u]
        exact sub_le_sub_left (Real.exp_le_exp.mpr hle) 1
      exact (Real.rpow_le_rpow_of_nonpos hb₁.1 hbb₁ (sub_nonpos.mpr hβ1)).trans
        (le_max_right 1 _)
    · exact (Real.rpow_le_one hb.1.le hb.2.le (sub_nonneg.mpr hβ1.le)).trans
        (le_max_left 1 _)
  have hlin_u : Real.exp u * Real.exp (-(α / 2) * Real.exp u) ≤ 2 / α := by
    set w : ℝ := (α / 2) * Real.exp u
    have hw : 0 < w := by positivity
    have hwe : w * Real.exp (-w) ≤ 1 := by
      have h1 : w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
      rw [Real.exp_neg]
      calc w * (Real.exp w)⁻¹ ≤ Real.exp w * (Real.exp w)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos w).le)
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos w).ne'
    have heq : Real.exp u * Real.exp (-(α / 2) * Real.exp u) = (2 / α) * (w * Real.exp (-w)) := by
      dsimp [w]
      field_simp [hα.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hwe (by positivity : 0 ≤ 2 / α)).trans_eq (mul_one _)
  have hquad_u : Real.exp (-(α / 2) * Real.exp u) ≤ Real.exp (-(κ * x ^ 2)) := by
    have hlamx_le : lam * x ≤ u := by
      have hcx : c * x ≤ Real.exp (c * x) - 1 := by linarith [Real.add_one_le_exp (c * x)]
      calc lam * x = (lam / c) * (c * x) := by field_simp [hc.ne']
        _ ≤ (lam / c) * (Real.exp (c * x) - 1) :=
            mul_le_mul_of_nonneg_left hcx (div_pos hlam hc).le
    have hsq_le : (lam * x) ^ 2 / 2 ≤ Real.exp u := by
      have hq := Real.quadratic_le_exp_of_nonneg hu.le
      have h1 : (lam * x) ^ 2 ≤ u ^ 2 :=
        sq_le_sq' (by linarith [mul_pos hlam hx0, hu]) hlamx_le
      linarith
    have harg : -(α / 2) * Real.exp u ≤ -(κ * x ^ 2) := by
      have h1 : -(α / 2) * Real.exp u ≤ -(α / 2) * ((lam * x) ^ 2 / 2) :=
        mul_le_mul_of_nonpos_left hsq_le (by linarith)
      have h2 : -(α / 2) * ((lam * x) ^ 2 / 2) = -(κ * x ^ 2) := by
        dsimp [κ]; ring
      exact h1.trans_eq h2
    exact Real.exp_le_exp.mpr harg
  have hexp_split : Real.exp (-α * (Real.exp u - 1)) =
      Real.exp α * Real.exp (-(α / 2) * Real.exp u) * Real.exp (-(α / 2) * Real.exp u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexp_tc : Real.exp (c * x) * Real.exp (t * x) * Real.exp (-(α / 2) * Real.exp u) ≤
      Real.exp ((t + c) ^ 2 / (4 * κ)) * Real.exp (-(κ * (x - μ₀) ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : c * x + t * x + -(κ * x ^ 2) =
        (t + c) ^ 2 / (4 * κ) + -(κ * (x - μ₀) ^ 2) := by
      dsimp [μ₀]
      field_simp [hκ.ne']
      ring
    linarith [Real.exp_le_exp.mp hquad_u]
  have hnonneg : 0 ≤ α * β * lam * Real.exp (c * x) * Real.exp u *
      Real.exp (-α * (Real.exp u - 1)) * b ^ (β - 1) * Real.exp (t * x) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le)
      (Real.rpow_nonneg hb.1.le _)) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnonneg]
  calc α * β * lam * Real.exp (c * x) * Real.exp u * Real.exp (-α * (Real.exp u - 1)) *
        b ^ (β - 1) * Real.exp (t * x)
      = (α * β * lam * Real.exp α * b ^ (β - 1)) *
          (Real.exp u * Real.exp (-(α / 2) * Real.exp u)) *
          (Real.exp (c * x) * Real.exp (t * x) * Real.exp (-(α / 2) * Real.exp u)) := by
        rw [hexp_split]; ring
    _ ≤ (α * β * lam * Real.exp α * B) * (2 / α) *
          (Real.exp ((t + c) ^ 2 / (4 * κ)) * Real.exp (-(κ * (x - μ₀) ^ 2))) := by
        gcongr
    _ = C * Real.exp (-(κ * (x - μ₀) ^ 2)) := by dsimp [C]; ring

/-- Every real exponential moment of a valid $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$
distribution is finite. -/
theorem integrable_exp_mul_id_ogeGMeasure {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (ogeGMeasure α lam c β) := by
  rw [integrable_ogeGMeasure_iff]
  have hunion : IntegrableOn (fun x : ℝ ↦ ogeGPDFReal α lam c β x * Real.exp (t * x))
      (Iic 1 ∪ Ioi 1) volume :=
    (integrableOn_Iic_ogeGPDFReal_mul_exp hα hlam hc hβ t).union
      (integrableOn_Ioi_ogeGPDFReal_mul_exp hα hlam hc hβ t)
  rw [Iic_union_Ioi, integrableOn_univ] at hunion
  simpa only [smul_eq_mul] using hunion

/-- The exponential-integrability domain of `ogeGMeasure α lam c β` is all of `ℝ`. -/
@[simp] theorem integrableExpSet_id_ogeGMeasure {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) :
    ProbabilityTheory.integrableExpSet id (ogeGMeasure α lam c β) = Set.univ := by
  ext t
  exact iff_true_intro (integrable_exp_mul_id_ogeGMeasure hα hlam hc hβ t)

/-- Every natural raw moment of `ogeGMeasure α lam c β` is finite. -/
theorem integrable_pow_ogeGMeasure {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (r : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ r) (ogeGMeasure α lam c β) := by
  apply integrable_pow_of_mem_interior_integrableExpSet (X := id) (n := r)
  rw [integrableExpSet_id_ogeGMeasure hα hlam hc hβ, interior_univ]
  trivial

/-! ### Raw Moments and Integral Representations -/

/-- The `r`-th raw moment of the $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$
distribution. -/
@[expose] def ogeGMoment (α lam c β : ℝ) (r : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ r ∂ogeGMeasure α lam c β

/-- Unfolding lemma for `ogeGMoment`. -/
theorem ogeGMoment_def (α lam c β : ℝ) (r : ℕ) :
    ogeGMoment α lam c β r = ∫ x : ℝ, x ^ r ∂ogeGMeasure α lam c β := rfl

/-- At positive parameters, the zeroth moment of `ogeGMeasure` equals `1`. -/
@[simp] theorem ogeGMoment_zero {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) :
    ogeGMoment α lam c β 0 = 1 := by
  let _ := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  simp [ogeGMoment_def]

/-- At positive parameters, `ogeGMoment α lam c β r` equals the Lebesgue integral of
`x ^ r * ogeGPDFReal α lam c β x` over `(0, ∞)`. -/
theorem ogeGMoment_eq_integral_Ioi {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (r : ℕ) :
    ogeGMoment α lam c β r = ∫ x in Ioi 0, x ^ r * ogeGPDFReal α lam c β x := by
  rw [ogeGMoment_def, integral_ogeGMeasure_eq]
  simp_rw [smul_eq_mul]
  have hint : Integrable (fun x : ℝ ↦ ogeGPDFReal α lam c β x * x ^ r) := by
    have h := (integrable_ogeGMeasure_iff α lam c β).mp
      (integrable_pow_ogeGMeasure hα hlam hc hβ r)
    simpa only [smul_eq_mul] using h
  have hunion : (∫ x, ogeGPDFReal α lam c β x * x ^ r) =
      (∫ x in Iic 0, ogeGPDFReal α lam c β x * x ^ r) +
        (∫ x in Ioi 0, ogeGPDFReal α lam c β x * x ^ r) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
  have hzero : ∫ x in Iic 0, ogeGPDFReal α lam c β x * x ^ r = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [ogeGPDFReal_of_nonpos hx, zero_mul]
  rw [hunion, hzero, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
    one_smul]
  exact (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm

private lemma integrableOn_Ioo_ogeGQuantile_pow (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (r : ℕ) :
    IntegrableOn (fun q : ℝ ↦ (ogeGQuantile α lam c β q) ^ r) (Ioo 0 1) volume := by
  have hint : Integrable (fun x : ℝ ↦ x ^ r)
      ((TauCeti.Probability.uniformMeasure 0 1).map (ogeGQuantile α lam c β)) := by
    rw [ogeGMeasure_eq_map_uniformMeasure hα hlam hc hβ]
    exact integrable_pow_ogeGMeasure hα hlam hc hβ r
  rw [integrable_map_measure (by fun_prop) (measurable_ogeGQuantile α lam c β).aemeasurable,
    uniformMeasure_zero_one_eq_restrict_Ioo] at hint
  exact hint

/-- At positive parameters, `ogeGMoment α lam c β r` equals the integral of the `r`-th power of
`ogeGQuantile` over `(0, 1)`. -/
theorem ogeGMoment_eq_integral_quantile {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (r : ℕ) :
    ogeGMoment α lam c β r = ∫ q in Ioo 0 1, (ogeGQuantile α lam c β q) ^ r := by
  rw [ogeGMoment_def, ← ogeGMeasure_eq_map_uniformMeasure hα hlam hc hβ,
    integral_map (measurable_ogeGQuantile α lam c β).aemeasurable (by fun_prop),
    uniformMeasure_zero_one_eq_restrict_Ioo]

/-- At positive parameters, `ogeGMoment α lam c β r` equals the transformed exponential integral
over `(0, ∞)`. -/
theorem ogeGMoment_eq_integral_exp {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (r : ℕ) :
    ogeGMoment α lam c β r =
      β * ∫ y in Ioi 0,
        ((1 / c) * Real.log (1 + (c / lam) * Real.log (1 + y / α))) ^ r *
          Real.exp (-y) * (1 - Real.exp (-y)) ^ (β - 1) := by
  let φ : ℝ → ℝ := fun y ↦ (1 - Real.exp (-y)) ^ β
  let φ' : ℝ → ℝ := fun y ↦ β * (1 - Real.exp (-y)) ^ (β - 1) * Real.exp (-y)
  have hexp_mem : ∀ y ∈ Ioi (0 : ℝ), 1 - Real.exp (-y) ∈ Ioo 0 1 := fun y hy ↦ by
    have he : Real.exp (-y) ∈ Ioo 0 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)⟩
    exact ⟨sub_pos.mpr he.2, sub_lt_self 1 he.1⟩
  have himage : φ '' Ioi 0 = Ioo 0 1 := by
    ext q
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩
      have hm := hexp_mem y hy
      exact ⟨Real.rpow_pos_of_pos hm.1 _, Real.rpow_lt_one hm.1.le hm.2 hβ⟩
    · have hqβ : q ^ (1 / β) ∈ Ioo 0 1 :=
        ⟨Real.rpow_pos_of_pos hq.1 _, Real.rpow_lt_one hq.1.le hq.2 (one_div_pos.mpr hβ)⟩
      have hu : 1 - q ^ (1 / β) ∈ Ioo 0 1 := ⟨sub_pos.mpr hqβ.2, sub_lt_self 1 hqβ.1⟩
      refine ⟨-Real.log (1 - q ^ (1 / β)), neg_pos.mpr (Real.log_neg hu.1 hu.2), ?_⟩
      dsimp [φ]
      rw [neg_neg, Real.exp_log hu.1, sub_sub_cancel, ← Real.rpow_mul hq.1.le,
        one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hinj : InjOn φ (Ioi 0) := by
    intro y₁ hy₁ y₂ hy₂ h
    have hm₁ := hexp_mem y₁ hy₁
    have hm₂ := hexp_mem y₂ hy₂
    have hpow := congrArg (fun t : ℝ ↦ t ^ (1 / β)) h
    dsimp [φ] at hpow
    rw [← Real.rpow_mul hm₁.1.le, ← Real.rpow_mul hm₂.1.le, mul_one_div_cancel hβ.ne',
      Real.rpow_one, Real.rpow_one] at hpow
    have hexp : Real.exp (-y₁) = Real.exp (-y₂) := by linarith
    linarith [Real.exp_injective hexp]
  have hderiv : ∀ y ∈ Ioi 0, HasDerivWithinAt φ (φ' y) (Ioi 0) y := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp.const_sub 1
    exact ((h1.rpow_const (Or.inl (hexp_mem y hy).1.ne')).congr_deriv
      (by dsimp [φ']; ring)).hasDerivWithinAt
  rw [ogeGMoment_eq_integral_quantile hα hlam hc hβ r, ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hm := hexp_mem y hy
  have hφ'_pos : 0 < φ' y := by
    dsimp [φ']
    exact mul_pos (mul_pos hβ (Real.rpow_pos_of_pos hm.1 _)) (Real.exp_pos _)
  have hq_eq : ogeGQuantile α lam c β (φ y) =
      (1 / c) * Real.log (1 + (c / lam) * Real.log (1 + y / α)) := by
    rw [ogeGQuantile_def]
    dsimp [φ]
    rw [← Real.rpow_mul hm.1.le, mul_one_div_cancel hβ.ne', Real.rpow_one, sub_sub_cancel,
      Real.log_exp]
    have harg : 1 - (1 / α) * -y = 1 + y / α := by field_simp [hα.ne']; ring
    rw [harg]
  simp only [smul_eq_mul, abs_of_pos hφ'_pos, hq_eq]
  change (β * (1 - Real.exp (-y)) ^ (β - 1) * Real.exp (-y)) *
      ((1 / c) * Real.log (1 + (c / lam) * Real.log (1 + y / α))) ^ r =
    β * (((1 / c) * Real.log (1 + (c / lam) * Real.log (1 + y / α))) ^ r *
      Real.exp (-y) * (1 - Real.exp (-y)) ^ (β - 1))
  ring

/-! ### Series Representation (Repaired Theorem 1) -/

private lemma ogeGMoment_eq_beta_mul_integral_quantile_one (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (r : ℕ) :
    ogeGMoment α lam c β r =
      β * ∫ w in Ioo 0 1, (ogeGQuantile α lam c 1 w) ^ r * w ^ (β - 1) ∧
    IntegrableOn (fun w : ℝ ↦ (ogeGQuantile α lam c 1 w) ^ r * w ^ (β - 1))
      (Ioo 0 1) volume := by
  let ψ : ℝ → ℝ := fun w ↦ w ^ β
  let ψ' : ℝ → ℝ := fun w ↦ β * w ^ (β - 1)
  have himage : ψ '' Ioo 0 1 = Ioo 0 1 := by
    ext q
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Real.rpow_pos_of_pos hw.1 _, Real.rpow_lt_one hw.1.le hw.2 hβ⟩
    · refine ⟨q ^ (1 / β), ⟨Real.rpow_pos_of_pos hq.1 _,
        Real.rpow_lt_one hq.1.le hq.2 (one_div_pos.mpr hβ)⟩, ?_⟩
      dsimp [ψ]
      rw [← Real.rpow_mul hq.1.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hinj : InjOn ψ (Ioo 0 1) := by
    intro w₁ hw₁ w₂ hw₂ h
    have hpow := congrArg (fun t : ℝ ↦ t ^ (1 / β)) h
    dsimp [ψ] at hpow
    rwa [← Real.rpow_mul hw₁.1.le, ← Real.rpow_mul hw₂.1.le, mul_one_div_cancel hβ.ne',
      Real.rpow_one, Real.rpow_one] at hpow
  have hderiv : ∀ w ∈ Ioo 0 1, HasDerivWithinAt ψ (ψ' w) (Ioo 0 1) w := fun w hw ↦
    (Real.hasDerivAt_rpow_const (Or.inl hw.1.ne')).hasDerivWithinAt
  have hq_eq : ∀ w ∈ Ioo 0 1, ogeGQuantile α lam c β (ψ w) = ogeGQuantile α lam c 1 w := by
    intro w hw
    rw [ogeGQuantile_def, ogeGQuantile_def]
    dsimp [ψ]
    rw [← Real.rpow_mul hw.1.le, mul_one_div_cancel hβ.ne', div_one, Real.rpow_one]
  have hint_q := integrableOn_Ioo_ogeGQuantile_pow hα hlam hc hβ r
  rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hderiv hinj] at hint_q
  have hint_w : IntegrableOn (fun w : ℝ ↦ (ogeGQuantile α lam c 1 w) ^ r * w ^ (β - 1))
      (Ioo 0 1) volume := by
    refine IntegrableOn.congr_fun (hint_q.const_mul β⁻¹) (fun w hw ↦ ?_) measurableSet_Ioo
    have hψ'_pos : 0 < ψ' w := mul_pos hβ (Real.rpow_pos_of_pos hw.1 _)
    simp only [smul_eq_mul, abs_of_pos hψ'_pos, hq_eq w hw]
    dsimp [ψ']
    field_simp [hβ.ne']
  refine ⟨?_, hint_w⟩
  rw [ogeGMoment_eq_integral_quantile hα hlam hc hβ r]
  nth_rw 1 [← himage]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have hψ'_pos : 0 < ψ' w := mul_pos hβ (Real.rpow_pos_of_pos hw.1 _)
  simp only [smul_eq_mul, abs_of_pos hψ'_pos, hq_eq w hw]
  dsimp [ψ']
  ring

private lemma integral_Ioo_ogeGQuantile_mul_one_sub_pow (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (r i : ℕ) :
    (∫ w in Ioo 0 1, (ogeGQuantile α lam c 1 w) ^ r * (1 - w) ^ i) =
      (1 / ((i : ℝ) + 1)) * ogeGMoment (((i : ℝ) + 1) * α) lam c 1 r ∧
    IntegrableOn (fun w : ℝ ↦ (ogeGQuantile α lam c 1 w) ^ r * (1 - w) ^ i)
      (Ioo 0 1) volume := by
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := Nat.cast_add_one_pos i
  set p : ℝ := ((i : ℝ) + 1)⁻¹
  have hp : 0 < p := inv_pos.mpr hi_pos
  let θ : ℝ → ℝ := fun u ↦ 1 - (1 - u) ^ p
  let θ' : ℝ → ℝ := fun u ↦ p * (1 - u) ^ (p - 1)
  have hu_mem : ∀ u ∈ Ioo (0 : ℝ) 1, 1 - u ∈ Ioo 0 1 := fun u hu ↦
    ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  have himage : θ '' Ioo 0 1 = Ioo 0 1 := by
    ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩
      have h1u := hu_mem u hu
      have hp1 : (1 - u) ^ p ∈ Ioo 0 1 :=
        ⟨Real.rpow_pos_of_pos h1u.1 _, Real.rpow_lt_one h1u.1.le h1u.2 hp⟩
      exact ⟨sub_pos.mpr hp1.2, sub_lt_self 1 hp1.1⟩
    · have h1w := hu_mem w hw
      have hpow : (1 - w) ^ ((i : ℝ) + 1) ∈ Ioo 0 1 :=
        ⟨Real.rpow_pos_of_pos h1w.1 _, Real.rpow_lt_one h1w.1.le h1w.2 hi_pos⟩
      refine ⟨1 - (1 - w) ^ ((i : ℝ) + 1), ⟨sub_pos.mpr hpow.2, sub_lt_self 1 hpow.1⟩, ?_⟩
      dsimp [θ]
      rw [sub_sub_cancel, ← Real.rpow_mul h1w.1.le, mul_inv_cancel₀ hi_pos.ne', Real.rpow_one,
        sub_sub_cancel]
  have hinj : InjOn θ (Ioo 0 1) := by
    intro u₁ hu₁ u₂ hu₂ h
    have h1u₁ := hu_mem u₁ hu₁
    have h1u₂ := hu_mem u₂ hu₂
    have hsub : (1 - u₁) ^ p = (1 - u₂) ^ p := by dsimp [θ] at h; linarith
    have hpow := congrArg (fun t : ℝ ↦ t ^ ((i : ℝ) + 1)) hsub
    rw [← Real.rpow_mul h1u₁.1.le, ← Real.rpow_mul h1u₂.1.le, inv_mul_cancel₀ hi_pos.ne',
      Real.rpow_one, Real.rpow_one] at hpow
    linarith
  have hderiv : ∀ u ∈ Ioo 0 1, HasDerivWithinAt θ (θ' u) (Ioo 0 1) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have h2 := h1.rpow_const (p := p) (Or.inl (hu_mem u hu).1.ne')
    exact ((h2.const_sub 1).congr_deriv (by dsimp [θ']; ring)).hasDerivWithinAt
  have hident : ∀ u ∈ Ioo 0 1,
      |θ' u| * ((ogeGQuantile α lam c 1 (θ u)) ^ r * (1 - θ u) ^ i) =
        (1 / ((i : ℝ) + 1)) * (ogeGQuantile (((i : ℝ) + 1) * α) lam c 1 u) ^ r := by
    intro u hu
    have h1u := hu_mem u hu
    have hθ'_pos : 0 < θ' u := mul_pos hp (Real.rpow_pos_of_pos h1u.1 _)
    have h1θ : 1 - θ u = (1 - u) ^ p := by dsimp [θ]; ring
    have hq_eq : ogeGQuantile α lam c 1 (θ u) = ogeGQuantile (((i : ℝ) + 1) * α) lam c 1 u := by
      rw [ogeGQuantile_def, ogeGQuantile_def, div_one, Real.rpow_one, Real.rpow_one, h1θ,
        Real.log_rpow h1u.1]
      congr 2
      congr 2
      dsimp [p]
      field_simp [hα.ne', hi_pos.ne']
    have hcancel : (1 - u) ^ (p - 1) * ((1 - u) ^ p) ^ i = 1 := by
      rw [← Real.rpow_natCast ((1 - u) ^ p) i, ← Real.rpow_mul h1u.1.le, ← Real.rpow_add h1u.1]
      have hexp : (p - 1) + p * (i : ℝ) = 0 := by
        dsimp [p]
        field_simp [hi_pos.ne']
        ring
      rw [hexp, Real.rpow_zero]
    rw [abs_of_pos hθ'_pos, hq_eq, h1θ]
    dsimp [θ']
    calc p * (1 - u) ^ (p - 1) * ((ogeGQuantile (((i : ℝ) + 1) * α) lam c 1 u) ^ r *
            ((1 - u) ^ p) ^ i)
        = p * ((1 - u) ^ (p - 1) * ((1 - u) ^ p) ^ i) *
            (ogeGQuantile (((i : ℝ) + 1) * α) lam c 1 u) ^ r := by ring
      _ = (1 / ((i : ℝ) + 1)) * (ogeGQuantile (((i : ℝ) + 1) * α) lam c 1 u) ^ r := by
          rw [hcancel, mul_one, one_div]
  have hint_u := integrableOn_Ioo_ogeGQuantile_pow (mul_pos hi_pos hα) hlam hc one_pos r
  have hint_w : IntegrableOn (fun w : ℝ ↦ (ogeGQuantile α lam c 1 w) ^ r * (1 - w) ^ i)
      (Ioo 0 1) volume := by
    rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hderiv hinj]
    refine IntegrableOn.congr_fun (hint_u.const_mul (1 / ((i : ℝ) + 1)))
      (fun u hu ↦ (hident u hu).symm) measurableSet_Ioo
  refine ⟨?_, hint_w⟩
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hident, integral_const_mul,
    ← ogeGMoment_eq_integral_quantile (mul_pos hi_pos hα) hlam hc one_pos r]

private lemma hasSum_binomial_one_sub (β : ℝ) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ i * Ring.choose (β - 1) i * (1 - w) ^ i)
      (w ^ (β - 1)) := by
  have hball : -(1 - w) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [mem_eball_zero_iff, eNorm_neg, Real.eNorm_eq_ofReal_abs, abs_of_pos (sub_pos.mpr hw.2),
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    linarith [hw.1]
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := β - 1)).hasSum hball
  rw [zero_add, show (1 : ℝ) + -(1 - w) = w by ring] at hs
  refine hs.congr_fun fun i ↦ ?_
  rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate,
    show -(1 - w) = (-1 : ℝ) * (1 - w) by ring, mul_pow]
  ring

private lemma smeval_ascPochhammer_nonneg {y : ℝ} (hy : 0 ≤ y) (i : ℕ) :
    0 ≤ Polynomial.smeval (ascPochhammer ℕ i) y := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_zero, pow_one, nsmul_eq_mul, mul_one]
    exact mul_nonneg ih (add_nonneg hy (Nat.cast_nonneg k))

private lemma neg_one_pow_mul_choose_sub_one_nonneg {β : ℝ} (hβ : β ≤ 1) (i : ℕ) :
    0 ≤ (-1 : ℝ) ^ i * Ring.choose (β - 1) i := by
  have hneg : (-1 : ℝ) ^ i * Ring.choose (β - 1) i = Ring.multichoose (1 - β) i := by
    rw [show β - 1 = -(1 - β) by ring, Ring.choose_neg' (1 - β) i, Units.smul_def,
      zsmul_eq_mul]
    simp [← mul_assoc, ← mul_pow]
  rw [hneg]
  have hfac : (i.factorial : ℝ) * Ring.multichoose (1 - β) i =
      Polynomial.smeval (ascPochhammer ℕ i) (1 - β) := by
    simpa only [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 - β) i
  have hprod_nn : 0 ≤ (i.factorial : ℝ) * Ring.multichoose (1 - β) i := by
    rw [hfac]
    exact smeval_ascPochhammer_nonneg (sub_nonneg.mpr hβ) i
  exact nonneg_of_mul_nonneg_right hprod_nn (Nat.cast_pos.mpr (Nat.factorial_pos i))

private lemma choose_succ_eq (a : ℝ) (k : ℕ) :
    Ring.choose a (k + 1) = Ring.choose a k * ((a - k) / ((k : ℝ) + 1)) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_zero, pow_one, nsmul_eq_mul, mul_one, smul_eq_mul, smul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk : ((k : ℝ) + 1) ≠ 0 := (Nat.cast_add_one_pos k).ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk, hfac]

private lemma bernoulli_rpow_neg {x p : ℝ} (hx1 : -1 < x) (hx0 : x ≤ 0) (hp : 1 ≤ p) :
    1 + p * x ≤ (1 + x) ^ p := by
  rcases eq_or_lt_of_le hx0 with rfl | hlt
  · simp
  · have hlt1 : 1 + x < 1 := by linarith
    have hpos1 : 0 < 1 + x := by linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc (1 + x) 1) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (lt_of_lt_of_le hpos1 ht.1).ne'
    have hderiv : ∀ t ∈ Ioo (1 + x) 1, HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hpos1.trans ht.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t : ℝ ↦ p * t ^ (p - 1)) hlt1 hcont hderiv
    rw [Real.one_rpow] at hslope
    have hξ_le : ξ ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one (hpos1.trans hξ.1).le hξ.2.le (sub_nonneg.mpr hp)
    have hderiv_le : (1 - (1 + x) ^ p) / (1 - (1 + x)) ≤ p := by
      rw [← hslope]
      exact mul_le_of_le_one_right (by linarith) hξ_le
    have hden : 0 < 1 - (1 + x) := by linarith
    have hmul := (div_le_iff₀ hden).mp hderiv_le
    linarith

private lemma summable_abs_choose_of_one_lt {β : ℝ} (hβ : 1 < β) :
    Summable (fun i : ℕ ↦ |Ring.choose (β - 1) i|) := by
  obtain ⟨N, hN_pos, hβN⟩ : ∃ N : ℕ, 0 < N ∧ β ≤ (N : ℝ) :=
    ⟨max ⌈β⌉₊ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1),
      (Nat.le_ceil β).trans (Nat.cast_le.mpr (le_max_left ⌈β⌉₊ 1))⟩
  have hstep : ∀ k : ℕ, N ≤ k →
      ((k : ℝ) + 1) ^ β * |Ring.choose (β - 1) (k + 1)| ≤
        (k : ℝ) ^ β * |Ring.choose (β - 1) k| := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos hk)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := Nat.cast_add_one_pos k
    have hβk : β ≤ (k : ℝ) := hβN.trans (Nat.cast_le.mpr hk)
    have hsub_neg : β - 1 - (k : ℝ) < 0 := by linarith
    have habs_ratio : |(β - 1 - (k : ℝ)) / ((k : ℝ) + 1)| = 1 - β / ((k : ℝ) + 1) := by
      rw [abs_div, abs_of_neg hsub_neg, abs_of_pos hk1_pos]
      field_simp [hk1_pos.ne']
      ring
    have hbern : 1 - β / ((k : ℝ) + 1) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ β := by
      have hx1 : -1 < -(1 / ((k : ℝ) + 1)) := by
        rw [neg_lt_neg_iff, div_lt_one hk1_pos]
        linarith
      have hx0 : -(1 / ((k : ℝ) + 1)) ≤ 0 := neg_nonpos.mpr (by positivity)
      have hb := bernoulli_rpow_neg hx1 hx0 hβ.le
      have h1 : (1 : ℝ) + -(1 / ((k : ℝ) + 1)) = (k : ℝ) / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']
        ring
      have h2 : (1 : ℝ) + β * -(1 / ((k : ℝ) + 1)) = 1 - β / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']
        ring
      rwa [h1, h2] at hb
    have hchoose_le : |Ring.choose (β - 1) (k + 1)| ≤
        ((k : ℝ) / ((k : ℝ) + 1)) ^ β * |Ring.choose (β - 1) k| := by
      rw [choose_succ_eq, abs_mul, habs_ratio, mul_comm]
      exact mul_le_mul_of_nonneg_right hbern (abs_nonneg _)
    calc ((k : ℝ) + 1) ^ β * |Ring.choose (β - 1) (k + 1)|
        ≤ ((k : ℝ) + 1) ^ β * (((k : ℝ) / ((k : ℝ) + 1)) ^ β * |Ring.choose (β - 1) k|) :=
          mul_le_mul_of_nonneg_left hchoose_le (Real.rpow_pos_of_pos hk1_pos _).le
      _ = (k : ℝ) ^ β * |Ring.choose (β - 1) k| := by
          rw [Real.div_rpow hk_pos.le hk1_pos.le]
          have hrpow_ne : ((k : ℝ) + 1) ^ β ≠ 0 := (Real.rpow_pos_of_pos hk1_pos _).ne'
          field_simp [hrpow_ne]
  have hmono : ∀ d : ℕ,
      ((N + d : ℕ) : ℝ) ^ β * |Ring.choose (β - 1) (N + d)| ≤
        (N : ℝ) ^ β * |Ring.choose (β - 1) N| := by
    intro d
    induction d with
    | zero => rw [add_zero]
    | succ m ih =>
      have h1 := hstep (N + m) (Nat.le_add_right N m)
      have hcast : ((N + (m + 1) : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [hcast]
      exact h1.trans ih
  set C : ℝ := (N : ℝ) ^ β * |Ring.choose (β - 1) N|
  have htail : Summable (fun d : ℕ ↦ |Ring.choose (β - 1) (d + N)|) := by
    have hp : Summable (fun d : ℕ ↦ C * (1 / ((d + N : ℕ) : ℝ) ^ β)) :=
      ((summable_nat_add_iff N).mpr (Real.summable_one_div_nat_rpow.mpr hβ)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun d ↦ ?_) hp
    have hd_pos : (0 : ℝ) < ((d + N : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos (Nat.le_add_left N d))
    have hd_rpow : 0 < ((d + N : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos hd_pos _
    have hle := hmono d
    rw [add_comm N d] at hle
    rw [mul_one_div, le_div_iff₀ hd_rpow, mul_comm]
    exact hle
  exact (summable_nat_add_iff N).mp htail

/-- Valid convergent series representation of the `r`-th raw moment `ogeGMoment α lam c β r` for
positive parameters `α, lam, c, β > 0`. -/
theorem hasSum_ogeGMoment {α lam c β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hβ : 0 < β) (r : ℕ) :
    HasSum
      (fun i : ℕ ↦
        ((-1 : ℝ) ^ i * β / ((i : ℝ) + 1)) * Ring.choose (β - 1) i *
          ogeGMoment (((i : ℝ) + 1) * α) lam c 1 r)
      (ogeGMoment α lam c β r) := by
  let a : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ i * Ring.choose (β - 1) i
  let F : ℕ → ℝ → ℝ := fun i w ↦ a i * ((ogeGQuantile α lam c 1 w) ^ r * (1 - w) ^ i)
  let g : ℝ → ℝ := fun w ↦ (ogeGQuantile α lam c 1 w) ^ r * w ^ (β - 1)
  have hterm_int : ∀ i : ℕ,
      ∫ w in Ioo 0 1, F i w =
        (a i / ((i : ℝ) + 1)) * ogeGMoment (((i : ℝ) + 1) * α) lam c 1 r := by
    intro i
    dsimp [F]
    rw [integral_const_mul, (integral_Ioo_ogeGQuantile_mul_one_sub_pow hα hlam hc r i).1]
    ring
  have hterm_eq : ∀ i : ℕ,
      ((-1 : ℝ) ^ i * β / ((i : ℝ) + 1)) * Ring.choose (β - 1) i *
          ogeGMoment (((i : ℝ) + 1) * α) lam c 1 r =
        β * ∫ w in Ioo 0 1, F i w := by
    intro i
    rw [hterm_int i]
    dsimp [a]
    ring
  simp_rw [hterm_eq]
  obtain ⟨hmom_eq, hg_int⟩ := ogeGMoment_eq_beta_mul_integral_quantile_one hα hlam hc hβ r
  rw [hmom_eq]
  refine HasSum.mul_left β ?_
  rcases lt_trichotomy β 1 with hβ1 | rfl | hβ1
  · let μ : Measure ℝ := volume.restrict (Ioo 0 1)
    have hF_meas : ∀ i : ℕ, AEStronglyMeasurable (F i) μ := fun i ↦
      ((integral_Ioo_ogeGQuantile_mul_one_sub_pow hα hlam hc r i).2.const_mul (a i)).1
    have hF_nn : ∀ i : ℕ, ∀ᵐ w ∂μ, 0 ≤ F i w := by
      intro i
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have ha_nn : 0 ≤ a i := neg_one_pow_mul_choose_sub_one_nonneg hβ1.le i
      have hq_nn : 0 ≤ (ogeGQuantile α lam c 1 w) ^ r :=
        pow_nonneg (ogeGQuantile_pos hα hlam hc one_pos hw).le r
      have h1w_nn : 0 ≤ (1 - w) ^ i := pow_nonneg (sub_pos.mpr hw.2).le i
      exact mul_nonneg ha_nn (mul_nonneg hq_nn h1w_nn)
    have hg_nn : ∀ᵐ w ∂μ, 0 ≤ g w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact mul_nonneg (pow_nonneg (ogeGQuantile_pos hα hlam hc one_pos hw).le r)
        (Real.rpow_nonneg hw.1.le _)
    have htsum_enn : (∫⁻ w, ENNReal.ofReal (g w) ∂μ) =
        ∑' i, ∫⁻ w, ENNReal.ofReal (F i w) ∂μ := by
      have hae_eq : (fun w ↦ ENNReal.ofReal (g w)) =ᵐ[μ]
          fun w ↦ ∑' i, ENNReal.ofReal (F i w) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have hs : HasSum (fun i ↦ F i w) (g w) :=
          (hasSum_binomial_one_sub β hw).mul_left ((ogeGQuantile α lam c 1 w) ^ r) |>.congr_fun
            (fun i ↦ by dsimp [F]; ring)
        have hnn : ∀ i, 0 ≤ F i w := fun i ↦ mul_nonneg
          (neg_one_pow_mul_choose_sub_one_nonneg hβ1.le i)
          (mul_nonneg (pow_nonneg (ogeGQuantile_pos hα hlam hc one_pos hw).le r)
            (pow_nonneg (sub_pos.mpr hw.2).le i))
        rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hs.summable]
      rw [lintegral_congr_ae hae_eq]
      exact lintegral_tsum fun i ↦ (hF_meas i).aemeasurable.ennreal_ofReal
    have hF_int : ∀ i : ℕ, Integrable (F i) μ := fun i ↦
      (integral_Ioo_ogeGQuantile_mul_one_sub_pow hα hlam hc r i).2.const_mul (a i)
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn] at htsum_enn
    have hterm_enn : ∀ i : ℕ,
        (∫⁻ w, ENNReal.ofReal (F i w) ∂μ) = ENNReal.ofReal (∫ w, F i w ∂μ) := fun i ↦
      (ofReal_integral_eq_lintegral_ofReal (hF_int i) (hF_nn i)).symm
    simp_rw [hterm_enn] at htsum_enn
    have hint_nn : ∀ i : ℕ, 0 ≤ ∫ w, F i w ∂μ := fun i ↦ integral_nonneg_of_ae (hF_nn i)
    have hg_int_nn : 0 ≤ ∫ w, g w ∂μ := integral_nonneg_of_ae hg_nn
    have hsum_real : Summable (fun i : ℕ ↦ ∫ w, F i w ∂μ) := by
      refine summable_of_sum_range_le (c := ∫ w, g w ∂μ) hint_nn fun N ↦ ?_
      have hle : ENNReal.ofReal (∑ i ∈ Finset.range N, ∫ w, F i w ∂μ) ≤
          ENNReal.ofReal (∫ w, g w ∂μ) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hint_nn i, htsum_enn]
        exact sum_le_tsum (Finset.range N)
      exact (ENNReal.ofReal_le_ofReal_iff hg_int_nn).mp hle
    rw [← ENNReal.ofReal_tsum_of_nonneg hint_nn hsum_real] at htsum_enn
    have heq_real : (∑' i : ℕ, ∫ w, F i w ∂μ) = ∫ w, g w ∂μ :=
      (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hint_nn) hg_int_nn).mp htsum_enn.symm
    rw [← heq_real]
    exact hsum_real.hasSum
  · have hF0_eq : (∫ w in Ioo 0 1, F 0 w) =
        ∫ w in Ioo 0 1, (ogeGQuantile α lam c 1 w) ^ r * w ^ ((1 : ℝ) - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
      dsimp [F, a]
      simp
    have hzero : ∀ i : ℕ, i ≠ 0 → (∫ w in Ioo 0 1, F i w) = 0 := by
      intro i hi
      rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨k, rfl⟩
      have ha0 : a (k + 1) = 0 := by
        dsimp [a]
        rw [sub_self, Ring.choose_zero_succ, mul_zero]
      have hF0 : F (k + 1) = 0 := by ext w; dsimp [F]; rw [ha0, zero_mul]
      simp only [hF0, Pi.zero_apply, integral_zero]
    rw [← hF0_eq]
    exact hasSum_single 0 fun i hi ↦ hzero i hi
  · let μ : Measure ℝ := volume.restrict (Ioo 0 1)
    have hF_int : ∀ i : ℕ, Integrable (F i) μ := fun i ↦
      (integral_Ioo_ogeGQuantile_mul_one_sub_pow hα hlam hc r i).2.const_mul (a i)
    have hnorm_sum : Summable (fun i : ℕ ↦ ∫ w, ‖F i w‖ ∂μ) := by
      have ha_sum : Summable (fun i : ℕ ↦ |a i| * ogeGMoment α lam c 1 r) := by
        have h1 : Summable (fun i : ℕ ↦ |a i|) := by
          refine (summable_abs_choose_of_one_lt hβ1).congr fun i ↦ ?_
          dsimp [a]
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact h1.mul_right (ogeGMoment α lam c 1 r)
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun i ↦ ?_) ha_sum
      have hint_q1 := integrableOn_Ioo_ogeGQuantile_pow hα hlam hc one_pos r
      have hle_ae : ∀ᵐ w ∂μ, ‖F i w‖ ≤ |a i| * (ogeGQuantile α lam c 1 w) ^ r := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have hq_nn : 0 ≤ (ogeGQuantile α lam c 1 w) ^ r :=
          pow_nonneg (ogeGQuantile_pos hα hlam hc one_pos hw).le r
        have h1w_nn : 0 ≤ (1 - w) ^ i := pow_nonneg (sub_pos.mpr hw.2).le i
        have h1w_le : (1 - w) ^ i ≤ 1 := pow_le_one₀ (sub_pos.mpr hw.2).le (by linarith [hw.1])
        dsimp [F]
        rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hq_nn h1w_nn)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq_nn h1w_le)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      calc ∫ w, ‖F i w‖ ∂μ
          ≤ ∫ w, |a i| * (ogeGQuantile α lam c 1 w) ^ r ∂μ :=
            integral_mono_ae (hF_int i).norm (hint_q1.const_mul |a i|) hle_ae
        _ = |a i| * ogeGMoment α lam c 1 r := by
            rw [integral_const_mul, ← ogeGMoment_eq_integral_quantile hα hlam hc one_pos r]
    have hs := hasSum_integral_of_summable_integral_norm hF_int hnorm_sum
    have heq_int : (∫ w, (∑' i : ℕ, F i w) ∂μ) = ∫ w, g w ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
      have hpw : HasSum (fun i ↦ F i w) (g w) :=
        (hasSum_binomial_one_sub β hw).mul_left ((ogeGQuantile α lam c 1 w) ^ r) |>.congr_fun
          (fun i ↦ by dsimp [F]; ring)
      exact hpw.tsum_eq
    rwa [heq_int] at hs

/-! ### Counterexample to the Source 5-Fold Moment Series -/

/-- General term of the 5-fold series stated in Theorem 1 of the source paper. -/
@[expose] def ogeGPaperMomentTerm (α lam c β : ℝ) (r i j k l m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i + j + k + m) * Ring.choose (β - 1) i * (Nat.choose l m : ℝ) *
    (Nat.choose j k : ℝ) *
    (α ^ (j + 1) * β * lam ^ (l + 1) * ((i : ℝ) + 1) ^ j *
      ((j - k + 1 : ℕ) : ℝ) ^ l * (Nat.factorial r : ℝ)) /
    (c ^ (l + r + 1) * (Nat.factorial j : ℝ) * (Nat.factorial l : ℝ) *
      ((l - m + 1 : ℕ) : ℝ) ^ (r + 1))

/-- Unfolding lemma for `ogeGPaperMomentTerm`. -/
theorem ogeGPaperMomentTerm_def (α lam c β : ℝ) (r i j k l m : ℕ) :
    ogeGPaperMomentTerm α lam c β r i j k l m =
      (-1 : ℝ) ^ (i + j + k + m) * Ring.choose (β - 1) i * (Nat.choose l m : ℝ) *
        (Nat.choose j k : ℝ) *
        (α ^ (j + 1) * β * lam ^ (l + 1) * ((i : ℝ) + 1) ^ j *
          ((j - k + 1 : ℕ) : ℝ) ^ l * (Nat.factorial r : ℝ)) /
        (c ^ (l + r + 1) * (Nat.factorial j : ℝ) * (Nat.factorial l : ℝ) *
          ((l - m + 1 : ℕ) : ℝ) ^ (r + 1)) := rfl

/-- 5-fold infinite series printed for the `r`-th moment in Theorem 1 of the source paper. -/
@[expose] def ogeGPaperMomentSeries (α lam c β : ℝ) (r : ℕ) : ℝ :=
  ∑' i, ∑' j, ∑' k : Fin (j + 1), ∑' l, ∑' m : Fin (l + 1),
    ogeGPaperMomentTerm α lam c β r i j k l m

/-- Unfolding lemma for `ogeGPaperMomentSeries`. -/
theorem ogeGPaperMomentSeries_def (α lam c β : ℝ) (r : ℕ) :
    ogeGPaperMomentSeries α lam c β r =
      ∑' i, ∑' j, ∑' k : Fin (j + 1), ∑' l, ∑' m : Fin (l + 1),
        ogeGPaperMomentTerm α lam c β r i j k l m := rfl

/-- Each termwise integral `∫ x in Ioi 0, x ^ r * exp (c * (l - m + 1) * x)` appearing in the
source derivation of Theorem 1 fails to be Lebesgue integrable for `0 < c` and `m ≤ l`. -/
theorem not_integrableOn_paper_moment_integrand {c : ℝ} (hc : 0 < c) (r : ℕ) {l m : ℕ}
    (hml : m ≤ l) :
    ¬ IntegrableOn (fun x : ℝ ↦ x ^ r * Real.exp (c * ((l - m + 1 : ℕ) : ℝ) * x))
      (Ioi 0) volume := by
  intro hint
  have hint1 :
      IntegrableOn (fun x : ℝ ↦ x ^ r * Real.exp (c * ((l - m + 1 : ℕ) : ℝ) * x))
        (Ioi 1) volume :=
    hint.mono_set (Ioi_subset_Ioi zero_le_one)
  have hlm : 1 ≤ l - m + 1 := by
    have := Nat.sub_add_cancel hml
    omega
  have hbound : ∀ x ∈ Ioi (1 : ℝ),
      ‖(1 : ℝ)‖ ≤ ‖x ^ r * Real.exp (c * ((l - m + 1 : ℕ) : ℝ) * x)‖ := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hpow : 1 ≤ x ^ r := one_le_pow₀ hx1.le
    have hexp_arg : 0 ≤ c * ((l - m + 1 : ℕ) : ℝ) * x := by
      have hcast : (1 : ℝ) ≤ ((l - m + 1 : ℕ) : ℝ) := by exact_mod_cast hlm
      positivity
    have hexp : 1 ≤ Real.exp (c * ((l - m + 1 : ℕ) : ℝ) * x) := Real.one_le_exp hexp_arg
    have hmul : 1 ≤ x ^ r * Real.exp (c * ((l - m + 1 : ℕ) : ℝ) * x) :=
      one_le_mul_of_one_le_of_one_le hpow hexp
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (zero_le_one.trans hmul)]
    exact hmul
  have hone : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 1) volume :=
    Integrable.mono hint1 aestronglyMeasurable_const
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hbound x hx)
  have hfin : IsFiniteMeasure (volume.restrict (Ioi (1 : ℝ))) :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp hone
  have hlt : volume (Ioi (1 : ℝ)) < ⊤ := by
    simpa [Measure.restrict_apply_univ] using
      @measure_lt_top ℝ _ (volume.restrict (Ioi 1)) hfin univ
  rw [Real.volume_Ioi] at hlt
  exact lt_irrefl ⊤ hlt

private lemma paperMomentTerm_one_zero_of_ne_zero {i : ℕ} (hi : i ≠ 0) (j k l m : ℕ) :
    ogeGPaperMomentTerm 1 1 1 1 0 i j k l m = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨n, rfl⟩
  rw [ogeGPaperMomentTerm_def, sub_self, Ring.choose_zero_succ]
  ring

private lemma paperMomentTerm_one_zero_zero (j k l m : ℕ) :
    ogeGPaperMomentTerm 1 1 1 1 0 0 j k l m =
      ((-1 : ℝ) ^ (j + k) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
        (((j - k + 1 : ℕ) : ℝ) ^ l / (Nat.factorial l : ℝ)) *
        ((-1 : ℝ) ^ m * (Nat.choose l m : ℝ) / ((l - m + 1 : ℕ) : ℝ)) := by
  rw [ogeGPaperMomentTerm_def, sub_self, Ring.choose_zero_right]
  simp only [zero_add, Nat.cast_zero, one_pow, mul_one, one_mul, Nat.factorial_zero,
    Nat.cast_one]
  rw [pow_add (-1 : ℝ) (j + k) m]
  ring

private lemma sum_paperMomentTerm_m (j k l : ℕ) :
    (∑ m : Fin (l + 1), ogeGPaperMomentTerm 1 1 1 1 0 0 j k l m) =
      ((-1 : ℝ) ^ (j + k) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
        ∫ s in (0 : ℝ)..1, (((j - k + 1 : ℕ) : ℝ) * (-s)) ^ l / (Nat.factorial l : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range]
  simp_rw [paperMomentTerm_one_zero_zero]
  have hint_m : ∀ m ∈ Finset.range (l + 1),
      (1 : ℝ) / ((l - m + 1 : ℕ) : ℝ) = ∫ s in (0 : ℝ)..1, (1 - s) ^ (l - m) := by
    intro m _
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (l - m)) 1,
      sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  have hsum_m :
      (∑ m ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ m * (Nat.choose l m : ℝ) / ((l - m + 1 : ℕ) : ℝ)) =
      ∫ s in (0 : ℝ)..1, (-s) ^ l := by
    have h1 : (∑ m ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ m * (Nat.choose l m : ℝ) / ((l - m + 1 : ℕ) : ℝ)) =
        ∑ m ∈ Finset.range (l + 1),
          ∫ s in (0 : ℝ)..1, (-1 : ℝ) ^ m * (Nat.choose l m : ℝ) * (1 - s) ^ (l - m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [intervalIntegral.integral_const_mul, ← hint_m m hm]
      ring
    rw [h1, ← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hbin : ((-1 : ℝ) + (1 - s)) ^ l =
          ∑ m ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ m * (1 - s) ^ (l - m) * (Nat.choose l m : ℝ) :=
        add_pow (-1) (1 - s) l
      rw [show (-1 : ℝ) + (1 - s) = -s by ring] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    · intro m _
      exact (by fun_prop : Continuous fun s : ℝ ↦
        (-1 : ℝ) ^ m * (Nat.choose l m : ℝ) * (1 - s) ^ (l - m)).intervalIntegrable 0 1
  calc ∑ m ∈ Finset.range (l + 1),
        ((-1 : ℝ) ^ (j + k) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
          (((j - k + 1 : ℕ) : ℝ) ^ l / (Nat.factorial l : ℝ)) *
          ((-1 : ℝ) ^ m * (Nat.choose l m : ℝ) / ((l - m + 1 : ℕ) : ℝ))
      = ((-1 : ℝ) ^ (j + k) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
          (((j - k + 1 : ℕ) : ℝ) ^ l / (Nat.factorial l : ℝ)) *
          ∑ m ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ m * (Nat.choose l m : ℝ) / ((l - m + 1 : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]
    _ = ((-1 : ℝ) ^ (j + k) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
          ((((j - k + 1 : ℕ) : ℝ) ^ l / (Nat.factorial l : ℝ)) *
            ∫ s in (0 : ℝ)..1, (-s) ^ l) := by
        rw [hsum_m, mul_assoc]
    _ = ((-1 : ℝ) ^ (j + k) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
          ∫ s in (0 : ℝ)..1, (((j - k + 1 : ℕ) : ℝ) * (-s)) ^ l / (Nat.factorial l : ℝ) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 2
        ext s
        rw [mul_pow]
        ring

private lemma hasSum_paperMomentTerm_l (j k : ℕ) :
    HasSum
      (fun l : ℕ ↦ ∑' m : Fin (l + 1), ogeGPaperMomentTerm 1 1 1 1 0 0 j k l m)
      (((-1 : ℝ) ^ (j + k) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
        ∫ s in (0 : ℝ)..1, Real.exp (((j - k + 1 : ℕ) : ℝ) * (-s))) := by
  simp_rw [tsum_fintype, sum_paperMomentTerm_m]
  refine HasSum.mul_left _ ?_
  set u : ℝ := ((j - k + 1 : ℕ) : ℝ)
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun l _ ↦ u ^ l / (Nat.factorial l : ℝ))
    (fun l ↦ (by fun_prop : Continuous fun s : ℝ ↦
      (u * (-s)) ^ l / (Nat.factorial l : ℝ)).aestronglyMeasurable)
    (fun l ↦ ae_of_all _ fun s hs ↦ ?_)
    (ae_of_all _ fun _ _ ↦ Real.summable_pow_div_factorial u)
    intervalIntegrable_const
    (ae_of_all _ fun s _ ↦ ?_)
  · rw [uIoc_of_le zero_le_one] at hs
    have hu_nn : 0 ≤ u := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg hu_nn, abs_neg,
      abs_of_pos hs.1, abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hu_nn hs.1.le)
        (mul_le_of_le_one_right hu_nn (hs.2)) l)
      (Nat.cast_nonneg _)
  · rw [congrFun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) (u * (-s))]
    exact (Real.summable_pow_div_factorial (u * (-s))).hasSum

private lemma sum_paperMomentTerm_k (j : ℕ) :
    (∑ k : Fin (j + 1), ∑' l : ℕ, ∑' m : Fin (l + 1),
        ogeGPaperMomentTerm 1 1 1 1 0 0 j k l m) =
      ∫ s in (0 : ℝ)..1, Real.exp (-s) * ((1 - Real.exp (-s)) ^ j / (Nat.factorial j : ℝ)) := by
  have hk_eq : ∀ k : Fin (j + 1),
      (∑' l : ℕ, ∑' m : Fin (l + 1), ogeGPaperMomentTerm 1 1 1 1 0 0 j k l m) =
        ∫ s in (0 : ℝ)..1,
          ((-1 : ℝ) ^ (j + (k : ℕ)) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
            Real.exp (((j - (k : ℕ) + 1 : ℕ) : ℝ) * (-s)) := by
    intro k
    rw [(hasSum_paperMomentTerm_l j k).tsum_eq, intervalIntegral.integral_const_mul]
  simp_rw [hk_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∫ s in (0 : ℝ)..1,
    ((-1 : ℝ) ^ (j + k) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
      Real.exp (((j - k + 1 : ℕ) : ℝ) * (-s))), ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hbin : ((1 : ℝ) + -Real.exp (-s)) ^ j =
        ∑ k ∈ Finset.range (j + 1),
          (1 : ℝ) ^ k * (-Real.exp (-s)) ^ (j - k) * (Nat.choose j k : ℝ) :=
      add_pow 1 (-Real.exp (-s)) j
    have hsum_k :
        (∑ k ∈ Finset.range (j + 1),
          ((-1 : ℝ) ^ (j + k) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
            Real.exp (((j - k + 1 : ℕ) : ℝ) * (-s))) =
        (Real.exp (-s) / (Nat.factorial j : ℝ)) * ((1 : ℝ) + -Real.exp (-s)) ^ j := by
      rw [hbin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp_split : Real.exp (((j - k + 1 : ℕ) : ℝ) * (-s)) =
          Real.exp (-s) * (Real.exp (-s)) ^ (j - k) := by
        have hcast : ((j - k + 1 : ℕ) : ℝ) * (-s) = (-s) + ((j - k : ℕ) : ℝ) * (-s) := by
          push_cast; ring
        rw [hcast, Real.exp_add, Real.exp_nat_mul]
      have hsign : (-1 : ℝ) ^ (j + k) = (-1 : ℝ) ^ (j - k) := by
        have hjk_eq : j + k = (j - k) + 2 * k := by omega
        rw [hjk_eq, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      rw [hexp_split, hsign, one_pow, one_mul, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hsum_k, show (1 : ℝ) + -Real.exp (-s) = 1 - Real.exp (-s) by ring]
    ring
  · intro k _
    exact (by fun_prop : Continuous fun s : ℝ ↦
      ((-1 : ℝ) ^ (j + k) * (Nat.choose j k : ℝ) / (Nat.factorial j : ℝ)) *
        Real.exp (((j - k + 1 : ℕ) : ℝ) * (-s))).intervalIntegrable 0 1

/-- At unit parameters `(1, 1, 1, 1)` and order `r = 0`, the source 5-fold series converges to
`∫ t in (0 : ℝ)..1, Real.exp (1 - t - Real.exp (-t))`. -/
theorem ogeGPaperMomentSeries_one_zero_eq :
    ogeGPaperMomentSeries 1 1 1 1 0 =
      ∫ t in (0 : ℝ)..1, Real.exp (1 - t - Real.exp (-t)) := by
  rw [ogeGPaperMomentSeries_def]
  have hi0 :
      (∑' i : ℕ, ∑' j : ℕ, ∑' k : Fin (j + 1), ∑' l : ℕ, ∑' m : Fin (l + 1),
        ogeGPaperMomentTerm 1 1 1 1 0 i j k l m) =
      ∑' j : ℕ, ∑' k : Fin (j + 1), ∑' l : ℕ, ∑' m : Fin (l + 1),
        ogeGPaperMomentTerm 1 1 1 1 0 0 j k l m := by
    refine tsum_eq_single 0 fun i hi ↦ ?_
    simp [paperMomentTerm_one_zero_of_ne_zero hi]
  rw [hi0]
  have hj_eq : ∀ j : ℕ,
      (∑' k : Fin (j + 1), ∑' l : ℕ, ∑' m : Fin (l + 1),
        ogeGPaperMomentTerm 1 1 1 1 0 0 j k l m) =
      ∫ s in (0 : ℝ)..1, Real.exp (-s) * ((1 - Real.exp (-s)) ^ j / (Nat.factorial j : ℝ)) :=
    fun j ↦ by rw [tsum_fintype, sum_paperMomentTerm_k j]
  simp_rw [hj_eq]
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun j _ ↦ (1 : ℝ) ^ j / (Nat.factorial j : ℝ))
    (fun j ↦ (by fun_prop : Continuous fun s : ℝ ↦
      Real.exp (-s) * ((1 - Real.exp (-s)) ^ j / (Nat.factorial j : ℝ))).aestronglyMeasurable)
    (fun j ↦ ae_of_all _ fun s hs ↦ ?_)
    (ae_of_all _ fun _ _ ↦ Real.summable_pow_div_factorial 1)
    intervalIntegrable_const
    (ae_of_all _ fun s _ ↦ ?_)).tsum_eq
  · rw [uIoc_of_le zero_le_one] at hs
    have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have h1e_nn : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr hexp_le
    have h1e_le : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
    have hprod_nn : 0 ≤ Real.exp (-s) * ((1 - Real.exp (-s)) ^ j / (Nat.factorial j : ℝ)) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg h1e_nn _) (Nat.cast_nonneg _))
    rw [Real.norm_of_nonneg hprod_nn]
    calc Real.exp (-s) * ((1 - Real.exp (-s)) ^ j / (Nat.factorial j : ℝ))
        ≤ 1 * ((1 - Real.exp (-s)) ^ j / (Nat.factorial j : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_le
            (div_nonneg (pow_nonneg h1e_nn _) (Nat.cast_nonneg _))
      _ ≤ 1 * ((1 : ℝ) ^ j / (Nat.factorial j : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ h1e_nn h1e_le j) (Nat.cast_nonneg _))
            zero_le_one
      _ = (1 : ℝ) ^ j / (Nat.factorial j : ℝ) := one_mul _
  · have hs_exp : HasSum (fun j : ℕ ↦ (1 - Real.exp (-s)) ^ j / (Nat.factorial j : ℝ))
        (Real.exp (1 - Real.exp (-s))) := by
      rw [congrFun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) (1 - Real.exp (-s))]
      exact (Real.summable_pow_div_factorial (1 - Real.exp (-s))).hasSum
    have hmul := hs_exp.mul_left (Real.exp (-s))
    have hexp_eq : Real.exp (-s) * Real.exp (1 - Real.exp (-s)) =
        Real.exp (1 - s - Real.exp (-s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [hexp_eq] at hmul

/-- Closed-form exponential evaluation of `ogeGPaperMomentSeries 1 1 1 1 0`. -/
theorem ogeGPaperMomentSeries_one_zero_eq_exp :
    ogeGPaperMomentSeries 1 1 1 1 0 = Real.exp (1 - Real.exp (-1)) - 1 := by
  rw [ogeGPaperMomentSeries_one_zero_eq]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.exp (1 - Real.exp (-t)))
        (Real.exp (1 - s - Real.exp (-s))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp.const_sub 1
    refine h1.exp.congr_deriv ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (1 - s - Real.exp (-s))) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (1 - s - Real.exp (-s))).intervalIntegrable
      0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, neg_zero, Real.exp_zero,
    sub_self, Real.exp_zero]

/-- At unit parameters `(1, 1, 1, 1)` and order `r = 0`, the source 5-fold series is strictly
less than `1`. -/
theorem ogeGPaperMomentSeries_one_zero_lt_one :
    ogeGPaperMomentSeries 1 1 1 1 0 < 1 := by
  rw [ogeGPaperMomentSeries_one_zero_eq_exp]
  have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have he_neg1 : (1 : ℝ) / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
    linarith
  have harg : 1 - Real.exp (-1) < 2 / 3 := by linarith
  have hexp_lt : Real.exp (1 - Real.exp (-1)) < Real.exp (2 / 3) :=
    Real.exp_lt_exp.mpr harg
  have hexp_23 : Real.exp (2 / 3) < 2 := by
    by_contra hle
    have h2 : (2 : ℝ) ≤ Real.exp (2 / 3) := not_lt.mp hle
    have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3)) ^ 3 := pow_le_pow_left₀ zero_le_two h2 3
    have hpow_eq : (Real.exp (2 / 3)) ^ 3 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have he1_sq : (Real.exp 1) ^ 2 < 8 := by
      have hsq : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [Real.exp_pos 1]) he1
      linarith
    linarith
  linarith

/-- Counterexample to Theorem 1 of the source paper: at valid positive parameters
`α = 1, lam = 1, c = 1, β = 1` and `r = 0`, `ogeGPaperMomentSeries 1 1 1 1 0` disagrees with
`ogeGMoment 1 1 1 1 0`. -/
theorem ogeGPaperMomentSeries_ne_ogeGMoment :
    ogeGPaperMomentSeries 1 1 1 1 0 ≠ ogeGMoment 1 1 1 1 0 := by
  rw [ogeGMoment_zero one_pos one_pos one_pos one_pos]
  exact ogeGPaperMomentSeries_one_zero_lt_one.ne

end Papers.arxiv_1507_06400
