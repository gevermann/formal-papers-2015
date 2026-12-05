module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gugan Thoppe, Vivek S. Borkar, "A
   Concentration Bound for Stochastic Approximation via Alekseev's Formula",
   arXiv:1506.08657v6 (2019-03-30), https://arxiv.org/abs/1506.08657. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Concentration Inequalities for Sums of Martingale-Differences (Appendix A)

Formalizes Appendix A of Thoppe–Borkar (`arXiv:1506.08657v6`):
* `Papers.arxiv_1506_08657.expBound` (Lemma A.2) and `condExp_expBound`
* `Papers.arxiv_1506_08657.expSum_bound` (Lemma A.1) via monotone truncation in `lintegral`
* `Papers.arxiv_1506_08657.concMartingales` (Theorem A.1)
* `Papers.arxiv_1506_08657.concMartingalesMultivariate` (Theorem A.2)
* `Papers.arxiv_1506_08657.concMartingalesMultivariate_simplified` and
  `concMartingalesMultivariate_unitThreshold` (Remark A.1)
* `Finset.Ico n₀ n` corollaries `concMartingalesMultivariate_Ico` and
  `concMartingalesMultivariate_Ico_unitThreshold` for `MainProof.lean`.
-/

public section

namespace Papers.arxiv_1506_08657

open MeasureTheory Set
open scoped NNReal ENNReal

/-! ### 1. Pointwise Exponential Bound and Lemma A.2 -/

section ExpBound

/-- Monotonicity helper on `[0, ∞)`: a continuous function with nonnegative derivative on `(0, ∞)`
is monotone on `[0, ∞)`. -/
private lemma mono_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ t > 0, HasDerivAt f (f' t) t) (hnn : ∀ t > 0, 0 ≤ f' t) : MonotoneOn f (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuousOn
    (fun t ht ↦ (hd t (by rwa [interior_Ici] at ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; rw [(hd t ht).deriv]; exact hnn t ht)

/-- Pointwise bound `exp u ≤ 1 + u + (r² / (1 - r)) * exp y` for `|u| ≤ r * y`, `0 ≤ r < 1`,
`0 ≤ y`. Avoids power-series/integral interchange. -/
private lemma exp_le_one_add_add_mul_exp {u r y : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : 0 ≤ y) (hu : |u| ≤ r * y) :
    Real.exp u ≤ 1 + u + (r ^ 2 / (1 - r)) * Real.exp y := by
  have hstep1 : Real.exp u - 1 - u ≤ Real.exp |u| - 1 - |u| := by
    by_cases hsign : 0 ≤ u
    · rw [abs_of_nonneg hsign]
    · push Not at hsign; rw [abs_of_neg hsign]
      have hf := mono_Ici_of_hasDerivAt (f := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t)
        (f' := fun t ↦ Real.exp t - Real.exp (-t) * (-1) - 2 * 1) (by fun_prop)
        (fun t _ ↦ ((Real.hasDerivAt_exp t).fun_sub
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).fun_sub
          ((hasDerivAt_id t).const_mul 2))
        (fun t _ ↦ nonneg_of_mul_nonneg_left (by
          rw [Real.exp_neg, show (Real.exp t - (Real.exp t)⁻¹ * -1 - 2 * 1) * Real.exp t =
            (Real.exp t - 1) ^ 2 by field_simp; ring]
          exact sq_nonneg _) (Real.exp_pos t))
      have hf0 := hf self_mem_Ici (show (0 : ℝ) ≤ -u by linarith) (by linarith)
      simp only [neg_zero, Real.exp_zero, mul_zero, sub_self, neg_neg] at hf0; linarith
  have hstep2 : Real.exp |u| - 1 - |u| ≤ Real.exp (r * y) - 1 - r * y := by
    have hg := mono_Ici_of_hasDerivAt (f := fun t ↦ Real.exp t - 1 - t)
      (f' := fun t ↦ Real.exp t - 0 - 1) (by fun_prop)
      (fun t _ ↦ ((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t (1 : ℝ))).fun_sub
        (hasDerivAt_id t))
      (fun t ht ↦ by linarith [Real.one_le_exp ht.le])
    exact hg (abs_nonneg u) (mul_nonneg hr0 hy) hu
  have hstep3 : Real.exp (r * y) - 1 - r * y ≤ r ^ 2 * (Real.exp y - 1 - y) := by
    have hh := mono_Ici_of_hasDerivAt
      (f := fun t ↦ r ^ 2 * (Real.exp t - 1 - t) - (Real.exp (r * t) - 1 - r * t))
      (f' := fun t ↦ r ^ 2 * (Real.exp t - 0 - 1) - (Real.exp (r * t) * (r * 1) - 0 - r * 1))
      (by fun_prop)
      (fun t _ ↦ ((((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t (1 : ℝ))).fun_sub
        (hasDerivAt_id t)).const_mul (r ^ 2)).fun_sub
        ((((Real.hasDerivAt_exp (r * t)).comp t ((hasDerivAt_id t).const_mul r)).fun_sub
          (hasDerivAt_const t (1 : ℝ))).fun_sub ((hasDerivAt_id t).const_mul r)))
      (fun t _ ↦ by
        have hconv := convexOn_exp.2 (mem_univ t) (mem_univ (0 : ℝ)) hr0
          (show 0 ≤ 1 - r by linarith) (show r + (1 - r) = 1 by ring)
        simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
        linarith [mul_nonneg hr0 (show 0 ≤ r * (Real.exp t - 1) - (Real.exp (r * t) - 1) by
          linarith)])
    have hh0 := hh self_mem_Ici hy hy
    simp only [mul_zero, Real.exp_zero, sub_self, mul_zero] at hh0; linarith
  have hstep4 : r ^ 2 * (Real.exp y - 1 - y) ≤ (r ^ 2 / (1 - r)) * Real.exp y :=
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (sub_pos.mpr hr1)).mpr (mul_le_of_le_one_right (sq_nonneg r) (by linarith)))
      (Real.exp_pos y).le)
  linarith

/-- Pointwise specialization of `exp_le_one_add_add_mul_exp` to `u = ω₀ * α * δ * X`. -/
private lemma exp_mul_le_linear_add_exp {α X δ A ω₀ : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hω₀ : 0 ≤ ω₀) (hωA : ω₀ * A < 1) (hα : |α| ≤ A) :
    Real.exp (ω₀ * α * δ * X) ≤
      1 + (ω₀ * δ) * (α * X) + ((ω₀ * A) ^ 2 / (1 - ω₀ * A)) * Real.exp (δ * |X|) := by
  have hu : |ω₀ * α * δ * X| ≤ (ω₀ * A) * (δ * |X|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hω₀, abs_of_pos hδ]
    calc ω₀ * |α| * δ * |X| = (ω₀ * |α|) * (δ * |X|) := by ring
      _ ≤ (ω₀ * A) * (δ * |X|) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hα hω₀) (mul_nonneg hδ.le (abs_nonneg _))
  simpa only [show ω₀ * α * δ * X = (ω₀ * δ) * (α * X) by ring] using
    exp_le_one_add_add_mul_exp (mul_nonneg hω₀ hA) hωA (mul_nonneg hδ.le (abs_nonneg _)) hu

/-- Integrability of `α * X` follows from boundedness of `α` and `Integrable (exp (δ * |X|))`. -/
private lemma integrable_mul_of_exp_abs {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {α X : Ω → ℝ} {δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A)
    (hα_meas : AEStronglyMeasurable α μ) (hX_meas : AEStronglyMeasurable X μ)
    (hα_bdd : ∀ ω, |α ω| ≤ A) (hX_exp_int : Integrable (fun ω ↦ Real.exp (δ * |X ω|)) μ) :
    Integrable (fun ω ↦ α ω * X ω) μ := by
  refine (hX_exp_int.const_mul (A / δ)).mono' (hα_meas.mul hX_meas) (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hXle : |X ω| ≤ Real.exp (δ * |X ω|) / δ :=
    (le_div_iff₀' hδ).mpr (by linarith [Real.add_one_le_exp (δ * |X ω|)])
  calc |α ω| * |X ω| ≤ A * (Real.exp (δ * |X ω|) / δ) :=
        mul_le_mul (hα_bdd ω) hXle (abs_nonneg _) hA
    _ = (A / δ) * Real.exp (δ * |X ω|) := by ring

/-- Integrability of `exp (ω₀ * α * δ * X)` when `|α| ≤ A`, `0 ≤ ω₀`, `ω₀ * A < 1`, and
`exp (δ * |X|)` is integrable. -/
private lemma integrable_exp_mul_of_exp_abs {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {α X : Ω → ℝ} {δ A ω₀ : ℝ} (hδ : 0 < δ) (hω₀ : 0 ≤ ω₀) (hωA : ω₀ * A < 1)
    (hα_meas : AEStronglyMeasurable α μ) (hX_meas : AEStronglyMeasurable X μ)
    (hα_bdd : ∀ ω, |α ω| ≤ A) (hX_exp_int : Integrable (fun ω ↦ Real.exp (δ * |X ω|)) μ) :
    Integrable (fun ω ↦ Real.exp (ω₀ * α ω * δ * X ω)) μ := by
  refine hX_exp_int.mono'
    (Real.continuous_exp.comp_aestronglyMeasurable
      (((hα_meas.const_mul ω₀).mul_const δ).mul hX_meas))
    (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hω₀, abs_of_pos hδ]
  calc ω₀ * |α ω| * δ * |X ω| = (ω₀ * |α ω|) * (δ * |X ω|) := by ring
    _ ≤ (ω₀ * A) * (δ * |X ω|) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hα_bdd ω) hω₀) (mul_nonneg hδ.le (abs_nonneg _))
    _ ≤ δ * |X ω| := mul_le_of_le_one_left (mul_nonneg hδ.le (abs_nonneg _)) hωA.le

/-- Lemma A.2 of Thoppe–Borkar (`arXiv:1506.08657v6`, Appendix A):
if `|α| ≤ A`, `E[α X] = 0`, and `E[exp (δ |X|)] ≤ C`, then for `0 ≤ ω₀` with `ω₀ * A < 1`,
`E[exp (ω₀ α δ X)] ≤ exp (C A² ω₀² / (1 - A ω₀))`. -/
theorem expBound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α X : Ω → ℝ} {δ C A ω₀ : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hω₀ : 0 ≤ ω₀) (hωA : ω₀ * A < 1)
    (hα_meas : AEStronglyMeasurable α μ) (hX_meas : AEStronglyMeasurable X μ)
    (hα_bdd : ∀ ω, |α ω| ≤ A) (hX_exp_int : Integrable (fun ω ↦ Real.exp (δ * |X ω|)) μ)
    (hX_exp_le : ∫ ω, Real.exp (δ * |X ω|) ∂μ ≤ C) (hαX_zero : ∫ ω, α ω * X ω ∂μ = 0) :
    ∫ ω, Real.exp (ω₀ * α ω * δ * X ω) ∂μ ≤ Real.exp (C * A ^ 2 * ω₀ ^ 2 / (1 - A * ω₀)) := by
  have hint_lhs := integrable_exp_mul_of_exp_abs hδ hω₀ hωA hα_meas hX_meas hα_bdd hX_exp_int
  have hint_αX := integrable_mul_of_exp_abs hδ hA hα_meas hX_meas hα_bdd hX_exp_int
  set c : ℝ := (ω₀ * A) ^ 2 / (1 - ω₀ * A) with hc_def
  have hc0 : 0 ≤ c := div_nonneg (sq_nonneg _) (sub_pos.mpr hωA).le
  have hint12 : Integrable (fun ω ↦ (1 : ℝ) + (ω₀ * δ) * (α ω * X ω)) μ :=
    (integrable_const (1 : ℝ)).add (hint_αX.const_mul (ω₀ * δ))
  have hint_le := integral_mono hint_lhs (hint12.add (hX_exp_int.const_mul c)) fun ω ↦
    exp_mul_le_linear_add_exp hδ hA hω₀ hωA (hα_bdd ω)
  have hrhs_eq : ∫ ω, (((1 : ℝ) + (ω₀ * δ) * (α ω * X ω)) + c * Real.exp (δ * |X ω|)) ∂μ =
      1 + c * ∫ ω, Real.exp (δ * |X ω|) ∂μ := by
    rw [integral_add hint12 (hX_exp_int.const_mul c),
      integral_add (integrable_const (1 : ℝ)) (hint_αX.const_mul (ω₀ * δ)),
      integral_const, integral_const_mul, integral_const_mul, hαX_zero, mul_zero, add_zero]
    simp [probReal_univ]
  calc ∫ ω, Real.exp (ω₀ * α ω * δ * X ω) ∂μ
      ≤ 1 + c * ∫ ω, Real.exp (δ * |X ω|) ∂μ := hint_le.trans hrhs_eq.le
    _ ≤ 1 + c * C := by gcongr
    _ = C * A ^ 2 * ω₀ ^ 2 / (1 - A * ω₀) + 1 := by simp only [hc_def]; ring
    _ ≤ Real.exp (C * A ^ 2 * ω₀ ^ 2 / (1 - A * ω₀)) := Real.add_one_le_exp _

/-- Conditional variant of Lemma A.2 used in Theorem A.1:
for `m ≤ mΩ`, `StronglyMeasurable[m] α`, `|α| ≤ A`, `μ[X | m] =ᵐ[μ] 0`, and
`μ[exp (δ |X|) | m] ≤ᵐ[μ] C`, we have
`μ[exp (ω₀ α δ X) | m] ≤ᵐ[μ] exp (C A² ω₀² / (1 - A ω₀))`. -/
theorem condExp_expBound {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α X : Ω → ℝ} {δ C A ω₀ : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hω₀ : 0 ≤ ω₀) (hωA : ω₀ * A < 1)
    (hα_meas : StronglyMeasurable[m] α) (hX_meas : AEStronglyMeasurable X μ)
    (hα_bdd : ∀ ω, |α ω| ≤ A) (hX_int : Integrable X μ) (hX_cond : μ[X | m] =ᵐ[μ] 0)
    (hX_exp_int : Integrable (fun ω ↦ Real.exp (δ * |X ω|)) μ)
    (hX_exp_cond : μ[fun ω ↦ Real.exp (δ * |X ω|) | m] ≤ᵐ[μ] fun _ ↦ C) :
    μ[fun ω ↦ Real.exp (ω₀ * α ω * δ * X ω) | m] ≤ᵐ[μ]
      fun _ ↦ Real.exp (C * A ^ 2 * ω₀ ^ 2 / (1 - A * ω₀)) := by
  have hα_mΩ : AEStronglyMeasurable α μ := (hα_meas.mono hm).aestronglyMeasurable
  have hint_lhs := integrable_exp_mul_of_exp_abs hδ hω₀ hωA hα_mΩ hX_meas hα_bdd hX_exp_int
  have hint_αX := integrable_mul_of_exp_abs hδ hA hα_mΩ hX_meas hα_bdd hX_exp_int
  set c : ℝ := (ω₀ * A) ^ 2 / (1 - ω₀ * A) with hc_def
  have hc0 : 0 ≤ c := div_nonneg (sq_nonneg _) (sub_pos.mpr hωA).le
  have hint12 : Integrable (fun ω ↦ (1 : ℝ) + (ω₀ * δ) * (α ω * X ω)) μ :=
    (integrable_const (1 : ℝ)).add (hint_αX.const_mul (ω₀ * δ))
  have hmono := condExp_mono (m := m) hint_lhs (hint12.add (hX_exp_int.const_mul c))
    (ae_of_all μ fun ω ↦ exp_mul_le_linear_add_exp hδ hA hω₀ hωA (hα_bdd ω))
  have hpull : μ[fun ω ↦ α ω * X ω | m] =ᵐ[μ] fun ω ↦ α ω * μ[X | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hα_meas hint_αX hX_int
  filter_upwards [hmono, condExp_add hint12 (hX_exp_int.const_mul c) m,
    condExp_add (integrable_const (1 : ℝ)) (hint_αX.const_mul (ω₀ * δ)) m,
    condExp_smul (μ := μ) (ω₀ * δ) (fun ω ↦ α ω * X ω) m,
    condExp_smul (μ := μ) c (fun ω ↦ Real.exp (δ * |X ω|)) m,
    hpull, hX_cond, hX_exp_cond] with ω h1 h2 h3 h4 h5 h6 h7 h8
  have hlin : μ[fun ω ↦ ((1 : ℝ) + (ω₀ * δ) * (α ω * X ω)) + c * Real.exp (δ * |X ω|) | m] ω =
      1 + c * μ[fun ω ↦ Real.exp (δ * |X ω|) | m] ω := by
    change μ[(fun ω ↦ (1 : ℝ) + (ω₀ * δ) * (α ω * X ω)) +
      (fun ω ↦ c * Real.exp (δ * |X ω|)) | m] ω = _
    rw [h2, Pi.add_apply]
    change μ[(fun _ : Ω ↦ (1 : ℝ)) + (fun ω ↦ (ω₀ * δ) * (α ω * X ω)) | m] ω +
      μ[c • (fun ω ↦ Real.exp (δ * |X ω|)) | m] ω = _
    rw [h3, Pi.add_apply, condExp_const hm (1 : ℝ), h5, Pi.smul_apply, smul_eq_mul]
    change 1 + μ[(ω₀ * δ) • (fun ω ↦ α ω * X ω) | m] ω + _ = _
    rw [h4, Pi.smul_apply, smul_eq_mul, h6, h7, Pi.zero_apply, mul_zero, mul_zero, add_zero]
  calc μ[fun ω ↦ Real.exp (ω₀ * α ω * δ * X ω) | m] ω
      ≤ 1 + c * μ[fun ω ↦ Real.exp (δ * |X ω|) | m] ω := h1.trans hlin.le
    _ ≤ 1 + c * C := by gcongr
    _ = C * A ^ 2 * ω₀ ^ 2 / (1 - A * ω₀) + 1 := by simp only [hc_def]; ring
    _ ≤ Real.exp (C * A ^ 2 * ω₀ ^ 2 / (1 - A * ω₀)) := Real.add_one_le_exp _

end ExpBound

/-! ### 2. Iterated Conditioning via Monotone Truncation (Lemma A.1) -/

section ExpSum

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- Strong `ℱ m`-measurability of `ω ↦ exp (ω₀ * δ * ∑ k ∈ Finset.range m, α k ω * X k ω)`. -/
private lemma stronglyMeasurable_exp_weightedSum {α X : ℕ → Ω → ℝ} {δ ω₀ : ℝ} {m n : ℕ}
    (hmn : m ≤ n) (hα_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α k))
    (hX_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ (k + 1)] (X k)) :
    StronglyMeasurable[ℱ m]
      (fun ω ↦ Real.exp (ω₀ * δ * ∑ k ∈ Finset.range m, α k ω * X k ω)) := by
  have hsum : StronglyMeasurable[ℱ m] (fun ω ↦ ∑ k ∈ Finset.range m, α k ω * X k ω) := by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range m, α k ω * X k ω) =
        ∑ k ∈ Finset.range m, fun ω ↦ α k ω * X k ω by ext ω; simp]
    refine Finset.stronglyMeasurable_sum (Finset.range m) fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hk_n : k ∈ Finset.range n := Finset.mem_range.mpr (hk_lt.trans_le hmn)
    exact ((hα_meas k hk_n).mono (ℱ.mono hk_lt.le)).mul
      ((hX_meas k hk_n).mono (ℱ.mono (Nat.succ_le_of_lt hk_lt)))
  exact Real.continuous_exp.comp_stronglyMeasurable (hsum.const_mul (ω₀ * δ))

/-- Core `lintegral` induction for Lemma A.1 via bounded monotone truncation. -/
private lemma lintegral_expSum_le [IsProbabilityMeasure μ]
    {α X : ℕ → Ω → ℝ} {ℓ : ℕ → ℝ → ℝ} {δ ω₀ : ℝ} {n : ℕ}
    (hα_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α k))
    (hX_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hZ_int : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (ω₀ * α k ω * δ * X k ω)) μ)
    (hZ_cond : ∀ k ∈ Finset.range n,
      μ[fun ω ↦ Real.exp (ω₀ * α k ω * δ * X k ω) | ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp (ℓ k ω₀)) :
    ∀ m ≤ n,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (ω₀ * δ * ∑ k ∈ Finset.range m, α k ω * X k ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range m, ℓ k ω₀)) := by
  intro m hm
  induction m with
  | zero => simp [measure_univ]
  | succ m ih =>
    have hm_mem : m ∈ Finset.range n := Finset.mem_range.mpr (Nat.lt_of_succ_le hm)
    have ihm := ih (Nat.le_of_succ_le hm)
    let P : Ω → ℝ := fun ω ↦ Real.exp (ω₀ * δ * ∑ k ∈ Finset.range m, α k ω * X k ω)
    let Z : Ω → ℝ := fun ω ↦ Real.exp (ω₀ * α m ω * δ * X m ω)
    have hP_meas : StronglyMeasurable[ℱ m] P :=
      stronglyMeasurable_exp_weightedSum (Nat.le_of_succ_le hm) hα_meas hX_meas
    have hZ_meas : Measurable Z := ((Real.continuous_exp.comp_stronglyMeasurable
      ((((hα_meas m hm_mem).mono (ℱ.mono (Nat.le_succ m))).const_mul ω₀ |>.mul_const δ).mul
        (hX_meas m hm_mem))).mono (ℱ.le (m + 1))).measurable
    have htrunc : ∀ M : ℕ, ∫⁻ ω, ENNReal.ofReal (min (P ω) (M : ℝ) * Z ω) ∂μ ≤
        ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range (m + 1), ℓ k ω₀)) := by
      intro M
      let PM : Ω → ℝ := fun ω ↦ min (P ω) (M : ℝ)
      have hPM_meas : StronglyMeasurable[ℱ m] PM :=
        (continuous_id.min continuous_const).comp_stronglyMeasurable hP_meas
      have hPM_nn : ∀ ω, 0 ≤ PM ω := fun ω ↦ le_min (Real.exp_pos _).le (Nat.cast_nonneg M)
      have hPM_le_M : ∀ ω, ‖PM ω‖ ≤ (M : ℝ) := fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hPM_nn ω)]; exact min_le_right _ _
      have hPM_int := Integrable.of_bound
        (hPM_meas.mono (ℱ.le m)).aestronglyMeasurable (M : ℝ) (ae_of_all μ hPM_le_M)
      have hprod_int := (hZ_int m hm_mem).bdd_mul (hPM_meas.mono (ℱ.le m)).aestronglyMeasurable
        (ae_of_all μ hPM_le_M)
      have hpull := condExp_mul_of_stronglyMeasurable_left hPM_meas hprod_int (hZ_int m hm_mem)
      have hprod_le : ∫ ω, PM ω * Z ω ∂μ ≤ Real.exp (ℓ m ω₀) * ∫ ω, PM ω ∂μ := by
        rw [← integral_condExp (ℱ.le m)]
        calc ∫ ω, μ[fun ω ↦ PM ω * Z ω | ℱ m] ω ∂μ
            = ∫ ω, PM ω * μ[Z | ℱ m] ω ∂μ := integral_congr_ae hpull
          _ ≤ ∫ ω, PM ω * Real.exp (ℓ m ω₀) ∂μ := integral_mono_ae
              (integrable_condExp.congr hpull) (hPM_int.mul_const _)
              (by filter_upwards [hZ_cond m hm_mem] with ω hω
                  exact mul_le_mul_of_nonneg_left hω (hPM_nn ω))
          _ = Real.exp (ℓ m ω₀) * ∫ ω, PM ω ∂μ := by rw [integral_mul_const, mul_comm]
      calc ∫⁻ ω, ENNReal.ofReal (PM ω * Z ω) ∂μ
          = ENNReal.ofReal (∫ ω, PM ω * Z ω ∂μ) := (ofReal_integral_eq_lintegral_ofReal hprod_int
              (ae_of_all μ fun ω ↦ mul_nonneg (hPM_nn ω) (Real.exp_pos _).le)).symm
        _ ≤ ENNReal.ofReal (Real.exp (ℓ m ω₀) * ∫ ω, PM ω ∂μ) := ENNReal.ofReal_le_ofReal hprod_le
        _ = ENNReal.ofReal (Real.exp (ℓ m ω₀)) * ∫⁻ ω, ENNReal.ofReal (PM ω) ∂μ := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
              ofReal_integral_eq_lintegral_ofReal hPM_int (ae_of_all μ hPM_nn)]
        _ ≤ ENNReal.ofReal (Real.exp (ℓ m ω₀)) * ∫⁻ ω, ENNReal.ofReal (P ω) ∂μ := by
            gcongr with ω; exact min_le_left _ _
        _ ≤ ENNReal.ofReal (Real.exp (ℓ m ω₀)) *
              ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range m, ℓ k ω₀)) := by gcongr
        _ = ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range (m + 1), ℓ k ω₀)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
              Finset.sum_range_succ, add_comm]
    have hsplit : (fun ω ↦ ENNReal.ofReal
        (Real.exp (ω₀ * δ * ∑ k ∈ Finset.range (m + 1), α k ω * X k ω))) =
        fun ω ↦ ⨆ M : ℕ, ENNReal.ofReal (min (P ω) (M : ℝ) * Z ω) := by
      ext ω
      rw [show Real.exp (ω₀ * δ * ∑ k ∈ Finset.range (m + 1), α k ω * X k ω) = P ω * Z ω by
        simp only [P, Z, Finset.sum_range_succ, mul_add, Real.exp_add]; congr 2; ring]
      refine le_antisymm ?_ (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le))
      obtain ⟨M, hM⟩ := exists_nat_ge (P ω)
      exact le_iSup_of_le M (by rw [min_eq_left hM])
    have hmeas_M : ∀ M : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (min (P ω) (M : ℝ) * Z ω)) :=
      fun M ↦ ENNReal.measurable_ofReal.comp
        ((((continuous_id.min continuous_const).comp_stronglyMeasurable hP_meas).mono
          (ℱ.le m)).measurable.mul hZ_meas)
    have hmono_M : Monotone (fun M : ℕ ↦ fun ω ↦ ENNReal.ofReal (min (P ω) (M : ℝ) * Z ω)) :=
      fun _ _ hM ω ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_min_left (P ω) (Nat.cast_le.mpr hM))
          (Real.exp_pos _).le)
    rw [hsplit, lintegral_iSup hmeas_M hmono_M]
    exact iSup_le htrunc

/-- Integrability of `exp (ω₀ δ ∑_{k < n} α_k X_k)` under Lemma A.1 hypotheses. -/
theorem integrable_exp_weightedSum [IsProbabilityMeasure μ]
    {α X : ℕ → Ω → ℝ} {ℓ : ℕ → ℝ → ℝ} {δ ω₀ : ℝ} {n : ℕ}
    (hα_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α k))
    (hX_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hZ_int : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (ω₀ * α k ω * δ * X k ω)) μ)
    (hZ_cond : ∀ k ∈ Finset.range n,
      μ[fun ω ↦ Real.exp (ω₀ * α k ω * δ * X k ω) | ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp (ℓ k ω₀)) :
    Integrable (fun ω ↦ Real.exp (ω₀ * δ * ∑ k ∈ Finset.range n, α k ω * X k ω)) μ := by
  refine ⟨((stronglyMeasurable_exp_weightedSum le_rfl hα_meas hX_meas).mono
    (ℱ.le n)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ fun _ ↦ (Real.exp_pos _).le)]
  exact (lintegral_expSum_le hα_meas hX_meas hZ_int hZ_cond n le_rfl).trans_lt ENNReal.ofReal_lt_top

/-- Lemma A.1 of Thoppe–Borkar (`arXiv:1506.08657v6`, Appendix A):
if `μ[exp (ω₀ α_k δ X_k) | ℱ k] ≤ᵐ[μ] exp (ℓ k ω₀)` for `k < n`, then
`∫ ω, exp (ω₀ δ ∑_{k < n} α_k X_k) ∂μ ≤ exp (∑_{k < n} ℓ k ω₀)`. -/
theorem expSum_bound [IsProbabilityMeasure μ]
    {α X : ℕ → Ω → ℝ} {ℓ : ℕ → ℝ → ℝ} {δ ω₀ : ℝ} {n : ℕ}
    (hα_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α k))
    (hX_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hZ_int : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (ω₀ * α k ω * δ * X k ω)) μ)
    (hZ_cond : ∀ k ∈ Finset.range n,
      μ[fun ω ↦ Real.exp (ω₀ * α k ω * δ * X k ω) | ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp (ℓ k ω₀)) :
    ∫ ω, Real.exp (ω₀ * δ * ∑ k ∈ Finset.range n, α k ω * X k ω) ∂μ ≤
      Real.exp (∑ k ∈ Finset.range n, ℓ k ω₀) := by
  have hint := integrable_exp_weightedSum hα_meas hX_meas hZ_int hZ_cond
  have hlin := lintegral_expSum_le hα_meas hX_meas hZ_int hZ_cond n le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ fun _ ↦ (Real.exp_pos _).le)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlin

end ExpSum

/-! ### 3. Univariate Concentration Inequality (Theorem A.1) -/

section UnivariateConc

/-- Explicit positive constant `c(δ, C, γ₁, γ₂)` in Theorems A.1 and A.2. -/
noncomputable def univariateConcConst (δ C γ₁ γ₂ : ℝ) : ℝ :=
  min (δ ^ 2 / (C * γ₁ * γ₂ * (1 + Real.sqrt 2) ^ 2)) (δ / (γ₂ * (1 + Real.sqrt 2) ^ 2))

theorem univariateConcConst_def (δ C γ₁ γ₂ : ℝ) :
    univariateConcConst δ C γ₁ γ₂ =
      min (δ ^ 2 / (C * γ₁ * γ₂ * (1 + Real.sqrt 2) ^ 2))
        (δ / (γ₂ * (1 + Real.sqrt 2) ^ 2)) := by rfl

theorem univariateConcConst_pos {δ C γ₁ γ₂ : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    0 < univariateConcConst δ C γ₁ γ₂ := by
  rw [univariateConcConst_def]
  have : 0 < (1 + Real.sqrt 2) ^ 2 := by positivity
  exact lt_min (by positivity) (by positivity)

/-- Direct Liu–Watbled (2.4) algebraic optimizer identity and two-regime lower bound. -/
private lemma liuWatbled_optimizer {δ C γ₁ γ₂ β ξ : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hβ : 0 < β) (hξ : 0 < ξ) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ * (γ₂ * β) < 1 ∧
      (if ξ ≤ C * γ₁ / δ then δ ^ 2 * ξ ^ 2 / (C * γ₁ * γ₂ * β * (1 + Real.sqrt 2) ^ 2)
      else δ * ξ / (γ₂ * β * (1 + Real.sqrt 2) ^ 2)) ≤
      ω₀ * δ * ξ - C * γ₁ * γ₂ * β * ω₀ ^ 2 / (1 - γ₂ * β * ω₀) := by
  set a : ℝ := C * γ₁ / δ with ha_def
  have ha : 0 < a := by positivity
  set s : ℝ := Real.sqrt (a + ξ) with hs_def
  set t : ℝ := Real.sqrt a with ht_def
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have ht : 0 < t := Real.sqrt_pos.mpr ha
  set r : ℝ := t / s with hr_def
  have hr0 : 0 < r := div_pos ht hs
  have hr1 : r < 1 := (div_lt_one hs).mpr (Real.sqrt_lt_sqrt ha.le (by linarith))
  set ω₀ : ℝ := (1 - r) / (γ₂ * β) with hω₀_def
  have hγβ : 0 < γ₂ * β := mul_pos hγ₂ hβ
  refine ⟨ω₀, div_pos (sub_pos.mpr hr1) hγβ,
    by rw [hω₀_def, div_mul_cancel₀ _ hγβ.ne']; linarith, ?_⟩
  have hst_sq : s ^ 2 = a + ξ := Real.sq_sqrt (by linarith)
  have ht_sq : t ^ 2 = a := Real.sq_sqrt ha.le
  rw [show ω₀ * δ * ξ - C * γ₁ * γ₂ * β * ω₀ ^ 2 / (1 - γ₂ * β * ω₀) =
      δ / (γ₂ * β) * (s - t) ^ 2 by
    rw [show 1 - γ₂ * β * ω₀ = r by rw [hω₀_def, mul_div_cancel₀ _ hγβ.ne']; ring,
      show C * γ₁ = δ * a by rw [ha_def]; field_simp, hω₀_def, hr_def,
      show ξ = s ^ 2 - t ^ 2 by linarith, ← ht_sq]
    field_simp [hγβ.ne', hs.ne', ht.ne']; ring]
  have hrat : s - t = ξ / (s + t) := (eq_div_iff (by linarith)).mpr (by nlinarith [hst_sq, ht_sq])
  have h12_pos : 0 < 1 + Real.sqrt 2 := by positivity
  split_ifs with hcase
  · have hs_le : s ≤ Real.sqrt 2 * t := by
      rw [hs_def, ht_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hdiff_ge : ξ / ((1 + Real.sqrt 2) * t) ≤ s - t := by
      rw [hrat]; exact div_le_div_of_nonneg_left hξ.le (by positivity) (by linarith)
    have hsq_ge : ξ ^ 2 / ((1 + Real.sqrt 2) ^ 2 * a) ≤ (s - t) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hdiff_ge 2
      rwa [div_pow, mul_pow, ht_sq] at h1
    calc δ ^ 2 * ξ ^ 2 / (C * γ₁ * γ₂ * β * (1 + Real.sqrt 2) ^ 2)
        = δ / (γ₂ * β) * (ξ ^ 2 / ((1 + Real.sqrt 2) ^ 2 * a)) := by
          rw [ha_def]; field_simp [hδ.ne', hC.ne', hγ₁.ne', hγ₂.ne', hβ.ne', h12_pos.ne']
      _ ≤ δ / (γ₂ * β) * (s - t) ^ 2 := mul_le_mul_of_nonneg_left hsq_ge (by positivity)
  · push Not at hcase
    have hs_le : s ≤ Real.sqrt 2 * Real.sqrt ξ := by
      rw [hs_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have ht_le : t ≤ Real.sqrt ξ := Real.sqrt_le_sqrt hcase.le
    have hdiff_ge : Real.sqrt ξ / (1 + Real.sqrt 2) ≤ s - t := by
      rw [hrat, show Real.sqrt ξ / (1 + Real.sqrt 2) = ξ / ((1 + Real.sqrt 2) * Real.sqrt ξ) by
        have := Real.mul_self_sqrt hξ.le
        field_simp [h12_pos.ne', (Real.sqrt_pos.mpr hξ).ne']; linarith]
      exact div_le_div_of_nonneg_left hξ.le (by positivity) (by linarith)
    have hsq_ge : ξ / (1 + Real.sqrt 2) ^ 2 ≤ (s - t) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hdiff_ge 2
      rwa [div_pow, Real.sq_sqrt hξ.le] at h1
    calc δ * ξ / (γ₂ * β * (1 + Real.sqrt 2) ^ 2)
        = δ / (γ₂ * β) * (ξ / (1 + Real.sqrt 2) ^ 2) := by
          field_simp [hγ₂.ne', hβ.ne', h12_pos.ne']
      _ ≤ δ / (γ₂ * β) * (s - t) ^ 2 := mul_le_mul_of_nonneg_left hsq_ge (by positivity)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- One-sided concentration inequality for a weighted martingale-difference sum (intermediate
sharp bound in the proof of Theorem A.1, lines 1474–1480 of `arXiv:1506.08657v6`). -/
theorem concMartingales_oneSided [IsProbabilityMeasure μ]
    {X α : ℕ → Ω → ℝ} {A : ℕ → ℝ} {δ C γ₁ γ₂ β ξ : ℝ} {n : ℕ}
    (hX : IsMartingaleDifference X ℱ μ)
    (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hβ : 0 < β) (hξ : 0 < ξ)
    (hX_exp_int : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (δ * |X k ω|)) μ)
    (hX_exp_cond : ∀ k ∈ Finset.range n,
      μ[fun ω ↦ Real.exp (δ * |X k ω|) | ℱ k] ≤ᵐ[μ] fun _ ↦ C)
    (hα_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α k))
    (hα_bdd : ∀ k ∈ Finset.range n, ∀ ω, |α k ω| ≤ A k)
    (hA_sum : ∑ k ∈ Finset.range n, A k ≤ γ₁) (hA_max : ∀ k ∈ Finset.range n, A k ≤ γ₂ * β) :
    μ.real {ω | ξ < ∑ k ∈ Finset.range n, α k ω * X k ω} ≤
      if ξ ≤ C * γ₁ / δ then
        Real.exp (-δ ^ 2 * ξ ^ 2 / (C * γ₁ * γ₂ * β * (1 + Real.sqrt 2) ^ 2))
      else Real.exp (-δ * ξ / (γ₂ * β * (1 + Real.sqrt 2) ^ 2)) := by
  obtain ⟨ω₀, hω₀_pos, hω₀_lt, hopt⟩ := liuWatbled_optimizer hδ hC hγ₁ hγ₂ hβ hξ
  have hΩ_ne : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h
    exact one_ne_zero (measure_univ (μ := μ).symm.trans (by simp [Set.eq_empty_of_isEmpty]))
  let ℓ : ℕ → ℝ → ℝ := fun k w ↦ C * γ₂ * β * A k * w ^ 2 / (1 - γ₂ * β * w)
  have h1_sub_pos : 0 < 1 - γ₂ * β * ω₀ := by linarith
  have hZ_int : ∀ k ∈ Finset.range n,
      Integrable (fun ω ↦ Real.exp (ω₀ * α k ω * δ * X k ω)) μ := fun k hk ↦
    integrable_exp_mul_of_exp_abs hδ hω₀_pos.le
      ((mul_le_mul_of_nonneg_left (hA_max k hk) hω₀_pos.le).trans_lt hω₀_lt)
      ((hα_meas k hk).mono (ℱ.le k)).aestronglyMeasurable
      ((hX.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (hα_bdd k hk) (hX_exp_int k hk)
  have hZ_cond : ∀ k ∈ Finset.range n,
      μ[fun ω ↦ Real.exp (ω₀ * α k ω * δ * X k ω) | ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp (ℓ k ω₀) := by
    intro k hk
    have hAk0 : 0 ≤ A k := (abs_nonneg _).trans (hα_bdd k hk (Classical.arbitrary Ω))
    have hAk_le : A k ≤ γ₂ * β := hA_max k hk
    have hcond := condExp_expBound (ℱ.le k) hδ hAk0 hω₀_pos.le
      ((mul_le_mul_of_nonneg_left hAk_le hω₀_pos.le).trans_lt hω₀_lt) (hα_meas k hk)
      ((hX.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (hα_bdd k hk) (hX.integrable k) (hX.condExp_ae_eq_zero k)
      (hX_exp_int k hk) (hX_exp_cond k hk)
    filter_upwards [hcond] with ω hω
    refine hω.trans (Real.exp_le_exp.mpr (div_le_div₀ (by positivity) ?_ h1_sub_pos
      (by linarith [mul_le_mul_of_nonneg_right hAk_le hω₀_pos.le])))
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAk_le hC.le) hAk0) (sq_nonneg ω₀)]
  have hS_int := integrable_exp_weightedSum hα_meas (fun k _ ↦ hX.stronglyMeasurable_succ k)
    hZ_int hZ_cond
  have hS_bound := expSum_bound hα_meas (fun k _ ↦ hX.stronglyMeasurable_succ k) hZ_int hZ_cond
  have hsum_ℓ : ∑ k ∈ Finset.range n, ℓ k ω₀ ≤
      C * γ₁ * γ₂ * β * ω₀ ^ 2 / (1 - γ₂ * β * ω₀) := by
    rw [show ∑ k ∈ Finset.range n, ℓ k ω₀ =
        (C * γ₂ * β * ω₀ ^ 2 / (1 - γ₂ * β * ω₀)) * ∑ k ∈ Finset.range n, A k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [ℓ]; ring]
    exact (mul_le_mul_of_nonneg_left hA_sum (by positivity)).trans_eq (by ring)
  have hsub : {ω | ξ < ∑ k ∈ Finset.range n, α k ω * X k ω} ⊆
      {ω | Real.exp (ω₀ * δ * ξ) ≤ Real.exp (ω₀ * δ * ∑ k ∈ Finset.range n, α k ω * X k ω)} :=
    fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le (mul_pos hω₀_pos hδ).le)
  have hm2 : Real.exp (ω₀ * δ * ξ) * μ.real {ω | ξ < ∑ k ∈ Finset.range n, α k ω * X k ω} ≤
      Real.exp (C * γ₁ * γ₂ * β * ω₀ ^ 2 / (1 - γ₂ * β * ω₀)) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ ↦ (Real.exp_pos _).le) hS_int _).trans
        (hS_bound.trans (Real.exp_le_exp.mpr hsum_ℓ)))
  have hprob_le : μ.real {ω | ξ < ∑ k ∈ Finset.range n, α k ω * X k ω} ≤
      Real.exp (-(ω₀ * δ * ξ - C * γ₁ * γ₂ * β * ω₀ ^ 2 / (1 - γ₂ * β * ω₀))) :=
    ((le_div_iff₀' (Real.exp_pos _)).mpr hm2).trans_eq (by rw [← Real.exp_sub]; congr 1; ring)
  refine hprob_le.trans ?_
  split_ifs at hopt ⊢ <;> refine Real.exp_le_exp.mpr ?_
  · linarith [show -δ ^ 2 * ξ ^ 2 / (C * γ₁ * γ₂ * β * (1 + Real.sqrt 2) ^ 2) =
      -(δ ^ 2 * ξ ^ 2 / (C * γ₁ * γ₂ * β * (1 + Real.sqrt 2) ^ 2)) by ring]
  · linarith [show -δ * ξ / (γ₂ * β * (1 + Real.sqrt 2) ^ 2) =
      -(δ * ξ / (γ₂ * β * (1 + Real.sqrt 2) ^ 2)) by ring]

/-- Single-`n`, explicit-constant form of Theorem A.1 using
`univariateConcConst δ C γ₁ γ₂`. -/
theorem concMartingales_fixed [IsProbabilityMeasure μ]
    {X α : ℕ → Ω → ℝ} {A : ℕ → ℝ} {δ C γ₁ γ₂ β ξ : ℝ} {n : ℕ}
    (hX : IsMartingaleDifference X ℱ μ)
    (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hβ : 0 < β) (hξ : 0 < ξ)
    (hX_exp_int : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (δ * |X k ω|)) μ)
    (hX_exp_cond : ∀ k ∈ Finset.range n,
      μ[fun ω ↦ Real.exp (δ * |X k ω|) | ℱ k] ≤ᵐ[μ] fun _ ↦ C)
    (hα_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α k))
    (hα_bdd : ∀ k ∈ Finset.range n, ∀ ω, |α k ω| ≤ A k)
    (hA_sum : ∑ k ∈ Finset.range n, A k ≤ γ₁) (hA_max : ∀ k ∈ Finset.range n, A k ≤ γ₂ * β) :
    μ.real {ω | ξ < |∑ k ∈ Finset.range n, α k ω * X k ω|} ≤
      if ξ ≤ C * γ₁ / δ then 2 * Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ ^ 2 / β)
      else 2 * Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ / β) := by
  have hpos := concMartingales_oneSided hX hδ hC hγ₁ hγ₂ hβ hξ
    hX_exp_int hX_exp_cond hα_meas hα_bdd hA_sum hA_max
  have hneg := concMartingales_oneSided hX.neg hδ hC hγ₁ hγ₂ hβ hξ
    (by simpa only [abs_neg] using hX_exp_int)
    (by simpa only [abs_neg] using hX_exp_cond) hα_meas hα_bdd hA_sum hA_max
  have hsub : {ω | ξ < |∑ k ∈ Finset.range n, α k ω * X k ω|} ⊆
      {ω | ξ < ∑ k ∈ Finset.range n, α k ω * X k ω} ∪
      {ω | ξ < ∑ k ∈ Finset.range n, α k ω * (-X k ω)} := by
    intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · right; simp only [mul_neg, Finset.sum_neg_distrib]; linarith
  have hunion := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have hc1 : univariateConcConst δ C γ₁ γ₂ ≤ δ ^ 2 / (C * γ₁ * γ₂ * (1 + Real.sqrt 2) ^ 2) :=
    min_le_left _ _
  have hc2 : univariateConcConst δ C γ₁ γ₂ ≤ δ / (γ₂ * (1 + Real.sqrt 2) ^ 2) := min_le_right _ _
  have h12 : (1 + Real.sqrt 2) ^ 2 ≠ 0 := by positivity
  split_ifs at hpos hneg ⊢
  · have h1 := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ ξ ^ 2 / β by positivity)
    rw [show (δ ^ 2 / (C * γ₁ * γ₂ * (1 + Real.sqrt 2) ^ 2)) * (ξ ^ 2 / β) =
        δ ^ 2 * ξ ^ 2 / (C * γ₁ * γ₂ * β * (1 + Real.sqrt 2) ^ 2) by
      field_simp [hC.ne', hγ₁.ne', hγ₂.ne', hβ.ne', h12]] at h1
    have hexp := Real.exp_le_exp.mpr (show -δ ^ 2 * ξ ^ 2 /
        (C * γ₁ * γ₂ * β * (1 + Real.sqrt 2) ^ 2) ≤
        -univariateConcConst δ C γ₁ γ₂ * ξ ^ 2 / β by
      linarith [show -univariateConcConst δ C γ₁ γ₂ * ξ ^ 2 / β =
        -(univariateConcConst δ C γ₁ γ₂ * (ξ ^ 2 / β)) by ring,
        show -δ ^ 2 * ξ ^ 2 / (C * γ₁ * γ₂ * β * (1 + Real.sqrt 2) ^ 2) =
        -(δ ^ 2 * ξ ^ 2 / (C * γ₁ * γ₂ * β * (1 + Real.sqrt 2) ^ 2)) by ring])
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ ξ / β by positivity)
    rw [show (δ / (γ₂ * (1 + Real.sqrt 2) ^ 2)) * (ξ / β) =
        δ * ξ / (γ₂ * β * (1 + Real.sqrt 2) ^ 2) by field_simp [hγ₂.ne', hβ.ne', h12]] at h1
    have hexp := Real.exp_le_exp.mpr (show -δ * ξ / (γ₂ * β * (1 + Real.sqrt 2) ^ 2) ≤
        -univariateConcConst δ C γ₁ γ₂ * ξ / β by
      linarith [show -univariateConcConst δ C γ₁ γ₂ * ξ / β =
        -(univariateConcConst δ C γ₁ γ₂ * (ξ / β)) by ring,
        show -δ * ξ / (γ₂ * β * (1 + Real.sqrt 2) ^ 2) =
        -(δ * ξ / (γ₂ * β * (1 + Real.sqrt 2) ^ 2)) by ring])
    linarith

/-- Theorem A.1 of Thoppe–Borkar (`arXiv:1506.08657v6`, Appendix A):
concentration bound for weighted sums `S_n = ∑_{k < n} α_{n, k} X_k` of a real-valued
martingale-difference sequence with uniform constant `c > 0` depending only on `δ, C, γ₁, γ₂`. -/
theorem concMartingales [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α : ℕ → ℕ → Ω → ℝ} {A : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {δ C γ₁ γ₂ : ℝ}
    (hX : IsMartingaleDifference X ℱ μ) (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hβ : ∀ n, 0 < β n) (hX_exp_int : ∀ k, Integrable (fun ω ↦ Real.exp (δ * |X k ω|)) μ)
    (hX_exp_cond : ∀ k, μ[fun ω ↦ Real.exp (δ * |X k ω|) | ℱ k] ≤ᵐ[μ] fun _ ↦ C)
    (hα_meas : ∀ n, ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α n k))
    (hα_bdd : ∀ n, ∀ k ∈ Finset.range n, ∀ ω, |α n k ω| ≤ A n k)
    (hA_sum : ∀ n, ∑ k ∈ Finset.range n, A n k ≤ γ₁)
    (hA_max : ∀ n, ∀ k ∈ Finset.range n, A n k ≤ γ₂ * β n) :
    ∃ c > 0, ∀ (n : ℕ) (ξ : ℝ), 0 < ξ →
      μ.real {ω | ξ < |∑ k ∈ Finset.range n, α n k ω * X k ω|} ≤
        if ξ ≤ C * γ₁ / δ then 2 * Real.exp (-c * ξ ^ 2 / β n)
        else 2 * Real.exp (-c * ξ / β n) := by
  refine ⟨univariateConcConst δ C γ₁ γ₂, univariateConcConst_pos hδ hC hγ₁ hγ₂, fun n ξ hξ ↦ ?_⟩
  exact concMartingales_fixed hX hδ hC hγ₁ hγ₂ (hβ n) hξ (fun k _ ↦ hX_exp_int k)
    (fun k _ ↦ hX_exp_cond k) (hα_meas n) (hα_bdd n) (hA_sum n) (hA_max n)

end UnivariateConc

/-! ### 4. Multivariate Concentration (Theorem A.2) & Remark A.1 -/

section MultivariateConc

/-- The `(i, j)`-th matrix entry of a bounded linear operator on `EuclideanSpace ℝ (Fin d)` is
bounded in absolute value by its operator norm. -/
private lemma abs_op_entry_le_norm {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |(T (EuclideanSpace.single j (1 : ℝ))).ofLp i| ≤ ‖T‖ := by
  have h1 : |(T (EuclideanSpace.single j (1 : ℝ))).ofLp i| ≤
      ‖T (EuclideanSpace.single j (1 : ℝ))‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (T (EuclideanSpace.single j (1 : ℝ))) i
  have h2 := T.le_opNorm (EuclideanSpace.single j (1 : ℝ))
  rw [show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by
    simp [EuclideanSpace.single, PiLp.norm_single], mul_one] at h2
  exact h1.trans h2

/-- Coordinate expansion of `T v` in the standard basis of `EuclideanSpace ℝ (Fin d)`. -/
private lemma op_apply_coord {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (T v).ofLp i = ∑ j : Fin d, (T (EuclideanSpace.single j (1 : ℝ))).ofLp i * v.ofLp j := by
  have hv : v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    change v.ofLp k = EuclideanSpace.proj k (∑ j : Fin d, v.ofLp j • EuclideanSpace.single j 1)
    rw [map_sum]; simp [EuclideanSpace.proj, EuclideanSpace.single]
  change EuclideanSpace.proj i (T v) = _
  conv_lhs => rw [hv]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- Coordinate projection of a `EuclideanSpace ℝ (Fin d)`-valued martingale-difference sequence. -/
private lemma isMartingaleDifference_coord
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsMartingaleDifference X ℱ μ) (j : Fin d) :
    IsMartingaleDifference (fun k ω ↦ (X k ω).ofLp j) ℱ μ := by
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  refine isMartingaleDifference_iff.mpr
    ⟨fun k ↦ π.continuous.comp_stronglyMeasurable (hX.stronglyMeasurable_succ k),
      fun k ↦ π.integrable_comp (hX.integrable k), fun k ↦ ?_⟩
  have hcomm : μ[fun ω ↦ π (X k ω) | ℱ k] =ᵐ[μ] fun ω ↦ π (μ[X k | ℱ k] ω) :=
    (π.comp_condExp_comm (hX.integrable k)).symm
  filter_upwards [hcomm, hX.condExp_ae_eq_zero k] with ω hc hz
  change μ[fun ω ↦ π (X k ω) | ℱ k] ω = 0
  rw [hc, hz, Pi.zero_apply, map_zero]

/-- Single-`n`, explicit-constant form of Theorem A.2. -/
theorem concMartingalesMultivariate_fixed [NeZero d] [IsProbabilityMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℕ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : ℕ → ℝ} {δ C γ₁ γ₂ β ξ : ℝ} {n : ℕ}
    (hX : IsMartingaleDifference X ℱ μ)
    (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hβ : 0 < β) (hξ : 0 < ξ)
    (hX_exp_int : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (δ * ‖X k ω‖)) μ)
    (hX_exp_cond : ∀ k ∈ Finset.range n,
      μ[fun ω ↦ Real.exp (δ * ‖X k ω‖) | ℱ k] ≤ᵐ[μ] fun _ ↦ C)
    (hα_meas : ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α k))
    (hα_bdd : ∀ k ∈ Finset.range n, ∀ ω, ‖α k ω‖ ≤ A k)
    (hA_sum : ∑ k ∈ Finset.range n, A k ≤ γ₁) (hA_max : ∀ k ∈ Finset.range n, A k ≤ γ₂ * β) :
    μ.real {ω | ξ < ‖∑ k ∈ Finset.range n, α k ω (X k ω)‖} ≤
      if ξ ≤ C * γ₁ * (d : ℝ) * Real.sqrt d / δ then
        2 * (d : ℝ) ^ 2 *
          Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ ^ 2 / ((d : ℝ) ^ 3 * β))
      else
        2 * (d : ℝ) ^ 2 *
          Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ / ((d : ℝ) * Real.sqrt d * β)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hdsd_pos : 0 < (d : ℝ) * Real.sqrt d := mul_pos hd_pos hsd_pos
  set ξ' : ℝ := ξ / ((d : ℝ) * Real.sqrt d) with hξ'_def
  have hξ'_pos : 0 < ξ' := div_pos hξ hdsd_pos
  let S : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ k ∈ Finset.range n, α k ω (X k ω)
  let αE : Fin d → Fin d → ℕ → Ω → ℝ :=
    fun i j k ω ↦ (α k ω (EuclideanSpace.single j (1 : ℝ))).ofLp i
  let XC : Fin d → ℕ → Ω → ℝ := fun j k ω ↦ (X k ω).ofLp j
  have hsub : {ω | ξ < ‖S ω‖} ⊆ ⋃ i : Fin d, ⋃ j : Fin d,
      {ω | ξ' < |∑ k ∈ Finset.range n, αE i j k ω * XC j k ω|} := by
    intro ω hω; simp only [mem_ofPred_eq, mem_iUnion] at hω ⊢
    by_contra hall; push Not at hall
    have hcoord : ∀ i : Fin d, |(S ω).ofLp i| ≤ ξ / Real.sqrt d := fun i ↦ by
      have hSi : (S ω).ofLp i = ∑ j : Fin d, ∑ k ∈ Finset.range n, αE i j k ω * XC j k ω := by
        change EuclideanSpace.proj i (∑ k ∈ Finset.range n, α k ω (X k ω)) = _
        rw [map_sum]
        exact (Finset.sum_congr rfl fun k _ ↦ op_apply_coord (α k ω) (X k ω) i).trans
          Finset.sum_comm
      rw [hSi]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hall i j).trans_eq
        (by simp [hξ'_def]; field_simp [hd_pos.ne', hsd_pos.ne']))
    have hnorm_sq : ‖S ω‖ ^ 2 ≤ ξ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖(S ω).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin d, (ξ / Real.sqrt d) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = ξ ^ 2 := by simp [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
    nlinarith [norm_nonneg (S ω)]
  have hentry_bound : ∀ i j : Fin d,
      μ.real {ω | ξ' < |∑ k ∈ Finset.range n, αE i j k ω * XC j k ω|} ≤
        if ξ' ≤ C * γ₁ / δ then 2 * Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ' ^ 2 / β)
        else 2 * Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ' / β) := by
    intro i j
    have hXj := isMartingaleDifference_coord hX j
    have hXj_exp_int : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (δ * |XC j k ω|)) μ :=
      fun k hk ↦ (hX_exp_int k hk).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).comp_aestronglyMeasurable
          ((hXj.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable)
        (ae_of_all μ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hδ.le)
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (X k ω) j)
    exact concMartingales_fixed hXj hδ hC hγ₁ hγ₂ hβ hξ'_pos hXj_exp_int
      (fun k hk ↦ (condExp_mono (hXj_exp_int k hk) (hX_exp_int k hk) (ae_of_all μ fun ω ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (X k ω) j) hδ.le))).trans
        (hX_exp_cond k hk))
      (fun k hk ↦ ((EuclideanSpace.proj i).continuous.comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace.single j (1 : ℝ))).continuous).comp_stronglyMeasurable (hα_meas k hk))
      (fun k hk ω ↦ (abs_op_entry_le_norm (α k ω) i j).trans (hα_bdd k hk ω)) hA_sum hA_max
  have hunion : μ.real {ω | ξ < ‖S ω‖} ≤ ∑ i : Fin d, ∑ j : Fin d,
      μ.real {ω | ξ' < |∑ k ∈ Finset.range n, αE i j k ω * XC j k ω|} :=
    (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le (μ := μ) _).trans
      (Finset.sum_le_sum fun _ _ ↦ measureReal_iUnion_fintype_le (μ := μ) _))
  have hiff : ξ' ≤ C * γ₁ / δ ↔ ξ ≤ C * γ₁ * (d : ℝ) * Real.sqrt d / δ := by
    rw [hξ'_def, div_le_iff₀ hdsd_pos]
    exact ⟨fun h ↦ h.trans (by ring_nf; exact le_rfl), fun h ↦ h.trans (by ring_nf; exact le_rfl)⟩
  have hξ'_sq : ξ' ^ 2 = ξ ^ 2 / (d : ℝ) ^ 3 := by
    rw [hξ'_def, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
  calc μ.real {ω | ξ < ‖S ω‖}
      ≤ ∑ i : Fin d, ∑ j : Fin d, if ξ' ≤ C * γ₁ / δ then
          2 * Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ' ^ 2 / β)
        else 2 * Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ' / β) :=
        hunion.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_bound i j)
    _ = (d : ℝ) ^ 2 * (if ξ' ≤ C * γ₁ / δ then
          2 * Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ' ^ 2 / β)
        else 2 * Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ' / β)) := by simp [sq, mul_assoc]
    _ = if ξ ≤ C * γ₁ * (d : ℝ) * Real.sqrt d / δ then
          2 * (d : ℝ) ^ 2 *
            Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ ^ 2 / ((d : ℝ) ^ 3 * β))
        else 2 * (d : ℝ) ^ 2 *
            Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ / ((d : ℝ) * Real.sqrt d * β)) := by
        split_ifs with h1 h2 h2
        · rw [hξ'_sq, ← mul_assoc, mul_comm ((d : ℝ) ^ 2) 2]; congr 2; ring
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rw [hξ'_def, ← mul_assoc, mul_comm ((d : ℝ) ^ 2) 2]; congr 2; ring

/-- Theorem A.2 of Thoppe–Borkar (`arXiv:1506.08657v6`, Appendix A):
multivariate concentration inequality Eq. (A.1) for weighted
martingale-difference sums in `EuclideanSpace ℝ (Fin d)`. -/
theorem concMartingalesMultivariate [NeZero d] [IsProbabilityMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {δ C γ₁ γ₂ : ℝ}
    (hX : IsMartingaleDifference X ℱ μ) (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hβ : ∀ n, 0 < β n) (hX_exp_int : ∀ k, Integrable (fun ω ↦ Real.exp (δ * ‖X k ω‖)) μ)
    (hX_exp_cond : ∀ k, μ[fun ω ↦ Real.exp (δ * ‖X k ω‖) | ℱ k] ≤ᵐ[μ] fun _ ↦ C)
    (hα_meas : ∀ n, ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α n k))
    (hα_bdd : ∀ n, ∀ k ∈ Finset.range n, ∀ ω, ‖α n k ω‖ ≤ A n k)
    (hA_sum : ∀ n, ∑ k ∈ Finset.range n, A n k ≤ γ₁)
    (hA_max : ∀ n, ∀ k ∈ Finset.range n, A n k ≤ γ₂ * β n) :
    ∃ c > 0, ∀ (n : ℕ) (ξ : ℝ), 0 < ξ →
      μ.real {ω | ξ < ‖∑ k ∈ Finset.range n, α n k ω (X k ω)‖} ≤
        if ξ ≤ C * γ₁ * (d : ℝ) * Real.sqrt d / δ then
          2 * (d : ℝ) ^ 2 * Real.exp (-c * ξ ^ 2 / ((d : ℝ) ^ 3 * β n))
        else 2 * (d : ℝ) ^ 2 * Real.exp (-c * ξ / ((d : ℝ) * Real.sqrt d * β n)) := by
  refine ⟨univariateConcConst δ C γ₁ γ₂, univariateConcConst_pos hδ hC hγ₁ hγ₂, fun n ξ hξ ↦ ?_⟩
  exact concMartingalesMultivariate_fixed hX hδ hC hγ₁ hγ₂ (hβ n) hξ (fun k _ ↦ hX_exp_int k)
    (fun k _ ↦ hX_exp_cond k) (hα_meas n) (hα_bdd n) (hA_sum n) (hA_max n)

/-- Leading prefactor `c₁(d) = 2 d²` in Remark A.1. -/
def multivariateConcC1 (d : ℕ) : ℝ := 2 * (d : ℝ) ^ 2
theorem multivariateConcC1_def (d : ℕ) : multivariateConcC1 d = 2 * (d : ℝ) ^ 2 := by rfl
theorem multivariateConcC1_pos (d : ℕ) [NeZero d] : 0 < multivariateConcC1 d := by
  rw [multivariateConcC1_def]; have : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d); positivity

/-- Exponent constant `c₂(d, δ, C, γ₁, γ₂) = c(δ, C, γ₁, γ₂) / d³` in Remark A.1. -/
noncomputable def multivariateConcC2 (d : ℕ) (δ C γ₁ γ₂ : ℝ) : ℝ :=
  univariateConcConst δ C γ₁ γ₂ / (d : ℝ) ^ 3
theorem multivariateConcC2_def (d : ℕ) (δ C γ₁ γ₂ : ℝ) :
    multivariateConcC2 d δ C γ₁ γ₂ = univariateConcConst δ C γ₁ γ₂ / (d : ℝ) ^ 3 := by rfl
theorem multivariateConcC2_pos (d : ℕ) [NeZero d] {δ C γ₁ γ₂ : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    0 < multivariateConcC2 d δ C γ₁ γ₂ := by
  rw [multivariateConcC2_def]; have : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact div_pos (univariateConcConst_pos hδ hC hγ₁ hγ₂) (by positivity)

/-- Purely algebraic step unifying the `(d³, d √d)` denominators into `c₂ = c / d³`. -/
private lemma rephrase_sameConst [NeZero d] {c β ξ C' p : ℝ} (hc : 0 < c) (hβ : 0 < β) (hξ : 0 < ξ)
    (hp : p ≤ if ξ ≤ C' then 2 * (d : ℝ) ^ 2 * Real.exp (-c * ξ ^ 2 / ((d : ℝ) ^ 3 * β))
      else 2 * (d : ℝ) ^ 2 * Real.exp (-c * ξ / ((d : ℝ) * Real.sqrt d * β))) :
    p ≤ if ξ ≤ C' then 2 * (d : ℝ) ^ 2 * Real.exp (-(c / (d : ℝ) ^ 3) * ξ ^ 2 / β)
      else 2 * (d : ℝ) ^ 2 * Real.exp (-(c / (d : ℝ) ^ 3) * ξ / β) := by
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < d := by linarith
  have hsd_le : Real.sqrt d ≤ d := (Real.sqrt_le_iff).mpr ⟨hd_pos.le, by nlinarith⟩
  refine hp.trans ?_; split_ifs
  · apply le_of_eq; congr 2; ring
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : (c / (d : ℝ) ^ 3) * ξ / β ≤ c * ξ / ((d : ℝ) * Real.sqrt d * β) := by
      rw [show (c / (d : ℝ) ^ 3) * ξ / β = c * ξ / ((d : ℝ) ^ 3 * β) by ring]
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos (mul_pos hd_pos (Real.sqrt_pos.mpr hd_pos)) hβ)
        (mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg d]) hβ.le)
    linarith [show -c * ξ / ((d : ℝ) * Real.sqrt d * β) =
        -(c * ξ / ((d : ℝ) * Real.sqrt d * β)) by ring,
      show -(c / (d : ℝ) ^ 3) * ξ / β = -((c / (d : ℝ) ^ 3) * ξ / β) by ring]

/-- Purely algebraic step replacing threshold `C'` by `1` via `min (ξ, ξ²)`. -/
private lemma rephrase_unitThreshold [NeZero d] {c β ξ C' p : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hξ : 0 < ξ)
    (hp : p ≤ if ξ ≤ C' then 2 * (d : ℝ) ^ 2 * Real.exp (-c * ξ ^ 2 / ((d : ℝ) ^ 3 * β))
      else 2 * (d : ℝ) ^ 2 * Real.exp (-c * ξ / ((d : ℝ) * Real.sqrt d * β))) :
    p ≤ if ξ ≤ 1 then 2 * (d : ℝ) ^ 2 * Real.exp (-(c / (d : ℝ) ^ 3) * ξ ^ 2 / β)
      else 2 * (d : ℝ) ^ 2 * Real.exp (-(c / (d : ℝ) ^ 3) * ξ / β) := by
  refine (rephrase_sameConst hc hβ hξ hp).trans ?_
  have hcoef : 0 ≤ (c / (d : ℝ) ^ 3) / β := by positivity
  have heq2 : -(c / (d : ℝ) ^ 3) * ξ ^ 2 / β = -((c / (d : ℝ) ^ 3) / β * ξ ^ 2) := by ring
  have heq1 : -(c / (d : ℝ) ^ 3) * ξ / β = -((c / (d : ℝ) ^ 3) / β * ξ) := by ring
  split_ifs with hC' h1 h1
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (show ξ ≤ ξ ^ 2 by nlinarith) hcoef]
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (show ξ ^ 2 ≤ ξ by nlinarith) hcoef]
  · exact le_rfl

/-- Remark A.1 (Eq. (A.4), threshold `C'`). -/
theorem concMartingalesMultivariate_simplified [NeZero d] [IsProbabilityMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {δ C γ₁ γ₂ : ℝ}
    (hX : IsMartingaleDifference X ℱ μ) (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hβ : ∀ n, 0 < β n) (hX_exp_int : ∀ k, Integrable (fun ω ↦ Real.exp (δ * ‖X k ω‖)) μ)
    (hX_exp_cond : ∀ k, μ[fun ω ↦ Real.exp (δ * ‖X k ω‖) | ℱ k] ≤ᵐ[μ] fun _ ↦ C)
    (hα_meas : ∀ n, ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α n k))
    (hα_bdd : ∀ n, ∀ k ∈ Finset.range n, ∀ ω, ‖α n k ω‖ ≤ A n k)
    (hA_sum : ∀ n, ∑ k ∈ Finset.range n, A n k ≤ γ₁)
    (hA_max : ∀ n, ∀ k ∈ Finset.range n, A n k ≤ γ₂ * β n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ C' > 0, ∀ (n : ℕ) (ξ : ℝ), 0 < ξ →
      μ.real {ω | ξ < ‖∑ k ∈ Finset.range n, α n k ω (X k ω)‖} ≤
        if ξ ≤ C' then c₁ * Real.exp (-c₂ * ξ ^ 2 / β n) else c₁ * Real.exp (-c₂ * ξ / β n) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine ⟨multivariateConcC1 d, multivariateConcC1_pos d,
    multivariateConcC2 d δ C γ₁ γ₂, multivariateConcC2_pos d hδ hC hγ₁ hγ₂,
    C * γ₁ * (d : ℝ) * Real.sqrt d / δ, by positivity, fun n ξ hξ ↦ ?_⟩
  rw [multivariateConcC1_def, multivariateConcC2_def]
  exact rephrase_sameConst (univariateConcConst_pos hδ hC hγ₁ hγ₂) (hβ n) hξ
    (concMartingalesMultivariate_fixed hX hδ hC hγ₁ hγ₂ (hβ n) hξ (fun k _ ↦ hX_exp_int k)
      (fun k _ ↦ hX_exp_cond k) (hα_meas n) (hα_bdd n) (hA_sum n) (hA_max n))

/-- Remark A.1 (Eq. (A.5), threshold `1`, `Finset.range n`). -/
theorem concMartingalesMultivariate_unitThreshold [NeZero d] [IsProbabilityMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {δ C γ₁ γ₂ : ℝ}
    (hX : IsMartingaleDifference X ℱ μ) (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hβ : ∀ n, 0 < β n) (hX_exp_int : ∀ k, Integrable (fun ω ↦ Real.exp (δ * ‖X k ω‖)) μ)
    (hX_exp_cond : ∀ k, μ[fun ω ↦ Real.exp (δ * ‖X k ω‖) | ℱ k] ≤ᵐ[μ] fun _ ↦ C)
    (hα_meas : ∀ n, ∀ k ∈ Finset.range n, StronglyMeasurable[ℱ k] (α n k))
    (hα_bdd : ∀ n, ∀ k ∈ Finset.range n, ∀ ω, ‖α n k ω‖ ≤ A n k)
    (hA_sum : ∀ n, ∑ k ∈ Finset.range n, A n k ≤ γ₁)
    (hA_max : ∀ n, ∀ k ∈ Finset.range n, A n k ≤ γ₂ * β n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (n : ℕ) (ξ : ℝ), 0 < ξ →
      μ.real {ω | ξ < ‖∑ k ∈ Finset.range n, α n k ω (X k ω)‖} ≤
        if ξ ≤ 1 then c₁ * Real.exp (-c₂ * ξ ^ 2 / β n) else c₁ * Real.exp (-c₂ * ξ / β n) := by
  refine ⟨multivariateConcC1 d, multivariateConcC1_pos d,
    multivariateConcC2 d δ C γ₁ γ₂, multivariateConcC2_pos d hδ hC hγ₁ hγ₂, fun n ξ hξ ↦ ?_⟩
  rw [multivariateConcC1_def, multivariateConcC2_def]
  exact rephrase_unitThreshold (univariateConcConst_pos hδ hC hγ₁ hγ₂) (hβ n) hξ
    (concMartingalesMultivariate_fixed hX hδ hC hγ₁ hγ₂ (hβ n) hξ (fun k _ ↦ hX_exp_int k)
      (fun k _ ↦ hX_exp_cond k) (hα_meas n) (hα_bdd n) (hA_sum n) (hA_max n))

end MultivariateConc

/-! ### 5. Index-Shifted `Finset.Ico n₀ n` Corollaries for `MainProof.lean` -/

section IndexShifted

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- Index-shifted filtration `j ↦ ℱ (n₀ + j)`. -/
private def shiftFiltration (ℱ : Filtration ℕ mΩ) (n₀ : ℕ) : Filtration ℕ mΩ where
  seq j := ℱ (n₀ + j)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij n₀)
  le' j := ℱ.le (n₀ + j)

/-- Index-shifted `Finset.Ico n₀ n` corollary of Theorem A.2,
requiring hypotheses only on `k ∈ Finset.Ico n₀ n` for direct use under conditional measures
`P[|E]` (`E ∈ ℱ n₀`) in `MainProof.lean` (Theorem 6.3). -/
theorem concMartingalesMultivariate_Ico [NeZero d] [IsProbabilityMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℕ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : ℕ → ℝ} {δ C γ₁ γ₂ β ξ : ℝ} {n₀ n : ℕ}
    (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hβ : 0 < β) (hξ : 0 < ξ)
    (hX_meas : ∀ k ∈ Finset.Ico n₀ n, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_int : ∀ k ∈ Finset.Ico n₀ n, Integrable (X k) μ)
    (hX_md : ∀ k ∈ Finset.Ico n₀ n, μ[X k | ℱ k] =ᵐ[μ] 0)
    (hX_exp_int : ∀ k ∈ Finset.Ico n₀ n, Integrable (fun ω ↦ Real.exp (δ * ‖X k ω‖)) μ)
    (hX_exp_cond : ∀ k ∈ Finset.Ico n₀ n,
      μ[fun ω ↦ Real.exp (δ * ‖X k ω‖) | ℱ k] ≤ᵐ[μ] fun _ ↦ C)
    (hα_meas : ∀ k ∈ Finset.Ico n₀ n, StronglyMeasurable[ℱ k] (α k))
    (hα_bdd : ∀ k ∈ Finset.Ico n₀ n, ∀ ω, ‖α k ω‖ ≤ A k)
    (hA_sum : ∑ k ∈ Finset.Ico n₀ n, A k ≤ γ₁) (hA_max : ∀ k ∈ Finset.Ico n₀ n, A k ≤ γ₂ * β) :
    μ.real {ω | ξ < ‖∑ k ∈ Finset.Ico n₀ n, α k ω (X k ω)‖} ≤
      if ξ ≤ C * γ₁ * (d : ℝ) * Real.sqrt d / δ then
        2 * (d : ℝ) ^ 2 *
          Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ ^ 2 / ((d : ℝ) ^ 3 * β))
      else
        2 * (d : ℝ) ^ 2 *
          Real.exp (-univariateConcConst δ C γ₁ γ₂ * ξ / ((d : ℝ) * Real.sqrt d * β)) := by
  by_cases hle : n ≤ n₀
  · have hset : {ω : Ω | ξ < ‖∑ k ∈ Finset.Ico n₀ n, α k ω (X k ω)‖} = ∅ := by
      ext ω; simp [Finset.Ico_eq_empty_of_le hle, not_lt.mpr hξ.le]
    rw [hset, measureReal_empty]; split_ifs <;> positivity
  · push Not at hle
    let ℱ' : Filtration ℕ mΩ := shiftFiltration ℱ n₀
    let X' : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun j ↦ if n₀ + j < n then X (n₀ + j) else 0
    let α' : ℕ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun j ↦ if n₀ + j < n then α (n₀ + j) else 0
    let A' : ℕ → ℝ := fun j ↦ if n₀ + j < n then A (n₀ + j) else 0
    have hmem : ∀ j ∈ Finset.range (n - n₀), n₀ + j ∈ Finset.Ico n₀ n := fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    have hIco : ∀ {j}, n₀ + j < n → n₀ + j ∈ Finset.Ico n₀ n := fun hj ↦
      Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, hj⟩
    have hX'_md : IsMartingaleDifference X' ℱ' μ := isMartingaleDifference_iff.mpr
      ⟨fun j ↦ by
        change StronglyMeasurable[ℱ (n₀ + (j + 1))] (if n₀ + j < n then X (n₀ + j) else 0)
        by_cases hj : n₀ + j < n
        · simp only [hj, ↓reduceIte]; exact hX_meas _ (hIco hj)
        · simp only [hj, ↓reduceIte]; exact stronglyMeasurable_zero,
       fun j ↦ by
        change Integrable (if n₀ + j < n then X (n₀ + j) else 0) μ
        by_cases hj : n₀ + j < n
        · simp only [hj, ↓reduceIte]; exact hX_int _ (hIco hj)
        · simp only [hj, ↓reduceIte]; exact integrable_zero _ _ _,
       fun j ↦ by
        change μ[if n₀ + j < n then X (n₀ + j) else 0 | ℱ (n₀ + j)] =ᵐ[μ] 0
        by_cases hj : n₀ + j < n
        · simp only [hj, ↓reduceIte]; exact hX_md _ (hIco hj)
        · simp only [hj, ↓reduceIte, condExp_zero]; rfl⟩
    have hX'_exp_int : ∀ j ∈ Finset.range (n - n₀),
        Integrable (fun ω ↦ Real.exp (δ * ‖X' j ω‖)) μ := fun j hj ↦ by
      simpa only [X', (Finset.mem_Ico.mp (hmem j hj)).2, ↓reduceIte] using
        hX_exp_int (n₀ + j) (hmem j hj)
    have hX'_exp_cond : ∀ j ∈ Finset.range (n - n₀),
        μ[fun ω ↦ Real.exp (δ * ‖X' j ω‖) | ℱ' j] ≤ᵐ[μ] fun _ ↦ C := fun j hj ↦ by
      change μ[fun ω ↦ Real.exp (δ * ‖(if n₀ + j < n then X (n₀ + j) else 0) ω‖) | ℱ (n₀ + j)]
        ≤ᵐ[μ] fun _ ↦ C
      simpa only [(Finset.mem_Ico.mp (hmem j hj)).2, ↓reduceIte] using
        hX_exp_cond (n₀ + j) (hmem j hj)
    have hα'_meas : ∀ j ∈ Finset.range (n - n₀), StronglyMeasurable[ℱ' j] (α' j) := fun j hj ↦ by
      change StronglyMeasurable[ℱ (n₀ + j)] (if n₀ + j < n then α (n₀ + j) else 0)
      simp only [(Finset.mem_Ico.mp (hmem j hj)).2, ↓reduceIte]; exact hα_meas _ (hmem j hj)
    have hα'_bdd : ∀ j ∈ Finset.range (n - n₀), ∀ ω, ‖α' j ω‖ ≤ A' j := fun j hj ω ↦ by
      simpa only [α', A', (Finset.mem_Ico.mp (hmem j hj)).2, ↓reduceIte] using
        hα_bdd (n₀ + j) (hmem j hj) ω
    have hA'_sum : ∑ j ∈ Finset.range (n - n₀), A' j ≤ γ₁ := by
      rw [show ∑ j ∈ Finset.range (n - n₀), A' j = ∑ k ∈ Finset.Ico n₀ n, A k by
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [A', (Finset.mem_Ico.mp (hmem j hj)).2]]
      exact hA_sum
    have hA'_max : ∀ j ∈ Finset.range (n - n₀), A' j ≤ γ₂ * β := fun j hj ↦ by
      simpa only [A', (Finset.mem_Ico.mp (hmem j hj)).2, ↓reduceIte] using
        hA_max (n₀ + j) (hmem j hj)
    have hsum_eq : ∀ ω, ∑ j ∈ Finset.range (n - n₀), α' j ω (X' j ω) =
        ∑ k ∈ Finset.Ico n₀ n, α k ω (X k ω) := fun ω ↦ by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [α', X', (Finset.mem_Ico.mp (hmem j hj)).2]
    simpa only [hsum_eq] using concMartingalesMultivariate_fixed hX'_md hδ hC hγ₁ hγ₂ hβ hξ
      hX'_exp_int hX'_exp_cond hα'_meas hα'_bdd hA'_sum hA'_max

/-- Index-shifted `Finset.Ico n₀ n` corollary of Remark A.1 with
threshold `1` and explicit positive constants `multivariateConcC1 d` and
`multivariateConcC2 d δ C γ₁ γ₂`. -/
theorem concMartingalesMultivariate_Ico_unitThreshold [NeZero d] [IsProbabilityMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℕ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : ℕ → ℝ} {δ C γ₁ γ₂ β ξ : ℝ} {n₀ n : ℕ}
    (hδ : 0 < δ) (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hβ : 0 < β) (hξ : 0 < ξ)
    (hX_meas : ∀ k ∈ Finset.Ico n₀ n, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_int : ∀ k ∈ Finset.Ico n₀ n, Integrable (X k) μ)
    (hX_md : ∀ k ∈ Finset.Ico n₀ n, μ[X k | ℱ k] =ᵐ[μ] 0)
    (hX_exp_int : ∀ k ∈ Finset.Ico n₀ n, Integrable (fun ω ↦ Real.exp (δ * ‖X k ω‖)) μ)
    (hX_exp_cond : ∀ k ∈ Finset.Ico n₀ n,
      μ[fun ω ↦ Real.exp (δ * ‖X k ω‖) | ℱ k] ≤ᵐ[μ] fun _ ↦ C)
    (hα_meas : ∀ k ∈ Finset.Ico n₀ n, StronglyMeasurable[ℱ k] (α k))
    (hα_bdd : ∀ k ∈ Finset.Ico n₀ n, ∀ ω, ‖α k ω‖ ≤ A k)
    (hA_sum : ∑ k ∈ Finset.Ico n₀ n, A k ≤ γ₁) (hA_max : ∀ k ∈ Finset.Ico n₀ n, A k ≤ γ₂ * β) :
    μ.real {ω | ξ < ‖∑ k ∈ Finset.Ico n₀ n, α k ω (X k ω)‖} ≤
      if ξ ≤ 1 then multivariateConcC1 d * Real.exp (-multivariateConcC2 d δ C γ₁ γ₂ * ξ ^ 2 / β)
      else multivariateConcC1 d * Real.exp (-multivariateConcC2 d δ C γ₁ γ₂ * ξ / β) := by
  rw [multivariateConcC1_def, multivariateConcC2_def]
  exact rephrase_unitThreshold (univariateConcConst_pos hδ hC hγ₁ hγ₂) hβ hξ
    (concMartingalesMultivariate_Ico hδ hC hγ₁ hγ₂ hβ hξ
      hX_meas hX_int hX_md hX_exp_int hX_exp_cond hα_meas hα_bdd hA_sum hA_max)

end IndexShifted

end Papers.arxiv_1506_08657
