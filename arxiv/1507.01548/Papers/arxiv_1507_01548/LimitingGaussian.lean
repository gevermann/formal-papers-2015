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
public import PaperLib.Probability.BrownianMotion.Bridge
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.Asymptotics.DeHaan
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Limiting Gaussian Target Functional, Variance, and Non-Constancy

This module formalizes the integral identity `(\ref{GAMMA})`, the limiting target functional of
Theorem 2 (Part 2), and the asymptotic variance and non-constancy properties of Corollary 1 of
Benchaira, Meraghni, and Necir (`arXiv:1507.01548`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-1507.01548».limitingGaussianTarget`,
  `Papers.«arxiv-1507.01548».limitingGaussianTarget_apply`,
  `Papers.«arxiv-1507.01548».limitingGaussianTarget_def`: limiting Gaussian functional
  $-\gamma \mathbf{W}(1) + \frac{\gamma}{\gamma_1 + \gamma_2} \int_0^1 (\gamma_2 - \gamma_1 -
  \gamma \log s) s^{-\gamma/\gamma_2 - 1} \mathbf{W}(s)\, ds$.
- `Papers.«arxiv-1507.01548».asymptoticVariance_pos`: positivity $\sigma^2 > 0$ for
  $0 < \gamma_1 < \gamma_2$.
- `Papers.«arxiv-1507.01548».limitingGaussianIntegral_eq_target_of_integrable`,
  `Papers.«arxiv-1507.01548».limitingGaussianIntegral_eq_target_of_bound`,
  `Papers.«arxiv-1507.01548».limitingGaussianIntegral_eq_target_ae`: deterministic and Brownian
  proofs of `(\ref{GAMMA})`.
- `Papers.«arxiv-1507.01548».memLp_limitingGaussianTarget_two`,
  `Papers.«arxiv-1507.01548».integral_limitingGaussianTarget`,
  `Papers.«arxiv-1507.01548».integral_sq_limitingGaussianTarget`,
  `Papers.«arxiv-1507.01548».variance_limitingGaussianTarget`,
  `Papers.«arxiv-1507.01548».not_ae_const_limitingGaussianTarget`,
  `Papers.«arxiv-1507.01548».not_ae_const_limitingGaussianProcess_of_one_lt`: $L^2$ regularity,
  mean zero, variance $\sigma^2$, and non-constancy.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1507.01548`):
- Section 3 (`\label{Theorem2}`, `\label{Cor1}`): limiting functional and $\sigma^2 > 0$.
- Section 5 (`main.tex:1374-1451`, `(\ref{GAMMA})`): proof of `(\ref{GAMMA})` and covariance
  calculations for $\mathbf{E}[\Delta_i \Delta_j]$ and $\sigma^2$.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1507_01548

/-! ### 1. Limiting Gaussian Target Functional and Positivity of Asymptotic Variance -/

/-- Limiting Gaussian functional appearing in `(\ref{GAMMA})` and Theorem 2:
$-\gamma \mathbf{W}(1) + \frac{\gamma}{\gamma_1 + \gamma_2} \int_{(0, 1]}
(\gamma_2 - \gamma_1 - \gamma \log s) s^{-\gamma/\gamma_2 - 1} \mathbf{W}(s)\, ds$. -/
noncomputable def limitingGaussianTarget {Ω : Type*} (γ₁ γ₂ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (ω : Ω) : ℝ :=
  -harmonicTailIndex γ₁ γ₂ * W 1 ω +
    (harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)) *
      ∫ s in Ioc (0 : ℝ) 1,
        (γ₂ - γ₁ - harmonicTailIndex γ₁ γ₂ * Real.log s) *
          s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) * W (Real.toNNReal s) ω

/-- Pointwise expansion of `limitingGaussianTarget`. -/
@[simp]
lemma limitingGaussianTarget_apply {Ω : Type*} (γ₁ γ₂ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    limitingGaussianTarget γ₁ γ₂ W ω =
      -harmonicTailIndex γ₁ γ₂ * W 1 ω +
        (harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)) *
          ∫ s in Ioc (0 : ℝ) 1,
            (γ₂ - γ₁ - harmonicTailIndex γ₁ γ₂ * Real.log s) *
              s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) * W (Real.toNNReal s) ω := by rfl

/-- Definitional expansion of `limitingGaussianTarget` as a function on `Ω`. -/
lemma limitingGaussianTarget_def {Ω : Type*} (γ₁ γ₂ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    limitingGaussianTarget γ₁ γ₂ W = fun ω ↦
      -harmonicTailIndex γ₁ γ₂ * W 1 ω +
        (harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)) *
          ∫ s in Ioc (0 : ℝ) 1,
            (γ₂ - γ₁ - harmonicTailIndex γ₁ γ₂ * Real.log s) *
              s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) * W (Real.toNNReal s) ω := by rfl

private lemma harmonicTailIndex_pos {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    0 < harmonicTailIndex γ₁ γ₂ := by rw [harmonicTailIndex_apply]; positivity

private lemma harmonicTailIndex_inv {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    (harmonicTailIndex γ₁ γ₂)⁻¹ = γ₁⁻¹ + γ₂⁻¹ := by
  rw [harmonicTailIndex_apply]; field_simp [hγ₁, hγ₂]; ring

private lemma harmonicTailIndex_div_snd {γ₁ γ₂ : ℝ} (hγ₂ : γ₂ ≠ 0) :
    harmonicTailIndex γ₁ γ₂ / γ₂ = γ₁ / (γ₁ + γ₂) := by
  rw [harmonicTailIndex_apply]; field_simp [hγ₂]

private lemma one_sub_harmonicTailIndex_div_snd {γ₁ γ₂ : ℝ} (hγ₂ : γ₂ ≠ 0)
    (hsum : γ₁ + γ₂ ≠ 0) :
    1 - harmonicTailIndex γ₁ γ₂ / γ₂ = γ₂ / (γ₁ + γ₂) := by
  rw [harmonicTailIndex_div_snd hγ₂]; field_simp [hsum]; ring

private lemma integrable_add_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω + g ω) P := hf.add hg

private lemma integrable_sub_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω - g ω) P := hf.sub hg

private lemma setIntegral_congr_Ioc {a b : ℝ} {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioc a b)] g) :
    ∫ x in Ioc a b, f x = ∫ x in Ioc a b, g x :=
  setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp h)

/-- For $0 < \gamma_1 < \gamma_2$, the asymptotic variance $\sigma^2$ of Corollary 1 is
strictly positive. -/
theorem asymptoticVariance_pos {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : γ₁ < γ₂) :
    0 < asymptoticVariance γ₁ γ₂ := by
  have hγ₂_pos : 0 < γ₂ := hγ₁.trans hγ₂
  have hγ_pos : 0 < harmonicTailIndex γ₁ γ₂ := harmonicTailIndex_pos hγ₁ hγ₂_pos
  have hsub_pos : 0 < 1 - γ₁ / γ₂ := sub_pos.mpr ((div_lt_one hγ₂_pos).mpr hγ₂)
  rw [asymptoticVariance_apply]; positivity

/-! ### 2. Integral Identity `(\ref{GAMMA})` -/

private lemma image_rpow_neg_Ioo_zero_one {γ : ℝ} (hγ : 0 < γ) :
    (fun u : ℝ ↦ u ^ (-γ)) '' Ioo 0 1 = Ioi 1 := by
  ext x; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    have h1 : (1 : ℝ) ^ (-γ) < u ^ (-γ) := by
      rw [← inv_lt_inv₀ (Real.rpow_pos_of_pos hu.1 _) (Real.rpow_pos_of_pos zero_lt_one _),
        ← Real.rpow_neg hu.1.le, ← Real.rpow_neg zero_le_one, neg_neg]
      exact Real.rpow_lt_rpow hu.1.le hu.2 hγ
    simpa [Real.one_rpow] using h1
  · have hx_pos : 0 < x := zero_lt_one.trans hx
    refine ⟨x ^ (-γ⁻¹), ⟨Real.rpow_pos_of_pos hx_pos _,
      Real.rpow_lt_one_of_one_lt_of_neg hx (neg_lt_zero.mpr (inv_pos.mpr hγ))⟩, ?_⟩
    dsimp only; rw [← Real.rpow_mul hx_pos.le, neg_mul_neg, inv_mul_cancel₀ hγ.ne', Real.rpow_one]

private lemma integral_Ioi_one_eq_Ioo_rpow {γ : ℝ} (hγ : 0 < γ) (g : ℝ → ℝ) :
    ∫ x in Ioi (1 : ℝ), g x = ∫ u in Ioo (0 : ℝ) 1, (γ * u ^ (-γ - 1)) * g (u ^ (-γ)) := by
  rw [← image_rpow_neg_Ioo_zero_one hγ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn (neg_ne_zero.mpr hγ.ne')).mono fun _ hu ↦ hu.1.le)]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [smul_eq_mul, abs_mul, abs_neg, abs_of_pos hγ, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]

private lemma integrableOn_Ioi_one_iff_Ioo_rpow {γ : ℝ} (hγ : 0 < γ) (g : ℝ → ℝ) :
    IntegrableOn g (Ioi 1) volume ↔
      IntegrableOn (fun u : ℝ ↦ (γ * u ^ (-γ - 1)) * g (u ^ (-γ))) (Ioo 0 1) volume := by
  rw [← image_rpow_neg_Ioo_zero_one hγ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn (neg_ne_zero.mpr hγ.ne')).mono fun _ hu ↦ hu.1.le)]
  refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  rw [smul_eq_mul, abs_mul, abs_neg, abs_of_pos hγ, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]

private lemma image_mul_left_Ioc {u : ℝ} (hu : 0 < u) :
    (fun s : ℝ ↦ u * s) '' Ioc 0 1 = Ioc 0 u := by
  ext v; refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨mul_pos hu hs.1, mul_le_of_le_one_right hu.le hs.2⟩
  · exact ⟨v / u, ⟨div_pos hv.1 hu, (div_le_one hu).mpr hv.2⟩, mul_div_cancel₀ v hu.ne'⟩

private lemma integral_Ioc_mul_left {u : ℝ} (hu : 0 < u) (g : ℝ → ℝ) :
    ∫ v in Ioc (0 : ℝ) u, g v = ∫ s in Ioc (0 : ℝ) 1, u * g (u * s) := by
  rw [← image_mul_left_Ioc hu, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun s _ ↦ ((hasDerivAt_id' s).const_mul u).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hu.ne' h)]
  refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ ?_
  rw [smul_eq_mul, mul_one, abs_of_pos hu]

private lemma integrableOn_Ioc_mul_left_iff {u : ℝ} (hu : 0 < u) (g : ℝ → ℝ) :
    IntegrableOn g (Ioc 0 u) volume ↔
      IntegrableOn (fun s : ℝ ↦ u * g (u * s)) (Ioc 0 1) volume := by
  rw [← image_mul_left_Ioc hu,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
      (fun s _ ↦ ((hasDerivAt_id' s).const_mul u).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hu.ne' h)]
  refine integrableOn_congr_fun (fun _ _ ↦ ?_) measurableSet_Ioc
  rw [smul_eq_mul, mul_one, abs_of_pos hu]

private lemma integral_Ioo_Iic_inv {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∫ u in Ioo (0 : ℝ) 1, (if v ≤ u then u⁻¹ else 0) = -Real.log v := by
  have hinter : Ioo (0 : ℝ) 1 ∩ Ici v = Ico v 1 := by
    ext u; exact ⟨fun ⟨hu, hvu⟩ ↦ ⟨hvu, hu.2⟩, fun ⟨hvu, hu1⟩ ↦ ⟨⟨hv.1.trans_le hvu, hu1⟩, hvu⟩⟩
  have heq : (fun u : ℝ ↦ if v ≤ u then u⁻¹ else 0) = (Ici v).indicator (fun u ↦ u⁻¹) := by
    ext u; by_cases h : v ≤ u <;> simp [h]
  rw [heq, setIntegral_indicator measurableSet_Ici, hinter,
    setIntegral_congr_set (Ico_ae_eq_Ioc (a := v) (b := 1)),
    ← intervalIntegral.integral_of_le hv.2.le, _root_.integral_inv_of_pos hv.1 zero_lt_one,
    one_div, Real.log_inv]

private lemma aestronglyMeasurable_toNNReal_of_integrableOn {a : ℝ} {w : ℝ≥0 → ℝ}
    (hw : IntegrableOn (fun s : ℝ ↦ s ^ a * w (Real.toNNReal s)) (Ioc 0 1) volume) :
    AEStronglyMeasurable (fun s : ℝ ↦ w (Real.toNNReal s))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  refine ((measurable_id.pow_const (-a)).aestronglyMeasurable.mul hw.aestronglyMeasurable).congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  dsimp only [Pi.mul_apply, id_eq]
  rw [← mul_assoc, ← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Deterministic integral identity `(\ref{GAMMA})`: under integrability of the two marginal
integrals and the product integrand on $(1, \infty) \times (0, 1]$,
$\int_1^\infty x^{-1} \mathbf{\Gamma}(x; w)\, dx$ equals `limitingGaussianTarget`. -/
theorem limitingGaussianIntegral_eq_target_of_integrable {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {w : ℝ≥0 → ℝ}
    (hw1 : IntegrableOn (fun x : ℝ ↦
      x ^ (1 / γ₂ - 1) * w (Real.toNNReal (x ^ (-1 / harmonicTailIndex γ₁ γ₂))))
      (Ioi 1) volume)
    (hw2 : IntegrableOn (fun s : ℝ ↦
      s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) * w (Real.toNNReal s)) (Ioc 0 1) volume)
    (hw3 : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 ^ (1 / γ₂ - 1) * p.2 ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) *
        w (Real.toNNReal (p.1 ^ (-1 / harmonicTailIndex γ₁ γ₂) * p.2)))
      (Ioi 1 ×ˢ Ioc 0 1) volume) :
    (∫ x in Ioi (1 : ℝ), x⁻¹ * limitingGaussianProcess γ₁ γ₂ (fun t _ ↦ w t) x ()) =
      limitingGaussianTarget γ₁ γ₂ (fun t _ ↦ w t) () := by
  set γ := harmonicTailIndex γ₁ γ₂
  have hγ_pos := harmonicTailIndex_pos hγ₁ hγ₂; have hsum_pos := add_pos hγ₁ hγ₂
  have hγ_inv : γ⁻¹ = γ₁⁻¹ + γ₂⁻¹ := harmonicTailIndex_inv hγ₁.ne' hγ₂.ne'
  have hpow_neg : ∀ x : ℝ, 0 < x → x ^ (-γ₁⁻¹ - 1) * x ^ γ⁻¹ = x ^ (1 / γ₂ - 1) := fun x hx ↦ by
    rw [← Real.rpow_add hx, hγ_inv]; congr 1; ring
  have hpow_m1 : ∀ x : ℝ, 0 < x → x⁻¹ * x ^ (-γ₁⁻¹) = x ^ (-γ₁⁻¹ - 1) := fun x hx ↦ by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; ring
  have hpow_div : ∀ x : ℝ, x ^ (-1 / γ) = x ^ (-γ⁻¹) := fun x ↦ by congr 1; ring
  let μx := volume.restrict (Ioi (1 : ℝ)); let μu := volume.restrict (Ioo (0 : ℝ) 1)
  let μs := volume.restrict (Ioc (0 : ℝ) 1)
  let F : ℝ × ℝ → ℝ := fun p ↦
    p.1 ^ (1 / γ₂ - 1) * p.2 ^ (-γ / γ₂ - 1) * w (Real.toNNReal (p.1 ^ (-γ⁻¹) * p.2))
  have hw3_prod : Integrable F (μx.prod μs) := by
    rw [Measure.prod_restrict]
    exact hw3.congr_fun (fun p _ ↦ by dsimp only [F]; rw [hpow_div p.1])
      (measurableSet_Ioi.prod measurableSet_Ioc)
  have hw3_right : ∀ᵐ x ∂μx, Integrable (fun s : ℝ ↦
      s ^ (-γ / γ₂ - 1) * (x ^ γ⁻¹ * w (Real.toNNReal (x ^ (-γ⁻¹) * s)))) μs := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hw3_prod.prod_right_ae] with x hx hix
    have hx_pos : 0 < x := zero_lt_one.trans hx
    refine (hix.const_mul (x ^ (-γ₁⁻¹ - 1))⁻¹).congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
    dsimp only [F]; rw [← hpow_neg x hx_pos]
    field_simp [(Real.rpow_pos_of_pos hx_pos _).ne']
  set I₁ : ℝ := ∫ x in Ioi (1 : ℝ), x ^ (1 / γ₂ - 1) * w (Real.toNNReal (x ^ (-γ⁻¹)))
  set I₂ : ℝ := ∫ s in Ioc (0 : ℝ) 1, s ^ (-γ / γ₂ - 1) * w (Real.toNNReal s)
  set I_log : ℝ := ∫ s in Ioc (0 : ℝ) 1, (-Real.log s) * s ^ (-γ / γ₂ - 1) * w (Real.toNNReal s)
  set J_F : ℝ := ∫ x in Ioi (1 : ℝ), ∫ s in Ioc (0 : ℝ) 1, F (x, s)
  have h_ae_integrand :
      (fun x : ℝ ↦ x⁻¹ * limitingGaussianProcess γ₁ γ₂ (fun t _ ↦ w t) x ()) =ᵐ[μx]
      fun x : ℝ ↦
        ((γ / γ₁) * (x ^ (1 / γ₂ - 1) * w (Real.toNNReal (x ^ (-γ⁻¹)))) -
          (γ / γ₁ * w 1) * x ^ (-γ₁⁻¹ - 1)) +
        ((γ / (γ₁ + γ₂)) * (∫ s in Ioc (0 : ℝ) 1, F (x, s)) -
          ((γ / (γ₁ + γ₂)) * I₂) * x ^ (-γ₁⁻¹ - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hw3_right] with x hx hix
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hsub : ∫ s in Ioc (0 : ℝ) 1, s ^ (-γ / γ₂ - 1) *
        (x ^ γ⁻¹ * w (Real.toNNReal (x ^ (-γ⁻¹) * s)) - w (Real.toNNReal s)) =
        (∫ s in Ioc (0 : ℝ) 1,
          s ^ (-γ / γ₂ - 1) * (x ^ γ⁻¹ * w (Real.toNNReal (x ^ (-γ⁻¹) * s)))) - I₂ := by
      rw [show (fun s : ℝ ↦ s ^ (-γ / γ₂ - 1) *
          (x ^ γ⁻¹ * w (Real.toNNReal (x ^ (-γ⁻¹) * s)) - w (Real.toNNReal s))) =
          fun s : ℝ ↦ s ^ (-γ / γ₂ - 1) * (x ^ γ⁻¹ * w (Real.toNNReal (x ^ (-γ⁻¹) * s))) -
            s ^ (-γ / γ₂ - 1) * w (Real.toNNReal s) by ext s; ring]
      exact integral_sub hix hw2
    have hmul_in : x ^ (-γ₁⁻¹ - 1) *
        (∫ s in Ioc (0 : ℝ) 1,
          s ^ (-γ / γ₂ - 1) * (x ^ γ⁻¹ * w (Real.toNNReal (x ^ (-γ⁻¹) * s)))) =
        ∫ s in Ioc (0 : ℝ) 1, F (x, s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp only [F]; rw [← hpow_neg x hx_pos]; ring
    have hmul_x1 : x⁻¹ * ((γ / γ₁ * x ^ (-γ₁⁻¹)) *
        (x ^ γ⁻¹ * w (Real.toNNReal (x ^ (-γ⁻¹))) - w 1)) =
        (γ / γ₁) * (x ^ (1 / γ₂ - 1) * w (Real.toNNReal (x ^ (-γ⁻¹)))) -
          (γ / γ₁ * w 1) * x ^ (-γ₁⁻¹ - 1) := by
      rw [← hpow_neg x hx_pos, ← hpow_m1 x hx_pos]; ring
    have hmul_x2 : x⁻¹ * ((γ / (γ₁ + γ₂) * x ^ (-γ₁⁻¹)) *
        ((∫ s in Ioc (0 : ℝ) 1,
          s ^ (-γ / γ₂ - 1) * (x ^ γ⁻¹ * w (Real.toNNReal (x ^ (-γ⁻¹) * s)))) - I₂)) =
        (γ / (γ₁ + γ₂)) * (∫ s in Ioc (0 : ℝ) 1, F (x, s)) -
          ((γ / (γ₁ + γ₂)) * I₂) * x ^ (-γ₁⁻¹ - 1) := by
      rw [← hmul_in, ← hpow_m1 x hx_pos]; ring
    rw [limitingGaussianProcess_apply, hsub, mul_add]
    dsimp only [γ] at hmul_x1 hmul_x2 ⊢
    rw [hmul_x1, hmul_x2]
  have hpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-γ₁⁻¹ - 1)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith [inv_pos.mpr hγ₁]) zero_lt_one
  have hpow_val : ∫ x in Ioi (1 : ℝ), x ^ (-γ₁⁻¹ - 1) = γ₁ := by
    rw [integral_Ioi_rpow_of_lt (by linarith [inv_pos.mpr hγ₁]) zero_lt_one, Real.one_rpow]
    field_simp [hγ₁.ne']; ring
  have hw1' : IntegrableOn (fun x : ℝ ↦
      x ^ (1 / γ₂ - 1) * w (Real.toNNReal (x ^ (-γ⁻¹)))) (Ioi 1) volume :=
    hw1.congr_fun (fun x _ ↦ by dsimp only; rw [hpow_div x]) measurableSet_Ioi
  have hi1 := hw1'.const_mul (γ / γ₁); have hi2 := hpow_int.const_mul (γ / γ₁ * w 1)
  have hi3 := hw3_prod.integral_prod_left.const_mul (γ / (γ₁ + γ₂))
  have hi4 := hpow_int.const_mul ((γ / (γ₁ + γ₂)) * I₂)
  have h_split : ∫ x in Ioi (1 : ℝ), x⁻¹ * limitingGaussianProcess γ₁ γ₂ (fun t _ ↦ w t) x () =
      ((γ / γ₁) * I₁ - (γ / γ₁ * w 1) * γ₁) +
        ((γ / (γ₁ + γ₂)) * J_F - ((γ / (γ₁ + γ₂)) * I₂) * γ₁) := by
    rw [setIntegral_congr_ae measurableSet_Ioi
        ((ae_restrict_iff' measurableSet_Ioi).mp h_ae_integrand),
      integral_add (integrable_sub_fun hi1 hi2) (integrable_sub_fun hi3 hi4),
      integral_sub hi1 hi2, integral_sub hi3 hi4,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hpow_val]
  have hrpow_inv : ∀ u : ℝ, 0 < u → (u ^ (-γ)) ^ (-γ⁻¹) = u := fun u hu ↦ by
    rw [← Real.rpow_mul hu.le, neg_mul_neg, mul_inv_cancel₀ hγ_pos.ne', Real.rpow_one]
  have hrpow_comp : ∀ u : ℝ, 0 < u →
      γ * u ^ (-γ - 1) * (u ^ (-γ)) ^ (1 / γ₂ - 1) = γ * u ^ (-γ / γ₂ - 1) := fun u hu ↦ by
    rw [← Real.rpow_mul hu.le, mul_assoc γ, ← Real.rpow_add hu]; congr 2; ring
  have h_term2 : I₁ = γ * I₂ := by
    dsimp only [I₁, I₂]
    rw [integral_Ioi_one_eq_Ioo_rpow hγ_pos, ← integral_const_mul,
      setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [hrpow_inv u hu.1, ← mul_assoc, hrpow_comp u hu.1]; ring
  let G : ℝ × ℝ → ℝ := fun q ↦
    q.1 ^ (-γ / γ₂ - 1) * q.2 ^ (-γ / γ₂ - 1) * w (Real.toNNReal (q.1 * q.2))
  let H : ℝ × ℝ → ℝ := fun q ↦
    if q.2 ≤ q.1 then q.1⁻¹ * q.2 ^ (-γ / γ₂ - 1) * w (Real.toNNReal q.2) else 0
  have hFG_eq : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ s : ℝ,
      (γ * u ^ (-γ - 1)) * F (u ^ (-γ), s) = γ * G (u, s) := fun u hu s ↦ by
    dsimp only [F, G]
    rw [hrpow_inv u hu.1, ← mul_assoc, ← mul_assoc, hrpow_comp u hu.1]; ring
  have hG_norm_int : Integrable (fun u : ℝ ↦ ∫ s in Ioc (0 : ℝ) 1, ‖G (u, s)‖) μu := by
    have hnorm_x :=
      (integrableOn_Ioi_one_iff_Ioo_rpow hγ_pos _).mp hw3_prod.integral_norm_prod_left
    have heq : (fun u : ℝ ↦ (γ * u ^ (-γ - 1)) * ∫ s in Ioc (0 : ℝ) 1, ‖F (u ^ (-γ), s)‖) =ᵐ[μu]
        fun u : ℝ ↦ γ * ∫ s in Ioc (0 : ℝ) 1, ‖G (u, s)‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        ← abs_of_pos (mul_pos hγ_pos (Real.rpow_pos_of_pos hu.1 _)), ← abs_mul, hFG_eq u hu s,
        abs_mul, abs_of_pos hγ_pos]
    exact ((hnorm_x.congr heq).const_mul γ⁻¹).congr
      (Eventually.of_forall fun u ↦ by dsimp only; rw [inv_mul_cancel_left₀ hγ_pos.ne'])
  have hH_meas : AEStronglyMeasurable H (μu.prod μs) := by
    have h_ind : Measurable (fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then q.1⁻¹ else 0) :=
      Measurable.ite (isClosed_le continuous_snd continuous_fst).measurableSet
        measurable_fst.inv measurable_const
    exact (h_ind.aestronglyMeasurable.mul
      ((measurable_snd.pow_const (-γ / γ₂ - 1)).aestronglyMeasurable.mul
        (aestronglyMeasurable_toNNReal_of_integrableOn hw2).comp_snd)).congr
      (Eventually.of_forall fun q ↦ by dsimp only [H, Pi.mul_apply]; split_ifs <;> ring)
  have hH_slice : ∀ u ∈ Ioo (0 : ℝ) 1,
      Integrable (fun v : ℝ ↦ H (u, v)) μs ∧
      (∫ v in Ioc (0 : ℝ) 1, H (u, v)) = ∫ s in Ioc (0 : ℝ) 1, G (u, s) ∧
      (∫ v in Ioc (0 : ℝ) 1, ‖H (u, v)‖) = ∫ s in Ioc (0 : ℝ) 1, ‖G (u, s)‖ := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have hIoc_sub : Ioc (0 : ℝ) u ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hu.2.le
    have h_eq_G :
        (fun s : ℝ ↦ u * (u⁻¹ * (u * s) ^ (-γ / γ₂ - 1) * w (Real.toNNReal (u * s)))) =ᵐ[μs]
        fun s : ℝ ↦ G (u, s) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only [G]; rw [Real.mul_rpow hu_pos.le hs.1.le]; field_simp [hu_pos.ne']
    have h_int_v : IntegrableOn (fun v : ℝ ↦ u⁻¹ * v ^ (-γ / γ₂ - 1) * w (Real.toNNReal v))
        (Ioc 0 u) volume :=
      ((hw2.mono_set hIoc_sub).const_mul u⁻¹).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ _ ↦ by dsimp only; ring)
    have h_ind_eq : (fun v : ℝ ↦ H (u, v)) =ᵐ[μs] (Ioc (0 : ℝ) u).indicator
        (fun v : ℝ ↦ u⁻¹ * v ^ (-γ / γ₂ - 1) * w (Real.toNNReal v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      dsimp only [H]; split_ifs with hvu
      · rw [Set.indicator_of_mem (show v ∈ Ioc (0 : ℝ) u from ⟨hv.1, hvu⟩)]
      · rw [Set.indicator_of_notMem (show v ∉ Ioc (0 : ℝ) u from fun h ↦ hvu h.2)]
    refine ⟨?_, ?_, ?_⟩
    · rw [integrable_congr h_ind_eq, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hIoc_sub]
      exact h_int_v
    · rw [setIntegral_congr_Ioc h_ind_eq, setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right hIoc_sub, integral_Ioc_mul_left hu_pos]
      exact setIntegral_congr_Ioc h_eq_G
    · have h_ind_norm : (fun v : ℝ ↦ ‖H (u, v)‖) =ᵐ[μs] (Ioc (0 : ℝ) u).indicator
          (fun v : ℝ ↦ ‖u⁻¹ * v ^ (-γ / γ₂ - 1) * w (Real.toNNReal v)‖) :=
        h_ind_eq.mono fun v hv ↦ by
          dsimp only at hv ⊢; rw [hv]; by_cases hmem : v ∈ Ioc (0 : ℝ) u <;> simp [hmem]
      rw [setIntegral_congr_Ioc h_ind_norm, setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right hIoc_sub, integral_Ioc_mul_left hu_pos]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h_eq_G] with s hs hs_mem
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← hs hs_mem]
      calc u * |u⁻¹ * (u * s) ^ (-γ / γ₂ - 1) * w (Real.toNNReal (u * s))|
          = |u| * |u⁻¹ * (u * s) ^ (-γ / γ₂ - 1) * w (Real.toNNReal (u * s))| := by
            rw [abs_of_pos hu_pos]
        _ = _ := (abs_mul _ _).symm
  have hH_int : Integrable H (μu.prod μs) := by
    rw [integrable_prod_iff hH_meas]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ (hH_slice u hu).1,
      hG_norm_int.congr ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
        (hH_slice u hu).2.2.symm)⟩
  have hH_inner_v : (fun v : ℝ ↦ ∫ u in Ioo (0 : ℝ) 1, H (u, v)) =ᵐ[μs]
      fun v : ℝ ↦ (-Real.log v) * v ^ (-γ / γ₂ - 1) * w (Real.toNNReal v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with v hv hv1
    have hmul : (fun u : ℝ ↦ H (u, v)) =
        fun u : ℝ ↦ (if v ≤ u then u⁻¹ else 0) * (v ^ (-γ / γ₂ - 1) * w (Real.toNNReal v)) := by
      ext u; dsimp only [H]; split_ifs <;> ring
    rw [hmul, integral_mul_const, integral_Ioo_Iic_inv ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩]; ring
  have hlog_int : IntegrableOn
      (fun v : ℝ ↦ (-Real.log v) * v ^ (-γ / γ₂ - 1) * w (Real.toNNReal v)) (Ioc 0 1) volume :=
    hH_int.integral_prod_right.congr hH_inner_v
  have h_term3b : J_F = γ * I_log := by
    dsimp only [J_F, I_log]
    rw [integral_Ioi_one_eq_Ioo_rpow hγ_pos]
    have heq_u :
        (fun u : ℝ ↦ (γ * u ^ (-γ - 1)) * ∫ s in Ioc (0 : ℝ) 1, F (u ^ (-γ), s)) =ᵐ[μu]
        fun u : ℝ ↦ γ * ∫ v in Ioc (0 : ℝ) 1, H (u, v) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hFG_eq u hu s,
        integral_const_mul, ← (hH_slice u hu).2.1]
    rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp heq_u),
      integral_const_mul, (integral_prod H hH_int).symm.trans (integral_prod_symm H hH_int),
      setIntegral_congr_Ioc hH_inner_v]
  have h_target_split : ∫ s in Ioc (0 : ℝ) 1,
      (γ₂ - γ₁ - γ * Real.log s) * s ^ (-γ / γ₂ - 1) * w (Real.toNNReal s) =
      (γ₂ - γ₁) * I₂ + γ * I_log := by
    have heq : (fun s : ℝ ↦
        (γ₂ - γ₁ - γ * Real.log s) * s ^ (-γ / γ₂ - 1) * w (Real.toNNReal s)) =
        fun s : ℝ ↦ (γ₂ - γ₁) * (s ^ (-γ / γ₂ - 1) * w (Real.toNNReal s)) +
          γ * ((-Real.log s) * s ^ (-γ / γ₂ - 1) * w (Real.toNNReal s)) := funext fun s ↦ by ring
    rw [heq, integral_add (hw2.const_mul _) (hlog_int.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [h_split, h_term2, h_term3b, limitingGaussianTarget_apply]
  dsimp only [γ] at h_target_split ⊢
  rw [h_target_split, harmonicTailIndex_apply]
  field_simp [hγ₁.ne', hγ₂.ne', hsum_pos.ne']; ring

/-- Deterministic integral identity `(\ref{GAMMA})` for a continuous sample path satisfying a
local Hölder bound $|w(s)| \le C s^\beta$ near $0$ with $\beta > \gamma / \gamma_2$. -/
theorem limitingGaussianIntegral_eq_target_of_bound {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {w : ℝ≥0 → ℝ} (hw_cont : Continuous w)
    (hw_bound : ∃ C ≥ (0 : ℝ), ∃ β > harmonicTailIndex γ₁ γ₂ / γ₂,
      ∀ s ∈ Icc (0 : ℝ) 1, |w (Real.toNNReal s)| ≤ C * s ^ β) :
    (∫ x in Ioi (1 : ℝ), x⁻¹ * limitingGaussianProcess γ₁ γ₂ (fun t _ ↦ w t) x ()) =
      limitingGaussianTarget γ₁ γ₂ (fun t _ ↦ w t) () := by
  obtain ⟨C, _, β, hβ, hbd⟩ := hw_bound
  set γ := harmonicTailIndex γ₁ γ₂
  have hγ_pos : 0 < γ := harmonicTailIndex_pos hγ₁ hγ₂
  have hneg_inv : -1 / γ < 0 := div_neg_of_neg_of_pos (by norm_num) hγ_pos
  have hβ_div : 1 / γ₂ < β / γ :=
    (lt_div_iff₀ hγ_pos).mpr (by rw [div_mul_eq_mul_div, one_mul]; exact hβ)
  have hx_dom : IntegrableOn (fun x : ℝ ↦ C * x ^ (1 / γ₂ - β / γ - 1)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  have hs_dom : IntegrableOn (fun s : ℝ ↦ C * s ^ (β - γ / γ₂ - 1)) (Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (by linarith))).const_mul C
  have hw_meas : Measurable (fun r : ℝ ↦ w (Real.toNNReal r)) :=
    hw_cont.measurable.comp continuous_real_toNNReal.measurable
  have hw1 : IntegrableOn (fun x : ℝ ↦
      x ^ (1 / γ₂ - 1) * w (Real.toNNReal (x ^ (-1 / γ)))) (Ioi 1) volume := by
    refine hx_dom.mono'
      (((measurable_id.pow_const _).mul
        (hw_meas.comp (measurable_id.pow_const _))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    have hx_pos : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    calc x ^ (1 / γ₂ - 1) * |w (Real.toNNReal (x ^ (-1 / γ)))|
        ≤ x ^ (1 / γ₂ - 1) * (C * (x ^ (-1 / γ)) ^ β) :=
          mul_le_mul_of_nonneg_left (hbd _ ⟨Real.rpow_nonneg hx_pos.le _,
            Real.rpow_le_one_of_one_le_of_nonpos hx.le hneg_inv.le⟩)
            (Real.rpow_pos_of_pos hx_pos _).le
      _ = C * x ^ (1 / γ₂ - β / γ - 1) := by
          rw [← Real.rpow_mul hx_pos.le, ← mul_assoc, mul_comm _ C, mul_assoc,
            ← Real.rpow_add hx_pos]; congr 2; ring
  have hw2 : IntegrableOn (fun s : ℝ ↦ s ^ (-γ / γ₂ - 1) * w (Real.toNNReal s))
      (Ioc 0 1) volume := by
    refine hs_dom.mono' (((measurable_id.pow_const _).mul hw_meas).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    calc s ^ (-γ / γ₂ - 1) * |w (Real.toNNReal s)|
        ≤ s ^ (-γ / γ₂ - 1) * (C * s ^ β) :=
          mul_le_mul_of_nonneg_left (hbd s ⟨hs.1.le, hs.2⟩) (Real.rpow_pos_of_pos hs.1 _).le
      _ = C * s ^ (β - γ / γ₂ - 1) := by
          rw [← mul_assoc, mul_comm _ C, mul_assoc, ← Real.rpow_add hs.1]; congr 2; ring
  have hw3 : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 ^ (1 / γ₂ - 1) * p.2 ^ (-γ / γ₂ - 1) * w (Real.toNNReal (p.1 ^ (-1 / γ) * p.2)))
      (Ioi 1 ×ˢ Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun p : ℝ × ℝ ↦
        p.1 ^ (1 / γ₂ - β / γ - 1) * (C * p.2 ^ (β - γ / γ₂ - 1))) (Ioi 1 ×ˢ Ioc 0 1) volume := by
      have h_prod : (volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) 1)) =
          volume.restrict (Ioi 1 ×ˢ Ioc 0 1) := Measure.prod_restrict _ _
      rw [IntegrableOn, ← h_prod]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).mul_prod hs_dom
    refine hdom.mono'
      ((((measurable_fst.pow_const _).mul (measurable_snd.pow_const _)).mul
        (hw_meas.comp ((measurable_fst.pow_const _).mul measurable_snd))).aestronglyMeasurable)
      ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)).mono fun p hp ↦ ?_)
    have hx_pos : 0 < p.1 := zero_lt_one.trans hp.1
    have hs_pos : 0 < p.2 := hp.2.1
    have hpow1_le : p.1 ^ (-1 / γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp.1.le hneg_inv.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
    calc p.1 ^ (1 / γ₂ - 1) * p.2 ^ (-γ / γ₂ - 1) * |w (Real.toNNReal (p.1 ^ (-1 / γ) * p.2))|
        ≤ p.1 ^ (1 / γ₂ - 1) * p.2 ^ (-γ / γ₂ - 1) * (C * (p.1 ^ (-1 / γ) * p.2) ^ β) :=
          mul_le_mul_of_nonneg_left (hbd _ ⟨mul_nonneg (Real.rpow_nonneg hx_pos.le _) hs_pos.le,
            by nlinarith [hp.2.2, Real.rpow_nonneg hx_pos.le (-1 / γ)]⟩)
            (mul_nonneg (Real.rpow_pos_of_pos hx_pos _).le (Real.rpow_pos_of_pos hs_pos _).le)
      _ = (p.1 ^ (1 / γ₂ - 1) * p.1 ^ ((-1 / γ) * β)) *
            (C * (p.2 ^ (-γ / γ₂ - 1) * p.2 ^ β)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hx_pos.le _) hs_pos.le,
            ← Real.rpow_mul hx_pos.le]; ring
      _ = p.1 ^ (1 / γ₂ - β / γ - 1) * (C * p.2 ^ (β - γ / γ₂ - 1)) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hs_pos]
          rw [show 1 / γ₂ - 1 + -1 / γ * β = 1 / γ₂ - β / γ - 1 by ring,
            show -γ / γ₂ - 1 + β = β - γ / γ₂ - 1 by ring]
  exact limitingGaussianIntegral_eq_target_of_integrable hγ₁ hγ₂ hw1 hw2 hw3

/-! ### 3. Brownian Measurability, Moment Bounds, and `(\ref{GAMMA})` for Brownian Motion -/

private lemma aestronglyMeasurable_comp_brownian {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {μ : Measure α} {φ : α → ℝ} (hφ : Measurable φ) :
    AEStronglyMeasurable (fun q : α × Ω ↦ W (Real.toNNReal (φ q.1)) q.2) (μ.prod P) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  let tGrid : ℕ → ℤ → ℝ≥0 := fun n k ↦ Real.toNNReal ((k : ℝ) / ((n : ℝ) + 1))
  have hex : ∀ n k, ∃ g : Ω → ℝ, StronglyMeasurable g ∧ W (tGrid n k) =ᵐ[P] g := fun n k ↦
    ⟨_, (hPB.integrable_eval (tGrid n k)).aestronglyMeasurable.stronglyMeasurable_mk,
      (hPB.integrable_eval (tGrid n k)).aestronglyMeasurable.ae_eq_mk⟩
  choose u hu_sm hu_ae using hex
  have hf_sm : ∀ n, StronglyMeasurable (fun q : α × Ω ↦ u n ⌊((n : ℝ) + 1) * φ q.1⌋ q.2) :=
    fun n ↦ (stronglyMeasurable_uncurry_of_countable (hu_sm n)).comp_measurable
      (((Int.measurable_floor.comp (measurable_const.mul hφ)).comp
        measurable_fst).prodMk measurable_snd)
  have hae_all :
      ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ W t ω) ∧ ∀ n k, u n k ω = W (tGrid n k) ω :=
    hW.cont.and (ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ (hu_ae n k).symm)
  obtain ⟨N, hN_sub, _, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_all)
  have hlim : ∀ᵐ q ∂(μ.prod P), Tendsto (fun n ↦ u n ⌊((n : ℝ) + 1) * φ q.1⌋ q.2)
      atTop (𝓝 (W (Real.toNNReal (φ q.1)) q.2)) := by
    have hcompl : ∀ᵐ q ∂(μ.prod P), q ∈ (univ ×ˢ N)ᶜ := by
      rw [ae_iff, show {a : α × Ω | a ∉ (univ ×ˢ N)ᶜ} = univ ×ˢ N by ext q; simp,
        Measure.prod_prod, hN_zero, mul_zero]
    refine hcompl.mono fun q hq ↦ ?_
    have hgood : Continuous (fun t : ℝ≥0 ↦ W t q.2) ∧ ∀ n k, u n k q.2 = W (tGrid n k) q.2 := by
      by_contra hbad; exact hq ⟨mem_univ q.1, hN_sub hbad⟩
    have htend_arg : Tendsto (fun n : ℕ ↦ ((⌊((n : ℝ) + 1) * φ q.1⌋ : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 (φ q.1)) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 := (div_lt_div_iff_of_pos_right hn1).mpr
        (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one (((n : ℝ) + 1) * φ q.1)))
      have h2 := (div_le_div_iff_of_pos_right hn1).mpr (Int.floor_le (((n : ℝ) + 1) * φ q.1))
      rw [sub_div, mul_div_cancel_left₀ _ hn1.ne'] at h1
      rw [mul_div_cancel_left₀ _ hn1.ne'] at h2
      rw [Real.dist_eq]
      exact (abs_lt.mpr ⟨neg_lt_sub_iff_lt_add'.mpr (sub_lt_iff_lt_add.mp h1),
        sub_lt_iff_lt_add.mpr (lt_add_of_pos_of_le (one_div_pos.mpr hn1) h2)⟩).trans_le
        ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hN₀.le)
    exact ((hgood.1.comp continuous_real_toNNReal).continuousAt.tendsto.comp htend_arg).congr
      fun n ↦ (hgood.2 n ⌊((n : ℝ) + 1) * φ q.1⌋).symm
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf_sm n).aestronglyMeasurable) hlim

private lemma integral_brownian_mul_eq_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hPB : IsPreBrownianReal W P) (s t : ℝ≥0) :
    ∫ ω, W s ω * W t ω ∂P = min (s : ℝ) (t : ℝ) := by
  have := hPB.isGaussianProcess.isProbabilityMeasure
  have hcov := covariance_eq_sub
    (hPB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    (hPB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  rw [hPB.covariance_eval, hPB.integral_eval, hPB.integral_eval, mul_zero, sub_zero] at hcov
  exact hcov.symm

private lemma integral_abs_brownian_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hPB : IsPreBrownianReal W P) (t : ℝ≥0) :
    ∫ ω, |W t ω| ∂P ≤ √(t : ℝ) := by
  have := hPB.isGaussianProcess.isProbabilityMeasure
  let m : ℝ := ∫ ω, |W t ω| ∂P
  have ht2 := (hPB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have h1 := (hPB.integrable_eval t).abs
  have h2 := ht2.integrable_sq
  have hint_nonneg : 0 ≤ ∫ ω, (|W t ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun ω ↦ (|W t ω| - m) ^ 2) = fun ω ↦ (W t ω ^ 2 - 2 * m * |W t ω|) + m ^ 2 := by
    ext ω; rw [sub_sq, sq_abs]; ring
  have hint_eq : ∫ ω, (|W t ω| - m) ^ 2 ∂P = (∫ ω, W t ω ^ 2 ∂P) - m ^ 2 := by
    rw [heq, integral_add (f := fun ω ↦ W t ω ^ 2 - 2 * m * |W t ω|) (g := fun _ ↦ m ^ 2)
        (h2.sub (h1.const_mul _)) (integrable_const _),
      integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const, probReal_univ,
      one_smul]
    change (∫ ω, W t ω ^ 2 ∂P) - 2 * m * m + m ^ 2 = (∫ ω, W t ω ^ 2 ∂P) - m ^ 2; ring
  have hsq : ∫ ω, W t ω ^ 2 ∂P = (t : ℝ) := by
    simpa [pow_two, min_self] using integral_brownian_mul_eq_min hPB t t
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma ae_brownian_eq_zero_of_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hPB : IsPreBrownianReal W P) {t : ℝ≥0} (ht : (t : ℝ) = 0) :
    W t =ᵐ[P] fun _ ↦ 0 := by
  have := hPB.isGaussianProcess.isProbabilityMeasure
  have ht2 := (hPB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hsq : ∫ ω, W t ω ^ 2 ∂P = 0 := by
    simpa [pow_two, ht, min_self] using integral_brownian_mul_eq_min hPB t t
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) ht2.integrable_sq).mp hsq).mono
    fun ω hω ↦ by simpa using hω

private lemma integral_abs_brownian_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hPB : IsPreBrownianReal W P) (s t : ℝ≥0) :
    ∫ ω, |W s ω * W t ω| ∂P ≤ √(s : ℝ) * √(t : ℝ) := by
  have := hPB.isGaussianProcess.isProbabilityMeasure
  have hs2 := (hPB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have ht2 := (hPB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  rcases eq_or_lt_of_le s.coe_nonneg with hs0 | hs_pos
  · have hmul0 : (fun ω ↦ |W s ω * W t ω|) =ᵐ[P] fun _ ↦ 0 :=
      (ae_brownian_eq_zero_of_eq hPB hs0.symm).mono fun _ hω ↦ by simp [hω]
    rw [integral_congr_ae hmul0, integral_zero, ← hs0, Real.sqrt_zero, zero_mul]
  · rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
    · have hmul0 : (fun ω ↦ |W s ω * W t ω|) =ᵐ[P] fun _ ↦ 0 :=
        (ae_brownian_eq_zero_of_eq hPB ht0.symm).mono fun _ hω ↦ by simp [hω]
      rw [integral_congr_ae hmul0, integral_zero, ← ht0, Real.sqrt_zero, mul_zero]
    · set a : ℝ := √(s : ℝ); set b : ℝ := √(t : ℝ)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hs_pos
      have hb_pos : 0 < b := Real.sqrt_pos.mpr ht_pos
      have hpt : ∀ ω, |W s ω * W t ω| ≤
          (a * b) * ((1 / 2 : ℝ) * (W s ω ^ 2 / (s : ℝ) + W t ω ^ 2 / (t : ℝ))) := fun ω ↦ by
        have hsq := two_mul_le_add_sq (|W s ω| / a) (|W t ω| / b)
        rw [div_pow, div_pow, sq_abs, sq_abs, Real.sq_sqrt s.coe_nonneg,
          Real.sq_sqrt t.coe_nonneg] at hsq
        have hid : |W s ω * W t ω| = (a * b) * ((|W s ω| / a) * (|W t ω| / b)) := by
          rw [abs_mul]; field_simp [ha_pos.ne', hb_pos.ne']
        rw [hid]; exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos ha_pos hb_pos).le
      have hR1 : Integrable (fun ω ↦
          (a * b) * ((1 / 2 : ℝ) * (W s ω ^ 2 / (s : ℝ) + W t ω ^ 2 / (t : ℝ)))) P :=
        (((hs2.integrable_sq.div_const _).add
          (ht2.integrable_sq.div_const _)).const_mul _).const_mul _
      have hs_sq : ∫ ω, W s ω ^ 2 ∂P = (s : ℝ) := by
        simpa [pow_two, min_self] using integral_brownian_mul_eq_min hPB s s
      have ht_sq : ∫ ω, W t ω ^ 2 ∂P = (t : ℝ) := by
        simpa [pow_two, min_self] using integral_brownian_mul_eq_min hPB t t
      refine (integral_mono (hs2.integrable_mul ht2).abs hR1 hpt).trans_eq ?_
      rw [integral_const_mul, integral_const_mul, integral_add (hs2.integrable_sq.div_const _)
        (ht2.integrable_sq.div_const _), integral_div, integral_div, hs_sq, ht_sq,
        div_self hs_pos.ne', div_self ht_pos.ne']
      ring

private lemma integrable_weight_mul_brownian {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {μ : Measure α} {f φ dom : α → ℝ} (hf : Measurable f) (hφ : Measurable φ)
    (hφ_nn : ∀ᵐ a ∂μ, 0 ≤ φ a) (hdom : Integrable dom μ)
    (hb : ∀ᵐ a ∂μ, |f a| * √(φ a) ≤ dom a) :
    Integrable (fun q : α × Ω ↦ f q.1 * W (Real.toNNReal (φ q.1)) q.2) (μ.prod P) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  have hm : AEStronglyMeasurable (fun q : α × Ω ↦ f q.1 * W (Real.toNNReal (φ q.1)) q.2)
      (μ.prod P) := (hf.comp measurable_fst).aestronglyMeasurable.mul
        (aestronglyMeasurable_comp_brownian hW hφ)
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun a ↦ by dsimp only; exact (hPB.integrable_eval _).const_mul _,
    hdom.mono' hm.norm.integral_prod_right' ?_⟩
  filter_upwards [hφ_nn, hb] with a ha_nn ha_bd
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hnorm : (fun ω ↦ ‖f a * W (Real.toNNReal (φ a)) ω‖) =
      fun ω ↦ |f a| * |W (Real.toNNReal (φ a)) ω| := funext fun _ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
  rw [hnorm, integral_const_mul]
  have hle := integral_abs_brownian_le hPB (Real.toNNReal (φ a))
  rw [Real.coe_toNNReal _ ha_nn] at hle
  exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans ha_bd

private lemma integrable_weight_mul_brownian_prod_eval {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {μ : Measure α} {f φ₁ φ₂ dom : α → ℝ} (hf : Measurable f)
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (hφ₁_nn : ∀ᵐ a ∂μ, 0 ≤ φ₁ a) (hφ₂_nn : ∀ᵐ a ∂μ, 0 ≤ φ₂ a)
    (hdom : Integrable dom μ) (hb : ∀ᵐ a ∂μ, |f a| * (√(φ₁ a) * √(φ₂ a)) ≤ dom a) :
    Integrable (fun q : α × Ω ↦
      f q.1 * W (Real.toNNReal (φ₁ q.1)) q.2 * W (Real.toNNReal (φ₂ q.1)) q.2) (μ.prod P) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  have hm : AEStronglyMeasurable (fun q : α × Ω ↦
      f q.1 * W (Real.toNNReal (φ₁ q.1)) q.2 * W (Real.toNNReal (φ₂ q.1)) q.2) (μ.prod P) :=
    ((hf.comp measurable_fst).aestronglyMeasurable.mul
      (aestronglyMeasurable_comp_brownian hW hφ₁)).mul
      (aestronglyMeasurable_comp_brownian hW hφ₂)
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun a ↦ ?_, hdom.mono' hm.norm.integral_prod_right' ?_⟩
  · dsimp only
    have h1 := (hPB.isGaussianProcess.hasGaussianLaw_eval (Real.toNNReal (φ₁ a))).memLp_two
    have h2 := (hPB.isGaussianProcess.hasGaussianLaw_eval (Real.toNNReal (φ₂ a))).memLp_two
    exact ((h1.integrable_mul h2).const_mul (f a)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  · filter_upwards [hφ₁_nn, hφ₂_nn, hb] with a ha1 ha2 ha_bd
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm : (fun ω ↦ ‖f a * W (Real.toNNReal (φ₁ a)) ω * W (Real.toNNReal (φ₂ a)) ω‖) =
        fun ω ↦ |f a| * |W (Real.toNNReal (φ₁ a)) ω * W (Real.toNNReal (φ₂ a)) ω| :=
      funext fun _ ↦ by rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    rw [hnorm, integral_const_mul]
    have hle := integral_abs_brownian_mul_le hPB (Real.toNNReal (φ₁ a)) (Real.toNNReal (φ₂ a))
    rw [Real.coe_toNNReal _ ha1, Real.coe_toNNReal _ ha2] at hle
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans ha_bd

/-- Equation `(\ref{GAMMA})` for standard Brownian motion: for $0 < \gamma_1 < \gamma_2$ and
`IsBrownianReal W P`, $\mathbf{P}$-almost surely
$\int_1^\infty x^{-1} \mathbf{\Gamma}(x; \mathbf{W})\, dx = \text{limitingGaussianTarget}$. -/
theorem limitingGaussianIntegral_eq_target_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ}
    (hW : IsBrownianReal W P) (hγ₁ : 0 < γ₁) (hγ₂ : γ₁ < γ₂) :
    ∀ᵐ ω ∂P,
      (∫ x in Ioi (1 : ℝ), x⁻¹ * limitingGaussianProcess γ₁ γ₂ W x ω) =
        limitingGaussianTarget γ₁ γ₂ W ω := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  set γ := harmonicTailIndex γ₁ γ₂
  have hγ₂_pos := hγ₁.trans hγ₂; have hsum_pos := add_pos hγ₁ hγ₂_pos
  have hγ_inv : 1 / γ = 1 / γ₁ + 1 / γ₂ := by
    simp only [one_div]; exact harmonicTailIndex_inv hγ₁.ne' hγ₂_pos.ne'
  have hγ_div_lt : γ / γ₂ < 1 / 2 := by
    rw [harmonicTailIndex_div_snd hγ₂_pos.ne', div_lt_div_iff₀ hsum_pos two_pos]; linarith
  have hx_lt : 1 / γ₂ - 1 / (2 * γ) - 1 < -1 := by
    have h2 : 1 / γ₂ < 1 / γ₁ := one_div_lt_one_div_of_lt hγ₁ hγ₂
    have h2γ : 1 / (2 * γ) = (1 / γ₁ + 1 / γ₂) / 2 := by rw [← hγ_inv]; ring
    linarith
  let μx := volume.restrict (Ioi (1 : ℝ)); let μs := volume.restrict (Ioc (0 : ℝ) 1)
  let μp : Measure (ℝ × ℝ) := volume.restrict (Ioi (1 : ℝ) ×ˢ Ioc (0 : ℝ) 1)
  have hx_dom : Integrable (fun x : ℝ ↦ x ^ (1 / γ₂ - 1 / (2 * γ) - 1)) μx :=
    integrableOn_Ioi_rpow_of_lt hx_lt zero_lt_one
  have hs_dom : Integrable (fun s : ℝ ↦ s ^ (1 / 2 - γ / γ₂ - 1)) μs :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith))
  have hp_dom : Integrable (fun p : ℝ × ℝ ↦
      p.1 ^ (1 / γ₂ - 1 / (2 * γ) - 1) * p.2 ^ (1 / 2 - γ / γ₂ - 1)) μp := by
    rw [show μp = μx.prod μs from (Measure.prod_restrict _ _).symm]; exact hx_dom.mul_prod hs_dom
  have h1_int := integrable_weight_mul_brownian hW (μ := μx)
    (f := fun x : ℝ ↦ x ^ (1 / γ₂ - 1)) (φ := fun x : ℝ ↦ x ^ (-1 / γ))
    (measurable_id.pow_const _) (measurable_id.pow_const _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
      Real.rpow_nonneg (zero_lt_one.trans hx).le _) hx_dom
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
      have hx_pos : 0 < x := zero_lt_one.trans hx
      rw [abs_of_pos (Real.rpow_pos_of_pos hx_pos _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      refine le_of_eq ?_; congr 1; ring)
  have h2_int := integrable_weight_mul_brownian hW (μ := μs)
    (f := fun s : ℝ ↦ s ^ (-γ / γ₂ - 1)) (φ := id)
    (measurable_id.pow_const _) measurable_id
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.1.le) hs_dom
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [id_eq, abs_of_pos (Real.rpow_pos_of_pos hs.1 _), Real.sqrt_eq_rpow,
        ← Real.rpow_add hs.1]
      refine le_of_eq ?_; congr 1; ring)
  have h3_int := integrable_weight_mul_brownian hW (μ := μp)
    (f := fun p : ℝ × ℝ ↦ p.1 ^ (1 / γ₂ - 1) * p.2 ^ (-γ / γ₂ - 1))
    (φ := fun p : ℝ × ℝ ↦ p.1 ^ (-1 / γ) * p.2)
    ((measurable_fst.pow_const _).mul (measurable_snd.pow_const _))
    ((measurable_fst.pow_const _).mul measurable_snd)
    ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)).mono fun p hp ↦
      mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hp.1).le _) hp.2.1.le) hp_dom
    ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)).mono fun p hp ↦ by
      have hx_pos : 0 < p.1 := zero_lt_one.trans hp.1
      have hs_pos : 0 < p.2 := hp.2.1
      rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_pos_of_pos hs_pos _)),
        Real.sqrt_mul (Real.rpow_nonneg hx_pos.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hx_pos.le]
      have h1 : p.1 ^ (1 / γ₂ - 1) * p.1 ^ (-1 / γ * (1 / 2)) =
          p.1 ^ (1 / γ₂ - 1 / (2 * γ) - 1) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
      have h2 : p.2 ^ (-γ / γ₂ - 1) * p.2 ^ (1 / 2 : ℝ) = p.2 ^ (1 / 2 - γ / γ₂ - 1) := by
        rw [← Real.rpow_add hs_pos]; congr 1; ring
      exact le_of_eq (by rw [← h1, ← h2]; ring))
  filter_upwards [h1_int.prod_left_ae, h2_int.prod_left_ae, h3_int.prod_left_ae]
    with ω hw1 hw2 hw3
  simpa only [limitingGaussianProcess_apply, limitingGaussianTarget_apply] using
    limitingGaussianIntegral_eq_target_of_integrable hγ₁ hγ₂_pos (w := fun t ↦ W t ω) hw1 hw2 hw3

/-! ### 4. Weighted Brownian Moments and Power–Log Integrals -/

private lemma integrableOn_Ioc_zero_one_rpow_mul_abs_log_pow {a : ℝ} (ha : -1 < a) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ a * |Real.log s| ^ k) (Ioc 0 1) volume := by
  let δ : ℝ := (a + 1) / (2 * ((k : ℝ) + 1))
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hexp_gt : -1 < a - (k : ℝ) * δ := by
    have hk_le : (k : ℝ) * δ ≤ (a + 1) / 2 := by
      dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [show (k : ℝ) ≤ (k : ℝ) + 1 by linarith]
    linarith
  have h_dom : IntegrableOn (fun s : ℝ ↦ δ⁻¹ ^ k * s ^ (a - (k : ℝ) * δ)) (Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hexp_gt)).const_mul _
  refine h_dom.mono'
    (((measurable_id.pow_const a).mul
      ((continuous_abs.measurable.comp Real.measurable_log).pow_const k)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  have h1 : δ * (-Real.log s) + 1 ≤ s ^ (-δ) := by
    have he := Real.add_one_le_exp (-δ * Real.log s)
    rw [mul_comm (-δ), ← Real.rpow_def_of_pos hs.1] at he; linarith
  have hlog_le : |Real.log s| ≤ δ⁻¹ * s ^ (-δ) := by
    rw [abs_of_nonpos (Real.log_nonpos hs.1.le hs.2)]
    exact (le_inv_mul_iff₀ hδ).mpr (by linarith)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le a) (pow_nonneg (abs_nonneg _) k))]
  calc s ^ a * |Real.log s| ^ k
      ≤ s ^ a * (δ⁻¹ * s ^ (-δ)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlog_le k)
          (Real.rpow_nonneg hs.1.le a)
    _ = δ⁻¹ ^ k * s ^ (a - (k : ℝ) * δ) := by
        rw [mul_pow, ← Real.rpow_natCast (s ^ (-δ)) k, ← Real.rpow_mul hs.1.le,
          ← mul_assoc, mul_comm _ (δ⁻¹ ^ k), mul_assoc, ← Real.rpow_add hs.1]; congr 2; ring

private lemma integrableOn_Ioc_zero_one_rpow_mul_log_pow {a : ℝ} (ha : -1 < a) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ a * (Real.log s) ^ k) (Ioc 0 1) volume :=
  (integrableOn_Ioc_zero_one_rpow_mul_abs_log_pow ha k).mono'
    ((measurable_id.pow_const a).mul (Real.measurable_log.pow_const k)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _), abs_pow])

private lemma integral_Ioc_rpow_mul_log {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ s in Ioc (0 : ℝ) t, s ^ (α - 1) * Real.log s =
      t ^ α * Real.log t / α - t ^ α / α ^ 2 := by
  have h1 : ∫ s in Ioc (0 : ℝ) 1, s ^ (α - 1) * Real.log s = -(1 / α ^ 2) := by
    have hval := Asymptotics.integral_Ioi_rpow_neg_sub_one_mul_log hα
    rw [integral_Ioi_one_eq_Ioo_rpow zero_lt_one,
      setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))] at hval
    have heq : (fun u : ℝ ↦ ((1 : ℝ) * u ^ (-(1 : ℝ) - 1)) *
        ((u ^ (-(1 : ℝ))) ^ (-α - 1) * Real.log (u ^ (-(1 : ℝ))))) =ᵐ[volume.restrict (Ioc 0 1)]
        fun u : ℝ ↦ -(u ^ (α - 1) * Real.log u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [one_mul, ← Real.rpow_mul hu.1.le, Real.rpow_neg_one, Real.log_inv]
      calc u ^ (-1 - 1 : ℝ) * (u ^ (-1 * (-α - 1)) * -Real.log u)
          = -((u ^ (-1 - 1 : ℝ) * u ^ (-1 * (-α - 1))) * Real.log u) := by ring
        _ = -(u ^ (α - 1) * Real.log u) := by rw [← Real.rpow_add hu.1]; congr 3; ring
    rw [setIntegral_congr_Ioc heq, integral_neg] at hval; linarith
  have hi_pow : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith))
  have hi_log : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.log u) (Ioc 0 1) volume := by
    simpa only [pow_one] using integrableOn_Ioc_zero_one_rpow_mul_log_pow (a := α - 1)
      (by linarith) 1
  have heq :
      (fun u : ℝ ↦ t * ((t * u) ^ (α - 1) * Real.log (t * u))) =ᵐ[volume.restrict (Ioc 0 1)]
      fun u : ℝ ↦ (t ^ α * Real.log t) * u ^ (α - 1) + t ^ α * (u ^ (α - 1) * Real.log u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.mul_rpow ht.le hu.1.le, Real.log_mul ht.ne' hu.1.ne']
    have hpow : t * t ^ (α - 1) = t ^ α := by
      calc t * t ^ (α - 1) = t ^ (1 : ℝ) * t ^ (α - 1) := by rw [Real.rpow_one]
        _ = t ^ α := by rw [← Real.rpow_add ht]; congr 1; ring
    calc t * (t ^ (α - 1) * u ^ (α - 1) * (Real.log t + Real.log u))
        = (t * t ^ (α - 1)) * u ^ (α - 1) * Real.log t +
            (t * t ^ (α - 1)) * u ^ (α - 1) * Real.log u := by ring
      _ = _ := by rw [hpow]; ring
  have hp_val : ∫ u in Ioc (0 : ℝ) 1, u ^ (α - 1) = 1 / α := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      _root_.integral_rpow (Or.inl (by linarith)),
      Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]; congr 1; ring
  rw [integral_Ioc_mul_left ht, setIntegral_congr_Ioc heq,
    integral_add (hi_pow.const_mul _) (hi_log.const_mul _),
    integral_const_mul, integral_const_mul, hp_val, h1]
  ring

private lemma integral_Ioc_rpow_mul_log_sq_one {α : ℝ} (hα : 0 < α) :
    ∫ s in Ioc (0 : ℝ) 1, s ^ (α - 1) * (Real.log s) ^ 2 = 2 / α ^ 3 := by
  let F : ℝ → ℝ := fun s ↦ s ^ α * ((Real.log s) ^ 2 / α - 2 * Real.log s / α ^ 2 + 2 / α ^ 3)
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (s ^ (α - 1) * (Real.log s) ^ 2) s := by
    intro s hs
    have hpow := Real.hasDerivAt_rpow_const (Or.inl hs.1.ne') (p := α)
    have hlog1 := Real.hasDerivAt_log hs.1.ne'
    have hlog2 : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ 2) (2 * Real.log s * s⁻¹) s := by
      convert hlog1.pow 2 using 1; ring
    have hs_pow : s ^ α = s ^ (α - 1) * s := by
      calc s ^ α = s ^ (α - 1) * s ^ (1 : ℝ) := by rw [← Real.rpow_add hs.1]; congr 1; ring
        _ = s ^ (α - 1) * s := by rw [Real.rpow_one]
    convert hpow.mul
      (((hlog2.div_const α).sub ((hlog1.const_mul 2).div_const (α ^ 2))).add_const (2 / α ^ 3))
      using 1
    dsimp only [Pi.sub_apply]
    rw [hs_pow]; field_simp [hα.ne', hs.1.ne']; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1) * (Real.log s) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_Ioc_zero_one_rpow_mul_log_pow (a := α - 1) (by linarith) 2)
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hpow0 : Tendsto (fun s : ℝ ↦ s ^ α) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuous_rpow_const hα.le).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by simp [Real.zero_rpow hα.ne'])
    have hlog2 : Tendsto (fun s : ℝ ↦ (Real.log s * s ^ (α / 2)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (_root_.tendsto_log_mul_rpow_nhdsGT_zero (half_pos hα)).pow 2
    have hcomb : Tendsto (fun s : ℝ ↦
        (Real.log s * s ^ (α / 2)) ^ 2 / α - 2 * (Real.log s * s ^ α) / α ^ 2 +
          2 * s ^ α / α ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hlog2.div_const α).sub
        (((_root_.tendsto_log_mul_rpow_nhdsGT_zero hα).const_mul 2).div_const (α ^ 2))).add
        ((hpow0.const_mul 2).div_const (α ^ 3))
    refine hcomb.congr' (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ ?_)
    dsimp only [F]
    have hsq : (s ^ (α / 2)) ^ 2 = s ^ α := by
      rw [← Real.rpow_natCast (s ^ (α / 2)) 2, ← Real.rpow_mul hs.le]; congr 1; ring
    rw [mul_pow, hsq]; ring
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) :=
    ((Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).mul
      ((((Real.continuousAt_log one_ne_zero).pow 2).div_const α).sub
        (((Real.continuousAt_log one_ne_zero).const_mul 2).div_const (α ^ 2)) |>.add
        continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint hlim0 hlim1,
    sub_zero]
  dsimp only [F]; simp

private lemma weighted_brownian_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {g : ℝ → ℝ} (hg_meas : Measurable g)
    {c : ℝ} (hc : 0 ≤ c) (hg_int : IntegrableOn (fun s : ℝ ↦ |g s| * √s) (Ioc 0 1) volume)
    (t : ℝ≥0) :
    Integrable (fun q : ℝ × Ω ↦ g q.1 * W (Real.toNNReal (c * q.1)) q.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod P) ∧
      Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal (c * s)) ω) P ∧
      ∫ ω, (∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal (c * s)) ω) ∂P = 0 ∧
      Integrable (fun ω ↦ (∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal (c * s)) ω) * W t ω) P ∧
      ∫ ω, (∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal (c * s)) ω) * W t ω ∂P =
        ∫ s in Ioc (0 : ℝ) 1, g s * min (c * s) (t : ℝ) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  let μs := volume.restrict (Ioc (0 : ℝ) 1); have : IsFiniteMeasure μs := ⟨by simp [μs]⟩
  have h1_int := integrable_weight_mul_brownian hW (μ := μs) hg_meas
    (φ := fun s : ℝ ↦ c * s) (measurable_const.mul measurable_id)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ mul_nonneg hc hs.1.le)
    (hg_int.const_mul √c)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
      rw [Real.sqrt_mul hc]; exact le_of_eq (by ring))
  have hI_mean : ∫ ω, (∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal (c * s)) ω) ∂P = 0 := by
    change ∫ ω, (∫ s, g s * W (Real.toNNReal (c * s)) ω ∂μs) ∂P = 0
    rw [← integral_prod_symm _ h1_int, integral_prod _ h1_int,
      show (fun s : ℝ ↦ ∫ ω, g s * W (Real.toNNReal (c * s)) ω ∂P) = fun _ ↦ 0 from
        funext fun s ↦ by rw [integral_const_mul, hPB.integral_eval, mul_zero], integral_zero]
  have hm_W1 := integrable_weight_mul_brownian_prod_eval hW (μ := μs) hg_meas
    (φ₁ := fun s : ℝ ↦ c * s) (measurable_const.mul measurable_id) measurable_const
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ mul_nonneg hc hs.1.le)
    (Eventually.of_forall fun _ ↦ t.coe_nonneg) (hg_int.const_mul (√c * √(t : ℝ)))
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
      rw [Real.sqrt_mul hc]; exact le_of_eq (by ring))
  have heq_w : (fun ω ↦ (∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal (c * s)) ω) * W t ω) =
      fun ω ↦ ∫ s in Ioc (0 : ℝ) 1,
        g s * W (Real.toNNReal (c * s)) ω * W (Real.toNNReal (t : ℝ)) ω :=
    funext fun ω ↦ by rw [Real.toNNReal_coe, integral_mul_const]
  have hI_W1 : ∫ ω, (∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal (c * s)) ω) * W t ω ∂P =
      ∫ s in Ioc (0 : ℝ) 1, g s * min (c * s) (t : ℝ) := by
    rw [heq_w]
    change ∫ ω, (∫ s, g s * W (Real.toNNReal (c * s)) ω * W (Real.toNNReal (t : ℝ)) ω ∂μs) ∂P = _
    rw [← integral_prod_symm _ hm_W1, integral_prod _ hm_W1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [show (fun ω ↦ g s * W (Real.toNNReal (c * s)) ω * W (Real.toNNReal (t : ℝ)) ω) =
        fun ω ↦ g s * (W (Real.toNNReal (c * s)) ω * W t ω) from
        funext fun ω ↦ by rw [Real.toNNReal_coe]; ring,
      integral_const_mul, integral_brownian_mul_eq_min hPB,
      Real.coe_toNNReal _ (mul_nonneg hc hs.1.le)]
  exact ⟨h1_int, h1_int.integral_prod_right, hI_mean,
    heq_w ▸ hm_W1.integral_prod_right, hI_W1⟩

private lemma weighted_brownian_integrable_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun s : ℝ ↦ |g s| * √s) (Ioc 0 1) volume) (t : ℝ≥0) :
    Integrable (fun q : ℝ × Ω ↦ g q.1 * W (Real.toNNReal q.1) q.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod P) ∧
      Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal s) ω) P ∧
      ∫ ω, (∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal s) ω) ∂P = 0 ∧
      Integrable (fun ω ↦ (∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal s) ω) * W t ω) P ∧
      ∫ ω, (∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal s) ω) * W t ω ∂P =
        ∫ s in Ioc (0 : ℝ) 1, g s * min s (t : ℝ) := by
  simpa only [one_mul] using weighted_brownian_integrable hW hg_meas zero_le_one hg_int t

private lemma weighted_brownian_prod_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {g₁ g₂ : ℝ → ℝ} (hg₁_meas : Measurable g₁)
    (hg₂_meas : Measurable g₂)
    (hg₁_int : IntegrableOn (fun s : ℝ ↦ |g₁ s| * √s) (Ioc 0 1) volume)
    (hg₂_int : IntegrableOn (fun t : ℝ ↦ |g₂ t| * √t) (Ioc 0 1) volume) :
    Integrable (fun q : (ℝ × ℝ) × Ω ↦
        (g₁ q.1.1 * W (Real.toNNReal q.1.1) q.2) * (g₂ q.1.2 * W (Real.toNNReal q.1.2) q.2))
      (((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))).prod P) ∧
      ∫ ω, (∫ s in Ioc (0 : ℝ) 1, g₁ s * W (Real.toNNReal s) ω) *
          (∫ t in Ioc (0 : ℝ) 1, g₂ t * W (Real.toNNReal t) ω) ∂P =
        (∫ t in Ioc (0 : ℝ) 1, g₂ t * ∫ s in Ioc (0 : ℝ) t, s * g₁ s) +
          ∫ s in Ioc (0 : ℝ) 1, g₁ s * ∫ t in Ioc (0 : ℝ) s, t * g₂ t := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  let μs : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μs := ⟨by simp [μs]⟩
  have hμp : μs.prod μs = volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :=
    Measure.prod_restrict _ _
  let F : (ℝ × ℝ) × Ω → ℝ := fun q ↦
    (g₁ q.1.1 * W (Real.toNNReal q.1.1) q.2) * (g₂ q.1.2 * W (Real.toNNReal q.1.2) q.2)
  have hmem_p : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hp1_nn : ∀ᵐ p ∂(μs.prod μs), 0 ≤ p.1 := hμp ▸ hmem_p.mono fun p hp ↦ hp.1.1.le
  have hp2_nn : ∀ᵐ p ∂(μs.prod μs), 0 ≤ p.2 := hμp ▸ hmem_p.mono fun p hp ↦ hp.2.1.le
  have hF_int : Integrable F ((μs.prod μs).prod P) := by
    have h0 := integrable_weight_mul_brownian_prod_eval hW (μ := μs.prod μs)
      (f := fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2)
      ((hg₁_meas.comp measurable_fst).mul (hg₂_meas.comp measurable_snd))
      measurable_fst measurable_snd hp1_nn hp2_nn (hg₁_int.mul_prod hg₂_int)
      (Eventually.of_forall fun p ↦ by rw [abs_mul]; exact le_of_eq (by ring))
    exact h0.congr (Eventually.of_forall fun q ↦ by dsimp only [F]; ring)
  have h1_int := (weighted_brownian_integrable_one hW hg₁_meas hg₁_int 1).1
  have h2_int := (weighted_brownian_integrable_one hW hg₂_meas hg₂_int 1).1
  have heq_prod : (fun ω ↦ (∫ s in Ioc (0 : ℝ) 1, g₁ s * W (Real.toNNReal s) ω) *
      (∫ t in Ioc (0 : ℝ) 1, g₂ t * W (Real.toNNReal t) ω)) =ᵐ[P]
      fun ω ↦ ∫ p : ℝ × ℝ, F (p, ω) ∂(μs.prod μs) := by
    filter_upwards [h1_int.prod_left_ae, h2_int.prod_left_ae] with ω _ _
    simpa only [F] using (integral_prod_mul (μ := μs) (ν := μs)
      (fun s ↦ g₁ s * W (Real.toNNReal s) ω) (fun t ↦ g₂ t * W (Real.toNNReal t) ω)).symm
  have hF_ae : (fun p : ℝ × ℝ ↦ ∫ ω, F (p, ω) ∂P) =ᵐ[μs.prod μs]
      fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 * min p.1 p.2 := by
    rw [hμp]; refine hmem_p.mono fun p hp ↦ ?_
    have heq : (fun ω ↦ F (p, ω)) =
        fun ω ↦ (g₁ p.1 * g₂ p.2) * (W (Real.toNNReal p.1) ω * W (Real.toNNReal p.2) ω) :=
      funext fun ω ↦ by dsimp only [F]; ring
    dsimp only; rw [heq, integral_const_mul, integral_brownian_mul_eq_min hPB,
      Real.coe_toNNReal _ hp.1.1.le, Real.coe_toNNReal _ hp.2.1.le]
  have hK_int : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 * min p.1 p.2) (μs.prod μs) :=
    hF_int.integral_prod_left.congr hF_ae
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let K₁ : ℝ × ℝ → ℝ := S₁.indicator (fun p ↦ g₁ p.1 * g₂ p.2 * min p.1 p.2)
  let K₂ : ℝ × ℝ → ℝ := S₂.indicator (fun p ↦ g₁ p.1 * g₂ p.2 * min p.1 p.2)
  have hK₁_int : Integrable K₁ (μs.prod μs) :=
    hK_int.indicator (isClosed_le continuous_fst continuous_snd).measurableSet
  have hK₂_int : Integrable K₂ (μs.prod μs) :=
    hK_int.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hK_split : (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 * min p.1 p.2) = fun p ↦ K₁ p + K₂ p := by
    ext p; by_cases h : p.1 ≤ p.2
    · simp [K₁, K₂, S₁, S₂, h, not_lt.mpr h]
    · simp [K₁, K₂, S₁, S₂, h, lt_of_not_ge h]
  have hI₁ : ∫ p : ℝ × ℝ, K₁ p ∂(μs.prod μs) =
      ∫ t in Ioc (0 : ℝ) 1, g₂ t * ∫ s in Ioc (0 : ℝ) t, s * g₁ s := by
    rw [integral_prod_symm _ hK₁_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have heq_s : EqOn (fun s : ℝ ↦ K₁ (s, t))
        ((Ioc (0 : ℝ) t).indicator (fun s ↦ g₂ t * (s * g₁ s))) (Ioc 0 1) := fun s hs ↦ by
      dsimp only [K₁, S₁]; by_cases hst : s ≤ t
      · rw [Set.indicator_of_mem hst,
          Set.indicator_of_mem (show s ∈ Ioc (0 : ℝ) t from ⟨hs.1, hst⟩), min_eq_left hst]; ring
      · rw [Set.indicator_of_notMem hst,
          Set.indicator_of_notMem (show s ∉ Ioc (0 : ℝ) t from fun h ↦ hst h.2)]
    rw [setIntegral_congr_fun measurableSet_Ioc heq_s, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_right ht.2), integral_const_mul]
  have hI₂ : ∫ p : ℝ × ℝ, K₂ p ∂(μs.prod μs) =
      ∫ s in Ioc (0 : ℝ) 1, g₁ s * ∫ t in Ioc (0 : ℝ) s, t * g₂ t := by
    rw [integral_prod _ hK₂_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have heq_t : EqOn (fun t : ℝ ↦ K₂ (s, t))
        ((Ioo (0 : ℝ) s).indicator (fun t ↦ g₁ s * (t * g₂ t))) (Ioc 0 1) := fun t ht ↦ by
      dsimp only [K₂, S₂]; by_cases hts : t < s
      · rw [Set.indicator_of_mem hts,
          Set.indicator_of_mem (show t ∈ Ioo (0 : ℝ) s from ⟨ht.1, hts⟩),
          min_eq_right hts.le]; ring
      · rw [Set.indicator_of_notMem hts,
          Set.indicator_of_notMem (show t ∉ Ioo (0 : ℝ) s from fun h ↦ hts h.2)]
    rw [setIntegral_congr_fun measurableSet_Ioc heq_t, setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hs.2)),
      setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := s)), integral_const_mul]
  rw [integral_congr_ae heq_prod, ← integral_prod_symm _ hF_int, integral_prod _ hF_int,
    integral_congr_ae hF_ae, hK_split, integral_add hK₁_int hK₂_int, hI₁, hI₂]
  exact ⟨hF_int, rfl⟩

private lemma weighted_brownian_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun s : ℝ ↦ |g s| * √s) (Ioc 0 1) volume) :
    MemLp (fun ω ↦ ∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal s) ω) 2 P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let μs : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have h_base := weighted_brownian_integrable_one hW hg_meas hg_int 1
  have h_prod := (weighted_brownian_prod_moments hW hg_meas hg_meas hg_int hg_int).1
  rw [memLp_two_iff_integrable_sq h_base.2.1.aestronglyMeasurable]
  have heq_sq : (fun ω ↦ (∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal s) ω) ^ 2) =ᵐ[P]
      fun ω ↦ ∫ p : ℝ × ℝ,
        (g p.1 * W (Real.toNNReal p.1) ω) * (g p.2 * W (Real.toNNReal p.2) ω) ∂(μs.prod μs) := by
    filter_upwards [h_base.1.prod_left_ae] with ω _
    rw [pow_two, ← integral_prod_mul (μ := μs) (ν := μs)
      (fun s ↦ g s * W (Real.toNNReal s) ω) (fun t ↦ g t * W (Real.toNNReal t) ω)]
  exact h_prod.integral_prod_right.congr heq_sq.symm

/-! ### 5. Mean, Second Moment, Variance, and Non-Constancy -/

private lemma limitingGaussianTarget_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : γ₁ < γ₂) :
    let γ := harmonicTailIndex γ₁ γ₂
    let ρ := 1 - γ / γ₂
    1 / 2 < ρ ∧
      IntegrableOn (fun s : ℝ ↦ |s ^ (ρ - 2)| * √s) (Ioc 0 1) volume ∧
      IntegrableOn (fun s : ℝ ↦ |s ^ (ρ - 2) * Real.log s| * √s) (Ioc 0 1) volume ∧
      (limitingGaussianTarget γ₁ γ₂ W =ᵐ[P] fun ω ↦
        -γ * W 1 ω + (γ / (γ₁ + γ₂)) *
          ((γ₂ - γ₁) * (∫ s in Ioc (0 : ℝ) 1, s ^ (ρ - 2) * W (Real.toNNReal s) ω) -
            γ * (∫ s in Ioc (0 : ℝ) 1,
              (s ^ (ρ - 2) * Real.log s) * W (Real.toNNReal s) ω))) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  set γ := harmonicTailIndex γ₁ γ₂
  set ρ := 1 - γ / γ₂
  have hγ₂_pos : 0 < γ₂ := hγ₁.trans hγ₂
  have hsum_pos : 0 < γ₁ + γ₂ := add_pos hγ₁ hγ₂_pos
  have hρ_gt : 1 / 2 < ρ := by
    rw [show ρ = γ₂ / (γ₁ + γ₂) from one_sub_harmonicTailIndex_div_snd hγ₂_pos.ne' hsum_pos.ne',
      lt_div_iff₀ hsum_pos]; linarith
  have hg₁_int : IntegrableOn (fun s : ℝ ↦ |s ^ (ρ - 2)| * √s) (Ioc 0 1) volume := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := ρ - 3 / 2) (by linarith))).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    dsimp only; rw [abs_of_pos (Real.rpow_pos_of_pos hs.1 _), Real.sqrt_eq_rpow,
      ← Real.rpow_add hs.1]; congr 1; ring
  have hg₂_int : IntegrableOn (fun s : ℝ ↦ |s ^ (ρ - 2) * Real.log s| * √s) (Ioc 0 1) volume := by
    refine (integrableOn_Ioc_zero_one_rpow_mul_abs_log_pow (a := ρ - 3 / 2)
      (by linarith) 1).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    dsimp only; rw [pow_one, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _), Real.sqrt_eq_rpow]
    rw [show s ^ (ρ - 3 / 2) * |Real.log s| = s ^ (ρ - 2) * |Real.log s| * s ^ (1 / 2 : ℝ) by
      rw [mul_right_comm, ← Real.rpow_add hs.1]; congr 2; ring]
  have hW1 := (weighted_brownian_integrable_one hW (g := fun s : ℝ ↦ s ^ (ρ - 2))
    (measurable_id.pow_const _) hg₁_int 1).1
  have hW2 := (weighted_brownian_integrable_one hW (g := fun s : ℝ ↦ s ^ (ρ - 2) * Real.log s)
    ((measurable_id.pow_const _).mul Real.measurable_log) hg₂_int 1).1
  refine ⟨hρ_gt, hg₁_int, hg₂_int, ?_⟩
  filter_upwards [hW1.prod_left_ae, hW2.prod_left_ae] with ω h1 h2
  rw [limitingGaussianTarget_apply]
  have heq : (fun s : ℝ ↦
      (γ₂ - γ₁ - γ * Real.log s) * s ^ (-γ / γ₂ - 1) * W (Real.toNNReal s) ω) =
      fun s : ℝ ↦ (γ₂ - γ₁) * (s ^ (ρ - 2) * W (Real.toNNReal s) ω) -
        γ * ((s ^ (ρ - 2) * Real.log s) * W (Real.toNNReal s) ω) := by
    ext s; dsimp only [ρ]; rw [show -γ / γ₂ - 1 = 1 - γ / γ₂ - 2 by ring]; ring
  dsimp only [γ] at heq ⊢
  rw [heq, integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]

/-- For $0 < \gamma_1 < \gamma_2$ and `IsBrownianReal W P`, `limitingGaussianTarget` belongs to
$L^2(\mathbf{P})$. -/
theorem memLp_limitingGaussianTarget_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ}
    (hW : IsBrownianReal W P) (hγ₁ : 0 < γ₁) (hγ₂ : γ₁ < γ₂) :
    MemLp (limitingGaussianTarget γ₁ γ₂ W) 2 P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨_, hg₁_int, hg₂_int, h_ae_eq⟩ := limitingGaussianTarget_decomp hW hγ₁ hγ₂
  have hΔ₁ := weighted_brownian_memLp_two hW
    (g := fun s : ℝ ↦ s ^ (1 - harmonicTailIndex γ₁ γ₂ / γ₂ - 2))
    (measurable_id.pow_const _) hg₁_int
  have hΔ₂ := weighted_brownian_memLp_two hW
    (g := fun s : ℝ ↦ s ^ (1 - harmonicTailIndex γ₁ γ₂ / γ₂ - 2) * Real.log s)
    ((measurable_id.pow_const _).mul Real.measurable_log) hg₂_int
  have hΔ₃ := (hW.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
  exact ((hΔ₃.const_mul _).add (((hΔ₁.const_mul _).sub (hΔ₂.const_mul _)).const_mul _)).ae_eq
    h_ae_eq.symm

/-- For $0 < \gamma_1 < \gamma_2$ and `IsBrownianReal W P`, `limitingGaussianTarget` has mean
$0$. -/
theorem integral_limitingGaussianTarget {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ}
    (hW : IsBrownianReal W P) (hγ₁ : 0 < γ₁) (hγ₂ : γ₁ < γ₂) :
    ∫ ω, limitingGaussianTarget γ₁ γ₂ W ω ∂P = 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  obtain ⟨_, hg₁_int, hg₂_int, h_ae_eq⟩ := limitingGaussianTarget_decomp hW hγ₁ hγ₂
  have hW1 := weighted_brownian_integrable_one hW
    (g := fun s : ℝ ↦ s ^ (1 - harmonicTailIndex γ₁ γ₂ / γ₂ - 2))
    (measurable_id.pow_const _) hg₁_int 1
  have hW2 := weighted_brownian_integrable_one hW
    (g := fun s : ℝ ↦ s ^ (1 - harmonicTailIndex γ₁ γ₂ / γ₂ - 2) * Real.log s)
    ((measurable_id.pow_const _).mul Real.measurable_log) hg₂_int 1
  rw [integral_congr_ae h_ae_eq,
    integral_add ((hPB.integrable_eval 1).const_mul _)
      ((integrable_sub_fun (hW1.2.1.const_mul _) (hW2.2.1.const_mul _)).const_mul _),
    integral_const_mul, hPB.integral_eval, mul_zero, zero_add, integral_const_mul,
    integral_sub (hW1.2.1.const_mul _) (hW2.2.1.const_mul _), integral_const_mul,
    integral_const_mul, hW1.2.2.1, hW2.2.2.1]
  ring

/-- Exact second moment of `limitingGaussianTarget` (Corollary 1, `main.tex:1419-1450`):
for $0 < \gamma_1 < \gamma_2$ and `IsBrownianReal W P`,
$\mathbf{E}[(\text{limitingGaussianTarget})^2] = \sigma^2$. -/
theorem integral_sq_limitingGaussianTarget {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ}
    (hW : IsBrownianReal W P) (hγ₁ : 0 < γ₁) (hγ₂ : γ₁ < γ₂) :
    ∫ ω, (limitingGaussianTarget γ₁ γ₂ W ω) ^ 2 ∂P = asymptoticVariance γ₁ γ₂ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  set γ := harmonicTailIndex γ₁ γ₂; set ρ := 1 - γ / γ₂
  have hγ₂_pos := hγ₁.trans hγ₂; have hsum_pos := add_pos hγ₁ hγ₂_pos
  obtain ⟨hρ_gt, hg₁_int, hg₂_int, h_ae_eq⟩ := limitingGaussianTarget_decomp hW hγ₁ hγ₂
  have hρ_pos : 0 < ρ := by linarith
  have h2ρ_pos : 0 < 2 * ρ - 1 := by linarith
  let g₁ : ℝ → ℝ := fun s ↦ s ^ (ρ - 2); let g₂ : ℝ → ℝ := fun s ↦ s ^ (ρ - 2) * Real.log s
  have hg₁_meas : Measurable g₁ := measurable_id.pow_const _
  have hg₂_meas : Measurable g₂ := (measurable_id.pow_const _).mul Real.measurable_log
  let Δ₁ : Ω → ℝ := fun ω ↦ ∫ s in Ioc (0 : ℝ) 1, g₁ s * W (Real.toNNReal s) ω
  let Δ₂ : Ω → ℝ := fun ω ↦ ∫ s in Ioc (0 : ℝ) 1, g₂ s * W (Real.toNNReal s) ω
  let Δ₃ : Ω → ℝ := W 1
  have hW1 := weighted_brownian_integrable_one hW hg₁_meas hg₁_int 1
  have hW2 := weighted_brownian_integrable_one hW hg₂_meas hg₂_int 1
  have hΔ₁_L2 := weighted_brownian_memLp_two hW hg₁_meas hg₁_int
  have hΔ₂_L2 := weighted_brownian_memLp_two hW hg₂_meas hg₂_int
  have hΔ₃_L2 := (hPB.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
  have hpow_2ρ : ∀ s : ℝ, 0 < s → s ^ (ρ - 2) * s ^ ρ = s ^ (2 * ρ - 2) := fun s hs ↦ by
    rw [← Real.rpow_add hs]; congr 1; ring
  have h_in₁ : ∀ t : ℝ, 0 < t → ∫ s in Ioc (0 : ℝ) t, s * g₁ s = t ^ ρ / ρ := fun t ht ↦ by
    have heq : (fun s : ℝ ↦ s * g₁ s) =ᵐ[volume.restrict (Ioc 0 t)] fun s : ℝ ↦ s ^ (ρ - 1) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only [g₁]
        rw [show s * s ^ (ρ - 2) = s ^ (1 : ℝ) * s ^ (ρ - 2) by rw [Real.rpow_one],
          ← Real.rpow_add hs.1]; congr 1; ring
    rw [setIntegral_congr_Ioc heq, ← intervalIntegral.integral_of_le ht.le,
      _root_.integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hρ_pos.ne', sub_zero]
  have h_in₂ : ∀ t : ℝ, 0 < t →
      ∫ s in Ioc (0 : ℝ) t, s * g₂ s = t ^ ρ * Real.log t / ρ - t ^ ρ / ρ ^ 2 := fun t ht ↦ by
    have heq : (fun s : ℝ ↦ s * g₂ s) =ᵐ[volume.restrict (Ioc 0 t)]
        fun s : ℝ ↦ s ^ (ρ - 1) * Real.log s :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only [g₂]; rw [← mul_assoc,
          show s * s ^ (ρ - 2) = s ^ (1 : ℝ) * s ^ (ρ - 2) by rw [Real.rpow_one],
          ← Real.rpow_add hs.1, show (1 : ℝ) + (ρ - 2) = ρ - 1 by ring]
    rw [setIntegral_congr_Ioc heq]; exact integral_Ioc_rpow_mul_log hρ_pos ht
  have h_p0 : ∫ t in Ioc (0 : ℝ) 1, t ^ (2 * ρ - 2) = 1 / (2 * ρ - 1) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      _root_.integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by linarith), sub_zero]; congr 1; ring
  have h_p1 : ∫ t in Ioc (0 : ℝ) 1, t ^ (2 * ρ - 2) * Real.log t = -1 / (2 * ρ - 1) ^ 2 := by
    rw [show (2 * ρ - 2 : ℝ) = (2 * ρ - 1) - 1 by ring,
      integral_Ioc_rpow_mul_log h2ρ_pos zero_lt_one, Real.one_rpow, Real.log_one]; ring
  have h_p2 : ∫ t in Ioc (0 : ℝ) 1, t ^ (2 * ρ - 2) * (Real.log t) ^ 2 = 2 / (2 * ρ - 1) ^ 3 := by
    rw [show (2 * ρ - 2 : ℝ) = (2 * ρ - 1) - 1 by ring]
    exact integral_Ioc_rpow_mul_log_sq_one h2ρ_pos
  have hint_p0 : IntegrableOn (fun t : ℝ ↦ t ^ (2 * ρ - 2)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith))
  have hint_p1 : IntegrableOn (fun t : ℝ ↦ t ^ (2 * ρ - 2) * Real.log t) (Ioc 0 1) volume := by
    simpa only [pow_one] using integrableOn_Ioc_zero_one_rpow_mul_log_pow (a := 2 * ρ - 2)
      (by linarith) 1
  have hint_p2 :
      IntegrableOn (fun t : ℝ ↦ t ^ (2 * ρ - 2) * (Real.log t) ^ 2) (Ioc 0 1) volume :=
    integrableOn_Ioc_zero_one_rpow_mul_log_pow (a := 2 * ρ - 2) (by linarith) 2
  have hE11 : ∫ ω, Δ₁ ω * Δ₁ ω ∂P = 2 / (ρ * (2 * ρ - 1)) := by
    rw [(weighted_brownian_prod_moments hW hg₁_meas hg₁_meas hg₁_int hg₁_int).2, ← two_mul]
    have hcongr : (fun t : ℝ ↦ g₁ t * ∫ s in Ioc (0 : ℝ) t, s * g₁ s) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) 1)] fun t : ℝ ↦ ρ⁻¹ * t ^ (2 * ρ - 2) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        dsimp only; rw [h_in₁ t ht.1]; dsimp only [g₁]; rw [← hpow_2ρ t ht.1]; ring
    rw [setIntegral_congr_Ioc hcongr, integral_const_mul, h_p0]
    field_simp [hρ_pos.ne', h2ρ_pos.ne']
  have hE12 : ∫ ω, Δ₁ ω * Δ₂ ω ∂P = (1 - 4 * ρ) / (ρ ^ 2 * (2 * ρ - 1) ^ 2) := by
    rw [(weighted_brownian_prod_moments hW hg₁_meas hg₂_meas hg₁_int hg₂_int).2]
    have hcA : (fun t : ℝ ↦ g₂ t * ∫ s in Ioc (0 : ℝ) t, s * g₁ s) =ᵐ[volume.restrict (Ioc 0 1)]
        fun t : ℝ ↦ ρ⁻¹ * (t ^ (2 * ρ - 2) * Real.log t) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        dsimp only; rw [h_in₁ t ht.1]; dsimp only [g₂]; rw [← hpow_2ρ t ht.1]; ring
    have hcB : (fun s : ℝ ↦ g₁ s * ∫ t in Ioc (0 : ℝ) s, t * g₂ t) =ᵐ[volume.restrict (Ioc 0 1)]
        fun s : ℝ ↦ ρ⁻¹ * (s ^ (2 * ρ - 2) * Real.log s) - (ρ ^ 2)⁻¹ * s ^ (2 * ρ - 2) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only; rw [h_in₂ s hs.1]; dsimp only [g₁]; rw [← hpow_2ρ s hs.1]; ring
    rw [setIntegral_congr_Ioc hcA, setIntegral_congr_Ioc hcB,
      integral_sub (hint_p1.const_mul _) (hint_p0.const_mul _),
      integral_const_mul, integral_const_mul, h_p1, h_p0]
    field_simp [hρ_pos.ne', h2ρ_pos.ne']; ring
  have hE22 : ∫ ω, Δ₂ ω * Δ₂ ω ∂P = 2 * (4 * ρ - 1) / (ρ ^ 2 * (2 * ρ - 1) ^ 3) := by
    rw [(weighted_brownian_prod_moments hW hg₂_meas hg₂_meas hg₂_int hg₂_int).2, ← two_mul]
    have hc : (fun t : ℝ ↦ g₂ t * ∫ s in Ioc (0 : ℝ) t, s * g₂ s) =ᵐ[volume.restrict (Ioc 0 1)]
        fun t : ℝ ↦ ρ⁻¹ * (t ^ (2 * ρ - 2) * (Real.log t) ^ 2) -
          (ρ ^ 2)⁻¹ * (t ^ (2 * ρ - 2) * Real.log t) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        dsimp only; rw [h_in₂ t ht.1]; dsimp only [g₂]; rw [← hpow_2ρ t ht.1]; ring
    rw [setIntegral_congr_Ioc hc, integral_sub (hint_p2.const_mul _) (hint_p1.const_mul _),
      integral_const_mul, integral_const_mul, h_p2, h_p1]
    field_simp [hρ_pos.ne', h2ρ_pos.ne']; ring
  have hE33 : ∫ ω, Δ₃ ω * Δ₃ ω ∂P = 1 := by
    simpa [Δ₃, min_self] using integral_brownian_mul_eq_min hPB 1 1
  have hE13 : ∫ ω, Δ₁ ω * Δ₃ ω ∂P = 1 / ρ := by
    have hm : (fun s : ℝ ↦ g₁ s * min s ((1 : ℝ≥0) : ℝ)) =ᵐ[volume.restrict (Ioc 0 1)]
        fun s : ℝ ↦ s * g₁ s :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ by
        dsimp only; rw [NNReal.coe_one, min_eq_left hs.2, mul_comm]
    change ∫ ω, Δ₁ ω * W 1 ω ∂P = 1 / ρ
    rw [hW1.2.2.2.2, setIntegral_congr_Ioc hm]
    exact (h_in₁ 1 zero_lt_one).trans (by rw [Real.one_rpow])
  have hE23 : ∫ ω, Δ₂ ω * Δ₃ ω ∂P = -1 / ρ ^ 2 := by
    have hm : (fun s : ℝ ↦ g₂ s * min s ((1 : ℝ≥0) : ℝ)) =ᵐ[volume.restrict (Ioc 0 1)]
        fun s : ℝ ↦ s * g₂ s :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ by
        dsimp only; rw [NNReal.coe_one, min_eq_left hs.2, mul_comm]
    change ∫ ω, Δ₂ ω * W 1 ω ∂P = -1 / ρ ^ 2
    rw [hW2.2.2.2.2, setIntegral_congr_Ioc hm]
    exact (h_in₂ 1 zero_lt_one).trans (by rw [Real.one_rpow, Real.log_one]; ring)
  let a : ℝ := (γ₂ - γ₁) / (γ₁ + γ₂); let b : ℝ := -γ / (γ₁ + γ₂)
  have h_ae_sq : (fun ω ↦ (limitingGaussianTarget γ₁ γ₂ W ω) ^ 2) =ᵐ[P] fun ω ↦
      (γ ^ 2 * a ^ 2) * (Δ₁ ω * Δ₁ ω) + (γ ^ 2 * b ^ 2) * (Δ₂ ω * Δ₂ ω) +
        (γ ^ 2) * (Δ₃ ω * Δ₃ ω) + (2 * γ ^ 2 * a * b) * (Δ₁ ω * Δ₂ ω) +
        (-2 * γ ^ 2 * a) * (Δ₁ ω * Δ₃ ω) + (-2 * γ ^ 2 * b) * (Δ₂ ω * Δ₃ ω) :=
    h_ae_eq.mono fun ω hω ↦ by
      dsimp only; rw [hω]; dsimp only [a, b, Δ₁, Δ₂, Δ₃, g₁, g₂, ρ, γ]; ring
  have hL2mul : ∀ {X Y : Ω → ℝ}, MemLp X 2 P → MemLp Y 2 P → ∀ c : ℝ,
      Integrable (fun ω ↦ c * (X ω * Y ω)) P := fun hX hY c ↦ (hX.integrable_mul hY).const_mul c
  have hi11 := hL2mul hΔ₁_L2 hΔ₁_L2 (γ ^ 2 * a ^ 2); have hi33 := hL2mul hΔ₃_L2 hΔ₃_L2 (γ ^ 2)
  have hi22 := hL2mul hΔ₂_L2 hΔ₂_L2 (γ ^ 2 * b ^ 2)
  have hi12 := hL2mul hΔ₁_L2 hΔ₂_L2 (2 * γ ^ 2 * a * b)
  have hi13 := hL2mul hΔ₁_L2 hΔ₃_L2 (-2 * γ ^ 2 * a)
  have hi23 := hL2mul hΔ₂_L2 hΔ₃_L2 (-2 * γ ^ 2 * b)
  have h12 := integrable_add_fun hi11 hi22; have h123 := integrable_add_fun h12 hi33
  have h1234 := integrable_add_fun h123 hi12; have h12345 := integrable_add_fun h1234 hi13
  rw [integral_congr_ae h_ae_sq, integral_add h12345 hi23, integral_add h1234 hi13,
    integral_add h123 hi12, integral_add h12 hi33, integral_add hi11 hi22,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hE11, hE22, hE33, hE12, hE13, hE23, asymptoticVariance_apply]
  have h1_sub : 1 - γ₁ / γ₂ = (γ₂ - γ₁) / γ₂ := by field_simp [hγ₂_pos.ne']
  have hρ_eq : ρ = γ₂ / (γ₁ + γ₂) := one_sub_harmonicTailIndex_div_snd hγ₂_pos.ne' hsum_pos.ne'
  have h2ρ_eq : 2 * ρ - 1 = (γ₂ - γ₁) / (γ₁ + γ₂) := by
    rw [hρ_eq]; field_simp [hsum_pos.ne']; ring
  have hdiff : γ₂ - γ₁ ≠ 0 := (sub_pos.mpr hγ₂).ne'
  dsimp only [a, b]; rw [h2ρ_eq, hρ_eq, h1_sub]; dsimp only [γ]; rw [harmonicTailIndex_apply]
  field_simp [hγ₁.ne', hγ₂_pos.ne', hsum_pos.ne', hdiff]; ring

/-- For $0 < \gamma_1 < \gamma_2$ and `IsBrownianReal W P`, the variance of
`limitingGaussianTarget` equals `asymptoticVariance γ₁ γ₂`. -/
theorem variance_limitingGaussianTarget {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ}
    (hW : IsBrownianReal W P) (hγ₁ : 0 < γ₁) (hγ₂ : γ₁ < γ₂) :
    Var[limitingGaussianTarget γ₁ γ₂ W; P] = asymptoticVariance γ₁ γ₂ := by
  have hL2 := memLp_limitingGaussianTarget_two hW hγ₁ hγ₂
  rw [variance_of_integral_eq_zero hL2.aestronglyMeasurable.aemeasurable
    (integral_limitingGaussianTarget hW hγ₁ hγ₂)]
  exact integral_sq_limitingGaussianTarget hW hγ₁ hγ₂

/-- Non-constancy of `limitingGaussianTarget`: for $0 < \gamma_1 < \gamma_2$ and
`IsBrownianReal W P`, `limitingGaussianTarget` is not $\mathbf{P}$-almost surely constant. -/
theorem not_ae_const_limitingGaussianTarget {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ : ℝ}
    (hW : IsBrownianReal W P) (hγ₁ : 0 < γ₁) (hγ₂ : γ₁ < γ₂) :
    ∀ c : ℝ, ¬ (limitingGaussianTarget γ₁ γ₂ W =ᵐ[P] fun _ ↦ c) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  intro c hc
  have hvar0 : Var[limitingGaussianTarget γ₁ γ₂ W; P] = 0 := by
    rw [variance_congr hc, variance_eq_sub (memLp_const c)]; simp [integral_const]
  have hpos := asymptoticVariance_pos hγ₁ hγ₂
  rw [← variance_limitingGaussianTarget hW hγ₁ hγ₂, hvar0] at hpos
  exact lt_irrefl 0 hpos

/-- Non-constancy of `limitingGaussianProcess`: for $0 < \gamma_1 < \gamma_2$, $x > 1$, and
`IsBrownianReal W P`, `limitingGaussianProcess γ₁ γ₂ W x` is not $\mathbf{P}$-almost surely
constant. -/
theorem not_ae_const_limitingGaussianProcess_of_one_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {γ₁ γ₂ x : ℝ}
    (hW : IsBrownianReal W P) (hγ₁ : 0 < γ₁) (hγ₂ : γ₁ < γ₂) (hx : 1 < x) :
    ∀ c : ℝ, ¬ (limitingGaussianProcess γ₁ γ₂ W x =ᵐ[P] fun _ ↦ c) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hPB := hW.toIsPreBrownianReal
  set γ := harmonicTailIndex γ₁ γ₂
  have hγ₂_pos := hγ₁.trans hγ₂; have hγ_pos := harmonicTailIndex_pos hγ₁ hγ₂_pos
  have hsum_pos := add_pos hγ₁ hγ₂_pos; have hx_pos := zero_lt_one.trans hx
  set u₀ : ℝ := x ^ (-γ⁻¹); have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos hx_pos _
  have hu₀_lt := Real.rpow_lt_one_of_one_lt_of_neg hx (neg_lt_zero.mpr (inv_pos.mpr hγ_pos))
  let t₀ : ℝ≥0 := Real.toNNReal u₀
  have ht₀_val : (t₀ : ℝ) = u₀ := Real.coe_toNNReal _ hu₀_pos.le
  let Z : Ω → ℝ := fun ω ↦ W 1 ω - W t₀ ω
  have hZ_L2 := ((hPB.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two).sub
    ((hPB.isGaussianProcess.hasGaussianLaw_eval t₀).memLp_two)
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    rw [integral_sub (hPB.integrable_eval 1) (hPB.integrable_eval t₀),
      hPB.integral_eval, hPB.integral_eval, sub_self]
  have hγ_div_lt : γ / γ₂ < 1 / 2 := by
    rw [harmonicTailIndex_div_snd hγ₂_pos.ne', div_lt_div_iff₀ hsum_pos two_pos]; linarith
  let g : ℝ → ℝ := fun s ↦ s ^ (-γ / γ₂ - 1)
  have hg_meas : Measurable g := measurable_id.pow_const _
  have hg_int : IntegrableOn (fun s : ℝ ↦ |g s| * √s) (Ioc 0 1) volume := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := 1 / 2 - γ / γ₂ - 1) (by linarith))).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    dsimp only [g]; rw [abs_of_pos (Real.rpow_pos_of_pos hs.1 _), Real.sqrt_eq_rpow,
      ← Real.rpow_add hs.1]; congr 1; ring
  have hU1 := weighted_brownian_integrable hW hg_meas hu₀_pos.le hg_int 1
  have hUt := weighted_brownian_integrable hW hg_meas hu₀_pos.le hg_int t₀
  have hS1 := weighted_brownian_integrable_one hW hg_meas hg_int 1
  have hSt := weighted_brownian_integrable_one hW hg_meas hg_int t₀
  let I₁ : Ω → ℝ := fun ω ↦ ∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal (u₀ * s)) ω
  let I₂ : Ω → ℝ := fun ω ↦ ∫ s in Ioc (0 : ℝ) 1, g s * W (Real.toNNReal s) ω
  have h_ae_lgp : limitingGaussianProcess γ₁ γ₂ W x =ᵐ[P] fun ω ↦
      ((γ / γ₁) * x ^ (-γ₁⁻¹)) * (x ^ γ⁻¹ * W t₀ ω - W 1 ω) +
        ((γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹)) * (x ^ γ⁻¹ * I₁ ω - I₂ ω) := by
    filter_upwards [hU1.1.prod_left_ae, hS1.1.prod_left_ae] with ω h1 h2
    rw [limitingGaussianProcess_apply]
    have hsplit : ∫ s in Ioc (0 : ℝ) 1, s ^ (-γ / γ₂ - 1) *
        (x ^ γ⁻¹ * W (Real.toNNReal (u₀ * s)) ω - W (Real.toNNReal s) ω) =
        x ^ γ⁻¹ * I₁ ω - I₂ ω := by
      have heq : (fun s : ℝ ↦ s ^ (-γ / γ₂ - 1) *
          (x ^ γ⁻¹ * W (Real.toNNReal (u₀ * s)) ω - W (Real.toNNReal s) ω)) =
          fun s : ℝ ↦ x ^ γ⁻¹ * (g s * W (Real.toNNReal (u₀ * s)) ω) -
            (g s * W (Real.toNNReal s) ω) := funext fun s ↦ by dsimp only [g]; ring
      rw [heq, integral_sub (h1.const_mul _) h2, integral_const_mul]
    dsimp only [γ, t₀, u₀] at hsplit ⊢; rw [hsplit]
  have h_mul_Z : ∀ {X : Ω → ℝ}, Integrable (fun ω ↦ X ω * W 1 ω) P →
      Integrable (fun ω ↦ X ω * W t₀ ω) P → Integrable (fun ω ↦ X ω * Z ω) P ∧
        ∫ ω, X ω * Z ω ∂P = ∫ ω, X ω * W 1 ω ∂P - ∫ ω, X ω * W t₀ ω ∂P := fun {X} h1 ht ↦
    have heq : (fun ω ↦ X ω * Z ω) = fun ω ↦ X ω * W 1 ω - X ω * W t₀ ω :=
      funext fun ω ↦ by dsimp only [Z]; ring
    ⟨heq.symm ▸ integrable_sub_fun h1 ht, by rw [heq, integral_sub h1 ht]⟩
  have h_WZ_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ W t ω * Z ω) P := fun t ↦
    (hPB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.integrable_mul hZ_L2
  have h_EZ : ∀ t : ℝ≥0, ∫ ω, W t ω * Z ω ∂P = min (t : ℝ) 1 - min (t : ℝ) u₀ := fun t ↦ by
    have ht_L2 := (hPB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    rw [(h_mul_Z (ht_L2.integrable_mul (hPB.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two)
      (ht_L2.integrable_mul (hPB.isGaussianProcess.hasGaussianLaw_eval t₀).memLp_two)).2,
      integral_brownian_mul_eq_min hPB t 1, integral_brownian_mul_eq_min hPB t t₀,
      NNReal.coe_one, ht₀_val]
  have h1_val : ∫ ω, (x ^ γ⁻¹ * W t₀ ω - W 1 ω) * Z ω ∂P = -(1 - u₀) := by
    have heq : (fun ω ↦ (x ^ γ⁻¹ * W t₀ ω - W 1 ω) * Z ω) =
        fun ω ↦ x ^ γ⁻¹ * (W t₀ ω * Z ω) - W 1 ω * Z ω := funext fun ω ↦ by ring
    rw [heq, integral_sub ((h_WZ_int t₀).const_mul _) (h_WZ_int 1), integral_const_mul,
      h_EZ t₀, h_EZ 1, ht₀_val, NNReal.coe_one, min_eq_left hu₀_lt.le, min_self,
      min_eq_right hu₀_lt.le, min_self, sub_self, mul_zero, zero_sub]
  have hI1_zero : ∫ ω, I₁ ω * Z ω ∂P = 0 := by
    rw [(h_mul_Z hU1.2.2.2.1 hUt.2.2.2.1).2, hU1.2.2.2.2, hUt.2.2.2.2, ht₀_val, NNReal.coe_one]
    have hc : (fun s : ℝ ↦ g s * min (u₀ * s) 1) =ᵐ[volume.restrict (Ioc 0 1)]
        fun s : ℝ ↦ g s * min (u₀ * s) u₀ :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        have hus1 : u₀ * s ≤ u₀ := mul_le_of_le_one_right hu₀_pos.le hs.2
        dsimp only; rw [min_eq_left (hus1.trans hu₀_lt.le), min_eq_left hus1]
    rw [setIntegral_congr_Ioc hc, sub_self]
  have hI2_nonneg : 0 ≤ ∫ ω, I₂ ω * Z ω ∂P := by
    rw [(h_mul_Z hS1.2.2.2.1 hSt.2.2.2.1).2, hS1.2.2.2.2, hSt.2.2.2.2, ht₀_val, NNReal.coe_one]
    have h_int_min : ∀ u : ℝ, 0 ≤ u →
        IntegrableOn (fun s : ℝ ↦ g s * min s u) (Ioc 0 1) volume := fun u hu ↦
      hg_int.mono'
        (hg_meas.mul (continuous_id.min continuous_const).measurable).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min hs.1.le hu)]
          exact mul_le_mul_of_nonneg_left
            ((min_le_left s u).trans (Real.le_sqrt_of_sq_le (by nlinarith [hs.1, hs.2])))
            (abs_nonneg _))
    have h_le : ∫ s in Ioc (0 : ℝ) 1, g s * min s u₀ ≤ ∫ s in Ioc (0 : ℝ) 1, g s * min s 1 :=
      setIntegral_mono_on (h_int_min u₀ hu₀_pos.le) (h_int_min 1 zero_le_one)
        measurableSet_Ioc fun s hs ↦
          mul_le_mul_of_nonneg_left (min_le_min le_rfl hu₀_lt.le) (Real.rpow_nonneg hs.1.le _)
    linarith
  have hprod_lt : ∫ ω, limitingGaussianProcess γ₁ γ₂ W x ω * Z ω ∂P < 0 := by
    have heq : (fun ω ↦ limitingGaussianProcess γ₁ γ₂ W x ω * Z ω) =ᵐ[P] fun ω ↦
        ((γ / γ₁) * x ^ (-γ₁⁻¹)) * ((x ^ γ⁻¹ * W t₀ ω - W 1 ω) * Z ω) +
          ((γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹)) * (x ^ γ⁻¹ * (I₁ ω * Z ω) - I₂ ω * Z ω) :=
      h_ae_lgp.mono fun ω hω ↦ by dsimp only; rw [hω]; ring
    have ha : Integrable (fun ω ↦
        ((γ / γ₁) * x ^ (-γ₁⁻¹)) * ((x ^ γ⁻¹ * W t₀ ω - W 1 ω) * Z ω)) P :=
      ((integrable_sub_fun ((h_WZ_int t₀).const_mul (x ^ γ⁻¹)) (h_WZ_int 1)).congr
        (Eventually.of_forall fun _ ↦ by ring)).const_mul _
    have hI1Z := (h_mul_Z hU1.2.2.2.1 hUt.2.2.2.1).1
    have hI2Z := (h_mul_Z hS1.2.2.2.1 hSt.2.2.2.1).1
    have hb : Integrable (fun ω ↦
        ((γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹)) * (x ^ γ⁻¹ * (I₁ ω * Z ω) - I₂ ω * Z ω)) P :=
      (integrable_sub_fun (hI1Z.const_mul (x ^ γ⁻¹)) hI2Z).const_mul _
    rw [integral_congr_ae heq, integral_add ha hb, integral_const_mul, integral_const_mul, h1_val,
      integral_sub (hI1Z.const_mul _) hI2Z, integral_const_mul, hI1_zero, mul_zero, zero_sub]
    have hfirst_neg : ((γ / γ₁) * x ^ (-γ₁⁻¹)) * -(1 - u₀) < 0 := by
      have h1 : 0 < (γ / γ₁) * x ^ (-γ₁⁻¹) :=
        mul_pos (div_pos hγ_pos hγ₁) (Real.rpow_pos_of_pos hx_pos _)
      nlinarith [sub_pos.mpr hu₀_lt]
    have hsecond_nonpos : ((γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹)) * -∫ ω, I₂ ω * Z ω ∂P ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (div_nonneg hγ_pos.le hsum_pos.le) (Real.rpow_pos_of_pos hx_pos _).le)
        (neg_nonpos.mpr hI2_nonneg)
    linarith
  intro c hc
  have hconst_eq : (fun ω ↦ limitingGaussianProcess γ₁ γ₂ W x ω * Z ω) =ᵐ[P] fun ω ↦ c * Z ω :=
    hc.mono fun ω hω ↦ by dsimp only; rw [hω]
  rw [integral_congr_ae hconst_eq, integral_const_mul, hZ_mean, mul_zero] at hprod_lt
  exact lt_irrefl 0 hprod_lt

end Papers.arxiv_1507_01548
