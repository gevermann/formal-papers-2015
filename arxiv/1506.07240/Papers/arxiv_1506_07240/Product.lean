module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bhandari, Ahmed Zayed, "Convolution
   and Product Theorem for the Special Affine Fourier Transform", arXiv:1506.07240 (v1),
   https://arxiv.org/abs/1506.07240. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_07240.Defs

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# SAFT Inversion Formula and Product Theorem

This module formalizes the inverse Special Affine Fourier Transform (iSAFT) recovery formula
(pointwise at continuity points, almost everywhere for $L^1$ transforms, and in inner-product
form), the SAFT product theorem (Part II of Theorem 1 in Bhandari and Zayed, `arXiv:1506.07240v1`),
a concrete non-vacuity witness for the product theorem, and explicit Gaussian counterexamples
documenting the spurious phase constant $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$ in the
source inversion and product formulas.

## Main declarations

- `Papers.arxiv_1506_07240.saftPhase_inv_eq_invSaftPhase`: identification
  $\Phi_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(t) = \Phi_{\boldsymbol{\Lambda}^{-1}}(t)$.
- `Papers.arxiv_1506_07240.saftConst_neg_mul_saftConst_mul_two_pi_abs`: branch identity
  $K_{-b} K_b \cdot 2\pi |b| = -i$ for all $b \ne 0$.
- `Papers.arxiv_1506_07240.saft_inv_saft_eq`, `Papers.arxiv_1506_07240.isaft_eq_self`,
  `Papers.arxiv_1506_07240.isaft_eq_ae`, `Papers.arxiv_1506_07240.isaft_eq_self_inner`:
  sharp SAFT inversion formulas $i \, \widehat{(\widehat{f}_{\boldsymbol{\Lambda}_S})}_{%
  \boldsymbol{\Lambda}_S^{\mathrm{inv}}}(t) = f(t)$ (pointwise at continuity points, a.e. on
  $\mathbb{R}$, and in `saftInner` form).
- `Papers.arxiv_1506_07240.saft_invSaftPhase_mul`: sharp SAFT product theorem
  $\widehat{(\Phi_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} f g)}_{\boldsymbol{\Lambda}_S}(\omega)
  = (\widehat{f}_{\boldsymbol{\Lambda}_S} *_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}
  \widehat{g}_{\boldsymbol{\Lambda}_S})(\omega)$ without continuity hypotheses on $f, g$.
- `Papers.arxiv_1506_07240.saft_invSaftPhase_mul_nonvacuous`: concrete non-degenerate
  joint-hypothesis witness for `saft_invSaftPhase_mul` where both sides are equal and nonzero.
- `Papers.arxiv_1506_07240.isaft_literal_counterexample`,
  `Papers.arxiv_1506_07240.isaft_literal_counterexample_inner`,
  `Papers.arxiv_1506_07240.product_literal_counterexample`: counterexamples showing the spurious
  factor $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$ in `ReportFormatCP.tex:216-218, 284`.

## Source correspondence

- `ReportFormatCP.tex:199-219`:
  `saftPhase_inv_eq_invSaftPhase`, `saft_inv_saft_eq`, `isaft_eq_self`, `isaft_eq_ae`,
  `isaft_eq_self_inner`.
- `ReportFormatCP.tex:282-285` (`\label{thm:saftconv}` Part II) and `325-364`:
  `saft_invSaftPhase_mul`, `saft_invSaftPhase_mul_nonvacuous`.

## Source notes

- In `ReportFormatCP.tex:216-218`, the source omits the principal-branch factor
  $i$ (since $K_{-b} K_b \cdot 2\pi |b| = -i$) and includes a spurious phase constant
  $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$. `isaft_eq_self`, `isaft_eq_ae`, and
  `isaft_eq_self_inner` establish the exact identities, while `isaft_literal_counterexample` and
  `isaft_literal_counterexample_inner` falsify the literal source equation.
- In `ReportFormatCP.tex:284` (`\label{thm:saftconv}` Part II), the source includes the same
  spurious factor $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$. `saft_invSaftPhase_mul` proves the
  exact product formula without $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$ and
  `product_literal_counterexample` falsifies the literal source equation.
-/

public section

namespace Papers.arxiv_1506_07240

open scoped ComplexConjugate Convolution FourierTransform SchwartzMap
open MeasureTheory Real

/-- Evaluating `saftPhase` at the inverse SAFT parameters $(\boldsymbol{\Lambda}^{-1},
\underline{\lambda}^{\mathrm{inv}})$ yields `invSaftPhase`. -/
theorem saftPhase_inv_eq_invSaftPhase (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (t : ℝ) :
    saftPhase Λ⁻¹ (invOffset Λ v) t = invSaftPhase Λ v t := by
  rw [saftPhase_apply, invSaftPhase_apply]
  dsimp only
  simp only [inv_sl2_apply_01, inv_sl2_apply_11, Complex.ofReal_neg]
  rw [mul_comm]
  congr 1 <;> congr 1 <;> ring

private lemma cpow_neg_ofReal_half {x : ℝ} (hx : 0 < x) :
    ((-x : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) * Complex.I := by
  have hne : ((-x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hx.ne')
  have hlog : Complex.log ((-x : ℝ) : ℂ) = (Real.log x : ℂ) + (Real.pi : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, abs_of_pos hx]
    · rw [Complex.log_im, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hx)]
      simp
  have hexp :
      Complex.log ((-x : ℝ) : ℂ) * (1 / 2 : ℂ) =
        ((Real.log x / 2 : ℝ) : ℂ) + ((Real.pi : ℂ) / 2) * Complex.I := by
    rw [hlog]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero hne, hexp, Complex.exp_add, ← Complex.ofReal_exp,
    Complex.exp_pi_div_two_mul_I]
  congr 2
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  ring

private lemma saftConst_neg_mul_saftConst_mul_two_pi_abs_of_pos {b : ℝ} (hb : 0 < b) :
    saftConst (-b) * saftConst b * ((2 * Real.pi * |b| : ℝ) : ℂ) = -Complex.I := by
  have hx : 0 < 2 * Real.pi * b := by positivity
  have hneg_arg : (2 * (Real.pi : ℂ) * ((-b : ℝ) : ℂ)) = ((-(2 * Real.pi * b) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [saftConst_of_ne_zero (neg_ne_zero.mpr hb.ne'), saftConst_of_pos hb, hneg_arg,
    cpow_neg_ofReal_half hx, abs_of_pos hb]
  have hsq : (Real.sqrt (2 * Real.pi * b) : ℂ) * (Real.sqrt (2 * Real.pi * b) : ℂ) =
      ((2 * Real.pi * b : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx.le]
  calc
    (((Real.sqrt (2 * Real.pi * b) : ℂ) * Complex.I)⁻¹ *
        ((Real.sqrt (2 * Real.pi * b))⁻¹ : ℂ) * ((2 * Real.pi * b : ℝ) : ℂ))
      = Complex.I⁻¹ * (((Real.sqrt (2 * Real.pi * b) : ℂ) *
          (Real.sqrt (2 * Real.pi * b) : ℂ))⁻¹ * ((2 * Real.pi * b : ℝ) : ℂ)) := by
        rw [mul_inv, mul_inv_rev]
        ring
    _ = Complex.I⁻¹ * 1 := by
        rw [hsq, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne')]
    _ = -Complex.I := by
        rw [mul_one, Complex.inv_I]

/-- Principal-branch normalization identity $K_{-b} K_b \cdot 2\pi |b| = -i$ for all
$b \ne 0$. -/
theorem saftConst_neg_mul_saftConst_mul_two_pi_abs {b : ℝ} (hb : b ≠ 0) :
    saftConst (-b) * saftConst b * ((2 * Real.pi * |b| : ℝ) : ℂ) = -Complex.I := by
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have hpos' : 0 < -b := neg_pos.mpr hneg
    have h := saftConst_neg_mul_saftConst_mul_two_pi_abs_of_pos hpos'
    rwa [neg_neg, abs_neg, mul_comm (saftConst b) (saftConst (-b))] at h
  · exact saftConst_neg_mul_saftConst_mul_two_pi_abs_of_pos hpos

private lemma fourierInv_fourier_eq_ae {φ : ℝ → ℂ} (hφ : Integrable φ)
    (hFφ : Integrable (𝓕 φ)) : 𝓕⁻ (𝓕 φ) =ᵐ[volume] φ := by
  let u : Lp ℂ 1 (volume : Measure ℝ) := hφ.toL1 φ
  let v : Lp ℂ 1 (volume : Measure ℝ) := hFφ.toL1 (𝓕 φ)
  have hdist : 𝓕 (u : 𝓢'(ℝ, ℂ)) = (v : 𝓢'(ℝ, ℂ)) := by
    ext η
    rw [Lp.fourier_toTemperedDistribution_apply u hφ hφ.coeFn_toL1 η,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hFφ.coeFn_toL1.mono fun _ hξ ↦ by dsimp only [v]; rw [hξ])
  filter_upwards [Lp.ae_eq_fourierInv_of_fourier_eq hdist, hφ.coeFn_toL1] with t ht hto
  rw [← Real.fourierInv_congr_ae hFφ.coeFn_toL1 t, ← ht, hto]

private lemma integral_shift_div_mul_self {a : ℝ} (ha : a ≠ 0) (p : ℝ) (g : ℝ → ℂ) :
    (∫ ω : ℝ, g ((ω - p) / a)) = ((|a| : ℝ) : ℂ) * ∫ ξ : ℝ, g ξ := by
  have hshift : (∫ ω : ℝ, g ((ω - p) / a)) = ∫ u : ℝ, g (u / a) := by
    rw [← integral_add_right_eq_self (fun ω : ℝ ↦ g ((ω - p) / a)) p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right]
  rw [hshift]
  have hcomp := Measure.integral_comp_mul_left (fun u : ℝ ↦ g (u / a)) a
  simp only [mul_div_cancel_left₀ _ ha, abs_inv, Complex.real_smul] at hcomp
  calc
    (∫ u : ℝ, g (u / a))
      = ((|a| : ℝ) : ℂ) * (((|a|⁻¹ : ℝ) : ℂ) * ∫ u : ℝ, g (u / a)) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (abs_ne_zero.mpr ha),
          Complex.ofReal_one, one_mul]
    _ = ((|a| : ℝ) : ℂ) * ∫ ξ : ℝ, g ξ := by
        rw [← hcomp]

private lemma saft_inv_saft_eq_fourierInv {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : Λ.1 0 1 ≠ 0) (v : Fin 2 → ℝ) (f : ℝ → ℂ) (t : ℝ) :
    saft Λ⁻¹ (invOffset Λ v) (saft Λ v f) t =
      (saftConst (-Λ.1 0 1) * saftConst (Λ.1 0 1) *
        ((2 * Real.pi * |Λ.1 0 1| : ℝ) : ℂ)) *
        (star (chirpMod Λ.1 t) * 𝓕⁻ (𝓕 (upChirp Λ.1 f)) t) := by
  have hbinv : (Λ⁻¹).1 0 1 ≠ 0 := by
    rw [inv_sl2_apply_01]
    exact neg_ne_zero.mpr hb
  have hbC : (Λ.1 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hscale_ne : 2 * Real.pi * Λ.1 0 1 ≠ 0 := by positivity [Real.pi_ne_zero, hb]
  rw [saft_of_ne_zero hbinv]
  have hrew :
      (∫ ω : ℝ, saft Λ v f ω * star (saftKernel Λ⁻¹ (invOffset Λ v) ω t)) =
        saftConst (-Λ.1 0 1) * saftConst (Λ.1 0 1) * star (chirpMod Λ.1 t) *
          ∫ ω : ℝ,
            Complex.exp (Complex.I * ((ω : ℂ) - (v 0 : ℂ)) * (t : ℂ) / (Λ.1 0 1 : ℂ)) *
              𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [saft_eq_fourierTransform hb, star_saftKernel_apply, saftPhase_apply, chirpMod_apply]
    dsimp only
    simp only [inv_sl2_apply_00, inv_sl2_apply_01, inv_sl2_apply_11, invOffset_zero,
      invOffset_one, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.star_def, map_mul]
    have hdot : (Λ.1 0 0 : ℂ) * ((Λ.1 0 1 : ℂ) * (v 1 : ℂ) - (Λ.1 1 1 : ℂ) * (v 0 : ℂ)) +
        (Λ.1 0 1 : ℂ) * ((Λ.1 1 0 : ℂ) * (v 0 : ℂ) - (Λ.1 0 0 : ℂ) * (v 1 : ℂ)) =
          -(v 0 : ℂ) := by
      have hd := invOffset_dot_eq_neg_fst Λ v
      simp only [invOffset_zero, invOffset_one] at hd
      exact_mod_cast hd
    have hexp :
        starRingEnd ℂ (Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
            ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) +
          starRingEnd ℂ (-Complex.I * ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ)))) +
          Complex.I / (2 * -(Λ.1 0 1 : ℂ)) *
            ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 + (Λ.1 0 0 : ℂ) * (t : ℂ) ^ 2 +
              2 * (ω : ℂ) * ((Λ.1 0 1 : ℂ) * (v 1 : ℂ) - (Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (t : ℂ)) -
              2 * (t : ℂ) * ((Λ.1 0 0 : ℂ) * ((Λ.1 0 1 : ℂ) * (v 1 : ℂ) -
                (Λ.1 1 1 : ℂ) * (v 0 : ℂ)) -
                -(Λ.1 0 1 : ℂ) * ((Λ.1 1 0 : ℂ) * (v 0 : ℂ) - (Λ.1 0 0 : ℂ) * (v 1 : ℂ)))) =
          starRingEnd ℂ (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (t : ℂ) ^ 2) +
            Complex.I * ((ω : ℂ) - (v 0 : ℂ)) * (t : ℂ) / (Λ.1 0 1 : ℂ) := by
      simp only [map_div₀, map_mul, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat, map_pow]
      have hlin : (Λ.1 0 0 : ℂ) * ((Λ.1 0 1 : ℂ) * (v 1 : ℂ) - (Λ.1 1 1 : ℂ) * (v 0 : ℂ)) -
          -(Λ.1 0 1 : ℂ) * ((Λ.1 1 0 : ℂ) * (v 0 : ℂ) - (Λ.1 0 0 : ℂ) * (v 1 : ℂ)) =
            -(v 0 : ℂ) := by
        linear_combination hdot
      rw [hlin]
      field_simp [hbC]
      ring
    calc
      saftConst (Λ.1 0 1) *
          (starRingEnd ℂ (Complex.exp (Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
            ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) *
          starRingEnd ℂ (Complex.exp (-Complex.I *
            ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ)))))) *
          𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) *
          (saftConst (-Λ.1 0 1) * Complex.exp (Complex.I / (2 * -(Λ.1 0 1 : ℂ)) *
            ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 + (Λ.1 0 0 : ℂ) * (t : ℂ) ^ 2 +
              2 * (ω : ℂ) * ((Λ.1 0 1 : ℂ) * (v 1 : ℂ) - (Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (t : ℂ)) -
              2 * (t : ℂ) * ((Λ.1 0 0 : ℂ) * ((Λ.1 0 1 : ℂ) * (v 1 : ℂ) -
                (Λ.1 1 1 : ℂ) * (v 0 : ℂ)) -
                -(Λ.1 0 1 : ℂ) * ((Λ.1 1 0 : ℂ) * (v 0 : ℂ) - (Λ.1 0 0 : ℂ) * (v 1 : ℂ))))))
        = saftConst (-Λ.1 0 1) * saftConst (Λ.1 0 1) *
            (Complex.exp (starRingEnd ℂ (Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
              ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) +
            starRingEnd ℂ (-Complex.I * ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ)))) +
            Complex.I / (2 * -(Λ.1 0 1 : ℂ)) *
              ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 + (Λ.1 0 0 : ℂ) * (t : ℂ) ^ 2 +
                2 * (ω : ℂ) * ((Λ.1 0 1 : ℂ) * (v 1 : ℂ) - (Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (t : ℂ)) -
                2 * (t : ℂ) * ((Λ.1 0 0 : ℂ) * ((Λ.1 0 1 : ℂ) * (v 1 : ℂ) -
                  (Λ.1 1 1 : ℂ) * (v 0 : ℂ)) -
                  -(Λ.1 0 1 : ℂ) * ((Λ.1 1 0 : ℂ) * (v 0 : ℂ) - (Λ.1 0 0 : ℂ) * (v 1 : ℂ)))))) *
            𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) := by
          simp only [← Complex.exp_conj, Complex.exp_add]
          ring
      _ = saftConst (-Λ.1 0 1) * saftConst (Λ.1 0 1) *
            starRingEnd ℂ (Complex.exp (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) *
              (t : ℂ) ^ 2)) *
            (Complex.exp (Complex.I * ((ω : ℂ) - (v 0 : ℂ)) * (t : ℂ) / (Λ.1 0 1 : ℂ)) *
              𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) := by
          rw [hexp, Complex.exp_add, ← Complex.exp_conj]
          ring
  rw [hrew]
  have hcov :
      (∫ ω : ℝ,
        Complex.exp (Complex.I * ((ω : ℂ) - (v 0 : ℂ)) * (t : ℂ) / (Λ.1 0 1 : ℂ)) *
          𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) =
      ((2 * Real.pi * |Λ.1 0 1| : ℝ) : ℂ) * 𝓕⁻ (𝓕 (upChirp Λ.1 f)) t := by
    have h1 := integral_shift_div_mul_self hscale_ne (v 0)
      (fun ξ : ℝ ↦ Complex.exp (((-2 * Real.pi * ξ * (-t) : ℝ) : ℂ) * Complex.I) •
        𝓕 (upChirp Λ.1 f) ξ)
    have habs : |2 * Real.pi * Λ.1 0 1| = 2 * Real.pi * |Λ.1 0 1| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
    rw [habs, ← Real.fourier_real_eq_integral_exp_smul, ← Real.fourierInv_eq_fourier_neg] at h1
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    push_cast
    field_simp [hbC]
  rw [hcov]
  ring

/-- Sharp SAFT inversion identity before multiplying by $i$: for $b = \Lambda_{0,1} \ne 0$,
$$\widehat{(\widehat{f}_{\boldsymbol{\Lambda}_S})}_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(t)
= K_{-b} K_b (2\pi |b|) \, f(t).$$ -/
theorem saft_inv_saft_eq {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) {f : ℝ → ℂ} (hf : Integrable f)
    (hFf : Integrable (𝓕 (upChirp Λ.1 f))) {t : ℝ} (ht : ContinuousAt f t) :
    saft Λ⁻¹ (invOffset Λ v) (saft Λ v f) t =
      (saftConst (-Λ.1 0 1) * saftConst (Λ.1 0 1) *
        ((2 * Real.pi * |Λ.1 0 1| : ℝ) : ℂ)) * f t := by
  have hf_up : Integrable (upChirp Λ.1 f) := integrable_upChirp Λ.1 hf
  have ht_up : ContinuousAt (upChirp Λ.1 f) t := by
    rw [upChirp_def]
    exact (continuous_chirpMod Λ.1).continuousAt.mul ht
  rw [saft_inv_saft_eq_fourierInv hb v f t, hf_up.fourierInv_fourier_eq hFf ht_up, upChirp_apply,
    ← mul_assoc (star (chirpMod Λ.1 t)), star_chirpMod_mul, one_mul]

/-- Sharp SAFT inversion theorem (`ReportFormatCP.tex:214-218`): for all
$b = \Lambda_{0,1} \ne 0$,
$$i \, \widehat{(\widehat{f}_{\boldsymbol{\Lambda}_S})}_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(t)
= f(t).$$ -/
theorem isaft_eq_self {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) {f : ℝ → ℂ} (hf : Integrable f)
    (hFf : Integrable (𝓕 (upChirp Λ.1 f))) {t : ℝ} (ht : ContinuousAt f t) :
    Complex.I * saft Λ⁻¹ (invOffset Λ v) (saft Λ v f) t = f t := by
  rw [saft_inv_saft_eq hb v hf hFf ht, saftConst_neg_mul_saftConst_mul_two_pi_abs hb,
    ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- Almost-everywhere SAFT inversion theorem (`ReportFormatCP.tex:214-218`):
for $b = \Lambda_{0,1} \ne 0$, $f \in L^1(\mathbb{R})$, and
$\mathcal{F}(\vec{f}_{\boldsymbol{\Lambda}}) \in L^1(\mathbb{R})$,
$$i \, \widehat{(\widehat{f}_{\boldsymbol{\Lambda}_S})}_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(t)
= f(t) \quad \text{for a.e. } t \in \mathbb{R}.$$ -/
theorem isaft_eq_ae {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) {f : ℝ → ℂ} (hf : Integrable f)
    (hFf : Integrable (𝓕 (upChirp Λ.1 f))) :
    (fun t : ℝ ↦ Complex.I * saft Λ⁻¹ (invOffset Λ v) (saft Λ v f) t) =ᵐ[volume] f := by
  have hf_up : Integrable (upChirp Λ.1 f) := integrable_upChirp Λ.1 hf
  filter_upwards [fourierInv_fourier_eq_ae hf_up hFf] with t ht
  rw [saft_inv_saft_eq_fourierInv hb v f t, ht, upChirp_apply,
    saftConst_neg_mul_saftConst_mul_two_pi_abs hb]
  calc
    Complex.I * ((-Complex.I) * (star (chirpMod Λ.1 t) * (chirpMod Λ.1 t * f t)))
      = (Complex.I * -Complex.I) * ((star (chirpMod Λ.1 t) * chirpMod Λ.1 t) * f t) := by ring
    _ = f t := by
        rw [mul_neg, Complex.I_mul_I, neg_neg, star_chirpMod_mul, one_mul, one_mul]

/-- Inner-product formulation of `isaft_eq_self` (`ReportFormatCP.tex:214-218`): for all $b =
\Lambda_{0,1} \ne 0$,
$$i \, \langle \widehat{f}_{\boldsymbol{\Lambda}_S},
\kappa_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(\cdot, t) \rangle = f(t).$$ -/
theorem isaft_eq_self_inner {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) {f : ℝ → ℂ} (hf : Integrable f)
    (hFf : Integrable (𝓕 (upChirp Λ.1 f))) {t : ℝ} (ht : ContinuousAt f t) :
    Complex.I * saftInner (saft Λ v f) (fun ω ↦ saftKernel Λ⁻¹ (invOffset Λ v) ω t) = f t := by
  have hbinv : (Λ⁻¹).1 0 1 ≠ 0 := by
    rw [inv_sl2_apply_01]
    exact neg_ne_zero.mpr hb
  rw [← saft_of_ne_zero_eq_saftInner hbinv (invOffset Λ v) (saft Λ v f) t]
  exact isaft_eq_self hb v hf hFf ht

private lemma continuous_convolution_mul_of_integrable_continuous_bounded {F G : ℝ → ℂ}
    (hF : Integrable F) (hG : Continuous G) {C : ℝ} (hGC : ∀ x : ℝ, ‖G x‖ ≤ C) :
    Continuous (F ⋆[ContinuousLinearMap.mul ℂ ℂ] G) := by
  rw [continuous_iff_seqContinuous]
  intro u x₀ hu
  have hlim : Filter.Tendsto (fun n ↦ ∫ y : ℝ, F y * G (u n - y)) Filter.atTop
      (nhds (∫ y : ℝ, F y * G (x₀ - y))) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖F y‖ * C)
      (fun n ↦ hF.aestronglyMeasurable.mul
        (hG.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (hF.norm.mul_const C) (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hGC _) (norm_nonneg _)
    · exact tendsto_const_nhds.mul ((hG.tendsto (x₀ - y)).comp (hu.sub tendsto_const_nhds))
  simpa only [Function.comp_def, MeasureTheory.convolution_mul] using hlim

private lemma fourier_mul_eq_convolution_fourier {φ ψ : ℝ → ℂ}
    (hφ : Integrable φ) (hψ : Integrable ψ)
    (hFφ : Integrable (𝓕 φ)) (hFψ : Integrable (𝓕 ψ)) (η : ℝ) :
    𝓕 (fun t : ℝ ↦ φ t * ψ t) η = (𝓕 φ ⋆[ContinuousLinearMap.mul ℂ ℂ] 𝓕 ψ) η := by
  let Ftilde : ℝ → ℂ := fun ξ ↦ 𝓕 φ (-ξ)
  let Gtilde : ℝ → ℂ := fun ξ ↦ 𝓕 ψ (-ξ)
  have hFt : Integrable Ftilde := hFφ.comp_neg
  have hGt : Integrable Gtilde := hFψ.comp_neg
  have hFtilde_ae : 𝓕 Ftilde =ᵐ[volume] φ := by
    dsimp only [Ftilde]
    rw [← Real.fourierInv_eq_fourier_comp_neg]
    exact fourierInv_fourier_eq_ae hφ hFφ
  have hGtilde_ae : 𝓕 Gtilde =ᵐ[volume] ψ := by
    dsimp only [Gtilde]
    rw [← Real.fourierInv_eq_fourier_comp_neg]
    exact fourierInv_fourier_eq_ae hψ hFψ
  let H : ℝ → ℂ := Ftilde ⋆[ContinuousLinearMap.mul ℂ ℂ] Gtilde
  have hH : Integrable H :=
    MeasureTheory.Integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hFt hGt
  have hGtilde_cont : Continuous Gtilde := hψ.continuous_fourier.comp continuous_neg
  have hGtilde_bdd : ∀ x : ℝ, ‖Gtilde x‖ ≤ ∫ t : ℝ, ‖ψ t‖ := fun x ↦
    Real.norm_fourier_le_integral_norm ψ (-x)
  have hcH : Continuous H :=
    continuous_convolution_mul_of_integrable_continuous_bounded hFt hGtilde_cont hGtilde_bdd
  have hFH_eq : 𝓕 H = fun t : ℝ ↦ 𝓕 Ftilde t * 𝓕 Gtilde t := by
    ext t
    exact Real.fourier_mul_convolution_eq hFt hGt t
  have hFH_ae : 𝓕 H =ᵐ[volume] fun t : ℝ ↦ φ t * ψ t := by
    rw [hFH_eq]
    filter_upwards [hFtilde_ae, hGtilde_ae] with t ht1 ht2
    rw [ht1, ht2]
  have hFGt_int : Integrable (𝓕 Gtilde) := hψ.congr hGtilde_ae.symm
  have hFH_int : Integrable (𝓕 H) := by
    rw [hFH_eq]
    exact hFGt_int.bdd_mul (c := ∫ ξ : ℝ, ‖Ftilde ξ‖) hFt.continuous_fourier.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ Real.norm_fourier_le_integral_norm Ftilde t)
  have hFFH : 𝓕 (fun t : ℝ ↦ φ t * ψ t) η = 𝓕⁻ (𝓕 H) (-η) := by
    have hFF : 𝓕 (fun t : ℝ ↦ φ t * ψ t) η = 𝓕 (𝓕 H) η := by
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      refine integral_congr_ae (hFH_ae.symm.mono fun t ht ↦ ?_)
      dsimp only at ht ⊢
      rw [ht]
    rw [hFF, Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [hFFH, congrFun (hcH.fourierInv_fourier_eq hH hFH_int) (-η)]
  simp only [H, Ftilde, Gtilde, MeasureTheory.convolution_mul]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  congr 1
  exact congrArg (𝓕 ψ) (by ring)

/-- Sharp SAFT product theorem (`ReportFormatCP.tex:282-285`, `\label{thm:saftconv}` Part II):
for $b = \Lambda_{0,1} \ne 0$,
$$\widehat{(\Phi_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} f g)}_{\boldsymbol{\Lambda}_S}(\omega)
= (\widehat{f}_{\boldsymbol{\Lambda}_S} *_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}
\widehat{g}_{\boldsymbol{\Lambda}_S})(\omega).$$ -/
theorem saft_invSaftPhase_mul {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hFf : Integrable (𝓕 (upChirp Λ.1 f))) (hFg : Integrable (𝓕 (upChirp Λ.1 g))) (ω : ℝ) :
    saft Λ v (fun t ↦ invSaftPhase Λ v t * f t * g t) ω =
      invSaftConv Λ (saft Λ v f) (saft Λ v g) ω := by
  have hbC : (Λ.1 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hscale_ne : 2 * Real.pi * Λ.1 0 1 ≠ 0 := by positivity [Real.pi_ne_zero, hb]
  let φ : ℝ → ℂ := upChirp Λ.1 f
  let ψ : ℝ → ℂ := upChirp Λ.1 g
  have hφ : Integrable φ := integrable_upChirp Λ.1 hf
  have hψ : Integrable ψ := integrable_upChirp Λ.1 hg
  have hlhs :
      saft Λ v (fun t ↦ invSaftPhase Λ v t * f t * g t) ω =
        saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
          (𝓕 φ ⋆[ContinuousLinearMap.mul ℂ ℂ] 𝓕 ψ) ((ω - 2 * v 0) / (2 * Real.pi * Λ.1 0 1)) := by
    rw [saft_eq_fourierTransform hb]
    congr 1
    rw [← fourier_mul_eq_convolution_fourier hφ hψ hFf hFg,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [φ, ψ]
    rw [upChirp_apply, upChirp_apply, upChirp_apply, invSaftPhase_eq_chirpMod_mul_exp,
      smul_eq_mul, smul_eq_mul]
    have hexp_t :
        Complex.exp (((-2 * Real.pi * t * ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) : ℝ) : ℂ) *
          Complex.I) * Complex.exp (Complex.I * (t : ℂ) * (v 0 : ℂ) / (Λ.1 0 1 : ℂ)) =
        Complex.exp (((-2 * Real.pi * t * ((ω - 2 * v 0) / (2 * Real.pi * Λ.1 0 1)) : ℝ) : ℂ) *
          Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hbC]
      ring
    calc
      Complex.exp (((-2 * Real.pi * t * ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) : ℝ) : ℂ) *
          Complex.I) *
        (chirpMod Λ.1 t * (chirpMod Λ.1 t *
          Complex.exp (Complex.I * (t : ℂ) * (v 0 : ℂ) / (Λ.1 0 1 : ℂ)) * f t * g t))
        = (Complex.exp (((-2 * Real.pi * t * ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) : ℝ) : ℂ) *
              Complex.I) *
            Complex.exp (Complex.I * (t : ℂ) * (v 0 : ℂ) / (Λ.1 0 1 : ℂ))) *
            ((chirpMod Λ.1 t * f t) * (chirpMod Λ.1 t * g t)) := by ring
      _ = Complex.exp (((-2 * Real.pi * t * ((ω - 2 * v 0) / (2 * Real.pi * Λ.1 0 1)) : ℝ) : ℂ) *
            Complex.I) *
          ((chirpMod Λ.1 t * f t) * (chirpMod Λ.1 t * g t)) := by rw [hexp_t]
  have hrhs :
      invSaftConv Λ (saft Λ v f) (saft Λ v g) ω =
        saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
          (𝓕 φ ⋆[ContinuousLinearMap.mul ℂ ℂ] 𝓕 ψ) ((ω - 2 * v 0) / (2 * Real.pi * Λ.1 0 1)) := by
    rw [invSaftConv_apply, integralConv_apply]
    have hint :
        (∫ ν : ℝ, upChirp (Λ⁻¹).1 (saft Λ v f) ν * upChirp (Λ⁻¹).1 (saft Λ v g) (ω - ν)) =
          saftConst (Λ.1 0 1) ^ 2 *
            Complex.exp (-Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
              ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) *
            ∫ ν : ℝ,
              𝓕 φ ((ν - v 0) / (2 * Real.pi * Λ.1 0 1)) *
                𝓕 ψ ((ω - ν - v 0) / (2 * Real.pi * Λ.1 0 1)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
      dsimp only [φ, ψ]
      rw [upChirp_apply, upChirp_apply, saft_eq_fourierTransform hb, saft_eq_fourierTransform hb,
        chirpMod_inv_sl2, chirpMod_inv_sl2, saftPhase_apply, saftPhase_apply]
      dsimp only
      simp only [Complex.star_def, map_mul]
      have h1 :
          Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ν : ℂ) ^ 2) *
            (Complex.exp (-(Complex.I * (ν : ℂ) / (Λ.1 0 1 : ℂ) *
              ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) *
            Complex.exp (Complex.I * ((Λ.1 1 1 : ℂ) * (ν : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ))))) =
          Complex.exp (-Complex.I * (ν : ℂ) / (Λ.1 0 1 : ℂ) *
            ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
      have h2 :
          Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) *
              ((ω - ν : ℝ) : ℂ) ^ 2) *
            (Complex.exp (-(Complex.I * ((ω - ν : ℝ) : ℂ) / (Λ.1 0 1 : ℂ) *
              ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) *
            Complex.exp (Complex.I *
              ((Λ.1 1 1 : ℂ) * ((ω - ν : ℝ) : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ))))) =
          Complex.exp (-Complex.I * ((ω - ν : ℝ) : ℂ) / (Λ.1 0 1 : ℂ) *
            ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
      have h12 :
          Complex.exp (-Complex.I * (ν : ℂ) / (Λ.1 0 1 : ℂ) *
              ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) *
            Complex.exp (-Complex.I * ((ω - ν : ℝ) : ℂ) / (Λ.1 0 1 : ℂ) *
              ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) =
          Complex.exp (-Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
            ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ν : ℂ) ^ 2) *
            (saftConst (Λ.1 0 1) *
              (starRingEnd ℂ (Complex.exp (Complex.I * (ν : ℂ) / (Λ.1 0 1 : ℂ) *
                ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) *
              starRingEnd ℂ (Complex.exp (-Complex.I *
                ((Λ.1 1 1 : ℂ) * (ν : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ)))))) *
              𝓕 (upChirp Λ.1 f) ((ν - v 0) / (2 * Real.pi * Λ.1 0 1))) *
            (Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) *
              ((ω - ν : ℝ) : ℂ) ^ 2) *
              (saftConst (Λ.1 0 1) *
                (starRingEnd ℂ (Complex.exp (Complex.I * ((ω - ν : ℝ) : ℂ) / (Λ.1 0 1 : ℂ) *
                  ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) *
                starRingEnd ℂ (Complex.exp (-Complex.I *
                  ((Λ.1 1 1 : ℂ) * ((ω - ν : ℝ) : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ)))))) *
                𝓕 (upChirp Λ.1 g) ((ω - ν - v 0) / (2 * Real.pi * Λ.1 0 1))))
          = saftConst (Λ.1 0 1) ^ 2 *
              ((Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ν : ℂ) ^ 2) *
                (Complex.exp (-(Complex.I * (ν : ℂ) / (Λ.1 0 1 : ℂ) *
                  ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) *
                Complex.exp (Complex.I *
                  ((Λ.1 1 1 : ℂ) * (ν : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ)))))) *
              (Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) *
                  ((ω - ν : ℝ) : ℂ) ^ 2) *
                (Complex.exp (-(Complex.I * ((ω - ν : ℝ) : ℂ) / (Λ.1 0 1 : ℂ) *
                  ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) *
                Complex.exp (Complex.I *
                  ((Λ.1 1 1 : ℂ) * ((ω - ν : ℝ) : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ))))))) *
              (𝓕 (upChirp Λ.1 f) ((ν - v 0) / (2 * Real.pi * Λ.1 0 1)) *
                𝓕 (upChirp Λ.1 g) ((ω - ν - v 0) / (2 * Real.pi * Λ.1 0 1))) := by
          simp only [← Complex.exp_conj, map_div₀, map_mul, map_sub, map_neg,
            Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_pow, neg_neg]
          ring
        _ = saftConst (Λ.1 0 1) ^ 2 *
              Complex.exp (-Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
                ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) *
              (𝓕 (upChirp Λ.1 f) ((ν - v 0) / (2 * Real.pi * Λ.1 0 1)) *
                𝓕 (upChirp Λ.1 g) ((ω - ν - v 0) / (2 * Real.pi * Λ.1 0 1))) := by
            rw [h1, h2, h12]
    have hcov :
        (∫ ν : ℝ,
          𝓕 φ ((ν - v 0) / (2 * Real.pi * Λ.1 0 1)) *
            𝓕 ψ ((ω - ν - v 0) / (2 * Real.pi * Λ.1 0 1))) =
        ((2 * Real.pi * |Λ.1 0 1| : ℝ) : ℂ) *
          (𝓕 φ ⋆[ContinuousLinearMap.mul ℂ ℂ] 𝓕 ψ) ((ω - 2 * v 0) / (2 * Real.pi * Λ.1 0 1)) := by
      have h1 := integral_shift_div_mul_self hscale_ne (v 0)
        (fun ξ : ℝ ↦ 𝓕 φ ξ * 𝓕 ψ ((ω - 2 * v 0) / (2 * Real.pi * Λ.1 0 1) - ξ))
      have habs : |2 * Real.pi * Λ.1 0 1| = 2 * Real.pi * |Λ.1 0 1| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
      rw [habs, ← MeasureTheory.convolution_mul] at h1
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
      dsimp only
      congr 1
      refine congrArg (𝓕 ψ) ?_
      rw [← sub_div]
      congr 1
      ring
    have hphase_ω :
        star (chirpMod (Λ⁻¹).1 ω) *
          Complex.exp (-Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
            ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) =
        star (saftPhase Λ v ω) := by
      rw [chirpMod_inv_sl2, saftPhase_apply]
      dsimp only
      simp only [Complex.star_def, map_mul, ← Complex.exp_conj, map_div₀, map_add, map_sub,
        map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_pow, ← Complex.exp_add]
      congr 1
      ring
    rw [hint, hcov]
    have h2pi_abs_ne : (2 * (Real.pi : ℂ) * ((|Λ.1 0 1| : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hb))
    calc
      star (saftConst (Λ.1 0 1)) * star (chirpMod (Λ⁻¹).1 ω) *
          (saftConst (Λ.1 0 1) ^ 2 *
            Complex.exp (-Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
              ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) *
            (((2 * Real.pi * |Λ.1 0 1| : ℝ) : ℂ) *
              (𝓕 φ ⋆[ContinuousLinearMap.mul ℂ ℂ] 𝓕 ψ)
                ((ω - 2 * v 0) / (2 * Real.pi * Λ.1 0 1))))
        = (saftConst (Λ.1 0 1) * star (saftConst (Λ.1 0 1))) *
            ((2 * Real.pi * |Λ.1 0 1| : ℝ) : ℂ) *
            saftConst (Λ.1 0 1) *
            (star (chirpMod (Λ⁻¹).1 ω) *
              Complex.exp (-Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
                ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) *
            (𝓕 φ ⋆[ContinuousLinearMap.mul ℂ ℂ] 𝓕 ψ)
              ((ω - 2 * v 0) / (2 * Real.pi * Λ.1 0 1)) := by ring
      _ = saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
            (𝓕 φ ⋆[ContinuousLinearMap.mul ℂ ℂ] 𝓕 ψ)
              ((ω - 2 * v 0) / (2 * Real.pi * Λ.1 0 1)) := by
          rw [saftConst_mul_star hb, hphase_ω]
          push_cast
          rw [inv_mul_cancel₀ h2pi_abs_ne, one_mul]
  rw [hlhs, hrhs]

private noncomputable def gaussianPi (t : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)

private lemma integrable_gaussianPi : Integrable gaussianPi := by
  have h : gaussianPi = fun x : ℝ ↦ Complex.exp (-((Real.pi : ℂ) * (x : ℂ) ^ 2)) := by
    ext x
    dsimp [gaussianPi]
    congr 1
    ring
  rw [h]
  simpa using integrable_cexp_quadratic (b := Real.pi) Real.pi_pos 0 0

private lemma continuous_gaussianPi : Continuous gaussianPi := by
  unfold gaussianPi
  fun_prop

private lemma fourier_gaussianPi : 𝓕 gaussianPi = gaussianPi := by
  have h : gaussianPi = fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (1 : ℂ) * (x : ℂ) ^ 2) := by
    ext x
    dsimp [gaussianPi]
    congr 1
    ring
  rw [h, fourier_gaussian_pi (b := (1 : ℂ)) (by norm_num)]
  ext x
  simp

private noncomputable def witnessSL2 : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, 1; -1, 0], by norm_num [Matrix.det_fin_two]⟩

private lemma integrable_fourier_upChirp_witnessSL2 :
    Integrable (𝓕 (upChirp witnessSL2.1 gaussianPi)) := by
  let β : ℂ := 1 - Complex.I / (2 * (Real.pi : ℂ))
  have hβ_re : 0 < β.re := by
    have hdiv : (Complex.I / (2 * (Real.pi : ℂ))).re = 0 := by
      have h2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi, Complex.div_ofReal_re, Complex.I_re, zero_div]
    simp [β, hdiv]
  have hup_eq : upChirp witnessSL2.1 gaussianPi =
      fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * β * (t : ℂ) ^ 2) := by
    ext t
    rw [upChirp_apply, chirpMod_apply]
    dsimp only [gaussianPi, β, witnessSL2]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_one, ← Complex.exp_add]
    congr 1
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpiC]
    ring
  have hF_up :
      𝓕 (upChirp witnessSL2.1 gaussianPi) =
        fun ξ : ℝ ↦ 1 / β ^ (1 / 2 : ℂ) * Complex.exp (-(Real.pi : ℂ) / β * (ξ : ℂ) ^ 2) := by
    rw [hup_eq]
    simpa [div_eq_mul_inv] using fourier_gaussian_pi hβ_re
  rw [hF_up]
  have hre : (-(Real.pi : ℂ) / β).re < 0 := by
    rw [neg_div, Complex.neg_re, Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact neg_lt_zero.mpr (div_pos (mul_pos Real.pi_pos hβ_re) (Complex.normSq_pos.mpr
      (fun h ↦ by have h0 := congrArg Complex.re h; simp at h0; linarith)))
  simpa using (integrable_cexp_quadratic' hre 0 0).const_mul (1 / β ^ (1 / 2 : ℂ))

private lemma saft_witnessSL2_prod_zero_ne_zero :
    saft witnessSL2 ![0, 1]
      (fun t ↦ invSaftPhase witnessSL2 ![0, 1] t * gaussianPi t * gaussianPi t) 0 ≠ 0 := by
  let v : Fin 2 → ℝ := ![0, 1]
  let γ : ℂ := 2 - Complex.I / (Real.pi : ℂ)
  have hγ_re : 0 < γ.re := by
    have hdiv : (Complex.I / (Real.pi : ℂ)).re = 0 := by
      have hpi : (Real.pi : ℂ) = ((Real.pi : ℝ) : ℂ) := rfl
      rw [hpi, Complex.div_ofReal_re, Complex.I_re, zero_div]
    simp [γ, hdiv]
  have hγ_ne : γ ≠ 0 := fun h ↦ by simp [h] at hγ_re
  have hlhs_val :
      saft witnessSL2 v
        (fun t ↦ invSaftPhase witnessSL2 v t * gaussianPi t * gaussianPi t) 0 =
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((γ ^ (1 / 2 : ℂ))⁻¹ : ℂ) := by
    have hb1 : witnessSL2.1 0 1 = 1 := rfl
    rw [saft_eq_fourierTransform (by simp [witnessSL2])]
    have hK : saftConst (witnessSL2.1 0 1) = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) := by
      rw [hb1, saftConst_of_pos zero_lt_one, mul_one]
    have hΦ : star (saftPhase witnessSL2 v 0) = 1 := by
      rw [saftPhase_apply]
      dsimp only [witnessSL2, v]
      simp
    have hfn :
        upChirp witnessSL2.1
          (fun t ↦ invSaftPhase witnessSL2 v t * gaussianPi t * gaussianPi t) =
          fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * γ * (t : ℂ) ^ 2) := by
      ext t
      rw [upChirp_apply, chirpMod_apply, invSaftPhase_eq_chirpMod_mul_exp, chirpMod_apply]
      dsimp only [gaussianPi, γ, witnessSL2, v]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_one, Complex.ofReal_zero,
        ← Complex.exp_add]
      congr 1
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpiC]
      ring
    have harg0 : ((0 : ℝ) - v 0) / (2 * Real.pi * witnessSL2.1 0 1) = 0 := by simp [v]
    rw [hK, hΦ, hfn, harg0, mul_one, fourier_gaussian_pi hγ_re]
    simp
  rw [hlhs_val]
  exact mul_ne_zero
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.two_pi_pos)))
    (inv_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hγ_ne)))

/-- Concrete non-degenerate joint-hypothesis witness for `saft_invSaftPhase_mul` where both sides
of the product identity agree and are nonzero. -/
theorem saft_invSaftPhase_mul_nonvacuous :
    ∃ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (f g : ℝ → ℂ) (ω : ℝ),
      Λ.1 0 1 ≠ 0 ∧
      Integrable f ∧ Integrable g ∧
      Integrable (𝓕 (upChirp Λ.1 f)) ∧ Integrable (𝓕 (upChirp Λ.1 g)) ∧
      saft Λ v (fun t ↦ invSaftPhase Λ v t * f t * g t) ω =
        invSaftConv Λ (saft Λ v f) (saft Λ v g) ω ∧
      saft Λ v (fun t ↦ invSaftPhase Λ v t * f t * g t) ω ≠ 0 := by
  have hb : witnessSL2.1 0 1 ≠ 0 := by simp [witnessSL2]
  have hFf := integrable_fourier_upChirp_witnessSL2
  exact ⟨witnessSL2, ![0, 1], gaussianPi, gaussianPi, 0, hb, integrable_gaussianPi,
    integrable_gaussianPi, hFf, hFf,
    saft_invSaftPhase_mul hb ![0, 1] integrable_gaussianPi integrable_gaussianPi hFf hFf 0,
    saft_witnessSL2_prod_zero_ne_zero⟩

/-- Counterexample showing that the literal SAFT inversion equation in
`ReportFormatCP.tex:216-218` fails on a standard Gaussian signal due to the
missing factor $i$ (and spurious factor $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$). -/
theorem isaft_literal_counterexample :
    ∃ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (f : ℝ → ℂ) (t : ℝ),
      Λ.1 0 1 ≠ 0 ∧
      Integrable f ∧
      Integrable (𝓕 (upChirp Λ.1 f)) ∧
      ContinuousAt f t ∧
      invPhaseConst Λ v * saft Λ⁻¹ (invOffset Λ v) (saft Λ v f) t ≠ f t := by
  let Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨!![0, 1; -1, 0], by norm_num [Matrix.det_fin_two]⟩
  have hup : upChirp Λ.1 gaussianPi = gaussianPi := by
    ext x
    simp [upChirp_apply, chirpMod_apply, Λ]
  have hFf : Integrable (𝓕 (upChirp Λ.1 gaussianPi)) := by
    rw [hup, fourier_gaussianPi]
    exact integrable_gaussianPi
  refine ⟨Λ, 0, gaussianPi, 0, by simp [Λ], integrable_gaussianPi, hFf,
    continuous_gaussianPi.continuousAt, ?_⟩
  have hinv := isaft_eq_self (Λ := Λ) (by simp [Λ]) 0 integrable_gaussianPi hFf (t := 0)
    continuous_gaussianPi.continuousAt
  have hg0 : gaussianPi 0 = 1 := by simp [gaussianPi]
  rw [hg0] at hinv
  have hsaft : saft Λ⁻¹ (invOffset Λ 0) (saft Λ 0 gaussianPi) 0 = -Complex.I := by
    calc
      saft Λ⁻¹ (invOffset Λ 0) (saft Λ 0 gaussianPi) 0
        = -Complex.I * (Complex.I * saft Λ⁻¹ (invOffset Λ 0) (saft Λ 0 gaussianPi) 0) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I := by rw [hinv, mul_one]
  have hconst : invPhaseConst Λ 0 = 1 := by
    rw [invPhaseConst_def]
    dsimp only [Λ]
    simp
  rw [hconst, hsaft, hg0, one_mul]
  intro h
  have him := congrArg Complex.im h
  simp at him

/-- Inner-product counterexample showing that the literal SAFT inversion equation in
`ReportFormatCP.tex:216-218` fails on a standard Gaussian signal. -/
theorem isaft_literal_counterexample_inner :
    ∃ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (f : ℝ → ℂ) (t : ℝ),
      Λ.1 0 1 ≠ 0 ∧
      Integrable f ∧
      Integrable (𝓕 (upChirp Λ.1 f)) ∧
      ContinuousAt f t ∧
      invPhaseConst Λ v *
        saftInner (saft Λ v f) (fun ω ↦ saftKernel Λ⁻¹ (invOffset Λ v) ω t) ≠ f t := by
  rcases isaft_literal_counterexample with ⟨Λ, v, f, t, hb, hf, hFf, ht, hne⟩
  have hbinv : (Λ⁻¹).1 0 1 ≠ 0 := by
    rw [inv_sl2_apply_01]
    exact neg_ne_zero.mpr hb
  refine ⟨Λ, v, f, t, hb, hf, hFf, ht, ?_⟩
  rw [← saft_of_ne_zero_eq_saftInner hbinv (invOffset Λ v) (saft Λ v f) t]
  exact hne

/-- Counterexample showing that the literal SAFT product equation in
`ReportFormatCP.tex:284` (`\label{thm:saftconv}` Part II) fails on Gaussian signals due to the
spurious phase factor $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$. -/
theorem product_literal_counterexample :
    ∃ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (f g : ℝ → ℂ) (ω : ℝ),
      Λ.1 0 1 ≠ 0 ∧
      Integrable f ∧
      Integrable g ∧
      Integrable (𝓕 (upChirp Λ.1 f)) ∧
      Integrable (𝓕 (upChirp Λ.1 g)) ∧
      Continuous f ∧
      Continuous g ∧
      saft Λ v (fun t ↦ invSaftPhase Λ v t * f t * g t) ω ≠
        invPhaseConst Λ v * invSaftConv Λ (saft Λ v f) (saft Λ v g) ω := by
  let v : Fin 2 → ℝ := ![0, 1]
  have hb : witnessSL2.1 0 1 ≠ 0 := by simp [witnessSL2]
  have hFf := integrable_fourier_upChirp_witnessSL2
  refine ⟨witnessSL2, v, gaussianPi, gaussianPi, 0, hb, integrable_gaussianPi,
    integrable_gaussianPi, hFf, hFf, continuous_gaussianPi, continuous_gaussianPi, ?_⟩
  have hprod := saft_invSaftPhase_mul hb v integrable_gaussianPi integrable_gaussianPi hFf hFf 0
  rw [← hprod]
  have hne0 := saft_witnessSL2_prod_zero_ne_zero
  have hconst : invPhaseConst witnessSL2 v = Complex.exp (Complex.I / 2) := by
    rw [invPhaseConst_def]
    dsimp only [witnessSL2, v]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_neg]
    congr 1
    ring
  have hconst_ne : invPhaseConst witnessSL2 v ≠ 1 := by
    rw [hconst]
    intro h
    have him := congrArg Complex.im h
    have hexp_im : (Complex.exp (Complex.I / 2)).im = Real.sin (1 / 2) := by
      have harg : Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I_im]
    rw [hexp_im, Complex.one_im] at him
    have hpos : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  intro h
  set c : ℂ := saft witnessSL2 v
    (fun t ↦ invSaftPhase witnessSL2 v t * gaussianPi t * gaussianPi t) 0
  have h1 : 1 * c = invPhaseConst witnessSL2 v * c := by
    simpa [one_mul] using h
  exact hconst_ne (mul_right_cancel₀ hne0 h1).symm

end Papers.arxiv_1506_07240
