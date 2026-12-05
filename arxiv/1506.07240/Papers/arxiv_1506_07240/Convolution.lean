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
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Convolution Theorem for the Special Affine Fourier Transform

This module formalizes the classical Fourier convolution theorem, the Figure 1 three-stage
block-diagram decomposition of SAFT convolution, the separable integral representation
$I_f(\omega)$, Part I of Theorem 1 (the SAFT convolution theorem), and non-vacuity Gaussian
witness theorems from Bhandari and Zayed (`arXiv:1506.07240v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1506_07240.fourierUnitary_stdConv`: classical Fourier convolution theorem
  $\mathscr{T}_{\mathsf{FT}}[f * g](\omega) = \mathscr{T}_{\mathsf{FT}}[f](\omega)
  \mathscr{T}_{\mathsf{FT}}[g](\omega)$ (`ReportFormatCP.tex:134-137`).
- `Papers.arxiv_1506_07240.fourierIntegral_integralConv`: unnormalized Fourier integral
  of `integralConv`.
- `Papers.arxiv_1506_07240.saftConv_eq_blockDiagram`: three-stage block-diagram decomposition
  of `saftConv` matching Figure 1 (`SAFTConvolution.pdf`, `ReportFormatCP.tex:250-268`).
- `Papers.arxiv_1506_07240.saftSepIntegral`: separable integral factor $I_f(\omega)$
  (`ReportFormatCP.tex:306-309`).
- `Papers.arxiv_1506_07240.saftSepIntegral_eq`: simplified separable integral identity
  $I_f(\omega) = \sqrt{\Phi_{\boldsymbol{\Lambda}_S}^*(\omega)}
  \Phi_{\boldsymbol{\Lambda}_S}(\omega) \widehat{f}_{\boldsymbol{\Lambda}_S}(\omega)$
  (`ReportFormatCP.tex:311-314`).
- `Papers.arxiv_1506_07240.saft_saftConv_eq_mul_sepIntegral`: factorization
  $\widehat{(f *_{\boldsymbol{\Lambda}_S} g)}_{\boldsymbol{\Lambda}_S}(\omega) =
  I_f(\omega) I_g(\omega)$ (`ReportFormatCP.tex:300-304`).
- `Papers.arxiv_1506_07240.saft_saftConv`: SAFT convolution theorem
  $\widehat{(f *_{\boldsymbol{\Lambda}_S} g)}_{\boldsymbol{\Lambda}_S}(\omega) =
  \Phi_{\boldsymbol{\Lambda}_S}(\omega) \widehat{f}_{\boldsymbol{\Lambda}_S}(\omega)
  \widehat{g}_{\boldsymbol{\Lambda}_S}(\omega)$ (`ReportFormatCP.tex:270-280`, Theorem 1 Part I).
- `Papers.arxiv_1506_07240.fourierUnitary_stdConv_nonvacuous`,
  `Papers.arxiv_1506_07240.saft_saftConv_nonvacuous`: concrete non-degenerate joint-hypothesis
  witness theorems on $f(t) = g(t) = e^{-t^2}$ at $\omega = 0$.

## Source correspondence

- `ReportFormatCP.tex:134-137`: `fourierUnitary_stdConv`.
- `ReportFormatCP.tex:250-268` (`\label{SAFTconv}`, Figure 1 `SAFTConvolution.pdf`):
  `saftConv_eq_blockDiagram`.
- `ReportFormatCP.tex:270-280` (`\label{thm:saftconv}`, Theorem 1 Part I): `saft_saftConv`.
- `ReportFormatCP.tex:300-314`:
  `saftSepIntegral`, `saftSepIntegral_eq`, `saft_saftConv_eq_mul_sepIntegral`.
- Non-vacuity Gaussian witness theorems: `fourierUnitary_stdConv_nonvacuous`,
  `saft_saftConv_nonvacuous`.
-/

public section

namespace Papers.arxiv_1506_07240

open scoped ComplexConjugate Convolution FourierTransform
open MeasureTheory Real

/-- Expresses the unitary Fourier transform `fourierUnitary` in terms of Mathlib's
Fourier integral `𝓕`. -/
theorem fourierUnitary_eq_fourierIntegral (f : ℝ → ℂ) (ω : ℝ) :
    fourierUnitary f ω = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * 𝓕 f (ω / (2 * Real.pi)) := by
  rw [fourierUnitary_apply, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : (↑(-2 * Real.pi * t * (ω / (2 * Real.pi))) * Complex.I : ℂ) =
      -Complex.I * (ω : ℂ) * (t : ℂ) := by
    push_cast
    field_simp [hpi]
  rw [smul_eq_mul, mul_comm, harg]

private theorem integralConv_eq_convolution (f g : ℝ → ℂ) :
    integralConv f g = f ⋆[ContinuousLinearMap.mul ℂ ℂ] g := by
  ext t
  rw [integralConv_apply, MeasureTheory.convolution_mul]

/-- Classical Fourier convolution theorem (`ReportFormatCP.tex:134-137`):
$$\mathscr{T}_{\mathsf{FT}}[f * g](\omega) =
\mathscr{T}_{\mathsf{FT}}[f](\omega) \mathscr{T}_{\mathsf{FT}}[g](\omega).$$ -/
theorem fourierUnitary_stdConv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    fourierUnitary (stdConv f g) ω = fourierUnitary f ω * fourierUnitary g ω := by
  let c : ℂ := ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
  have hstd : stdConv f g = c • (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) := by
    ext t
    rw [stdConv_apply, Pi.smul_apply, smul_eq_mul, ← integralConv_apply,
      integralConv_eq_convolution]
  have hsmul : 𝓕 (c • (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g)) (ω / (2 * Real.pi)) =
      c * 𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) (ω / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [fourierUnitary_eq_fourierIntegral (stdConv f g) ω, hstd, hsmul,
    Real.fourier_mul_convolution_eq hf hg (ω / (2 * Real.pi)),
    fourierUnitary_eq_fourierIntegral f ω, fourierUnitary_eq_fourierIntegral g ω]
  dsimp only [c]
  ring

/-- Unnormalized Fourier integral of the unnormalized integral convolution `integralConv`. -/
theorem fourierIntegral_integralConv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : ℝ) :
    𝓕 (integralConv f g) ξ = 𝓕 f ξ * 𝓕 g ξ := by
  rw [integralConv_eq_convolution, Real.fourier_mul_convolution_eq hf hg ξ]

/-- Three-stage block-diagram decomposition of SAFT convolution (`ReportFormatCP.tex:250-268`,
Figure 1 `SAFTConvolution.pdf`): up-chirp modulation of both inputs, unnormalized convolution,
and output multiplication by $K_b e^{-i\frac{a}{2b} t^2}$. -/
theorem saftConv_eq_blockDiagram (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g : ℝ → ℂ)
    (t : ℝ) :
    saftConv Λ f g t =
      (saftConst (Λ.1 0 1) *
        Complex.exp (-Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (t : ℂ) ^ 2)) *
        integralConv
          (fun z ↦ Complex.exp
            (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (z : ℂ) ^ 2) * f z)
          (fun z ↦ Complex.exp
            (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (z : ℂ) ^ 2) * g z)
          t := by
  have hstar :
      star (chirpMod Λ.1 t) =
        Complex.exp (-Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (t : ℂ) ^ 2) := by
    rw [chirpMod_apply, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_pow]
  rw [saftConv_apply, hstar, upChirp_def, upChirp_def]
  simp only [chirpMod_apply]

/-- Separable integral factor $I_f(\omega)$ in the SAFT convolution proof
(`ReportFormatCP.tex:306-309`):
$$I_f(\omega) = K_b \sqrt{\Phi_{\boldsymbol{\Lambda}_S}^*(\omega)}
\int_{\mathbb{R}} f(z) m_{\boldsymbol{\Lambda}}(z) e^{i\frac{z}{b}(p - \omega)}\,dz.$$ -/
noncomputable def saftSepIntegral (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  saftConst (Λ.1 0 1) * (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) *
    ∫ z : ℝ, f z * chirpMod Λ.1 z *
      Complex.exp (Complex.I * (z : ℂ) / (Λ.1 0 1 : ℂ) * ((v 0 : ℂ) - (ω : ℂ)))

lemma saftSepIntegral_def (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (f : ℝ → ℂ) :
    saftSepIntegral Λ v f = fun (ω : ℝ) ↦
      saftConst (Λ.1 0 1) * (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) *
        ∫ z : ℝ, f z * chirpMod Λ.1 z *
          Complex.exp (Complex.I * (z : ℂ) / (Λ.1 0 1 : ℂ) * ((v 0 : ℂ) - (ω : ℂ))) := by
  rfl

@[simp]
lemma saftSepIntegral_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (f : ℝ → ℂ) (ω : ℝ) :
    saftSepIntegral Λ v f ω =
      saftConst (Λ.1 0 1) * (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) *
        ∫ z : ℝ, f z * chirpMod Λ.1 z *
          Complex.exp (Complex.I * (z : ℂ) / (Λ.1 0 1 : ℂ) * ((v 0 : ℂ) - (ω : ℂ))) := by
  rfl

/-- Expresses `saftSepIntegral Λ v f ω` in terms of the Fourier integral of the up-chirp
modulated signal `upChirp Λ.1 f`. -/
theorem saftSepIntegral_eq_fourierTransform {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : Λ.1 0 1 ≠ 0) (v : Fin 2 → ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saftSepIntegral Λ v f ω =
      saftConst (Λ.1 0 1) * (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) *
        𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) := by
  rw [saftSepIntegral_apply, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hbC : (Λ.1 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg :
      Complex.I * (z : ℂ) / (Λ.1 0 1 : ℂ) * ((v 0 : ℂ) - (ω : ℂ)) =
      (↑(-2 * Real.pi * z * ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) * Complex.I : ℂ) := by
    push_cast
    field_simp [hbC, hpiC]
    ring
  rw [upChirp_apply, smul_eq_mul, harg]
  ring

/-- Simplified separable integral identity (`ReportFormatCP.tex:311-314`):
$$I_f(\omega) = \sqrt{\Phi_{\boldsymbol{\Lambda}_S}^*(\omega)}
\Phi_{\boldsymbol{\Lambda}_S}(\omega) \widehat{f}_{\boldsymbol{\Lambda}_S}(\omega).$$ -/
theorem saftSepIntegral_eq {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saftSepIntegral Λ v f ω =
      (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) * saftPhase Λ v ω * saft Λ v f ω := by
  rw [saftSepIntegral_eq_fourierTransform hb v f ω, saft_eq_fourierTransform hb v f ω]
  have hcancel : saftPhase Λ v ω * star (saftPhase Λ v ω) = 1 := saftPhase_mul_star Λ v ω
  calc
    saftConst (Λ.1 0 1) * (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) *
        𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) =
      (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) * (saftPhase Λ v ω * star (saftPhase Λ v ω)) *
        (saftConst (Λ.1 0 1) * 𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) := by
      rw [hcancel]
      ring
    _ = (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) * saftPhase Λ v ω *
        (saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
          𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) := by
      ring

private lemma star_saftPhase_half_pow_mul_self (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (ω : ℝ) :
    (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) * (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) =
      star (saftPhase Λ v ω) := by
  have hne : star (saftPhase Λ v ω) ≠ 0 := by
    intro h0
    have hnorm := norm_saftPhase Λ v ω
    rw [← norm_star, h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  rw [← Complex.cpow_add _ _ hne]
  norm_num

/-- Separable integral factorization of the SAFT of a SAFT convolution
(`ReportFormatCP.tex:300-304`):
$$\widehat{(f *_{\boldsymbol{\Lambda}_S} g)}_{\boldsymbol{\Lambda}_S}(\omega) =
I_f(\omega) I_g(\omega).$$ -/
theorem saft_saftConv_eq_mul_sepIntegral {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : Λ.1 0 1 ≠ 0) (v : Fin 2 → ℝ) {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ω : ℝ) :
    saft Λ v (saftConv Λ f g) ω = saftSepIntegral Λ v f ω * saftSepIntegral Λ v g ω := by
  let ξ : ℝ := (ω - v 0) / (2 * Real.pi * Λ.1 0 1)
  have hconv :
      saft Λ v (saftConv Λ f g) ω =
        (saftConst (Λ.1 0 1)) ^ 2 * star (saftPhase Λ v ω) *
          𝓕 (integralConv (upChirp Λ.1 f) (upChirp Λ.1 g)) ξ := by
    rw [saft_of_ne_zero hb, Real.fourier_real_eq_integral_exp_smul, saftPhase_apply]
    dsimp only
    rw [Complex.star_def, map_mul, ← Complex.exp_conj, ← Complex.exp_conj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [saftConv_apply, ← Complex.star_def, star_saftKernel_apply, chirpMod_apply]
    dsimp only
    rw [Complex.star_def, ← Complex.exp_conj, smul_eq_mul]
    have hbC : (Λ.1 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have harg :
        starRingEnd ℂ (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (t : ℂ) ^ 2) +
          Complex.I / (2 * (Λ.1 0 1 : ℂ)) *
            ((Λ.1 0 0 : ℂ) * (t : ℂ) ^ 2 + (Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 +
              2 * (t : ℂ) * ((v 0 : ℂ) - (ω : ℂ)) -
              2 * (ω : ℂ) * ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) =
        starRingEnd ℂ (Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
          ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) +
        starRingEnd ℂ (-Complex.I * ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ)))) +
        (↑(-2 * Real.pi * t * ξ) * Complex.I : ℂ) := by
      dsimp only [ξ]
      simp only [map_div₀, map_mul, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat, map_pow, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_div, Complex.ofReal_sub]
      field_simp [hbC, hpiC]
      ring
    have hexp :
        Complex.exp
            (starRingEnd ℂ (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (t : ℂ) ^ 2)) *
          Complex.exp
            (Complex.I / (2 * (Λ.1 0 1 : ℂ)) *
              ((Λ.1 0 0 : ℂ) * (t : ℂ) ^ 2 + (Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 +
                2 * (t : ℂ) * ((v 0 : ℂ) - (ω : ℂ)) -
                2 * (ω : ℂ) * ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) =
        Complex.exp
            (starRingEnd ℂ (Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
              ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) *
          Complex.exp
            (starRingEnd ℂ (-Complex.I * ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 /
              (2 * (Λ.1 0 1 : ℂ))))) *
          Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, harg]
    calc
      saftConst (Λ.1 0 1) *
          Complex.exp
            (starRingEnd ℂ (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (t : ℂ) ^ 2)) *
          integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t *
        (saftConst (Λ.1 0 1) *
          Complex.exp
            (Complex.I / (2 * (Λ.1 0 1 : ℂ)) *
              ((Λ.1 0 0 : ℂ) * (t : ℂ) ^ 2 + (Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 +
                2 * (t : ℂ) * ((v 0 : ℂ) - (ω : ℂ)) -
                2 * (ω : ℂ) * ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))))) =
        saftConst (Λ.1 0 1) ^ 2 *
          (Complex.exp
              (starRingEnd ℂ (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (t : ℂ) ^ 2)) *
            Complex.exp
              (Complex.I / (2 * (Λ.1 0 1 : ℂ)) *
                ((Λ.1 0 0 : ℂ) * (t : ℂ) ^ 2 + (Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 +
                  2 * (t : ℂ) * ((v 0 : ℂ) - (ω : ℂ)) -
                  2 * (ω : ℂ) * ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))))) *
          integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t := by
        ring
      _ =
        saftConst (Λ.1 0 1) ^ 2 *
          (Complex.exp
              (starRingEnd ℂ (Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
                ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) *
            Complex.exp
              (starRingEnd ℂ (-Complex.I * ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 /
                (2 * (Λ.1 0 1 : ℂ)))))) *
          (Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
            integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t) := by
        rw [hexp]
        ring
  rw [hconv,
    fourierIntegral_integralConv (integrable_upChirp Λ.1 hf) (integrable_upChirp Λ.1 hg) ξ,
    saftSepIntegral_eq_fourierTransform hb v f ω, saftSepIntegral_eq_fourierTransform hb v g ω]
  dsimp only [ξ]
  calc
    (saftConst (Λ.1 0 1)) ^ 2 * star (saftPhase Λ v ω) *
        (𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) *
          𝓕 (upChirp Λ.1 g) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) =
      (saftConst (Λ.1 0 1)) ^ 2 *
        ((star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) * (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ)) *
        (𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) *
          𝓕 (upChirp Λ.1 g) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) := by
      rw [star_saftPhase_half_pow_mul_self]
    _ =
      saftConst (Λ.1 0 1) * (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) *
          𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) *
        (saftConst (Λ.1 0 1) * (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) *
          𝓕 (upChirp Λ.1 g) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) := by
      ring

/-- SAFT Convolution Theorem (`ReportFormatCP.tex:270-280`, Theorem 1
Part I): for $b = \Lambda_{0,1} \ne 0$ and $f, g \in L^1(\mathbb{R})$,
$$\widehat{(f *_{\boldsymbol{\Lambda}_S} g)}_{\boldsymbol{\Lambda}_S}(\omega) =
\Phi_{\boldsymbol{\Lambda}_S}(\omega) \widehat{f}_{\boldsymbol{\Lambda}_S}(\omega)
\widehat{g}_{\boldsymbol{\Lambda}_S}(\omega).$$ -/
theorem saft_saftConv {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    saft Λ v (saftConv Λ f g) ω = saftPhase Λ v ω * saft Λ v f ω * saft Λ v g ω := by
  rw [saft_saftConv_eq_mul_sepIntegral hb v hf hg ω, saftSepIntegral_eq hb v f ω,
    saftSepIntegral_eq hb v g ω]
  calc
    (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) * saftPhase Λ v ω * saft Λ v f ω *
        ((star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) * saftPhase Λ v ω * saft Λ v g ω) =
      (((star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ) * (star (saftPhase Λ v ω)) ^ (1 / 2 : ℂ)) *
        saftPhase Λ v ω) * (saftPhase Λ v ω * saft Λ v f ω * saft Λ v g ω) := by
      ring
    _ = (star (saftPhase Λ v ω) * saftPhase Λ v ω) *
        (saftPhase Λ v ω * saft Λ v f ω * saft Λ v g ω) := by
      rw [star_saftPhase_half_pow_mul_self]
    _ = saftPhase Λ v ω * saft Λ v f ω * saft Λ v g ω := by
      rw [star_saftPhase_mul, one_mul]

private lemma integrable_complex_gaussian :
    Integrable (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2)) := by
  have hreal : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  refine hreal.mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have harg : -((t : ℂ) ^ 2) = ((-t ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal]

private lemma fourierIntegral_complex_gaussian (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2)) ξ =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint :
      (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
          Complex.exp (-(t : ℂ) ^ 2)) =
        ∫ t : ℝ, Complex.exp (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-1 * (t : ℂ) ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hint, fourierIntegral_gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  have hpi : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have hexp : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [div_one, hexp, ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hexp : -(((-2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) / (4 * 1) =
      -(Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 := by
    push_cast
    ring
  rw [hpi, hexp]

private lemma fourierIntegral_complex_gaussian_ne_zero (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2)) ξ ≠ 0 := by
  rw [fourierIntegral_complex_gaussian]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos))
    (Complex.exp_ne_zero _)

private lemma saftPhase_ne_zero (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (ω : ℝ) :
    saftPhase Λ v ω ≠ 0 := by
  intro h0
  have hnorm := norm_saftPhase Λ v ω
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Concrete non-degenerate joint-hypothesis witness theorem for `fourierUnitary_stdConv`
using $f(t) = g(t) = e^{-t^2}$ at $\omega = 0$. -/
theorem fourierUnitary_stdConv_nonvacuous :
    ∃ (f g : ℝ → ℂ) (ω : ℝ),
      Integrable f ∧ Integrable g ∧
      fourierUnitary (stdConv f g) ω = fourierUnitary f ω * fourierUnitary g ω ∧
      fourierUnitary (stdConv f g) ω ≠ 0 := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) ^ 2)
  refine ⟨f, f, 0, integrable_complex_gaussian, integrable_complex_gaussian,
    fourierUnitary_stdConv integrable_complex_gaussian integrable_complex_gaussian 0, ?_⟩
  rw [fourierUnitary_stdConv integrable_complex_gaussian integrable_complex_gaussian 0,
    fourierUnitary_eq_fourierIntegral]
  have hc : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.two_pi_pos))
  exact mul_self_ne_zero.mpr (mul_ne_zero hc (fourierIntegral_complex_gaussian_ne_zero _))

/-- Concrete non-degenerate joint-hypothesis witness theorem for `saft_saftConv` using
$\boldsymbol{\Lambda} = \bigl[\begin{smallmatrix}0 & 1 \\ -1 & 0\end{smallmatrix}\bigr]$,
$\underline{\lambda} = (1, 1)$, and $f(t) = g(t) = e^{-t^2}$ at $\omega = 0$. -/
theorem saft_saftConv_nonvacuous :
    ∃ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (f g : ℝ → ℂ) (ω : ℝ),
      Λ.1 0 1 ≠ 0 ∧ Integrable f ∧ Integrable g ∧
      saft Λ v (saftConv Λ f g) ω = saftPhase Λ v ω * saft Λ v f ω * saft Λ v g ω ∧
      saft Λ v (saftConv Λ f g) ω ≠ 0 := by
  let Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨!![0, 1; -1, 0], by norm_num [Matrix.det_fin_two]⟩
  let v : Fin 2 → ℝ := ![1, 1]
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) ^ 2)
  have hb : Λ.1 0 1 ≠ 0 := by
    dsimp only [Λ]
    norm_num
  refine ⟨Λ, v, f, f, 0, hb, integrable_complex_gaussian, integrable_complex_gaussian,
    saft_saftConv hb v integrable_complex_gaussian integrable_complex_gaussian 0, ?_⟩
  rw [saft_saftConv hb v integrable_complex_gaussian integrable_complex_gaussian 0]
  have hup : upChirp Λ.1 f = f := by
    ext t
    rw [upChirp_apply, chirpMod_apply]
    have ha0 : Λ.1 0 0 = 0 := rfl
    simp [ha0]
  have hsaft_ne : saft Λ v f 0 ≠ 0 := by
    rw [saft_eq_fourierTransform hb, hup]
    have hb1 : Λ.1 0 1 = 1 := rfl
    have hK : saftConst (Λ.1 0 1) ≠ 0 := by
      rw [hb1, saftConst_of_pos zero_lt_one]
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))
    exact mul_ne_zero (mul_ne_zero hK (star_ne_zero.mpr (saftPhase_ne_zero Λ v 0)))
      (fourierIntegral_complex_gaussian_ne_zero _)
  exact mul_ne_zero (mul_ne_zero (saftPhase_ne_zero Λ v 0) hsaft_ne) hsaft_ne

end Papers.arxiv_1506_07240
