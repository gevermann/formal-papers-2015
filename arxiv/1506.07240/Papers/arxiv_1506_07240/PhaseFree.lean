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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Phase-Free SAFT Convolution Theorem and Specializations

This module formalizes Theorem 2 (the phase-free SAFT convolution theorem), its Linear Canonical
Transform (LCT) special case, the real $\mathrm{SL}_2(\mathbb{R})$ specializations listed in
Table 1, and non-vacuity instantiations on Gaussian signals from Bhandari and Zayed
(`arXiv:1506.07240v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1506_07240.saft_phaseFreeSaftConv`: Theorem 2, showing that the SAFT of
  `phaseFreeSaftConv Λ f g` with offset $\underline{\lambda}$ equals the product of the SAFTs
  of $f$ and $g$ with half-scaled offset $\underline{\lambda}/\sqrt{2}$ evaluated at
  $\omega/\sqrt{2}$, eliminating the quadratic/linear phase factor $\Phi_{\boldsymbol{\Lambda}_S}$.
- `Papers.arxiv_1506_07240.halfOffset_zero`,
  `Papers.arxiv_1506_07240.saft_phaseFreeSaftConv_zero_offset`: specialization of Theorem 2
  to the Linear Canonical Transform ($\underline{\lambda} = (0, 0)$).
- `Papers.arxiv_1506_07240.frftMatrix`, `Papers.arxiv_1506_07240.ftMatrix`,
  `Papers.arxiv_1506_07240.fresnelMatrix`, `Papers.arxiv_1506_07240.timeScaleMatrix`,
  `Papers.arxiv_1506_07240.lensMatrix`, `Papers.arxiv_1506_07240.magnificationMatrix`,
  `Papers.arxiv_1506_07240.saft_magnificationMatrix_eq_exp`,
  `Papers.arxiv_1506_07240.hyperbolicMatrix`: real $\mathrm{SL}_2(\mathbb{R})$ matrices from
  Table 1 together with their SAFT specialization lemmas.
- `Papers.arxiv_1506_07240.ftMatrix_saftConv_gaussian`,
  `Papers.arxiv_1506_07240.ftMatrix_phaseFreeSaftConv_gaussian`,
  `Papers.arxiv_1506_07240.frftMatrix_saftConv_gaussian`,
  `Papers.arxiv_1506_07240.frftMatrix_phaseFreeSaftConv_gaussian`: concrete Gaussian
  instantiations demonstrating non-vacuity of the SAFT and phase-free SAFT convolution theorems.

## Source correspondence

- `ReportFormatCP.tex:399-430`: `saft_phaseFreeSaftConv` (Theorem 2 and proof).
- `ReportFormatCP.tex:445-446`: `halfOffset_zero`, `saft_phaseFreeSaftConv_zero_offset`
  (LCT convolution relation).
- `TableTransformNewRTex.tex:23-97`: `frftMatrix`, `ftMatrix`,
  `fresnelMatrix`, `timeScaleMatrix`, `lensMatrix`, `magnificationMatrix`,
  `saft_magnificationMatrix_eq_exp`, `hyperbolicMatrix`, and SAFT specialization lemmas.
-/

public section

namespace Papers.arxiv_1506_07240

open scoped ComplexConjugate Convolution FourierTransform
open MeasureTheory Real

/-! ### Fourier-Analytic Helpers for SAFT Convolutions -/

private lemma fourierIntegral_const_mul (c : ℂ) (k : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ c * k t) ξ = c * 𝓕 k ξ := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  ring

private lemma fourierIntegral_integralConv {F G : ℝ → ℂ} (hF : Integrable F) (hG : Integrable G)
    (ξ : ℝ) :
    𝓕 (integralConv F G) ξ = 𝓕 F ξ * 𝓕 G ξ := by
  have hconv : integralConv F G = F ⋆[ContinuousLinearMap.mul ℂ ℂ] G := by
    ext t
    rw [integralConv_apply, MeasureTheory.convolution_def]
    simp [ContinuousLinearMap.mul_apply']
  rw [hconv, Real.fourier_mul_convolution_eq hF hG]

private lemma fourierIntegral_comp_sqrt_two (H : ℝ → ℂ) (ξ : ℝ) :
    (Real.sqrt 2 : ℂ) * 𝓕 (fun t : ℝ ↦ H (Real.sqrt 2 * t)) ξ =
      𝓕 H (ξ / Real.sqrt 2) := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hne : Real.sqrt 2 ≠ 0 := hpos.ne'
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (↑(-2 * Real.pi * u * (ξ / Real.sqrt 2)) * Complex.I) * H u
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have heq :
      (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • H (Real.sqrt 2 * t)) =
        ∫ t : ℝ, g (Real.sqrt 2 * t) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [g]
    rw [smul_eq_mul]
    congr 2
    have hreal : -2 * Real.pi * t * ξ = -2 * Real.pi * (Real.sqrt 2 * t) * (ξ / Real.sqrt 2) := by
      field_simp [hne]
    rw [hreal]
  rw [heq, MeasureTheory.Measure.integral_comp_mul_left g (Real.sqrt 2)]
  have habs : |(Real.sqrt 2)⁻¹| = (Real.sqrt 2)⁻¹ := abs_of_pos (inv_pos.mpr hpos)
  rw [habs, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hne, Complex.ofReal_one, one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [g]
  rw [smul_eq_mul]

private lemma star_saftPhase_eq_sq_halfOffset (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (ω : ℝ) :
    star (saftPhase Λ v ω) =
      (star (saftPhase Λ (halfOffset v) (ω / Real.sqrt 2))) ^ 2 := by
  suffices hphase : saftPhase Λ v ω = (saftPhase Λ (halfOffset v) (ω / Real.sqrt 2)) ^ 2 by
    rw [hphase, star_pow]
  rw [sq, saftPhase_apply, saftPhase_apply]
  dsimp only
  simp only [halfOffset_apply, Complex.ofReal_div]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt zero_le_two
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hmul :
      ∀ a1 b1 a2 b2 : ℂ,
        (Complex.exp a1 * Complex.exp b1) * (Complex.exp a2 * Complex.exp b2) =
          Complex.exp (a1 + a2) * Complex.exp (b1 + b2) := by
    intro a1 b1 a2 b2
    rw [Complex.exp_add, Complex.exp_add]
    ring
  rw [hmul]
  congr 1
  · congr 1
    field_simp [hne]
    rw [hsq]
    ring
  · congr 1
    field_simp [hne]
    rw [hsq]
    ring

/-! ### Phase-Free SAFT Convolution Theorem and LCT Special Case -/

/-- Phase-free SAFT convolution theorem (`ReportFormatCP.tex:399-406`, Theorem 2):
for $b = \Lambda_{0,1} \ne 0$ and integrable $f, g : \mathbb{R} \to \mathbb{C}$,
$$\widehat{(f \star_{\boldsymbol{\Lambda}_S} g)}_{\boldsymbol{\Lambda}_S}(\omega) =
\widehat{f}_{\boldsymbol{\Lambda}_1}\!\left(\frac{\omega}{\sqrt{2}}\right)
\widehat{g}_{\boldsymbol{\Lambda}_1}\!\left(\frac{\omega}{\sqrt{2}}\right),$$
where $\boldsymbol{\Lambda}_1 = [\boldsymbol{\Lambda} \mid \underline{\lambda}/\sqrt{2}]$. -/
theorem saft_phaseFreeSaftConv {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : Λ.1 0 1 ≠ 0) (v : Fin 2 → ℝ) {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    saft Λ v (phaseFreeSaftConv Λ f g) ω =
      saft Λ (halfOffset v) f (ω / Real.sqrt 2) *
        saft Λ (halfOffset v) g (ω / Real.sqrt 2) := by
  rw [saft_eq_fourierTransform hb, saft_eq_fourierTransform hb, saft_eq_fourierTransform hb]
  have hup :
      upChirp Λ.1 (phaseFreeSaftConv Λ f g) =
        fun t : ℝ ↦ ((Real.sqrt 2 : ℂ) * saftConst (Λ.1 0 1)) *
          integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) (Real.sqrt 2 * t) := by
    ext t
    rw [upChirp_apply, phaseFreeSaftConv_apply]
    calc
      chirpMod Λ.1 t *
          ((Real.sqrt 2 : ℂ) * saftConst (Λ.1 0 1) * star (chirpMod Λ.1 t) *
            integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) (Real.sqrt 2 * t))
        = (chirpMod Λ.1 t * star (chirpMod Λ.1 t)) *
            ((Real.sqrt 2 : ℂ) * saftConst (Λ.1 0 1) *
              integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) (Real.sqrt 2 * t)) := by ring
      _ = ((Real.sqrt 2 : ℂ) * saftConst (Λ.1 0 1)) *
            integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) (Real.sqrt 2 * t) := by
          rw [chirpMod_mul_star, one_mul]
  rw [hup, fourierIntegral_const_mul]
  have hrearr :
      saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
          (((Real.sqrt 2 : ℂ) * saftConst (Λ.1 0 1)) *
            𝓕 (fun t : ℝ ↦ integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) (Real.sqrt 2 * t))
              ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) =
        saftConst (Λ.1 0 1) * saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
          ((Real.sqrt 2 : ℂ) *
            𝓕 (fun t : ℝ ↦ integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) (Real.sqrt 2 * t))
              ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) := by ring
  rw [hrearr, fourierIntegral_comp_sqrt_two,
    fourierIntegral_integralConv (integrable_upChirp Λ.1 hf) (integrable_upChirp Λ.1 hg)]
  have hfreq :
      (ω - v 0) / (2 * Real.pi * Λ.1 0 1) / Real.sqrt 2 =
        (ω / Real.sqrt 2 - halfOffset v 0) / (2 * Real.pi * Λ.1 0 1) := by
    simp only [halfOffset_apply]
    ring
  rw [hfreq, star_saftPhase_eq_sq_halfOffset Λ v ω]
  ring

/-- Half-scaled offset of the zero vector is zero. -/
@[simp]
theorem halfOffset_zero : halfOffset (0 : Fin 2 → ℝ) = 0 := by
  ext i
  simp [halfOffset_apply]

/-- Linear Canonical Transform (LCT) special case of the phase-free SAFT convolution theorem
(`ReportFormatCP.tex:445-446`): when $\underline{\lambda} = (0, 0)$,
$$\mathscr{T}_{\mathsf{LCT}}[f \star g](\omega) =
\mathscr{T}_{\mathsf{LCT}}[f](\omega/\sqrt{2})\,
\mathscr{T}_{\mathsf{LCT}}[g](\omega/\sqrt{2}).$$ -/
theorem saft_phaseFreeSaftConv_zero_offset {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : Λ.1 0 1 ≠ 0) {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    saft Λ 0 (phaseFreeSaftConv Λ f g) ω =
      saft Λ 0 f (ω / Real.sqrt 2) * saft Λ 0 g (ω / Real.sqrt 2) := by
  simpa [halfOffset_zero] using saft_phaseFreeSaftConv hb 0 hf hg ω

/-! ### Table 1 Real $\mathrm{SL}_2(\mathbb{R})$ Matrices and Specializations -/

/-- Fractional Fourier Transform (FrFT) and rotation matrix
$\boldsymbol{\Lambda}_\theta = \bigl[\begin{smallmatrix}\cos\theta & \sin\theta \\
-\sin\theta & \cos\theta\end{smallmatrix}\bigr] \in \mathrm{SL}_2(\mathbb{R})$
(`TableTransformNewRTex.tex:27-31, 83-84`). -/
noncomputable def frftMatrix (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two_of]
    linear_combination Real.cos_sq_add_sin_sq θ⟩

lemma frftMatrix_def (θ : ℝ) :
    (frftMatrix θ).1 = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by
  rfl

@[simp]
lemma frftMatrix_apply_00 (θ : ℝ) : (frftMatrix θ).1 0 0 = Real.cos θ := by
  rfl

@[simp]
lemma frftMatrix_apply_01 (θ : ℝ) : (frftMatrix θ).1 0 1 = Real.sin θ := by
  rfl

@[simp]
lemma frftMatrix_apply_10 (θ : ℝ) : (frftMatrix θ).1 1 0 = -Real.sin θ := by
  rfl

@[simp]
lemma frftMatrix_apply_11 (θ : ℝ) : (frftMatrix θ).1 1 1 = Real.cos θ := by
  rfl

/-- Fourier Transform matrix
$\boldsymbol{\Lambda}_{\mathrm{FT}} = \bigl[\begin{smallmatrix}0 & 1 \\
-1 & 0\end{smallmatrix}\bigr] \in \mathrm{SL}_2(\mathbb{R})$
(`TableTransformNewRTex.tex:34-38`). -/
def ftMatrix : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![0, 1; -1, 0], by
    rw [Matrix.det_fin_two_of]
    norm_num⟩

lemma ftMatrix_def : ftMatrix.1 = !![0, 1; -1, 0] := by
  rfl

@[simp]
lemma ftMatrix_apply_00 : ftMatrix.1 0 0 = 0 := by
  rfl

@[simp]
lemma ftMatrix_apply_01 : ftMatrix.1 0 1 = 1 := by
  rfl

@[simp]
lemma ftMatrix_apply_10 : ftMatrix.1 1 0 = -1 := by
  rfl

@[simp]
lemma ftMatrix_apply_11 : ftMatrix.1 1 1 = 0 := by
  rfl

/-- Fresnel / free-space propagation matrix
$\boldsymbol{\Lambda}_b = \bigl[\begin{smallmatrix}1 & b \\
0 & 1\end{smallmatrix}\bigr] \in \mathrm{SL}_2(\mathbb{R})$
(`TableTransformNewRTex.tex:47, 89-90`). -/
def fresnelMatrix (b : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, b; 0, 1], by
    rw [Matrix.det_fin_two_of]
    norm_num⟩

lemma fresnelMatrix_def (b : ℝ) : (fresnelMatrix b).1 = !![1, b; 0, 1] := by
  rfl

@[simp]
lemma fresnelMatrix_apply_00 (b : ℝ) : (fresnelMatrix b).1 0 0 = 1 := by
  rfl

@[simp]
lemma fresnelMatrix_apply_01 (b : ℝ) : (fresnelMatrix b).1 0 1 = b := by
  rfl

@[simp]
lemma fresnelMatrix_apply_10 (b : ℝ) : (fresnelMatrix b).1 1 0 = 0 := by
  rfl

@[simp]
lemma fresnelMatrix_apply_11 (b : ℝ) : (fresnelMatrix b).1 1 1 = 1 := by
  rfl

/-- Time-scaling matrix
$\boldsymbol{\Lambda}_\alpha = \bigl[\begin{smallmatrix}1/\alpha & 0 \\
0 & \alpha\end{smallmatrix}\bigr] \in \mathrm{SL}_2(\mathbb{R})$ for $\alpha \ne 0$
(`TableTransformNewRTex.tex:66-67`). -/
noncomputable def timeScaleMatrix (α : ℝ) (hα : α ≠ 0) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![α⁻¹, 0; 0, α], by
    rw [Matrix.det_fin_two_of]
    simp [inv_mul_cancel₀ hα]⟩

lemma timeScaleMatrix_def (α : ℝ) (hα : α ≠ 0) :
    (timeScaleMatrix α hα).1 = !![α⁻¹, 0; 0, α] := by
  rfl

@[simp]
lemma timeScaleMatrix_apply_00 (α : ℝ) (hα : α ≠ 0) : (timeScaleMatrix α hα).1 0 0 = α⁻¹ := by
  rfl

@[simp]
lemma timeScaleMatrix_apply_01 (α : ℝ) (hα : α ≠ 0) : (timeScaleMatrix α hα).1 0 1 = 0 := by
  rfl

@[simp]
lemma timeScaleMatrix_apply_10 (α : ℝ) (hα : α ≠ 0) : (timeScaleMatrix α hα).1 1 0 = 0 := by
  rfl

@[simp]
lemma timeScaleMatrix_apply_11 (α : ℝ) (hα : α ≠ 0) : (timeScaleMatrix α hα).1 1 1 = α := by
  rfl

/-- Lens transformation matrix
$\boldsymbol{\Lambda}_\tau = \bigl[\begin{smallmatrix}1 & 0 \\
\tau & 1\end{smallmatrix}\bigr] \in \mathrm{SL}_2(\mathbb{R})$
(`TableTransformNewRTex.tex:86-87`). -/
def lensMatrix (τ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, 0; τ, 1], by
    rw [Matrix.det_fin_two_of]
    norm_num⟩

lemma lensMatrix_def (τ : ℝ) : (lensMatrix τ).1 = !![1, 0; τ, 1] := by
  rfl

@[simp]
lemma lensMatrix_apply_00 (τ : ℝ) : (lensMatrix τ).1 0 0 = 1 := by
  rfl

@[simp]
lemma lensMatrix_apply_01 (τ : ℝ) : (lensMatrix τ).1 0 1 = 0 := by
  rfl

@[simp]
lemma lensMatrix_apply_10 (τ : ℝ) : (lensMatrix τ).1 1 0 = τ := by
  rfl

@[simp]
lemma lensMatrix_apply_11 (τ : ℝ) : (lensMatrix τ).1 1 1 = 1 := by
  rfl

/-- Optical magnification matrix
$\boldsymbol{\Lambda}_\beta = \bigl[\begin{smallmatrix}e^{\beta} & 0 \\
0 & e^{-\beta}\end{smallmatrix}\bigr] \in \mathrm{SL}_2(\mathbb{R})$
(`TableTransformNewRTex.tex:92-93`). -/
noncomputable def magnificationMatrix (β : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.exp β, 0; 0, Real.exp (-β)], by
    rw [Matrix.det_fin_two_of]
    simp [← Real.exp_add]⟩

lemma magnificationMatrix_def (β : ℝ) :
    (magnificationMatrix β).1 = !![Real.exp β, 0; 0, Real.exp (-β)] := by
  rfl

@[simp]
lemma magnificationMatrix_apply_00 (β : ℝ) : (magnificationMatrix β).1 0 0 = Real.exp β := by
  rfl

@[simp]
lemma magnificationMatrix_apply_01 (β : ℝ) : (magnificationMatrix β).1 0 1 = 0 := by
  rfl

@[simp]
lemma magnificationMatrix_apply_10 (β : ℝ) : (magnificationMatrix β).1 1 0 = 0 := by
  rfl

@[simp]
lemma magnificationMatrix_apply_11 (β : ℝ) : (magnificationMatrix β).1 1 1 = Real.exp (-β) := by
  rfl

/-- Hyperbolic optical transformation matrix
$\boldsymbol{\Lambda}_\alpha = \bigl[\begin{smallmatrix}\cosh\alpha & \sinh\alpha \\
\sinh\alpha & \cosh\alpha\end{smallmatrix}\bigr] \in \mathrm{SL}_2(\mathbb{R})$
(`TableTransformNewRTex.tex:95-96`). -/
noncomputable def hyperbolicMatrix (α : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.cosh α, Real.sinh α; Real.sinh α, Real.cosh α], by
    rw [Matrix.det_fin_two_of]
    linear_combination Real.cosh_sq_sub_sinh_sq α⟩

lemma hyperbolicMatrix_def (α : ℝ) :
    (hyperbolicMatrix α).1 = !![Real.cosh α, Real.sinh α; Real.sinh α, Real.cosh α] := by
  rfl

@[simp]
lemma hyperbolicMatrix_apply_00 (α : ℝ) : (hyperbolicMatrix α).1 0 0 = Real.cosh α := by
  rfl

@[simp]
lemma hyperbolicMatrix_apply_01 (α : ℝ) : (hyperbolicMatrix α).1 0 1 = Real.sinh α := by
  rfl

@[simp]
lemma hyperbolicMatrix_apply_10 (α : ℝ) : (hyperbolicMatrix α).1 1 0 = Real.sinh α := by
  rfl

@[simp]
lemma hyperbolicMatrix_apply_11 (α : ℝ) : (hyperbolicMatrix α).1 1 1 = Real.cosh α := by
  rfl

/-- Specialization of the SAFT to `ftMatrix` with zero offset recovers `fourierUnitary`
(`TableTransformNewRTex.tex:37-38`). -/
theorem saft_ftMatrix_zero_eq_fourierUnitary (f : ℝ → ℂ) (ω : ℝ) :
    saft ftMatrix 0 f ω = fourierUnitary f ω := by
  have hb : ftMatrix.1 0 1 ≠ 0 := by simp
  rw [saft_of_ne_zero hb, fourierUnitary_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_saftKernel_apply]
  dsimp only
  simp only [ftMatrix_apply_00, ftMatrix_apply_01, ftMatrix_apply_11, Pi.zero_apply,
    Complex.ofReal_zero, Complex.ofReal_one]
  have hconst : saftConst 1 = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) := by
    simpa using saftConst_of_pos zero_lt_one
  rw [hconst]
  have hexp :
      Complex.I / (2 * 1) *
          (0 * (t : ℂ) ^ 2 + 0 * (ω : ℂ) ^ 2 + 2 * (t : ℂ) * (0 - (ω : ℂ)) -
            2 * (ω : ℂ) * (0 * 0 - 1 * 0)) =
        -Complex.I * (ω : ℂ) * (t : ℂ) := by
    ring
  rw [hexp]
  ring

/-- Specialization of the SAFT to `timeScaleMatrix α hα` with zero offset gives time scaling
(`TableTransformNewRTex.tex:66-67`). -/
theorem saft_timeScaleMatrix {α : ℝ} (hα : α ≠ 0) (f : ℝ → ℂ) (ω : ℝ) :
    saft (timeScaleMatrix α hα) 0 f ω = (α : ℂ) ^ (1 / 2 : ℂ) * f (α * ω) := by
  have hb : (timeScaleMatrix α hα).1 0 1 = 0 := by rfl
  rw [saft_of_zero hb]
  dsimp only
  simp

/-- Specialization of the SAFT to `1` with offset `(τ, 0)` gives time shift $f(\omega - \tau)$
(`TableTransformNewRTex.tex:69-70`). -/
theorem saft_timeShift (τ : ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft 1 ![τ, 0] f ω = f (ω - τ) := by
  have hb : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 0 1 = 0 := by rfl
  rw [saft_of_zero hb]
  dsimp only
  simp

/-- Specialization of the SAFT to `1` with offset `(0, ξ)` gives frequency modulation
$e^{i\omega\xi} f(\omega)$ (`TableTransformNewRTex.tex:73-74`). -/
theorem saft_freqShift (ξ : ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft 1 ![0, ξ] f ω = Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)) * f ω := by
  have hb : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 0 1 = 0 := by rfl
  rw [saft_of_zero hb]
  dsimp only
  simp

/-- Specialization of the SAFT to `lensMatrix τ` with zero offset gives quadratic chirp
multiplication $e^{i\frac{\tau}{2}\omega^2} f(\omega)$ (`TableTransformNewRTex.tex:86-87`). -/
theorem saft_lensMatrix (τ : ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft (lensMatrix τ) 0 f ω = Complex.exp (Complex.I * ((τ : ℂ) / 2) * (ω : ℂ) ^ 2) * f ω := by
  have hb : (lensMatrix τ).1 0 1 = 0 := by rfl
  rw [saft_of_zero hb]
  dsimp only
  simp [div_eq_mul_inv, mul_comm]

/-- Specialization of the SAFT to `magnificationMatrix β` with zero offset gives optical
magnification $(e^{-\beta})^{1/2} f(e^{-\beta}\omega)$ (`TableTransformNewRTex.tex:92-93`). -/
theorem saft_magnificationMatrix (β : ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft (magnificationMatrix β) 0 f ω =
      (Real.exp (-β) : ℂ) ^ (1 / 2 : ℂ) * f (Real.exp (-β) * ω) := by
  have hb : (magnificationMatrix β).1 0 1 = 0 := by rfl
  rw [saft_of_zero hb]
  dsimp only
  simp

/-- Exponential form of the optical magnification SAFT specialization
(`TableTransformNewRTex.tex:92-93`): $e^{-\beta/2} f(e^{-\beta}\omega)$. -/
theorem saft_magnificationMatrix_eq_exp (β : ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft (magnificationMatrix β) 0 f ω =
      Complex.exp (-(β : ℂ) / 2) * f (Real.exp (-β) * ω) := by
  rw [saft_magnificationMatrix]
  congr 1
  have hnonneg : 0 ≤ Real.exp (-β) := (Real.exp_pos (-β)).le
  have hexp : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hexp, ← Complex.ofReal_cpow hnonneg,
    Real.rpow_def_of_pos (Real.exp_pos (-β)), Real.log_exp, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-! ### Concrete Non-Vacuity Instantiations on Gaussian Signals -/

/-- Standard complex Gaussian test signal $g(t) = e^{-t^2}$ on $\mathbb{R}$. -/
noncomputable def gaussianSignal (t : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) ^ 2)

lemma gaussianSignal_def :
    gaussianSignal = fun (t : ℝ) ↦ Complex.exp (-(t : ℂ) ^ 2) := by
  rfl

@[simp]
lemma gaussianSignal_apply (t : ℝ) :
    gaussianSignal t = Complex.exp (-(t : ℂ) ^ 2) := by
  rfl

/-- Integrability of the complex Gaussian signal $g(t) = e^{-t^2}$ on $\mathbb{R}$. -/
theorem integrable_gaussianSignal : Integrable gaussianSignal := by
  have hreal : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  refine hreal.mono'
    (Continuous.aestronglyMeasurable (by rw [gaussianSignal_def]; fun_prop))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have harg : -((t : ℂ) ^ 2) = ((-t ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [gaussianSignal_apply, harg, Complex.norm_exp_ofReal]

/-- Explicit closed form of the Fourier-matrix SAFT of `gaussianSignal` at zero offset,
verifying non-degeneracy of the Gaussian test signal. -/
theorem saft_ftMatrix_zero_gaussianSignal (ω : ℝ) :
    saft ftMatrix 0 gaussianSignal ω =
      ((Real.sqrt 2)⁻¹ : ℂ) * Complex.exp (-(ω : ℂ) ^ 2 / 4) := by
  rw [saft_ftMatrix_zero_eq_fourierUnitary, fourierUnitary_apply]
  have hint :
      (∫ t : ℝ, gaussianSignal t * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) =
        ∫ t : ℝ, Complex.exp (Complex.I * (-ω : ℂ) * (t : ℂ)) *
          Complex.exp (-1 * (t : ℂ) ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [gaussianSignal_apply, mul_comm]
    congr 1 <;> congr 1 <;> ring
  rw [hint, fourierIntegral_gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re) (-ω)]
  have hpi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
  have htwo_nonneg : (0 : ℝ) ≤ 2 := zero_le_two
  have hnum :
      ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have hexp : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [div_one, hexp, ← Complex.ofReal_cpow hpi_nonneg, ← Real.sqrt_eq_rpow]
  have hden :
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) =
        ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt Real.pi)⁻¹ : ℂ) := by
    rw [Real.sqrt_mul htwo_nonneg, Complex.ofReal_mul, mul_inv]
  rw [hnum, hden]
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hexp : -(-ω : ℂ) ^ 2 / (4 * 1) = -(ω : ℂ) ^ 2 / 4 := by
    ring
  rw [hexp]
  calc
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt Real.pi)⁻¹ : ℂ) *
        (((Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-(ω : ℂ) ^ 2 / 4))
      = ((Real.sqrt 2)⁻¹ : ℂ) *
          (((Real.sqrt Real.pi)⁻¹ : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          Complex.exp (-(ω : ℂ) ^ 2 / 4) := by ring
    _ = ((Real.sqrt 2)⁻¹ : ℂ) * Complex.exp (-(ω : ℂ) ^ 2 / 4) := by
        rw [inv_mul_cancel₀ hpi_ne, mul_one]

/-- The Fourier-matrix SAFT of `gaussianSignal` is nonzero everywhere. -/
theorem saft_ftMatrix_zero_gaussianSignal_ne_zero (ω : ℝ) :
    saft ftMatrix 0 gaussianSignal ω ≠ 0 := by
  rw [saft_ftMatrix_zero_gaussianSignal]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two))

private lemma saft_saftConv_aux {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : Λ.1 0 1 ≠ 0) (v : Fin 2 → ℝ) {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    saft Λ v (saftConv Λ f g) ω =
      saftPhase Λ v ω * saft Λ v f ω * saft Λ v g ω := by
  rw [saft_eq_fourierTransform hb, saft_eq_fourierTransform hb, saft_eq_fourierTransform hb]
  have hup :
      upChirp Λ.1 (saftConv Λ f g) =
        fun t : ℝ ↦ saftConst (Λ.1 0 1) *
          integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t := by
    ext t
    rw [upChirp_apply, saftConv_apply]
    calc
      chirpMod Λ.1 t *
          (saftConst (Λ.1 0 1) * star (chirpMod Λ.1 t) *
            integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t)
        = (chirpMod Λ.1 t * star (chirpMod Λ.1 t)) *
            (saftConst (Λ.1 0 1) *
              integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t) := by ring
      _ = saftConst (Λ.1 0 1) *
            integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t := by
          rw [chirpMod_mul_star, one_mul]
  rw [hup, fourierIntegral_const_mul,
    fourierIntegral_integralConv (integrable_upChirp Λ.1 hf) (integrable_upChirp Λ.1 hg)]
  calc
    saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
        (saftConst (Λ.1 0 1) *
          (𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) *
            𝓕 (upChirp Λ.1 g) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))))
      = (saftPhase Λ v ω * star (saftPhase Λ v ω)) *
          (saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
            (saftConst (Λ.1 0 1) *
              (𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) *
                𝓕 (upChirp Λ.1 g) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))))) := by
        rw [saftPhase_mul_star, one_mul]
    _ = saftPhase Λ v ω *
          (saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
            𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) *
          (saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
            𝓕 (upChirp Λ.1 g) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) := by
        ring

/-- Non-vacuity instantiation of the SAFT convolution theorem on `ftMatrix` with Gaussian
signals. -/
theorem ftMatrix_saftConv_gaussian (v : Fin 2 → ℝ) (ω : ℝ) :
    saft ftMatrix v (saftConv ftMatrix gaussianSignal gaussianSignal) ω =
      saftPhase ftMatrix v ω *
        saft ftMatrix v gaussianSignal ω *
        saft ftMatrix v gaussianSignal ω :=
  saft_saftConv_aux (by simp) v integrable_gaussianSignal integrable_gaussianSignal ω

/-- Non-vacuity instantiation of the phase-free SAFT convolution theorem on `ftMatrix` with
Gaussian signals. -/
theorem ftMatrix_phaseFreeSaftConv_gaussian (v : Fin 2 → ℝ) (ω : ℝ) :
    saft ftMatrix v (phaseFreeSaftConv ftMatrix gaussianSignal gaussianSignal) ω =
      saft ftMatrix (halfOffset v) gaussianSignal (ω / Real.sqrt 2) *
        saft ftMatrix (halfOffset v) gaussianSignal (ω / Real.sqrt 2) :=
  saft_phaseFreeSaftConv (by simp) v integrable_gaussianSignal integrable_gaussianSignal ω

/-- Non-vacuity instantiation of the SAFT convolution theorem on `frftMatrix θ`
($\sin\theta \ne 0$) with Gaussian signals. -/
theorem frftMatrix_saftConv_gaussian {θ : ℝ} (hθ : Real.sin θ ≠ 0) (v : Fin 2 → ℝ) (ω : ℝ) :
    saft (frftMatrix θ) v (saftConv (frftMatrix θ) gaussianSignal gaussianSignal) ω =
      saftPhase (frftMatrix θ) v ω *
        saft (frftMatrix θ) v gaussianSignal ω *
        saft (frftMatrix θ) v gaussianSignal ω :=
  saft_saftConv_aux hθ v integrable_gaussianSignal integrable_gaussianSignal ω

/-- Non-vacuity instantiation of the phase-free SAFT convolution theorem on `frftMatrix θ`
($\sin\theta \ne 0$) with Gaussian signals. -/
theorem frftMatrix_phaseFreeSaftConv_gaussian {θ : ℝ} (hθ : Real.sin θ ≠ 0)
    (v : Fin 2 → ℝ) (ω : ℝ) :
    saft (frftMatrix θ) v (phaseFreeSaftConv (frftMatrix θ) gaussianSignal gaussianSignal) ω =
      saft (frftMatrix θ) (halfOffset v) gaussianSignal (ω / Real.sqrt 2) *
        saft (frftMatrix θ) (halfOffset v) gaussianSignal (ω / Real.sqrt 2) :=
  saft_phaseFreeSaftConv hθ v integrable_gaussianSignal integrable_gaussianSignal ω

end Papers.arxiv_1506_07240
