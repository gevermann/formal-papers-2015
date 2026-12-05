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
public import Papers.arxiv_1506_07240.PhaseFree
public import PaperLib.Analysis.LinearCanonicalTransform.OffsetConvolution

/-!
# Complete Table 1 Specializations and Complex SAFT Parameters

This module formalizes the remaining SAFT specializations and all five complex-parameter matrix
entries from Table 1 (`TableTransformNewRTex.tex:23-97`) of Bhandari and Zayed
(`arXiv:1506.07240v1`), together with bridge theorems to `PaperLib`'s 1D OLCT convolution
operators, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1506_07240.saft_lct`, `Papers.arxiv_1506_07240.saft_lct_zero`:
  Table 1 Row 1 zero-offset Linear Canonical Transform specializations for $b \ne 0$ and $b = 0$.
- `Papers.arxiv_1506_07240.saft_frftMatrix`,
  `Papers.arxiv_1506_07240.saft_frftMatrix_of_sin_eq_zero`,
  `Papers.arxiv_1506_07240.saft_offsetFrftMatrix`,
  `Papers.arxiv_1506_07240.saft_offsetFrftMatrix_of_sin_eq_zero`,
  `Papers.arxiv_1506_07240.saft_offsetFtMatrix`,
  `Papers.arxiv_1506_07240.saft_fresnelMatrix`,
  `Papers.arxiv_1506_07240.saft_fresnelMatrix_zero`,
  `Papers.arxiv_1506_07240.saft_hyperbolicMatrix`,
  `Papers.arxiv_1506_07240.saft_hyperbolicMatrix_zero`: explicit SAFT integral and degenerate
  formulas for the remaining real $\mathrm{SL}_2(\mathbb{R})$ entries in Table 1.
- `Papers.arxiv_1506_07240.saftConstC`, `Papers.arxiv_1506_07240.saftComplex`,
  `Papers.arxiv_1506_07240.saftComplex_eq_saft`: complex-parameter analytic SAFT extension
  coinciding with `saft` on real $\mathrm{SL}_2(\mathbb{R})$ parameters with $b \ne 0$.
- `Papers.arxiv_1506_07240.laplaceMatrix`, `Papers.arxiv_1506_07240.laplaceSL2C`,
  `Papers.arxiv_1506_07240.saftComplex_laplaceMatrix`: Laplace transform entry in
  $\mathrm{SL}_2(\mathbb{C})$ and its bilateral Laplace integral reduction.
- `Papers.arxiv_1506_07240.fractionalLaplaceMatrix`,
  `Papers.arxiv_1506_07240.fractionalLaplaceSL2C`,
  `Papers.arxiv_1506_07240.saftComplex_fractionalLaplaceMatrix`: Fractional Laplace transform
  entry in $\mathrm{SL}_2(\mathbb{C})$.
- `Papers.arxiv_1506_07240.gaussWeierstrassMatrix`,
  `Papers.arxiv_1506_07240.gaussWeierstrassSL2C`,
  `Papers.arxiv_1506_07240.saftComplex_gaussWeierstrassMatrix`: Gauss--Weierstrass entry in
  $\mathrm{SL}_2(\mathbb{C})$ and its heat-kernel reduction.
- `Papers.arxiv_1506_07240.bilateralLaplaceMatrix`,
  `Papers.arxiv_1506_07240.bilateralLaplaceMatrix_det_ne_one`,
  `Papers.arxiv_1506_07240.saftComplex_bilateralLaplaceMatrix`,
  `Papers.arxiv_1506_07240.bargmannMatrix`,
  `Papers.arxiv_1506_07240.bargmannMatrix_det_ne_one`,
  `Papers.arxiv_1506_07240.saftComplex_bargmannMatrix`: determinant checks and explicit
  `saftComplex` integral reductions for the printed Table 1 Bilateral Laplace ($b \ne 0$) and
  Bargmann matrices.
- `Papers.arxiv_1506_07240.chirpModComplex`,
  `Papers.arxiv_1506_07240.chirpModComplex_gaussWeierstrass_norm_sq_ne_one`: non-unitarity of
  complex-parameter chirp modulation, explaining why the unit-modulus cancellation in Theorem 1
  holds strictly for real parameters.
- `Papers.arxiv_1506_07240.saftConv_eq_olctConv1D`,
  `Papers.arxiv_1506_07240.invSaftConv_eq_olctDualConv1D`: bridge identities relating `saftConv`
  and `invSaftConv` for $b \ne 0$ to `MeasureTheory.olctConv1D` and
  `MeasureTheory.olctDualConv1D`.

## Source correspondence

- `TableTransformNewRTex.tex:23-24`: `saft_lct`, `saft_lct_zero`.
- `TableTransformNewRTex.tex:27-35`: `saft_offsetFrftMatrix`,
  `saft_offsetFrftMatrix_of_sin_eq_zero`, `saft_frftMatrix`, `saft_frftMatrix_of_sin_eq_zero`,
  `saft_offsetFtMatrix`.
- `TableTransformNewRTex.tex:40-41`: `laplaceMatrix`, `laplaceSL2C`,
  `saftComplex_laplaceMatrix`.
- `TableTransformNewRTex.tex:44-45`: `fractionalLaplaceMatrix`, `fractionalLaplaceSL2C`,
  `saftComplex_fractionalLaplaceMatrix`.
- `TableTransformNewRTex.tex:47, 89-90`: `saft_fresnelMatrix`, `saft_fresnelMatrix_zero`.
- `TableTransformNewRTex.tex:49`: `bilateralLaplaceMatrix`, `det_bilateralLaplaceMatrix`,
  `bilateralLaplaceMatrix_det_ne_one`, `saftComplex_bilateralLaplaceMatrix`.
- `TableTransformNewRTex.tex:51`: `gaussWeierstrassMatrix`, `gaussWeierstrassSL2C`,
  `saftComplex_gaussWeierstrassMatrix`.
- `TableTransformNewRTex.tex:53-56`: `bargmannMatrix`, `det_bargmannMatrix`,
  `bargmannMatrix_det_ne_one`, `saftComplex_bargmannMatrix`.
- `TableTransformNewRTex.tex:95-96`: `saft_hyperbolicMatrix`, `saft_hyperbolicMatrix_zero`.
- `ReportFormatCP.tex:251, 284, 336`: `saftConv_eq_olctConv1D`, `invSaftConv_eq_olctDualConv1D`.

## Source notes

- In `TableTransformNewRTex.tex:49`, the Bilateral Laplace matrix
  $\bigl[\begin{smallmatrix} 1 & ib \\ i & 1 \end{smallmatrix}\bigr]$ has determinant $1 + b$,
  which differs from $1$ whenever $b \ne 0$ (`bilateralLaplaceMatrix_det_ne_one`).
- In `TableTransformNewRTex.tex:53-56`, the Bargmann matrix
  $\frac{1}{\sqrt{2}} \bigl[\begin{smallmatrix} 0 & e^{-i\pi/2} \\ -e^{-i\pi/2} & 1
  \end{smallmatrix}\bigr]$ has determinant $-1/2 \ne 1$ (`bargmannMatrix_det_ne_one`).
- For complex parameters, conjugating `saftKernel` conjugates $b$ as well as $i$, whereas the
  Laplace and Gauss--Weierstrass transforms arise from the un-conjugated analytic kernel
  `saftComplex`; furthermore, `chirpModComplex` fails to be unimodular when $a/b \notin \mathbb{R}$.
-/

public section

namespace Papers.arxiv_1506_07240

open scoped ComplexConjugate
open MeasureTheory Real

/-! ### Remaining Real $\mathrm{SL}_2(\mathbb{R})$ Table 1 Specializations -/

/-- SAFT specialization to the zero-offset Linear Canonical Transform
(`TableTransformNewRTex.tex:23-24`, Row 1) when $b = \Lambda_{0,1} \ne 0$. -/
theorem saft_lct {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (f : ℝ → ℂ) (ω : ℝ) :
    saft Λ 0 f ω =
      saftConst (Λ.1 0 1) *
        ∫ t : ℝ, f t * Complex.exp (Complex.I / (2 * (Λ.1 0 1 : ℂ)) *
          ((Λ.1 0 0 : ℂ) * (t : ℂ) ^ 2 + (Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 -
            2 * (t : ℂ) * (ω : ℂ))) := by
  rw [saft_of_ne_zero hb, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_saftKernel_apply]
  dsimp only
  simp only [Pi.zero_apply, Complex.ofReal_zero]
  ring_nf

/-- Degenerate zero-offset Linear Canonical Transform (`TableTransformNewRTex.tex:23-24`, Row 1)
when $b = \Lambda_{0,1} = 0$. -/
theorem saft_lct_zero {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 = 0)
    (f : ℝ → ℂ) (ω : ℝ) :
    saft Λ 0 f ω =
      (Λ.1 1 1 : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * ((Λ.1 1 0 : ℂ) * (Λ.1 1 1 : ℂ) / 2) * (ω : ℂ) ^ 2) *
        f (Λ.1 1 1 * ω) := by
  rw [saft_of_zero hb]
  dsimp only
  simp

/-- SAFT specialization to the Offset Fractional Fourier Transform
(`TableTransformNewRTex.tex:27-28`) when $\sin\theta \ne 0$. -/
theorem saft_offsetFrftMatrix {θ : ℝ} (hθ : Real.sin θ ≠ 0) (p q : ℝ) (f : ℝ → ℂ)
    (ω : ℝ) :
    saft (frftMatrix θ) ![p, q] f ω =
      saftConst (Real.sin θ) *
        ∫ t : ℝ, f t * Complex.exp (Complex.I / (2 * (Real.sin θ : ℂ)) *
          ((Real.cos θ : ℂ) * (t : ℂ) ^ 2 + (Real.cos θ : ℂ) * (ω : ℂ) ^ 2 +
            2 * (t : ℂ) * ((p : ℂ) - (ω : ℂ)) -
            2 * (ω : ℂ) * ((Real.cos θ : ℂ) * (p : ℂ) - (Real.sin θ : ℂ) * (q : ℂ)))) := by
  have hb : (frftMatrix θ).1 0 1 ≠ 0 := by simpa using hθ
  rw [saft_of_ne_zero hb, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_saftKernel_apply]
  dsimp only
  simp only [frftMatrix_apply_00, frftMatrix_apply_01, frftMatrix_apply_11,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Degenerate Offset Fractional Fourier Transform (`TableTransformNewRTex.tex:27-28`)
when $\sin\theta = 0$. -/
theorem saft_offsetFrftMatrix_of_sin_eq_zero {θ : ℝ} (hθ : Real.sin θ = 0)
    (p q : ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft (frftMatrix θ) ![p, q] f ω =
      (Real.cos θ : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (q : ℂ)) *
        f (Real.cos θ * (ω - p)) := by
  have hb : (frftMatrix θ).1 0 1 = 0 := by simp [hθ]
  rw [saft_of_zero hb]
  dsimp only
  simp [hθ]

/-- SAFT specialization to the Fractional Fourier Transform / Rotation
(`TableTransformNewRTex.tex:30-31, 83-84`) when $\sin\theta \ne 0$. -/
theorem saft_frftMatrix {θ : ℝ} (hθ : Real.sin θ ≠ 0) (f : ℝ → ℂ) (ω : ℝ) :
    saft (frftMatrix θ) 0 f ω =
      saftConst (Real.sin θ) *
        ∫ t : ℝ, f t * Complex.exp (Complex.I / (2 * (Real.sin θ : ℂ)) *
          ((Real.cos θ : ℂ) * ((t : ℂ) ^ 2 + (ω : ℂ) ^ 2) - 2 * (t : ℂ) * (ω : ℂ))) := by
  have hb : (frftMatrix θ).1 0 1 ≠ 0 := by simpa using hθ
  rw [saft_of_ne_zero hb, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_saftKernel_apply]
  dsimp only
  simp only [frftMatrix_apply_00, frftMatrix_apply_01, frftMatrix_apply_11, Pi.zero_apply,
    Complex.ofReal_zero]
  ring_nf

/-- Degenerate Fractional Fourier Transform / Rotation
(`TableTransformNewRTex.tex:30-31, 83-84`) when $\sin\theta = 0$. -/
theorem saft_frftMatrix_of_sin_eq_zero {θ : ℝ} (hθ : Real.sin θ = 0)
    (f : ℝ → ℂ) (ω : ℝ) :
    saft (frftMatrix θ) 0 f ω =
      (Real.cos θ : ℂ) ^ (1 / 2 : ℂ) * f (Real.cos θ * ω) := by
  have hb : (frftMatrix θ).1 0 1 = 0 := by simp [hθ]
  rw [saft_of_zero hb]
  dsimp only
  simp [hθ]

/-- SAFT specialization to the Offset Fourier Transform (`TableTransformNewRTex.tex:34-35`). -/
theorem saft_offsetFtMatrix (p q : ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft ftMatrix ![p, q] f ω =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (q : ℂ)) *
        ∫ t : ℝ, f t * Complex.exp (Complex.I * (t : ℂ) * ((p : ℂ) - (ω : ℂ))) := by
  have hb : ftMatrix.1 0 1 ≠ 0 := by simp
  rw [saft_of_ne_zero hb]
  have hconst : saftConst 1 = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) := by
    simpa using saftConst_of_pos zero_lt_one
  rw [mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_saftKernel_apply]
  dsimp only
  simp only [ftMatrix_apply_00, ftMatrix_apply_01, ftMatrix_apply_11,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one, hconst]
  have hexp :
      Complex.I / (2 * 1) *
          (0 * (t : ℂ) ^ 2 + 0 * (ω : ℂ) ^ 2 + 2 * (t : ℂ) * ((p : ℂ) - (ω : ℂ)) -
            2 * (ω : ℂ) * (0 * (p : ℂ) - 1 * (q : ℂ))) =
        Complex.I * (ω : ℂ) * (q : ℂ) + Complex.I * (t : ℂ) * ((p : ℂ) - (ω : ℂ)) := by
    ring
  rw [hexp, Complex.exp_add]
  ring

/-- SAFT specialization to the Fresnel / Free-Space Propagation transform
(`TableTransformNewRTex.tex:47, 89-90`) for $b \ne 0$. -/
theorem saft_fresnelMatrix {b : ℝ} (hb : b ≠ 0) (f : ℝ → ℂ) (ω : ℝ) :
    saft (fresnelMatrix b) 0 f ω =
      saftConst b *
        ∫ t : ℝ, f t * Complex.exp (Complex.I / (2 * (b : ℂ)) * ((t : ℂ) - (ω : ℂ)) ^ 2) := by
  have hb01 : (fresnelMatrix b).1 0 1 ≠ 0 := by simpa using hb
  rw [saft_of_ne_zero hb01, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_saftKernel_apply]
  dsimp only
  simp only [fresnelMatrix_apply_00, fresnelMatrix_apply_01, fresnelMatrix_apply_11,
    Pi.zero_apply, Complex.ofReal_zero, Complex.ofReal_one]
  ring_nf

/-- Degenerate Fresnel specialization ($b = 0$) reduces to the identity operator. -/
theorem saft_fresnelMatrix_zero (f : ℝ → ℂ) (ω : ℝ) :
    saft (fresnelMatrix 0) 0 f ω = f ω := by
  have hb : (fresnelMatrix 0).1 0 1 = 0 := by simp
  rw [saft_of_zero hb]
  dsimp only
  simp

/-- SAFT specialization to the Hyperbolic optical transformation
(`TableTransformNewRTex.tex:95-96`) for $\alpha \ne 0$. -/
theorem saft_hyperbolicMatrix {α : ℝ} (hα : α ≠ 0) (f : ℝ → ℂ) (ω : ℝ) :
    saft (hyperbolicMatrix α) 0 f ω =
      saftConst (Real.sinh α) *
        ∫ t : ℝ, f t * Complex.exp (Complex.I / (2 * (Real.sinh α : ℂ)) *
          ((Real.cosh α : ℂ) * ((t : ℂ) ^ 2 + (ω : ℂ) ^ 2) - 2 * (t : ℂ) * (ω : ℂ))) := by
  have hsinh : Real.sinh α ≠ 0 := by
    intro hs
    rw [Real.sinh_eq, div_eq_zero_iff] at hs
    rcases hs with hnum | htwo
    · have hexp : Real.exp α = Real.exp (-α) := sub_eq_zero.mp hnum
      have hαeq : α = -α := Real.exp_injective hexp
      exact hα (by linarith)
    · norm_num at htwo
  have hb : (hyperbolicMatrix α).1 0 1 ≠ 0 := by simpa using hsinh
  rw [saft_of_ne_zero hb, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_saftKernel_apply]
  dsimp only
  simp only [hyperbolicMatrix_apply_00, hyperbolicMatrix_apply_01, hyperbolicMatrix_apply_11,
    Pi.zero_apply, Complex.ofReal_zero]
  ring_nf

/-- Degenerate hyperbolic specialization ($\alpha = 0$) reduces to the identity operator. -/
theorem saft_hyperbolicMatrix_zero (f : ℝ → ℂ) (ω : ℝ) :
    saft (hyperbolicMatrix 0) 0 f ω = f ω := by
  have hb : (hyperbolicMatrix 0).1 0 1 = 0 := by simp
  rw [saft_of_zero hb]
  dsimp only
  simp

/-! ### Complex-Parameter SAFT Extension and Table 1 Complex Entries -/

/-- Complex-parameter SAFT normalization constant $K_b = (2\pi b)^{-1/2}$ (with $K_0 = 0$). -/
noncomputable def saftConstC (b : ℂ) : ℂ :=
  if b = 0 then 0 else ((2 * (Real.pi : ℂ) * b) ^ (1 / 2 : ℂ))⁻¹

lemma saftConstC_def (b : ℂ) :
    saftConstC b = if b = 0 then 0 else ((2 * (Real.pi : ℂ) * b) ^ (1 / 2 : ℂ))⁻¹ := by
  rfl

@[simp]
lemma saftConstC_zero : saftConstC 0 = 0 := by
  simp [saftConstC]

lemma saftConstC_of_ne_zero {b : ℂ} (hb : b ≠ 0) :
    saftConstC b = ((2 * (Real.pi : ℂ) * b) ^ (1 / 2 : ℂ))⁻¹ := by
  simp [saftConstC, hb]

/-- For real $b \in \mathbb{R}$, `saftConstC (b : ℂ)` coincides with `saftConst b`. -/
@[simp]
theorem saftConstC_ofReal (b : ℝ) : saftConstC (b : ℂ) = saftConst b := by
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [saftConstC_of_ne_zero (Complex.ofReal_ne_zero.mpr hb), saftConst_of_ne_zero hb]

/-- Complex-parameter analytic SAFT operator extending the $b \ne 0$ SAFT integral to complex
matrices $\mathbf{A} \in M_2(\mathbb{C})$ and complex offsets $\underline{\lambda} \in
\mathbb{C}^2$ without conjugating the matrix parameters. -/
noncomputable def saftComplex (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ)
    (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  let a : ℂ := A 0 0
  let b : ℂ := A 0 1
  let d : ℂ := A 1 1
  let p : ℂ := v 0
  let q : ℂ := v 1
  saftConstC b * ∫ t : ℝ, f t * Complex.exp (Complex.I / (2 * b) *
    (a * (t : ℂ) ^ 2 + d * (ω : ℂ) ^ 2 + 2 * (t : ℂ) * (p - (ω : ℂ)) -
      2 * (ω : ℂ) * (d * p - b * q)))

lemma saftComplex_def (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (f : ℝ → ℂ) :
    saftComplex A v f = fun (ω : ℝ) ↦
      let a : ℂ := A 0 0
      let b : ℂ := A 0 1
      let d : ℂ := A 1 1
      let p : ℂ := v 0
      let q : ℂ := v 1
      saftConstC b * ∫ t : ℝ, f t * Complex.exp (Complex.I / (2 * b) *
        (a * (t : ℂ) ^ 2 + d * (ω : ℂ) ^ 2 + 2 * (t : ℂ) * (p - (ω : ℂ)) -
          2 * (ω : ℂ) * (d * p - b * q))) := by
  rfl

@[simp]
lemma saftComplex_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ)
    (f : ℝ → ℂ) (ω : ℝ) :
    saftComplex A v f ω =
      let a : ℂ := A 0 0
      let b : ℂ := A 0 1
      let d : ℂ := A 1 1
      let p : ℂ := v 0
      let q : ℂ := v 1
      saftConstC b * ∫ t : ℝ, f t * Complex.exp (Complex.I / (2 * b) *
        (a * (t : ℂ) ^ 2 + d * (ω : ℂ) ^ 2 + 2 * (t : ℂ) * (p - (ω : ℂ)) -
          2 * (ω : ℂ) * (d * p - b * q))) := by
  rfl

/-- On real $\mathrm{SL}_2(\mathbb{R})$ matrices with $b \ne 0$ and real offsets, `saftComplex`
coincides with `saft`. -/
theorem saftComplex_eq_saft {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saftComplex (Λ.1.map Complex.ofReal) (fun i ↦ (v i : ℂ)) f ω = saft Λ v f ω := by
  rw [saft_of_ne_zero hb, saftComplex_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_saftKernel_apply]
  dsimp only
  simp only [Matrix.map_apply, saftConstC_ofReal]
  ring

/-- Laplace transform matrix $\boldsymbol{\Lambda}_{\mathrm{LT}} =
\bigl[\begin{smallmatrix} 0 & i \\ i & 0 \end{smallmatrix}\bigr]$
(`TableTransformNewRTex.tex:40-41`). -/
@[expose] def laplaceMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, Complex.I], ![Complex.I, 0]]

lemma laplaceMatrix_def :
    laplaceMatrix = Matrix.of ![![0, Complex.I], ![Complex.I, 0]] := by
  rfl

@[simp]
lemma laplaceMatrix_apply_00 : laplaceMatrix 0 0 = 0 := by
  rfl

@[simp]
lemma laplaceMatrix_apply_01 : laplaceMatrix 0 1 = Complex.I := by
  rfl

@[simp]
lemma laplaceMatrix_apply_10 : laplaceMatrix 1 0 = Complex.I := by
  rfl

@[simp]
lemma laplaceMatrix_apply_11 : laplaceMatrix 1 1 = 0 := by
  rfl

/-- `laplaceMatrix` has determinant $1$ and lies in $\mathrm{SL}_2(\mathbb{C})$. -/
theorem laplaceMatrix_det : laplaceMatrix.det = 1 := by
  rw [laplaceMatrix_def, Matrix.det_fin_two_of]
  simp [Complex.I_mul_I]

/-- Bundled $\mathrm{SL}_2(\mathbb{C})$ representative of `laplaceMatrix`. -/
@[expose] def laplaceSL2C : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨laplaceMatrix, laplaceMatrix_det⟩

/-- Specialization of `saftComplex` to `laplaceMatrix` recovers the bilateral Laplace kernel
$e^{-\omega t}$ up to the normalization constant $K_i$ (`TableTransformNewRTex.tex:40-41`). -/
theorem saftComplex_laplaceMatrix (f : ℝ → ℂ) (ω : ℝ) :
    saftComplex laplaceMatrix 0 f ω =
      saftConstC Complex.I * ∫ t : ℝ, f t * Complex.exp (-(ω : ℂ) * (t : ℂ)) := by
  rw [saftComplex_apply]
  dsimp only
  simp only [laplaceMatrix_apply_00, laplaceMatrix_apply_01, laplaceMatrix_apply_11,
    Pi.zero_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  congr 2
  have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Fractional Laplace transform matrix
$\bigl[\begin{smallmatrix} i\cos\theta & i\sin\theta \\ i\sin\theta & -i\cos\theta
\end{smallmatrix}\bigr]$ (`TableTransformNewRTex.tex:44-45`). -/
noncomputable def fractionalLaplaceMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I * Real.cos θ, Complex.I * Real.sin θ],
    ![Complex.I * Real.sin θ, -Complex.I * Real.cos θ]]

lemma fractionalLaplaceMatrix_def (θ : ℝ) :
    fractionalLaplaceMatrix θ =
      Matrix.of ![![Complex.I * Real.cos θ, Complex.I * Real.sin θ],
        ![Complex.I * Real.sin θ, -Complex.I * Real.cos θ]] := by
  rfl

@[simp]
lemma fractionalLaplaceMatrix_apply_00 (θ : ℝ) :
    fractionalLaplaceMatrix θ 0 0 = Complex.I * Real.cos θ := by
  rfl

@[simp]
lemma fractionalLaplaceMatrix_apply_01 (θ : ℝ) :
    fractionalLaplaceMatrix θ 0 1 = Complex.I * Real.sin θ := by
  rfl

@[simp]
lemma fractionalLaplaceMatrix_apply_10 (θ : ℝ) :
    fractionalLaplaceMatrix θ 1 0 = Complex.I * Real.sin θ := by
  rfl

@[simp]
lemma fractionalLaplaceMatrix_apply_11 (θ : ℝ) :
    fractionalLaplaceMatrix θ 1 1 = -Complex.I * Real.cos θ := by
  rfl

/-- `fractionalLaplaceMatrix θ` has determinant $1$ and lies in $\mathrm{SL}_2(\mathbb{C})$. -/
theorem fractionalLaplaceMatrix_det (θ : ℝ) : (fractionalLaplaceMatrix θ).det = 1 := by
  rw [fractionalLaplaceMatrix_def, Matrix.det_fin_two_of]
  have htrig : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  calc
    Complex.I * (Real.cos θ : ℂ) * (-Complex.I * (Real.cos θ : ℂ)) -
        Complex.I * (Real.sin θ : ℂ) * (Complex.I * (Real.sin θ : ℂ))
      = -(Complex.I * Complex.I) * ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) := by ring
    _ = 1 := by rw [Complex.I_mul_I, htrig]; ring

/-- Bundled $\mathrm{SL}_2(\mathbb{C})$ representative of `fractionalLaplaceMatrix θ`. -/
noncomputable def fractionalLaplaceSL2C (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨fractionalLaplaceMatrix θ, fractionalLaplaceMatrix_det θ⟩

/-- At $\theta = \pi / 2$, `fractionalLaplaceMatrix` reduces to `laplaceMatrix`. -/
theorem fractionalLaplaceMatrix_pi_div_two :
    fractionalLaplaceMatrix (Real.pi / 2) = laplaceMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Specialization of `saftComplex` to `fractionalLaplaceMatrix θ` for $\sin\theta \ne 0$
(`TableTransformNewRTex.tex:44-45`). -/
theorem saftComplex_fractionalLaplaceMatrix {θ : ℝ} (hθ : Real.sin θ ≠ 0) (f : ℝ → ℂ)
    (ω : ℝ) :
    saftComplex (fractionalLaplaceMatrix θ) 0 f ω =
      saftConstC (Complex.I * Real.sin θ) *
        ∫ t : ℝ, f t * Complex.exp
          (Complex.I * (Real.cos θ : ℂ) / (2 * (Real.sin θ : ℂ)) * ((t : ℂ) ^ 2 - (ω : ℂ) ^ 2) -
            (t : ℂ) * (ω : ℂ) / (Real.sin θ : ℂ)) := by
  rw [saftComplex_apply]
  dsimp only
  simp only [fractionalLaplaceMatrix_apply_00, fractionalLaplaceMatrix_apply_01,
    fractionalLaplaceMatrix_apply_11, Pi.zero_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  congr 2
  have hsin : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  field_simp [hsin, Complex.I_ne_zero]
  ring

/-- Printed Table 1 Bilateral Laplace matrix
$\bigl[\begin{smallmatrix} 1 & ib \\ i & 1 \end{smallmatrix}\bigr]$
(`TableTransformNewRTex.tex:49`). -/
@[expose] def bilateralLaplaceMatrix (b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, Complex.I * b], ![Complex.I, 1]]

lemma bilateralLaplaceMatrix_def (b : ℝ) :
    bilateralLaplaceMatrix b = Matrix.of ![![1, Complex.I * b], ![Complex.I, 1]] := by
  rfl

@[simp]
lemma bilateralLaplaceMatrix_apply_00 (b : ℝ) : bilateralLaplaceMatrix b 0 0 = 1 := by
  rfl

@[simp]
lemma bilateralLaplaceMatrix_apply_01 (b : ℝ) : bilateralLaplaceMatrix b 0 1 = Complex.I * b := by
  rfl

@[simp]
lemma bilateralLaplaceMatrix_apply_10 (b : ℝ) : bilateralLaplaceMatrix b 1 0 = Complex.I := by
  rfl

@[simp]
lemma bilateralLaplaceMatrix_apply_11 (b : ℝ) : bilateralLaplaceMatrix b 1 1 = 1 := by
  rfl

/-- The determinant of `bilateralLaplaceMatrix b` equals $1 + b$. -/
theorem det_bilateralLaplaceMatrix (b : ℝ) : (bilateralLaplaceMatrix b).det = 1 + (b : ℂ) := by
  rw [bilateralLaplaceMatrix_def, Matrix.det_fin_two_of]
  calc
    1 * 1 - Complex.I * (b : ℂ) * Complex.I
      = 1 - (Complex.I * Complex.I) * (b : ℂ) := by ring
    _ = 1 + (b : ℂ) := by rw [Complex.I_mul_I]; ring

/-- Whenever $b \ne 0$, `bilateralLaplaceMatrix b` fails the unit-determinant condition
$ad - bc = 1$ (`TableTransformNewRTex.tex:49`). -/
theorem bilateralLaplaceMatrix_det_ne_one {b : ℝ} (hb : b ≠ 0) :
    (bilateralLaplaceMatrix b).det ≠ 1 := by
  rw [det_bilateralLaplaceMatrix]
  intro h
  have hb0 : (b : ℂ) = 0 := by linear_combination h
  exact hb (Complex.ofReal_eq_zero.mp hb0)

/-- Specialization of `saftComplex` to the printed Table 1 Bilateral Laplace matrix
`bilateralLaplaceMatrix b` ($b \ne 0$) (`TableTransformNewRTex.tex:49`). -/
theorem saftComplex_bilateralLaplaceMatrix {b : ℝ} (hb : b ≠ 0) (f : ℝ → ℂ) (ω : ℝ) :
    saftComplex (bilateralLaplaceMatrix b) 0 f ω =
      saftConstC (Complex.I * b) *
        ∫ t : ℝ, f t * Complex.exp (((t : ℂ) - (ω : ℂ)) ^ 2 / (2 * (b : ℂ))) := by
  rw [saftComplex_apply]
  dsimp only
  simp only [bilateralLaplaceMatrix_apply_00, bilateralLaplaceMatrix_apply_01,
    bilateralLaplaceMatrix_apply_11, Pi.zero_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  congr 2
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  field_simp [hbC, Complex.I_ne_zero]
  ring

/-- Gauss--Weierstrass transform matrix
$\bigl[\begin{smallmatrix} 1 & -ib \\ 0 & 1 \end{smallmatrix}\bigr]$
(`TableTransformNewRTex.tex:51`). -/
@[expose] def gaussWeierstrassMatrix (b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, -Complex.I * b], ![0, 1]]

lemma gaussWeierstrassMatrix_def (b : ℝ) :
    gaussWeierstrassMatrix b = Matrix.of ![![1, -Complex.I * b], ![0, 1]] := by
  rfl

@[simp]
lemma gaussWeierstrassMatrix_apply_00 (b : ℝ) : gaussWeierstrassMatrix b 0 0 = 1 := by
  rfl

@[simp]
lemma gaussWeierstrassMatrix_apply_01 (b : ℝ) :
    gaussWeierstrassMatrix b 0 1 = -Complex.I * b := by
  rfl

@[simp]
lemma gaussWeierstrassMatrix_apply_10 (b : ℝ) : gaussWeierstrassMatrix b 1 0 = 0 := by
  rfl

@[simp]
lemma gaussWeierstrassMatrix_apply_11 (b : ℝ) : gaussWeierstrassMatrix b 1 1 = 1 := by
  rfl

/-- `gaussWeierstrassMatrix b` has determinant $1$ and lies in $\mathrm{SL}_2(\mathbb{C})$. -/
theorem gaussWeierstrassMatrix_det (b : ℝ) : (gaussWeierstrassMatrix b).det = 1 := by
  rw [gaussWeierstrassMatrix_def, Matrix.det_fin_two_of]
  ring

/-- Bundled $\mathrm{SL}_2(\mathbb{C})$ representative of `gaussWeierstrassMatrix b`. -/
@[expose] def gaussWeierstrassSL2C (b : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨gaussWeierstrassMatrix b, gaussWeierstrassMatrix_det b⟩

/-- Specialization of `saftComplex` to `gaussWeierstrassMatrix b` ($b \ne 0$) recovers the
Gauss--Weierstrass heat-kernel integral (`TableTransformNewRTex.tex:51`). -/
theorem saftComplex_gaussWeierstrassMatrix {b : ℝ} (hb : b ≠ 0) (f : ℝ → ℂ) (ω : ℝ) :
    saftComplex (gaussWeierstrassMatrix b) 0 f ω =
      saftConstC (-Complex.I * b) *
        ∫ t : ℝ, f t * Complex.exp (-((t : ℂ) - (ω : ℂ)) ^ 2 / (2 * (b : ℂ))) := by
  rw [saftComplex_apply]
  dsimp only
  simp only [gaussWeierstrassMatrix_apply_00, gaussWeierstrassMatrix_apply_01,
    gaussWeierstrassMatrix_apply_11, Pi.zero_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  congr 2
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  field_simp [hbC, Complex.I_ne_zero]
  ring

/-- Printed Table 1 Bargmann matrix
$\frac{1}{\sqrt{2}} \bigl[\begin{smallmatrix} 0 & e^{-i\pi/2} \\ -e^{-i\pi/2} & 1
\end{smallmatrix}\bigr]$ (`TableTransformNewRTex.tex:53-56`). -/
noncomputable def bargmannMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    Matrix.of ![![0, Complex.exp (-Complex.I * Real.pi / 2)],
      ![-Complex.exp (-Complex.I * Real.pi / 2), 1]]

lemma bargmannMatrix_def :
    bargmannMatrix =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        Matrix.of ![![0, Complex.exp (-Complex.I * Real.pi / 2)],
          ![-Complex.exp (-Complex.I * Real.pi / 2), 1]] := by
  rfl

@[simp]
lemma bargmannMatrix_apply_00 : bargmannMatrix 0 0 = 0 := by
  simp [bargmannMatrix]

@[simp]
lemma bargmannMatrix_apply_01 :
    bargmannMatrix 0 1 = -(Complex.I / (Real.sqrt 2 : ℂ)) := by
  rw [bargmannMatrix_def]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  have hexp : Complex.exp (-Complex.I * Real.pi / 2) = -Complex.I := by
    have harg : -Complex.I * (Real.pi : ℂ) / 2 = -((Real.pi / 2 : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hexp]
  ring

@[simp]
lemma bargmannMatrix_apply_10 :
    bargmannMatrix 1 0 = Complex.I / (Real.sqrt 2 : ℂ) := by
  rw [bargmannMatrix_def]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul]
  have hexp : Complex.exp (-Complex.I * Real.pi / 2) = -Complex.I := by
    have harg : -Complex.I * (Real.pi : ℂ) / 2 = -((Real.pi / 2 : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hexp]
  ring

@[simp]
lemma bargmannMatrix_apply_11 :
    bargmannMatrix 1 1 = (Real.sqrt 2 : ℂ)⁻¹ := by
  simp [bargmannMatrix]

/-- The determinant of the printed Bargmann matrix `bargmannMatrix` is $-1/2$. -/
theorem det_bargmannMatrix : bargmannMatrix.det = -(1 / 2 : ℂ) := by
  rw [bargmannMatrix_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  have hexp :
      Complex.exp (-Complex.I * Real.pi / 2) * (-Complex.exp (-Complex.I * Real.pi / 2)) =
        -(Complex.exp (-Complex.I * Real.pi)) := by
    rw [mul_neg, ← Complex.exp_add]
    congr 2
    ring
  have hpi : Complex.exp (-Complex.I * Real.pi) = -1 := by
    have h : -Complex.I * Real.pi = -(Real.pi * Complex.I) := by ring
    rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
      norm_num
    rw [sq, ← mul_inv, h2]
    norm_num
  simp only [zero_mul, zero_sub]
  rw [hexp, hpi, hsq]
  ring

/-- The printed Bargmann matrix in Table 1 (`TableTransformNewRTex.tex:53-56`) does not satisfy
$ad - bc = 1$. -/
theorem bargmannMatrix_det_ne_one : bargmannMatrix.det ≠ 1 := by
  rw [det_bargmannMatrix]
  norm_num

/-- Specialization of `saftComplex` to the printed Table 1 Bargmann matrix `bargmannMatrix`
(`TableTransformNewRTex.tex:53-56`). -/
theorem saftComplex_bargmannMatrix (f : ℝ → ℂ) (ω : ℝ) :
    saftComplex bargmannMatrix 0 f ω =
      saftConstC (-(Complex.I / (Real.sqrt 2 : ℂ))) *
        ∫ t : ℝ, f t *
          Complex.exp (-(ω : ℂ) ^ 2 / 2 + (Real.sqrt 2 : ℂ) * (t : ℂ) * (ω : ℂ)) := by
  rw [saftComplex_apply]
  dsimp only
  simp only [bargmannMatrix_apply_00, bargmannMatrix_apply_01, bargmannMatrix_apply_11,
    Pi.zero_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  congr 2
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  field_simp [hsqrt_ne, Complex.I_ne_zero]
  ring

/-- Complex-parameter chirp modulation $m_{\mathbf{A}}(t) = \exp(i\frac{a_{11}}{2 a_{12}} t^2)$
extending `chirpMod` to $\mathbf{A} \in M_2(\mathbb{C})$. -/
noncomputable def chirpModComplex (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (A 0 0 / (2 * A 0 1)) * (t : ℂ) ^ 2)

lemma chirpModComplex_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    chirpModComplex A = fun (t : ℝ) ↦
      Complex.exp (Complex.I * (A 0 0 / (2 * A 0 1)) * (t : ℂ) ^ 2) := by
  rfl

@[simp]
lemma chirpModComplex_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    chirpModComplex A t = Complex.exp (Complex.I * (A 0 0 / (2 * A 0 1)) * (t : ℂ) ^ 2) := by
  rfl

/-- For real matrices, `chirpModComplex` agrees with `chirpMod`. -/
theorem chirpModComplex_ofReal (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    chirpModComplex (A.map Complex.ofReal) t = chirpMod A t := by
  simp

/-- For the Gauss--Weierstrass matrix ($b > 0$) and $t \ne 0$, the complex chirp modulation fails
to be unimodular: $m_{\mathbf{A}}(t) m_{\mathbf{A}}^*(t) = e^{-t^2 / b} \ne 1$. -/
theorem chirpModComplex_gaussWeierstrass_norm_sq_ne_one {b : ℝ} (hb : 0 < b) {t : ℝ}
    (ht : t ≠ 0) :
    chirpModComplex (gaussWeierstrassMatrix b) t *
        star (chirpModComplex (gaussWeierstrassMatrix b) t) ≠ 1 := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hval : chirpModComplex (gaussWeierstrassMatrix b) t =
      ((Real.exp (-t ^ 2 / (2 * b)) : ℝ) : ℂ) := by
    rw [chirpModComplex_apply]
    simp only [gaussWeierstrassMatrix_apply_00, gaussWeierstrassMatrix_apply_01]
    have harg :
        Complex.I * (1 / (2 * (-Complex.I * (b : ℂ)))) * (t : ℂ) ^ 2 =
          ((-t ^ 2 / (2 * b) : ℝ) : ℂ) := by
      push_cast
      field_simp [hbC, Complex.I_ne_zero]
    rw [harg, Complex.ofReal_exp]
  rw [hval, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
  have hsum : -t ^ 2 / (2 * b) + -t ^ 2 / (2 * b) = -t ^ 2 / b := by ring
  rw [hsum]
  intro h
  have hre : Real.exp (-t ^ 2 / b) = 1 := by
    exact_mod_cast h
  have hlt : Real.exp (-t ^ 2 / b) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero ht)) hb)
  linarith

/-! ### PaperLib OLCT Convolution Bridges -/

/-- Relates the SAFT convolution `saftConv Λ f g t` for `Λ.1 0 1 ≠ 0` to `PaperLib`'s
1D OLCT convolution `MeasureTheory.olctConv1D Λ (v 0) f g t`. -/
theorem saftConv_eq_olctConv1D {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    saftConv Λ f g t =
      ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((Λ.1 1 1 * v 0 ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I)) *
        MeasureTheory.olctConv1D Λ (v 0) f g t := by
  rw [saftConv_apply, MeasureTheory.olctConv1D_apply, saftConst_eq_lctNormConst hb]
  have hpre :
      ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        MeasureTheory.lctNormConst (Λ.1 0 1) * star (chirpMod Λ.1 t) =
      ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((Λ.1 1 1 * v 0 ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I)) *
        (MeasureTheory.lctNormConst (Λ 0 1) *
          Complex.exp ((((Λ 1 1 * (v 0) ^ 2 - Λ 0 0 * t ^ 2) /
            (2 * Λ 0 1) : ℝ) : ℂ) * Complex.I)) := by
    rw [chirpMod_apply, Complex.star_def, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (t : ℂ) ^ 2) =
          -(((Λ.1 0 0 * t ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I) := by
      simp only [map_mul, map_div₀, map_ofNat, map_pow, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj]
    have hexp :
        Complex.exp (-(((Λ.1 0 0 * t ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-(((Λ.1 1 1 * v 0 ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((((Λ 1 1 * (v 0) ^ 2 - Λ 0 0 * t ^ 2) /
              (2 * Λ 0 1) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    change _ = _ * (MeasureTheory.lctNormConst (Λ.1 0 1) * _)
    ring
  have hint :
      integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t =
        ∫ τ : ℝ, f τ * g (t - τ) *
          Complex.exp (((Λ 0 0 * (τ ^ 2 + (t - τ) ^ 2) /
            (2 * Λ 0 1) : ℝ) : ℂ) * Complex.I) := by
    rw [integralConv_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only
    rw [upChirp_apply, upChirp_apply, chirpMod_apply, chirpMod_apply]
    have hexp :
        Complex.exp (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (τ : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) *
              ((t - τ : ℝ) : ℂ) ^ 2) =
          Complex.exp (((Λ 0 0 * (τ ^ 2 + (t - τ) ^ 2) /
            (2 * Λ 0 1) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      Complex.exp (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (τ : ℂ) ^ 2) * f τ *
          (Complex.exp (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) *
            ((t - τ : ℝ) : ℂ) ^ 2) * g (t - τ))
        = f τ * g (t - τ) *
            (Complex.exp (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (τ : ℂ) ^ 2) *
              Complex.exp (Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) *
                ((t - τ : ℝ) : ℂ) ^ 2)) := by ring
      _ = _ := by rw [hexp]
  rw [hpre, hint, mul_assoc]

/-- Relates the inverse-SAFT convolution `invSaftConv Λ F G ω` for `Λ.1 0 1 ≠ 0` to
`PaperLib`'s 1D dual OLCT convolution `MeasureTheory.olctDualConv1D Λ (v 0) F G ω`. -/
theorem invSaftConv_eq_olctDualConv1D {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) (F G : ℝ → ℂ) (ω : ℝ) :
    invSaftConv Λ F G ω =
      ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) * Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((Λ.1 1 1 * v 0 ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I) *
        MeasureTheory.olctDualConv1D Λ (v 0) F G ω := by
  rw [invSaftConv_apply, MeasureTheory.olctDualConv1D_apply, saftConst_eq_lctNormConst hb]
  have hstar :
      star (((Real.sign (Λ.1 0 1) : ℝ) : ℂ) *
          Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
          MeasureTheory.lctNormConst (Λ.1 0 1)) =
        ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) *
          Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
          star (MeasureTheory.lctNormConst (Λ.1 0 1)) := by
    rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hpi : starRingEnd ℂ (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
        -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hpi, ← Complex.star_def]
    ring
  rw [hstar, mul_assoc _ (star (chirpMod (Λ⁻¹).1 ω))]
  have hphase :
      ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) *
          Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
          star (MeasureTheory.lctNormConst (Λ.1 0 1)) =
        ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) *
          Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((Λ.1 1 1 * v 0 ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I) *
          (star (MeasureTheory.lctNormConst (Λ 0 1)) *
            Complex.exp (-(((Λ 1 1 * v 0 ^ 2 / (2 * Λ 0 1) : ℝ) : ℂ) * Complex.I))) := by
    have h1 :
        Complex.exp (((Λ.1 1 1 * v 0 ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((Λ 1 1 * v 0 ^ 2 / (2 * Λ 0 1) : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast
      ring
    change _ = _ * (star (MeasureTheory.lctNormConst (Λ.1 0 1)) * _)
    calc
      ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) * Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
          star (MeasureTheory.lctNormConst (Λ.1 0 1))
        = ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) *
            Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
            star (MeasureTheory.lctNormConst (Λ.1 0 1)) * 1 := (mul_one _).symm
      _ = _ := by rw [← h1]; ring
  have hint :
      star (chirpMod (Λ⁻¹).1 ω) * integralConv (upChirp (Λ⁻¹).1 F) (upChirp (Λ⁻¹).1 G) ω =
        ∫ ξ : ℝ, F ξ * G (ω - ξ) *
          Complex.exp (((Λ 1 1 * ξ * (ω - ξ) / Λ 0 1 : ℝ) : ℂ) * Complex.I) := by
    rw [integralConv_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [upChirp_apply, upChirp_apply, chirpMod_inv_sl2, chirpMod_inv_sl2, chirpMod_inv_sl2]
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ω : ℂ) ^ 2) =
          Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ω : ℂ) ^ 2 := by
      simp only [map_mul, map_neg, map_div₀, map_ofNat, map_pow, Complex.conj_I,
        Complex.conj_ofReal]
      ring
    rw [hconj]
    have hexp :
        Complex.exp (Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ω : ℂ) ^ 2) *
            (Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ξ : ℂ) ^ 2) *
              Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) *
                ((ω - ξ : ℝ) : ℂ) ^ 2)) =
          Complex.exp (((Λ 1 1 * ξ * (ω - ξ) / Λ 0 1 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hbC : (Λ.1 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
      change _ = (((Λ.1 1 1 * ξ * (ω - ξ) / Λ.1 0 1 : ℝ) : ℂ) * Complex.I)
      push_cast
      field_simp [hbC]
      ring
    calc
      Complex.exp (Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ω : ℂ) ^ 2) *
          (Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ξ : ℂ) ^ 2) * F ξ *
            (Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) *
              ((ω - ξ : ℝ) : ℂ) ^ 2) * G (ω - ξ)))
        = F ξ * G (ω - ξ) *
            (Complex.exp (Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ω : ℂ) ^ 2) *
              (Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (ξ : ℂ) ^ 2) *
                Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) *
                  ((ω - ξ : ℝ) : ℂ) ^ 2))) := by ring
      _ = _ := by rw [hexp]
  rw [hphase, hint]
  ring

end Papers.arxiv_1506_07240
