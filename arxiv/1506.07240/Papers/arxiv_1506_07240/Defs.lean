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

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import PaperLib.Analysis.LinearCanonicalTransform.Offset

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Definitions and Basic Identities for the Special Affine Fourier Transform

This module formalizes the core definitions and algebraic identities for the Special Affine
Fourier Transform (SAFT), chirp modulation, SAFT convolution, and phase-free SAFT convolution
from Bhandari and Zayed (`arXiv:1506.07240v1`).

## Main declarations

- `Papers.arxiv_1506_07240.fourierUnitary`: unitary Fourier transform on $\mathbb{R}$.
- `Papers.arxiv_1506_07240.stdConv`: standard $1/\sqrt{2\pi}$-normalized convolution on
  $\mathbb{R}$.
- `Papers.arxiv_1506_07240.integralConv`: unnormalized integral convolution on $\mathbb{R}$.
- `Papers.arxiv_1506_07240.saftConst`: SAFT normalization constant $K_b = (2\pi b)^{-1/2}$.
- `Papers.arxiv_1506_07240.saftKernel`: SAFT integral kernel $\kappa_{\boldsymbol{\Lambda}_S}$.
- `Papers.arxiv_1506_07240.saftInner`: standard $L^2(\mathbb{R})$ inner product
  $\langle f, g \rangle = \int_{\mathbb{R}} f(t) g^*(t)\,dt$.
- `Papers.arxiv_1506_07240.saft`: Special Affine Fourier Transform
  $\widehat{f}_{\boldsymbol{\Lambda}_S}$.
- `Papers.arxiv_1506_07240.invOffset`: inverse SAFT offset vector
  $\underline{\lambda}^{\mathrm{inv}} = -\boldsymbol{\Lambda}^{-1}\underline{\lambda}$.
- `Papers.arxiv_1506_07240.invPhaseConst`: spurious phase constant
  $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$.
- `Papers.arxiv_1506_07240.chirpMod`, `upChirp`, `downChirp`: chirp modulation and modulated
  functions (Definition 1).
- `Papers.arxiv_1506_07240.saftConv`, `invSaftConv`: SAFT and inverse-SAFT convolution
  operators (Definition 2).
- `Papers.arxiv_1506_07240.saftPhase`, `invSaftPhase`: quadratic/linear phase factors
  $\Phi_{\boldsymbol{\Lambda}_S}$ and $\Phi_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}$.
- `Papers.arxiv_1506_07240.phaseFreeSaftConv`: phase-free SAFT convolution
  $\star_{\boldsymbol{\Lambda}_S}$ (Definition 3).
- `Papers.arxiv_1506_07240.star_saftKernel_eq_olctKernel1D`,
  `Papers.arxiv_1506_07240.saft_eq_olct1D`: bridges relating the real SAFT kernel and
  transform (for $b \ne 0$) to `MeasureTheory.olctKernel1D` and `MeasureTheory.olct1D`.

## Source correspondence

- `ReportFormatCP.tex:128-137`: `fourierUnitary`, `stdConv`.
- `ReportFormatCP.tex:157-219`: `saftConst`, `saftKernel`, `saftInner`, `saft`, `invOffset`,
  `inv_sl2_apply_00`, `inv_sl2_apply_01`, `inv_sl2_apply_10`, `inv_sl2_apply_11`, `sl2_det_eq`,
  `invPhaseConst`.
- `ReportFormatCP.tex:229-243`:
  `chirpMod`, `upChirp`, `downChirp`.
- `ReportFormatCP.tex:247-258`: `saftConv`, `invSaftConv`.
- `ReportFormatCP.tex:280-285`: `saftPhase`, `invSaftPhase`.
- `ReportFormatCP.tex:383-405`: `phaseFreeSaftConv`, `halfOffset`.

## Source notes

- In `ReportFormatCP.tex:133`, standard convolution is defined with factor $1/\sqrt{2\pi}$,
  whereas the SAFT convolution proofs (`ReportFormatCP.tex:295`, `412`) use unnormalized integral
  convolution `integralConv` without $1/\sqrt{2\pi}$. Both operations are defined explicitly here.
- In `ReportFormatCP.tex:174` ($b = 0$ case), the source prints $x(d(\omega - p))$ as a
  typographical slip for $f(d(\omega - p))$.
-/

public section

namespace Papers.arxiv_1506_07240

open scoped ComplexConjugate FourierTransform
open MeasureTheory Real

/-- Unitary Fourier transform on $\mathbb{R}$:
$$\widehat{f}(\omega) = \frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} f(t) e^{-i\omega t}\,dt.$$ -/
noncomputable def fourierUnitary (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ t : ℝ, f t * Complex.exp (-Complex.I * (ω : ℂ) * t)

lemma fourierUnitary_def (f : ℝ → ℂ) :
    fourierUnitary f = fun (ω : ℝ) ↦
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ t : ℝ,
        f t * Complex.exp (-Complex.I * (ω : ℂ) * t) := by
  rfl

@[simp]
lemma fourierUnitary_apply (f : ℝ → ℂ) (ω : ℝ) :
    fourierUnitary f ω =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ t : ℝ,
        f t * Complex.exp (-Complex.I * (ω : ℂ) * t) := by
  rfl

/-- Standard $1/\sqrt{2\pi}$-normalized convolution on $\mathbb{R}$:
$$(f * g)(t) = \frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} f(x) g(t - x)\,dx.$$ -/
noncomputable def stdConv (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ x : ℝ, f x * g (t - x)

lemma stdConv_def (f g : ℝ → ℂ) :
    stdConv f g = fun (t : ℝ) ↦
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ x : ℝ, f x * g (t - x) := by
  rfl

@[simp]
lemma stdConv_apply (f g : ℝ → ℂ) (t : ℝ) :
    stdConv f g t = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ x : ℝ, f x * g (t - x) := by
  rfl

/-- Unnormalized integral convolution on $\mathbb{R}$:
$$(f *_{\mathrm{int}} g)(t) = \int_{\mathbb{R}} f(x) g(t - x)\,dx.$$ -/
noncomputable def integralConv (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, f x * g (t - x)

lemma integralConv_def (f g : ℝ → ℂ) :
    integralConv f g = fun (t : ℝ) ↦ ∫ x : ℝ, f x * g (t - x) := by
  rfl

@[simp]
lemma integralConv_apply (f g : ℝ → ℂ) (t : ℝ) :
    integralConv f g t = ∫ x : ℝ, f x * g (t - x) := by
  rfl

/-- SAFT normalization constant $K_b = (2\pi b)^{-1/2}$ (with $K_0 = 0$). -/
noncomputable def saftConst (b : ℝ) : ℂ :=
  if b = 0 then 0 else ((2 * Real.pi * b : ℂ) ^ (1 / 2 : ℂ))⁻¹

lemma saftConst_def (b : ℝ) :
    saftConst b = if b = 0 then 0 else ((2 * Real.pi * b : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
  rfl

@[simp]
lemma saftConst_zero : saftConst 0 = 0 := by simp [saftConst]

lemma saftConst_of_ne_zero {b : ℝ} (hb : b ≠ 0) :
    saftConst b = ((2 * Real.pi * b : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
  simp [saftConst, hb]

lemma saftConst_of_pos {b : ℝ} (hb : 0 < b) :
    saftConst b = ((Real.sqrt (2 * Real.pi * b))⁻¹ : ℂ) := by
  rw [saftConst_of_ne_zero hb.ne']
  have hnonneg : 0 ≤ 2 * Real.pi * b := by positivity
  have hbase : (2 * (Real.pi : ℂ) * (b : ℂ)) = ((2 * Real.pi * b : ℝ) : ℂ) := by push_cast; rfl
  have hexp : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hbase, hexp, ← Complex.ofReal_cpow hnonneg, ← Real.sqrt_eq_rpow]

lemma star_saftConst_of_pos {b : ℝ} (hb : 0 < b) :
    star (saftConst b) = saftConst b := by
  rw [saftConst_of_pos hb, Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]

lemma saftConst_mul_star {b : ℝ} (hb : b ≠ 0) :
    saftConst b * star (saftConst b) = ((2 * Real.pi * |b|)⁻¹ : ℂ) := by
  have hz : (2 * Real.pi * b : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hb)
  have hnorm : ‖(2 * Real.pi * b : ℂ) ^ (1 / 2 : ℂ)‖ ^ 2 = 2 * Real.pi * |b| := by
    rw [Complex.norm_cpow_of_ne_zero hz]
    simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
      zero_div, mul_zero, Real.exp_zero, div_one, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hpos : 0 ≤ 2 * Real.pi * |b| := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
    norm_num
  rw [saftConst_of_ne_zero hb, Complex.star_def, map_inv₀, ← mul_inv,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  push_cast
  rfl

/-- SAFT integral kernel $\kappa_{\boldsymbol{\Lambda}_S}(t, \omega)$ for $b = \Lambda_{0,1} \ne 0$:
$$\kappa_{\boldsymbol{\Lambda}_S}(t, \omega) =
K_b^* \exp\left(-\frac{i}{2b}(at^2 + d\omega^2 + 2t(p - \omega) - 2\omega(dp - bq))\right).$$ -/
noncomputable def saftKernel (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (t ω : ℝ) : ℂ :=
  let a : ℂ := Λ.1 0 0
  let b : ℂ := Λ.1 0 1
  let d : ℂ := Λ.1 1 1
  let p : ℂ := v 0
  let q : ℂ := v 1
  star (saftConst (Λ.1 0 1)) *
    Complex.exp (-Complex.I / (2 * b) *
      (a * (t : ℂ) ^ 2 + d * (ω : ℂ) ^ 2 + 2 * (t : ℂ) * (p - (ω : ℂ)) -
        2 * (ω : ℂ) * (d * p - b * q)))

lemma saftKernel_def (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    saftKernel Λ v = fun (t ω : ℝ) ↦
      let a : ℂ := Λ.1 0 0
      let b : ℂ := Λ.1 0 1
      let d : ℂ := Λ.1 1 1
      let p : ℂ := v 0
      let q : ℂ := v 1
      star (saftConst (Λ.1 0 1)) *
        Complex.exp (-Complex.I / (2 * b) *
          (a * (t : ℂ) ^ 2 + d * (ω : ℂ) ^ 2 + 2 * (t : ℂ) * (p - (ω : ℂ)) -
            2 * (ω : ℂ) * (d * p - b * q))) := by
  rfl

@[simp]
lemma saftKernel_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (t ω : ℝ) :
    saftKernel Λ v t ω =
      let a : ℂ := Λ.1 0 0
      let b : ℂ := Λ.1 0 1
      let d : ℂ := Λ.1 1 1
      let p : ℂ := v 0
      let q : ℂ := v 1
      star (saftConst (Λ.1 0 1)) *
        Complex.exp (-Complex.I / (2 * b) *
          (a * (t : ℂ) ^ 2 + d * (ω : ℂ) ^ 2 + 2 * (t : ℂ) * (p - (ω : ℂ)) -
            2 * (ω : ℂ) * (d * p - b * q))) := by
  rfl

lemma star_saftKernel_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (t ω : ℝ) :
    star (saftKernel Λ v t ω) =
      let a : ℂ := Λ.1 0 0
      let b : ℂ := Λ.1 0 1
      let d : ℂ := Λ.1 1 1
      let p : ℂ := v 0
      let q : ℂ := v 1
      saftConst (Λ.1 0 1) *
        Complex.exp (Complex.I / (2 * b) *
          (a * (t : ℂ) ^ 2 + d * (ω : ℂ) ^ 2 + 2 * (t : ℂ) * (p - (ω : ℂ)) -
            2 * (ω : ℂ) * (d * p - b * q))) := by
  simp only [saftKernel_apply, Complex.star_def, map_mul, starRingEnd_self_apply,
    ← Complex.exp_conj]
  congr 2
  simp only [div_eq_mul_inv, map_mul, map_neg, map_inv₀, map_add, map_sub, map_pow, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Standard $L^2(\mathbb{R})$ inner product
$\langle f, g \rangle = \int_{\mathbb{R}} f(t) g^*(t)\,dt$ (`ReportFormatCP.tex:170`). -/
noncomputable def saftInner (f g : ℝ → ℂ) : ℂ :=
  ∫ t : ℝ, f t * star (g t)

lemma saftInner_def (f g : ℝ → ℂ) :
    saftInner f g = ∫ t : ℝ, f t * star (g t) := by
  rfl

/-- Special Affine Fourier Transform (SAFT) $\widehat{f}_{\boldsymbol{\Lambda}_S}(\omega)$
for $\boldsymbol{\Lambda} \in \mathrm{SL}_2(\mathbb{R})$ and offset vector
$\underline{\lambda} = (p, q) \in \mathbb{R}^2$. -/
noncomputable def saft (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  if Λ.1 0 1 ≠ 0 then
    ∫ t : ℝ, f t * star (saftKernel Λ v t ω)
  else
    let c : ℂ := Λ.1 1 0
    let d : ℂ := Λ.1 1 1
    let p : ℂ := v 0
    let q : ℂ := v 1
    d ^ (1 / 2 : ℂ) *
      Complex.exp (Complex.I * (c * d / 2) * ((ω : ℂ) - p) ^ 2 + Complex.I * (ω : ℂ) * q) *
      f (Λ.1 1 1 * (ω - v 0))

lemma saft_def (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (f : ℝ → ℂ) :
    saft Λ v f = fun (ω : ℝ) ↦
      if Λ.1 0 1 ≠ 0 then
        ∫ t : ℝ, f t * star (saftKernel Λ v t ω)
      else
        let c : ℂ := Λ.1 1 0
        let d : ℂ := Λ.1 1 1
        let p : ℂ := v 0
        let q : ℂ := v 1
        d ^ (1 / 2 : ℂ) *
          Complex.exp (Complex.I * (c * d / 2) * ((ω : ℂ) - p) ^ 2 + Complex.I * (ω : ℂ) * q) *
          f (Λ.1 1 1 * (ω - v 0)) := by
  rfl

lemma saft_of_ne_zero {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft Λ v f ω = ∫ t : ℝ, f t * star (saftKernel Λ v t ω) := by
  simp [saft, hb]

lemma saft_of_ne_zero_eq_saftInner {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft Λ v f ω = saftInner f (fun t ↦ saftKernel Λ v t ω) := by
  rw [saft_of_ne_zero hb, saftInner_def]

lemma saft_of_zero {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 = 0)
    (v : Fin 2 → ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft Λ v f ω =
      let c : ℂ := Λ.1 1 0
      let d : ℂ := Λ.1 1 1
      let p : ℂ := v 0
      let q : ℂ := v 1
      d ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * (c * d / 2) * ((ω : ℂ) - p) ^ 2 + Complex.I * (ω : ℂ) * q) *
        f (Λ.1 1 1 * (ω - v 0)) := by
  simp [saft, hb]

lemma saft_of_zero_of_pos {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 = 0)
    (hd : 0 < Λ.1 1 1) (v : Fin 2 → ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft Λ v f ω =
      let c : ℂ := Λ.1 1 0
      let d : ℂ := Λ.1 1 1
      let p : ℂ := v 0
      let q : ℂ := v 1
      (Real.sqrt (Λ.1 1 1) : ℂ) *
        Complex.exp (Complex.I * (c * d / 2) * ((ω : ℂ) - p) ^ 2 + Complex.I * (ω : ℂ) * q) *
        f (Λ.1 1 1 * (ω - v 0)) := by
  rw [saft_of_zero hb]
  dsimp only
  have hexp : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hexp, ← Complex.ofReal_cpow hd.le, ← Real.sqrt_eq_rpow]

/-- Inverse SAFT offset vector $\underline{\lambda}^{\mathrm{inv}} = (p_0, q_0) =
(bq - dp, cp - aq) = -\boldsymbol{\Lambda}^{-1} \underline{\lambda}$. -/
def invOffset (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Λ.1 0 1 * v 1 - Λ.1 1 1 * v 0, Λ.1 1 0 * v 0 - Λ.1 0 0 * v 1]

lemma invOffset_def (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    invOffset Λ v = ![Λ.1 0 1 * v 1 - Λ.1 1 1 * v 0, Λ.1 1 0 * v 0 - Λ.1 0 0 * v 1] := by
  rfl

@[simp]
lemma invOffset_zero (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    invOffset Λ v 0 = Λ.1 0 1 * v 1 - Λ.1 1 1 * v 0 := by
  rfl

@[simp]
lemma invOffset_one (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    invOffset Λ v 1 = Λ.1 1 0 * v 0 - Λ.1 0 0 * v 1 := by
  rfl

lemma inv_sl2_apply_00 (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (Λ⁻¹).1 0 0 = Λ.1 1 1 :=
  Matrix.SpecialLinearGroup.inv_apply_zero_zero Λ

lemma inv_sl2_apply_01 (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (Λ⁻¹).1 0 1 = -Λ.1 0 1 :=
  Matrix.SpecialLinearGroup.inv_apply_zero_one Λ

lemma inv_sl2_apply_10 (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (Λ⁻¹).1 1 0 = -Λ.1 1 0 :=
  Matrix.SpecialLinearGroup.inv_apply_one_zero Λ

lemma inv_sl2_apply_11 (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (Λ⁻¹).1 1 1 = Λ.1 0 0 :=
  Matrix.SpecialLinearGroup.inv_apply_one_one Λ

lemma sl2_det_eq (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Λ.1 0 0 * Λ.1 1 1 - Λ.1 0 1 * Λ.1 1 0 = 1 :=
  Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one Λ

lemma invOffset_dot_eq_neg_fst (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    Λ.1 0 0 * invOffset Λ v 0 + Λ.1 0 1 * invOffset Λ v 1 = -v 0 := by
  have hdet := sl2_det_eq Λ
  simp only [invOffset_zero, invOffset_one]
  linear_combination -v 0 * hdet

lemma invOffset_eq_neg_inv_mulVec (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    invOffset Λ v = -Matrix.mulVec (Λ⁻¹).1 v := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.neg_apply, invOffset_zero, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, inv_sl2_apply_00, inv_sl2_apply_01]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.neg_apply, invOffset_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, inv_sl2_apply_10, inv_sl2_apply_11]
    ring

lemma invOffset_zero_eq_offsetInvP (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    invOffset Λ v 0 = MeasureTheory.offsetInvP Λ (v 0) (v 1) := by
  rw [invOffset_zero, MeasureTheory.offsetInvP_def]

lemma invOffset_one_eq_offsetInvQ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    invOffset Λ v 1 = MeasureTheory.offsetInvQ Λ (v 0) (v 1) := by
  rw [invOffset_one, MeasureTheory.offsetInvQ_def]

/-- Spurious phase factor $C_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} =
\exp\left(\frac{i}{2}(cdp^2 + abq^2 - 2adpq)\right)$ appearing in
`ReportFormatCP.tex:218` and `284`. -/
noncomputable def invPhaseConst (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) : ℂ :=
  let a : ℂ := Λ.1 0 0
  let b : ℂ := Λ.1 0 1
  let c : ℂ := Λ.1 1 0
  let d : ℂ := Λ.1 1 1
  let p : ℂ := v 0
  let q : ℂ := v 1
  Complex.exp (Complex.I / 2 * (c * d * p ^ 2 + a * b * q ^ 2 - 2 * a * d * p * q))

lemma invPhaseConst_def (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    invPhaseConst Λ v =
      let a : ℂ := Λ.1 0 0
      let b : ℂ := Λ.1 0 1
      let c : ℂ := Λ.1 1 0
      let d : ℂ := Λ.1 1 1
      let p : ℂ := v 0
      let q : ℂ := v 1
      Complex.exp (Complex.I / 2 * (c * d * p ^ 2 + a * b * q ^ 2 - 2 * a * d * p * q)) := by
  rfl

lemma invPhaseConst_eq_exp_offsetInvPhase (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (v : Fin 2 → ℝ) :
    invPhaseConst Λ v =
      Complex.exp (((MeasureTheory.offsetInvPhase Λ (v 0) (v 1) : ℝ) : ℂ) * Complex.I) := by
  rw [invPhaseConst_def, MeasureTheory.offsetInvPhase_def]
  push_cast
  ring_nf

/-- Chirp modulation function $m_{\mathbf{A}}(t) = \exp\left(i \frac{a_{11}}{2 a_{12}} t^2\right)$
for a $2 \times 2$ matrix $\mathbf{A}$ (`ReportFormatCP.tex:232`, Definition 1). -/
noncomputable def chirpMod (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((A 0 0 : ℂ) / (2 * (A 0 1 : ℂ))) * (t : ℂ) ^ 2)

lemma chirpMod_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    chirpMod A = fun (t : ℝ) ↦
      Complex.exp (Complex.I * ((A 0 0 : ℂ) / (2 * (A 0 1 : ℂ))) * (t : ℂ) ^ 2) := by
  rfl

@[simp]
lemma chirpMod_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    chirpMod A t = Complex.exp (Complex.I * ((A 0 0 : ℂ) / (2 * (A 0 1 : ℂ))) * (t : ℂ) ^ 2) := by
  rfl

lemma chirpMod_inv_sl2 (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) :
    chirpMod (Λ⁻¹).1 t =
      Complex.exp (-Complex.I * ((Λ.1 1 1 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (t : ℂ) ^ 2) := by
  simp only [chirpMod_apply, inv_sl2_apply_00, inv_sl2_apply_01, Complex.ofReal_neg]
  congr 1
  ring

lemma norm_chirpMod (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    ‖chirpMod A t‖ = 1 := by
  have h : Complex.I * ((A 0 0 : ℂ) / (2 * (A 0 1 : ℂ))) * (t : ℂ) ^ 2 =
      ((A 0 0 / (2 * A 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [chirpMod_apply, h, Complex.norm_exp_ofReal_mul_I]

lemma chirpMod_mul_star (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    chirpMod A t * star (chirpMod A t) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chirpMod]
  norm_num

lemma star_chirpMod_mul (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    star (chirpMod A t) * chirpMod A t = 1 := by
  rw [mul_comm, chirpMod_mul_star]

/-- Continuity of the chirp modulation function `chirpMod A`. -/
theorem continuous_chirpMod (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (chirpMod A) := by
  rw [chirpMod_def]
  fun_prop

/-- Up-chirp modulated function $\vec{f}_{\mathbf{A}}(t) = m_{\mathbf{A}}(t) f(t)$
(`ReportFormatCP.tex:238`, Definition 1). -/
noncomputable def upChirp (A : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  chirpMod A t * f t

lemma upChirp_def (A : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ → ℂ) :
    upChirp A f = fun (t : ℝ) ↦ chirpMod A t * f t := by
  rfl

@[simp]
lemma upChirp_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ → ℂ) (t : ℝ) :
    upChirp A f t = chirpMod A t * f t := by
  rfl

/-- Up-chirp modulation preserves Bochner integrability on $\mathbb{R}$. -/
theorem integrable_upChirp (A : Matrix (Fin 2) (Fin 2) ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (upChirp A f) := by
  rw [upChirp_def]
  exact hf.bdd_mul (continuous_chirpMod A).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ (norm_chirpMod A t).le)

/-- Up-chirp modulation preserves continuity on $\mathbb{R}$. -/
theorem continuous_upChirp (A : Matrix (Fin 2) (Fin 2) ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (upChirp A f) := by
  rw [upChirp_def]
  exact (continuous_chirpMod A).mul hf

/-- Down-chirp modulated function $\cev{f}_{\mathbf{A}}(t) = m_{\mathbf{A}}^*(t) f(t)$
(`ReportFormatCP.tex:238`, Definition 1). -/
noncomputable def downChirp (A : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  star (chirpMod A t) * f t

lemma downChirp_def (A : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ → ℂ) :
    downChirp A f = fun (t : ℝ) ↦ star (chirpMod A t) * f t := by
  rfl

@[simp]
lemma downChirp_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ → ℂ) (t : ℝ) :
    downChirp A f t = star (chirpMod A t) * f t := by
  rfl

/-- Down-chirp modulation preserves Bochner integrability on $\mathbb{R}$. -/
theorem integrable_downChirp (A : Matrix (Fin 2) (Fin 2) ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (downChirp A f) := by
  rw [downChirp_def]
  exact hf.bdd_mul (continuous_star.comp (continuous_chirpMod A)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by rw [norm_star, norm_chirpMod])

/-- SAFT convolution $(f *_{\boldsymbol{\Lambda}_S} g)(t) =
K_b m_{\boldsymbol{\Lambda}}^*(t) \int_{\mathbb{R}} \vec{f}_{\boldsymbol{\Lambda}}(z)
\vec{g}_{\boldsymbol{\Lambda}}(t - z)\,dz$ (`ReportFormatCP.tex:251`, Definition 2). -/
noncomputable def saftConv (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  saftConst (Λ.1 0 1) * star (chirpMod Λ.1 t) *
    integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t

lemma saftConv_def (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g : ℝ → ℂ) :
    saftConv Λ f g = fun (t : ℝ) ↦
      saftConst (Λ.1 0 1) * star (chirpMod Λ.1 t) *
        integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t := by
  rfl

@[simp]
lemma saftConv_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    saftConv Λ f g t =
      saftConst (Λ.1 0 1) * star (chirpMod Λ.1 t) *
        integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) t := by
  rfl

/-- Inverse-SAFT convolution $(F *_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}} G)(\omega) =
K_b^* m_{\boldsymbol{\Lambda}^{-1}}^*(\omega) \int_{\mathbb{R}}
\vec{F}_{\boldsymbol{\Lambda}^{-1}}(\nu) \vec{G}_{\boldsymbol{\Lambda}^{-1}}(\omega - \nu)\,d\nu$
(`ReportFormatCP.tex:284`, `336`). -/
noncomputable def invSaftConv (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (F G : ℝ → ℂ) (ω : ℝ) : ℂ :=
  star (saftConst (Λ.1 0 1)) * star (chirpMod (Λ⁻¹).1 ω) *
    integralConv (upChirp (Λ⁻¹).1 F) (upChirp (Λ⁻¹).1 G) ω

lemma invSaftConv_def (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (F G : ℝ → ℂ) :
    invSaftConv Λ F G = fun (ω : ℝ) ↦
      star (saftConst (Λ.1 0 1)) * star (chirpMod (Λ⁻¹).1 ω) *
        integralConv (upChirp (Λ⁻¹).1 F) (upChirp (Λ⁻¹).1 G) ω := by
  rfl

@[simp]
lemma invSaftConv_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (F G : ℝ → ℂ) (ω : ℝ) :
    invSaftConv Λ F G ω =
      star (saftConst (Λ.1 0 1)) * star (chirpMod (Λ⁻¹).1 ω) *
        integralConv (upChirp (Λ⁻¹).1 F) (upChirp (Λ⁻¹).1 G) ω := by
  rfl

/-- Forward SAFT convolution phase factor
$\Phi_{\boldsymbol{\Lambda}_S}(\omega) = e^{i\frac{\omega}{b}(dp - bq)} e^{-i\frac{d\omega^2}{2b}}$
(`ReportFormatCP.tex:280`, Theorem 1). -/
noncomputable def saftPhase (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (ω : ℝ) : ℂ :=
  let b : ℂ := Λ.1 0 1
  let d : ℂ := Λ.1 1 1
  let p : ℂ := v 0
  let q : ℂ := v 1
  Complex.exp (Complex.I * (ω : ℂ) / b * (d * p - b * q)) *
    Complex.exp (-Complex.I * (d * (ω : ℂ) ^ 2 / (2 * b)))

lemma saftPhase_def (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    saftPhase Λ v = fun (ω : ℝ) ↦
      let b : ℂ := Λ.1 0 1
      let d : ℂ := Λ.1 1 1
      let p : ℂ := v 0
      let q : ℂ := v 1
      Complex.exp (Complex.I * (ω : ℂ) / b * (d * p - b * q)) *
        Complex.exp (-Complex.I * (d * (ω : ℂ) ^ 2 / (2 * b))) := by
  rfl

@[simp]
lemma saftPhase_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (ω : ℝ) :
    saftPhase Λ v ω =
      let b : ℂ := Λ.1 0 1
      let d : ℂ := Λ.1 1 1
      let p : ℂ := v 0
      let q : ℂ := v 1
      Complex.exp (Complex.I * (ω : ℂ) / b * (d * p - b * q)) *
        Complex.exp (-Complex.I * (d * (ω : ℂ) ^ 2 / (2 * b))) := by
  rfl

lemma norm_saftPhase (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (ω : ℝ) :
    ‖saftPhase Λ v ω‖ = 1 := by
  have h1 : Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
      ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)) =
      ((ω / Λ.1 0 1 * (Λ.1 1 1 * v 0 - Λ.1 0 1 * v 1) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : -Complex.I * ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ))) =
      ((-(Λ.1 1 1 * ω ^ 2 / (2 * Λ.1 0 1)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [saftPhase_apply, norm_mul, h1, h2, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I, one_mul]

lemma saftPhase_mul_star (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (ω : ℝ) :
    saftPhase Λ v ω * star (saftPhase Λ v ω) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_saftPhase]
  norm_num

lemma star_saftPhase_mul (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (ω : ℝ) :
    star (saftPhase Λ v ω) * saftPhase Λ v ω = 1 := by
  rw [mul_comm, saftPhase_mul_star]

/-- Product theorem modulation factor $\Phi_{\boldsymbol{\Lambda}_S^{\mathrm{inv}}}(t) =
e^{i\frac{at^2}{2b}} e^{-i\frac{t}{b}(ap_0 + bq_0)}$ (`ReportFormatCP.tex:282`, Theorem 1). -/
noncomputable def invSaftPhase (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (t : ℝ) : ℂ :=
  let a : ℂ := Λ.1 0 0
  let b : ℂ := Λ.1 0 1
  let p0 : ℂ := invOffset Λ v 0
  let q0 : ℂ := invOffset Λ v 1
  Complex.exp (Complex.I * (a * (t : ℂ) ^ 2 / (2 * b))) *
    Complex.exp (-Complex.I * (t : ℂ) / b * (a * p0 + b * q0))

lemma invSaftPhase_def (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    invSaftPhase Λ v = fun (t : ℝ) ↦
      let a : ℂ := Λ.1 0 0
      let b : ℂ := Λ.1 0 1
      let p0 : ℂ := invOffset Λ v 0
      let q0 : ℂ := invOffset Λ v 1
      Complex.exp (Complex.I * (a * (t : ℂ) ^ 2 / (2 * b))) *
        Complex.exp (-Complex.I * (t : ℂ) / b * (a * p0 + b * q0)) := by
  rfl

@[simp]
lemma invSaftPhase_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    invSaftPhase Λ v t =
      let a : ℂ := Λ.1 0 0
      let b : ℂ := Λ.1 0 1
      let p0 : ℂ := invOffset Λ v 0
      let q0 : ℂ := invOffset Λ v 1
      Complex.exp (Complex.I * (a * (t : ℂ) ^ 2 / (2 * b))) *
        Complex.exp (-Complex.I * (t : ℂ) / b * (a * p0 + b * q0)) := by
  rfl

lemma invSaftPhase_eq_chirpMod_mul_exp (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (t : ℝ) :
    invSaftPhase Λ v t =
      chirpMod Λ.1 t * Complex.exp (Complex.I * (t : ℂ) * (v 0 : ℂ) / (Λ.1 0 1 : ℂ)) := by
  have hdot : (Λ.1 0 0 : ℂ) * (invOffset Λ v 0 : ℂ) +
      (Λ.1 0 1 : ℂ) * (invOffset Λ v 1 : ℂ) = -(v 0 : ℂ) := by
    exact_mod_cast invOffset_dot_eq_neg_fst Λ v
  rw [invSaftPhase_apply, chirpMod_apply]
  dsimp only
  rw [hdot]
  congr 1 <;> congr 1 <;> ring

/-- Phase-free SAFT convolution $(f \star_{\boldsymbol{\Lambda}_S} g)(t) =
\sqrt{2} K_b m_{\boldsymbol{\Lambda}}^*(t)
\int_{\mathbb{R}} \vec{f}_{\boldsymbol{\Lambda}}(\tau)
\vec{g}_{\boldsymbol{\Lambda}}(\sqrt{2}t - \tau)\,d\tau$
(`ReportFormatCP.tex:387`, Definition 3). -/
noncomputable def phaseFreeSaftConv (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.sqrt 2 : ℂ) * saftConst (Λ.1 0 1) * star (chirpMod Λ.1 t) *
    integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) (Real.sqrt 2 * t)

lemma phaseFreeSaftConv_def (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (f g : ℝ → ℂ) :
    phaseFreeSaftConv Λ f g = fun (t : ℝ) ↦
      (Real.sqrt 2 : ℂ) * saftConst (Λ.1 0 1) * star (chirpMod Λ.1 t) *
        integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) (Real.sqrt 2 * t) := by
  rfl

@[simp]
lemma phaseFreeSaftConv_apply (Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (f g : ℝ → ℂ) (t : ℝ) :
    phaseFreeSaftConv Λ f g t =
      (Real.sqrt 2 : ℂ) * saftConst (Λ.1 0 1) * star (chirpMod Λ.1 t) *
        integralConv (upChirp Λ.1 f) (upChirp Λ.1 g) (Real.sqrt 2 * t) := by
  rfl

/-- Half-scaled offset vector $\underline{\lambda}/\sqrt{2}$ for $\boldsymbol{\Lambda}_1 =
[\boldsymbol{\Lambda} \mid \underline{\lambda}/\sqrt{2}]$ (`ReportFormatCP.tex:404`). -/
noncomputable def halfOffset (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ v i / Real.sqrt 2

lemma halfOffset_def (v : Fin 2 → ℝ) :
    halfOffset v = fun i ↦ v i / Real.sqrt 2 := by
  rfl

@[simp]
lemma halfOffset_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    halfOffset v i = v i / Real.sqrt 2 := by
  rfl

/-- Expresses the SAFT for $b \ne 0$ directly in terms of the Fourier transform of the
up-chirp modulated signal:
$$\widehat{f}_{\boldsymbol{\Lambda}_S}(\omega) =
K_b \Phi_{\boldsymbol{\Lambda}_S}^*(\omega) \mathcal{F}(\vec{f}_{\boldsymbol{\Lambda}})
\left(\frac{\omega - p}{2\pi b}\right).$$ -/
theorem saft_eq_fourierTransform {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft Λ v f ω =
      saftConst (Λ.1 0 1) * star (saftPhase Λ v ω) *
        𝓕 (upChirp Λ.1 f) ((ω - v 0) / (2 * Real.pi * Λ.1 0 1)) := by
  rw [saft_of_ne_zero hb, Real.fourier_real_eq_integral_exp_smul, saftPhase_apply]
  dsimp only
  rw [Complex.star_def, map_mul, ← Complex.exp_conj, ← Complex.exp_conj, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [← Complex.star_def, star_saftKernel_apply, upChirp_apply, chirpMod_apply]
  dsimp only
  simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  have hbC : (Λ.1 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  suffices harg :
      Complex.I / (2 * (Λ.1 0 1 : ℂ)) *
        ((Λ.1 0 0 : ℂ) * (t : ℂ) ^ 2 + (Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 +
          2 * (t : ℂ) * ((v 0 : ℂ) - (ω : ℂ)) -
          2 * (ω : ℂ) * ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) =
      starRingEnd ℂ (Complex.I * (ω : ℂ) / (Λ.1 0 1 : ℂ) *
        ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ))) +
      starRingEnd ℂ (-Complex.I * ((Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 / (2 * (Λ.1 0 1 : ℂ)))) +
      (↑(-2 * Real.pi * t * ((ω - v 0) / (2 * Real.pi * Λ.1 0 1))) * Complex.I +
        Complex.I * ((Λ.1 0 0 : ℂ) / (2 * (Λ.1 0 1 : ℂ))) * (t : ℂ) ^ 2) by
    rw [harg]
    simp only [Complex.star_def, Complex.exp_add]
    ring
  simp only [map_div₀, map_mul, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat, map_pow, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_div, Complex.ofReal_sub]
  field_simp [hbC, hpiC]
  ring

private lemma cpow_ofReal_neg_half {r : ℝ} (hr : 0 < r) :
    ((-r : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt r : ℝ) : ℂ) * Complex.I := by
  have hrC : ((-r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hr.ne')
  have harg : ((-r : ℝ) : ℂ) = (r : ℂ) * (-1 : ℂ) := by push_cast; ring
  rw [Complex.cpow_def_of_ne_zero hrC, harg, Complex.log_ofReal_mul hr (by norm_num),
    Complex.log, norm_neg, norm_one, Real.log_one, Complex.ofReal_zero, zero_add,
    Complex.arg_neg_one, add_mul, Complex.exp_add]
  have h1 : Complex.exp (↑(Real.log r) * (1 / 2 : ℂ)) = ((Real.sqrt r : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp ((Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
    have he : (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by ring
    rw [he, Complex.exp_pi_div_two_mul_I]
  rw [h1, h2]

/-- Relates the SAFT normalization constant `saftConst b` to `PaperLib`'s principal-branch
normalization `MeasureTheory.lctNormConst b` for `b ≠ 0`. -/
lemma saftConst_eq_lctNormConst {b : ℝ} (hb : b ≠ 0) :
    saftConst b =
      ((Real.sign b : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        MeasureTheory.lctNormConst b := by
  rcases hb.lt_or_gt with hlt | hgt
  · have hr : 0 < 2 * Real.pi * (-b) := mul_pos Real.two_pi_pos (neg_pos.mpr hlt)
    have hnegb : (2 * Real.pi * b : ℂ) = ((-(2 * Real.pi * (-b)) : ℝ) : ℂ) := by
      push_cast
      ring
    have hsqrt : ((Real.sqrt (2 * Real.pi * (-b)) : ℝ) : ℂ) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (-b) : ℝ) : ℂ) := by
      rw [Real.sqrt_mul Real.two_pi_pos.le, Complex.ofReal_mul]
    have hpow : ((-b) ^ (-(1 / 2 : ℝ)) : ℝ) = (Real.sqrt (-b))⁻¹ := by
      rw [Real.rpow_neg (neg_pos.mpr hlt).le, ← Real.sqrt_eq_rpow]
    have hexp :
        Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [← Complex.exp_add]
      have harg : ((Real.pi / 4 : ℝ) : ℂ) * Complex.I +
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    push_cast at hexp
    rw [saftConst_of_ne_zero hb, hnegb, cpow_ofReal_neg_half hr, hsqrt, mul_assoc,
      mul_inv, mul_inv, Complex.inv_I, MeasureTheory.lctNormConst_eq hb,
      MeasureTheory.lctPhaseFactor_of_neg hlt, Real.sign_of_neg hlt, abs_of_neg hlt, hpow]
    push_cast
    linear_combination ((Real.sqrt (-b) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹) * hexp
  · have hpow : (b ^ (-(1 / 2 : ℝ)) : ℝ) = (Real.sqrt b)⁻¹ := by
      rw [Real.rpow_neg hgt.le, ← Real.sqrt_eq_rpow]
    have hsqrt : ((Real.sqrt (2 * Real.pi * b))⁻¹ : ℂ) =
        ((Real.sqrt b)⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) := by
      rw [Real.sqrt_mul Real.two_pi_pos.le, Complex.ofReal_mul, mul_inv]
      ring
    have hexp :
        Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    push_cast at hexp
    rw [saftConst_of_pos hgt, MeasureTheory.lctNormConst_eq hb,
      MeasureTheory.lctPhaseFactor_of_pos hgt, Real.sign_of_pos hgt, abs_of_pos hgt, hpow, hsqrt]
    push_cast
    linear_combination -((Real.sqrt b : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹) * hexp

/-- Relates the conjugate SAFT kernel `star (saftKernel Λ v t ω)` for `Λ.1 0 1 ≠ 0` to
`PaperLib`'s 1D OLCT kernel `MeasureTheory.olctKernel1D Λ (v 0) (v 1) t ω`. -/
theorem star_saftKernel_eq_olctKernel1D {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : Λ.1 0 1 ≠ 0) (v : Fin 2 → ℝ) (t ω : ℝ) :
    star (saftKernel Λ v t ω) =
      ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((Λ.1 1 1 * v 0 ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I)) *
        MeasureTheory.olctKernel1D Λ (v 0) (v 1) t ω := by
  rw [star_saftKernel_apply, MeasureTheory.olctKernel1D_eq_exp Λ hb, saftConst_eq_lctNormConst hb]
  dsimp only
  have hbC : (Λ.1 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hexp :
      Complex.exp (Complex.I / (2 * (Λ.1 0 1 : ℂ)) *
        ((Λ.1 0 0 : ℂ) * (t : ℂ) ^ 2 + (Λ.1 1 1 : ℂ) * (ω : ℂ) ^ 2 +
          2 * (t : ℂ) * ((v 0 : ℂ) - (ω : ℂ)) -
          2 * (ω : ℂ) * ((Λ.1 1 1 : ℂ) * (v 0 : ℂ) - (Λ.1 0 1 : ℂ) * (v 1 : ℂ)))) =
      Complex.exp (-(((Λ.1 1 1 * v 0 ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((((Λ.1 0 0 * t ^ 2 - 2 * t * (ω - v 0) -
          2 * ω * (Λ.1 1 1 * v 0 - Λ.1 0 1 * v 1) + Λ.1 1 1 * (ω ^ 2 + v 0 ^ 2)) /
            (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hbC]
    ring
  rw [hexp]
  ring

/-- Relates the SAFT `saft Λ v f ω` for `Λ.1 0 1 ≠ 0` to `PaperLib`'s 1D OLCT
`MeasureTheory.olct1D Λ (v 0) (v 1) f ω`. -/
theorem saft_eq_olct1D {Λ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : Λ.1 0 1 ≠ 0)
    (v : Fin 2 → ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    saft Λ v f ω =
      ((Real.sign (Λ.1 0 1) : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((Λ.1 1 1 * v 0 ^ 2 / (2 * Λ.1 0 1) : ℝ) : ℂ) * Complex.I)) *
        MeasureTheory.olct1D Λ (v 0) (v 1) f ω := by
  rw [saft_of_ne_zero hb, MeasureTheory.olct1D_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_saftKernel_eq_olctKernel1D hb]
  ring

end Papers.arxiv_1506_07240
