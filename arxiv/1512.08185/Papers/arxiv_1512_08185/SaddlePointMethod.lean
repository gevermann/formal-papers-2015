module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, M. V.
   Melikian, "Phase diagram for one-way traffic flow with local control", arXiv:1512.08185 (v1),
   https://arxiv.org/abs/1512.08185. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_08185.BromwichIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Saddle-Point Geometry and Vertical-Line Steepest-Descent Asymptotics

This module develops the saddle-point geometry of the holomorphic action
`S(z) = μ z - log(z^2 + α z + ω^2) + log(ω^2)` in the underdamped regime `0 ≤ α < 2ω` for ray
slopes `μ > 1 / τ` (`τ = √(ω^2 - α^2 / 4)`), and proves the general one-dimensional steepest
descent asymptotic theorem along the vertical contour `z(y) = a(μ) + i y` passing through both
conjugate saddle points `z_±(μ) = a(μ) ± (i / μ) √(μ^2 τ^2 - 1)` where `a(μ) = -α / 2 + 1 / μ`.

## Main declarations

- `Papers.arxiv_1512_08185.saddleLineReal`, `Papers.arxiv_1512_08185.saddleNu`,
  `Papers.arxiv_1512_08185.saddleRate`, `Papers.arxiv_1512_08185.saddleFreq`,
  `Papers.arxiv_1512_08185.saddlePhase`, `Papers.arxiv_1512_08185.saddleAmp`,
  `Papers.arxiv_1512_08185.saddlePlus`, `Papers.arxiv_1512_08185.saddleMinus`:
  saddle-line abscissa `a(μ)`, dimensionless parameter `ν`, exponential growth rate `f(μ)`,
  oscillation frequency `Ω(μ)`, phase shift `φ_0(μ)`, amplitude prefactor `c`, and conjugate
  saddle points `z_±(μ)`.
- `Papers.arxiv_1512_08185.charPolyC_saddlePlus`,
  `Papers.arxiv_1512_08185.norm_charPolyC_saddlePlus`,
  `Papers.arxiv_1512_08185.arg_charPolyC_saddlePlus`,
  `Papers.arxiv_1512_08185.saddleAction_saddlePlus`: exact polar evaluation of `P(z_+)` and
  `S(z_+) = f(μ) + i Ω(μ)`.
- `Papers.arxiv_1512_08185.deriv_saddleAction_saddlePlus`,
  `Papers.arxiv_1512_08185.deriv2_saddleAction_saddlePlus`: critical-point condition
  `S'(z_+) = 0` and nondegenerate curvature `S''(z_+) = (ν / τ^2)(ν + i)` with `Re S''(z_+) > 0`.
- `Papers.arxiv_1512_08185.norm_sq_charPolyC_saddleLine`,
  `Papers.arxiv_1512_08185.re_saddleAction_sub_saddleRate`: exact quartic profile of
  `|P(a(μ) + i y)|^2` and strict global maximum of `Re S(a(μ) + i y)` at `y = ± ν / μ`.
- `Papers.arxiv_1512_08185.tendsto_saddleIntegral_scaled`: general vertical-line steepest
  descent limit proved via local rescaling `y = y_+ + u / √k`, quadratic Taylor remainder bounds,
  dominated convergence, Gaussian evaluation, and exponential tail bounds.

## Source correspondence

Corresponds to Section 4.2 (Equations (48)–(51), lines 1194–1329) and the parameter formulas in
Theorem 8 (lines 551–556) of `arXiv:1512.08185v1` (`main.tex`).

## Formalization Notes

In `main.tex`, retaining the resolvent factor `-(z^2 + α z + ω^2)^{-1}` in Equations (46)–(47)
(line 1170) and the factor `1 / 2` from `φ_+ = π / 2 - (1 / 2) arg(S''(z_+))` (lines 1264, 1316)
yields the phase `saddlePhase α ω μ = π / 4 - (1 / 2) arctan(ν)` and prefactor amplitude
`saddleAmp ε α ω μ = ε √(μ / (2 π τ ν))`, while `saddleRate` (`f(μ)`) and `saddleFreq` (`Ω(μ)`)
match lines 552–555 verbatim.
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory Complex

/-! ### Saddle-Point Parameters and Conjugate Saddle Points -/

/-- Real part `a(μ) = -α / 2 + 1 / μ` of the vertical steepest-descent contour passing through
both saddle points. -/
noncomputable def saddleLineReal (α μ : ℝ) : ℝ :=
  -α / 2 + 1 / μ

/-- Function-level definition of `saddleLineReal`. -/
theorem saddleLineReal_def (α : ℝ) :
    saddleLineReal α = fun μ ↦ -α / 2 + 1 / μ := by
  rfl

@[simp]
theorem saddleLineReal_apply (α μ : ℝ) :
    saddleLineReal α μ = -α / 2 + 1 / μ := by
  rfl

/-- Dimensionless saddle parameter `ν = √(μ^2 τ^2 - 1)` for `μ > 1 / τ`. -/
noncomputable def saddleNu (α ω μ : ℝ) : ℝ :=
  √(μ ^ 2 * underdampedTau α ω ^ 2 - 1)

/-- Function-level definition of `saddleNu`. -/
theorem saddleNu_def (α ω : ℝ) :
    saddleNu α ω = fun μ ↦ √(μ ^ 2 * underdampedTau α ω ^ 2 - 1) := by
  rfl

@[simp]
theorem saddleNu_apply (α ω μ : ℝ) :
    saddleNu α ω μ = √(μ ^ 2 * underdampedTau α ω ^ 2 - 1) := by
  rfl

/-- Exponential ray growth rate `f(μ) = -(α μ) / 2 + 1 - log(2 τ / (μ ω^2))`. -/
noncomputable def saddleRate (α ω μ : ℝ) : ℝ :=
  -(α * μ) / 2 + 1 - Real.log (2 * underdampedTau α ω / (μ * ω ^ 2))

/-- Function-level definition of `saddleRate`. -/
theorem saddleRate_def (α ω : ℝ) :
    saddleRate α ω =
      fun μ ↦ -(α * μ) / 2 + 1 - Real.log (2 * underdampedTau α ω / (μ * ω ^ 2)) := by
  rfl

@[simp]
theorem saddleRate_apply (α ω μ : ℝ) :
    saddleRate α ω μ = -(α * μ) / 2 + 1 - Real.log (2 * underdampedTau α ω / (μ * ω ^ 2)) := by
  rfl

/-- Asymptotic oscillation frequency `Ω(μ) = ν - arctan(ν)` along the ray `t = μ k`. -/
noncomputable def saddleFreq (α ω μ : ℝ) : ℝ :=
  saddleNu α ω μ - Real.arctan (saddleNu α ω μ)

/-- Function-level definition of `saddleFreq`. -/
theorem saddleFreq_def (α ω : ℝ) :
    saddleFreq α ω = fun μ ↦ saddleNu α ω μ - Real.arctan (saddleNu α ω μ) := by
  rfl

@[simp]
theorem saddleFreq_apply (α ω μ : ℝ) :
    saddleFreq α ω μ = saddleNu α ω μ - Real.arctan (saddleNu α ω μ) := by
  rfl

/-- Asymptotic oscillation phase shift `φ_0(μ) = π / 4 - (1 / 2) arctan(ν)`. -/
noncomputable def saddlePhase (α ω μ : ℝ) : ℝ :=
  Real.pi / 4 - (1 / 2) * Real.arctan (saddleNu α ω μ)

/-- Function-level definition of `saddlePhase`. -/
theorem saddlePhase_def (α ω : ℝ) :
    saddlePhase α ω = fun μ ↦ Real.pi / 4 - (1 / 2) * Real.arctan (saddleNu α ω μ) := by
  rfl

@[simp]
theorem saddlePhase_apply (α ω μ : ℝ) :
    saddlePhase α ω μ = Real.pi / 4 - (1 / 2) * Real.arctan (saddleNu α ω μ) := by
  rfl

/-- Asymptotic prefactor amplitude `c = ε √(μ / (2 π τ ν))` for a single-particle velocity
perturbation of size `ε`. -/
noncomputable def saddleAmp (ε α ω μ : ℝ) : ℝ :=
  ε * √(μ / (2 * Real.pi * underdampedTau α ω * saddleNu α ω μ))

/-- Function-level definition of `saddleAmp`. -/
theorem saddleAmp_def (ε α ω : ℝ) :
    saddleAmp ε α ω =
      fun μ ↦ ε * √(μ / (2 * Real.pi * underdampedTau α ω * saddleNu α ω μ)) := by
  rfl

@[simp]
theorem saddleAmp_apply (ε α ω μ : ℝ) :
    saddleAmp ε α ω μ = ε * √(μ / (2 * Real.pi * underdampedTau α ω * saddleNu α ω μ)) := by
  rfl

/-- Upper-half-plane saddle point `z_+(μ) = a(μ) + i (ν / μ)`. -/
noncomputable def saddlePlus (α ω μ : ℝ) : ℂ :=
  (saddleLineReal α μ : ℂ) + I * ((saddleNu α ω μ / μ : ℝ) : ℂ)

/-- Function-level definition of `saddlePlus`. -/
theorem saddlePlus_def (α ω : ℝ) :
    saddlePlus α ω =
      fun μ ↦ (saddleLineReal α μ : ℂ) + I * ((saddleNu α ω μ / μ : ℝ) : ℂ) := by
  rfl

@[simp]
theorem saddlePlus_apply (α ω μ : ℝ) :
    saddlePlus α ω μ = (saddleLineReal α μ : ℂ) + I * ((saddleNu α ω μ / μ : ℝ) : ℂ) := by
  rfl

/-- Lower-half-plane saddle point `z_-(μ) = a(μ) - i (ν / μ)`. -/
noncomputable def saddleMinus (α ω μ : ℝ) : ℂ :=
  (saddleLineReal α μ : ℂ) - I * ((saddleNu α ω μ / μ : ℝ) : ℂ)

/-- Function-level definition of `saddleMinus`. -/
theorem saddleMinus_def (α ω : ℝ) :
    saddleMinus α ω =
      fun μ ↦ (saddleLineReal α μ : ℂ) - I * ((saddleNu α ω μ / μ : ℝ) : ℂ) := by
  rfl

@[simp]
theorem saddleMinus_apply (α ω μ : ℝ) :
    saddleMinus α ω μ = (saddleLineReal α μ : ℂ) - I * ((saddleNu α ω μ / μ : ℝ) : ℂ) := by
  rfl

/-- Conjugate relation `z_-(μ) = conj(z_+(μ))`. -/
theorem saddleMinus_eq_conj_saddlePlus (α ω μ : ℝ) :
    saddleMinus α ω μ = starRingEnd ℂ (saddlePlus α ω μ) := by
  rw [saddleMinus_apply, saddlePlus_apply, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-! ### Positivity and Algebraic Identities on `μ > 1 / τ` -/

/-- Every ray slope `μ > 1 / τ` in the underdamped regime is strictly positive. -/
theorem pos_of_inv_underdampedTau_lt {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) : 0 < μ := by
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  exact lt_trans (by positivity) hμ

/-- For `μ > 0`, the saddle contour abscissa `a(μ) = -α / 2 + 1 / μ` lies strictly to the right
of `-α / 2`. -/
theorem neg_half_lt_saddleLineReal (α : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    -α / 2 < saddleLineReal α μ := by
  rw [saddleLineReal_apply]
  linarith [one_div_pos.mpr hμ]

/-- For `μ > 1 / τ` in the underdamped regime, `saddleNu α ω μ > 0`. -/
theorem saddleNu_pos {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) : 0 < saddleNu α ω μ := by
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have h1 : 1 < μ * underdampedTau α ω := (div_lt_iff₀ hτ).mp hμ
  rw [saddleNu_apply]
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- Algebraic identity `ν^2 = μ^2 τ^2 - 1` for `μ > 1 / τ`. -/
theorem saddleNu_sq {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) :
    saddleNu α ω μ ^ 2 = μ ^ 2 * underdampedTau α ω ^ 2 - 1 := by
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have h1 : 1 < μ * underdampedTau α ω := (div_lt_iff₀ hτ).mp hμ
  rw [saddleNu_apply, Real.sq_sqrt (by nlinarith)]

/-- Algebraic identity `1 + ν^2 = μ^2 τ^2` for `μ > 1 / τ`. -/
theorem one_add_saddleNu_sq {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) :
    1 + saddleNu α ω μ ^ 2 = μ ^ 2 * underdampedTau α ω ^ 2 := by
  linarith [saddleNu_sq hα0 hα hμ]

/-! ### Saddle-Point Evaluation of `P(z)`, `S(z)`, `S'(z)`, and `S''(z)` -/

/-- Exact value `P(z_+) = (2 / μ^2)(1 + i ν)` at the upper saddle point. -/
theorem charPolyC_saddlePlus {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) :
    charPolyC α ω (saddlePlus α ω μ) =
      ((2 / μ ^ 2 : ℝ) : ℂ) * (1 + I * (saddleNu α ω μ : ℂ)) := by
  have hμ0 : μ ≠ 0 := (pos_of_inv_underdampedTau_lt hα0 hα hμ).ne'
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
  have hν2 : ((saddleNu α ω μ : ℂ) ^ 2) =
      (μ : ℂ) ^ 2 * (underdampedTau α ω : ℂ) ^ 2 - 1 := by
    exact_mod_cast saddleNu_sq hα0 hα hμ
  rw [charPolyC_eq_shift_sq_add_tau_sq hα0 hα, saddlePlus_apply, saddleLineReal_apply]
  have hshift :
      ((-α / 2 + 1 / μ : ℝ) : ℂ) + I * ((saddleNu α ω μ / μ : ℝ) : ℂ) + (α : ℂ) / 2 =
        (1 + I * (saddleNu α ω μ : ℂ)) / (μ : ℂ) := by
    push_cast
    field_simp [hμC]
    ring
  rw [hshift, div_pow]
  have htau : (underdampedTau α ω : ℂ) ^ 2 = (1 + (saddleNu α ω μ : ℂ) ^ 2) / (μ : ℂ) ^ 2 := by
    rw [hν2]
    field_simp [hμC]
    ring
  rw [htau]
  push_cast
  field_simp [hμC]
  calc
    (1 + I * (saddleNu α ω μ : ℂ)) ^ 2 + (1 + (saddleNu α ω μ : ℂ) ^ 2) =
      1 + 2 * I * (saddleNu α ω μ : ℂ) + I ^ 2 * (saddleNu α ω μ : ℂ) ^ 2 +
        (1 + (saddleNu α ω μ : ℂ) ^ 2) := by ring
    _ = (1 + I * (saddleNu α ω μ : ℂ)) * 2 := by rw [I_sq]; ring

/-- Modulus `‖P(z_+)‖ = 2 τ / μ` at the upper saddle point. -/
theorem norm_charPolyC_saddlePlus {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) :
    ‖charPolyC α ω (saddlePlus α ω μ)‖ = 2 * underdampedTau α ω / μ := by
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  rw [charPolyC_saddlePlus hα0 hα hμ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hnorm1 : ‖(1 : ℂ) + I * (saddleNu α ω μ : ℂ)‖ = μ * underdampedTau α ω := by
    have hsq : ‖(1 : ℂ) + I * (saddleNu α ω μ : ℂ)‖ ^ 2 =
        (μ * underdampedTau α ω) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
        add_zero, add_im, one_im, mul_im, ofReal_re, one_mul, zero_add]
      linarith [one_add_saddleNu_sq hα0 hα hμ, sq_nonneg (saddleNu α ω μ),
        show (μ * underdampedTau α ω) ^ 2 = μ ^ 2 * underdampedTau α ω ^ 2 by ring,
        show saddleNu α ω μ * saddleNu α ω μ = saddleNu α ω μ ^ 2 by ring]
    nlinarith [norm_nonneg ((1 : ℂ) + I * (saddleNu α ω μ : ℂ)), mul_pos hμ_pos hτ]
  rw [hnorm1]
  field_simp [hμ_pos.ne']

/-- Principal argument `arg(P(z_+)) = arctan(ν)` at the upper saddle point. -/
theorem arg_charPolyC_saddlePlus {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) :
    (charPolyC α ω (saddlePlus α ω μ)).arg = Real.arctan (saddleNu α ω μ) := by
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  rw [charPolyC_saddlePlus hα0 hα hμ, Complex.arg_real_mul _ (by positivity)]
  let w : ℂ := 1 + I * (saddleNu α ω μ : ℂ)
  have hw_re : w.re = 1 := by simp [w]
  have hw_im : w.im = saddleNu α ω μ := by simp [w]
  have habs : |w.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hw_re]))
  have hbounds := abs_lt.mp habs
  have htan : Real.tan w.arg = saddleNu α ω μ := by
    rw [Complex.tan_arg, hw_im, hw_re, div_one]
  calc
    w.arg = Real.arctan (Real.tan w.arg) := (Real.arctan_tan hbounds.1 hbounds.2).symm
    _ = Real.arctan (saddleNu α ω μ) := by rw [htan]

/-- Exact action evaluation `S(z_+) = f(μ) + i Ω(μ)` at the upper saddle point. -/
theorem saddleAction_saddlePlus {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) :
    saddleAction α ω μ (saddlePlus α ω μ) =
      (saddleRate α ω μ : ℂ) + I * (saddleFreq α ω μ : ℂ) := by
  have hω : 0 < ω := by linarith
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hlog :
      -Real.log (2 * underdampedTau α ω / μ) + Real.log (ω ^ 2) =
        -Real.log (2 * underdampedTau α ω / (μ * ω ^ 2)) := by
    have hdiv :
        2 * underdampedTau α ω / (μ * ω ^ 2) = (2 * underdampedTau α ω / μ) / ω ^ 2 := by
      ring
    rw [hdiv, Real.log_div (x := 2 * underdampedTau α ω / μ) (y := ω ^ 2)
      (by positivity) (by positivity)]
    ring
  apply Complex.ext
  · rw [saddleAction_apply]
    simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, Complex.log_re,
      norm_charPolyC_saddlePlus hα0 hα hμ, saddleRate_apply]
    simp only [saddlePlus_apply, saddleLineReal_apply, add_re, mul_re, ofReal_re, ofReal_im,
      I_re, I_im, add_im, mul_im]
    have hmul : μ * (-α / 2 + 1 / μ) = -(α * μ) / 2 + 1 := by
      field_simp [hμ_pos.ne']
    linarith [hmul, hlog]
  · rw [saddleAction_apply]
    simp only [add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, Complex.log_im,
      arg_charPolyC_saddlePlus hα0 hα hμ, saddleFreq_apply]
    simp only [saddlePlus_apply, saddleLineReal_apply, add_re, mul_re, ofReal_re, ofReal_im,
      I_re, I_im, add_im, mul_im]
    have hmul : μ * (saddleNu α ω μ / μ) = saddleNu α ω μ := by
      field_simp [hμ_pos.ne']
    linarith [hmul]

/-- Critical-point equation `S'(z_+) = 0` at the upper saddle point. -/
theorem deriv_saddleAction_saddlePlus {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) :
    deriv (saddleAction α ω μ) (saddlePlus α ω μ) = 0 := by
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
  have hz_re : -α / 2 < (saddlePlus α ω μ).re := by
    simpa [saddlePlus_apply] using neg_half_lt_saddleLineReal α hμ_pos
  rw [deriv_saddleAction hα0 hα hz_re, charPolyC_saddlePlus hα0 hα hμ]
  have hnum :
      2 * saddlePlus α ω μ + (α : ℂ) =
        ((2 / μ : ℝ) : ℂ) * (1 + I * (saddleNu α ω μ : ℂ)) := by
    rw [saddlePlus_apply, saddleLineReal_apply]
    push_cast
    field_simp [hμC]
    ring
  have hw_ne : (1 : ℂ) + I * (saddleNu α ω μ : ℂ) ≠ 0 := by
    intro h0
    have := congr_arg Complex.re h0
    simp at this
  rw [hnum]
  push_cast
  field_simp [hμC, hw_ne]
  ring

/-- Second-derivative curvature identity `S''(z_+) = (ν / τ^2)(ν + i)` with positive real part
`Re S''(z_+) = ν^2 / τ^2 > 0`. -/
theorem deriv2_saddleAction_saddlePlus {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) :
    (-(2 / charPolyC α ω (saddlePlus α ω μ)) +
        (2 * saddlePlus α ω μ + (α : ℂ)) ^ 2 / charPolyC α ω (saddlePlus α ω μ) ^ 2 =
      ((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) *
        ((saddleNu α ω μ : ℂ) + I)) ∧
    0 < (-(2 / charPolyC α ω (saddlePlus α ω μ)) +
        (2 * saddlePlus α ω μ + (α : ℂ)) ^ 2 / charPolyC α ω (saddlePlus α ω μ) ^ 2).re := by
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hν_pos : 0 < saddleNu α ω μ := saddleNu_pos hα0 hα hμ
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
  have hτC : (underdampedTau α ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  let w : ℂ := 1 + I * (saddleNu α ω μ : ℂ)
  have hw_ne : w ≠ 0 := by
    intro h0
    have := congr_arg Complex.re h0
    simp [w] at this
  have hP : charPolyC α ω (saddlePlus α ω μ) = (2 / (μ : ℂ) ^ 2) * w := by
    simpa [w] using charPolyC_saddlePlus hα0 hα hμ
  have hnum : 2 * saddlePlus α ω μ + (α : ℂ) = (2 / (μ : ℂ)) * w := by
    rw [saddlePlus_apply, saddleLineReal_apply]
    dsimp only [w]
    push_cast
    field_simp [hμC]
    ring
  have hquot1 : 2 / charPolyC α ω (saddlePlus α ω μ) = (μ : ℂ) ^ 2 / w := by
    rw [hP]
    field_simp [hμC, hw_ne]
  have hquot2 :
      (2 * saddlePlus α ω μ + (α : ℂ)) ^ 2 / charPolyC α ω (saddlePlus α ω μ) ^ 2 =
        (μ : ℂ) ^ 2 := by
    rw [hnum, hP]
    field_simp [hμC, hw_ne]
  have h1 : (1 : ℂ) + (saddleNu α ω μ : ℂ) ^ 2 =
      (μ : ℂ) ^ 2 * (underdampedTau α ω : ℂ) ^ 2 := by
    exact_mod_cast one_add_saddleNu_sq hα0 hα hμ
  have heq :
      -(2 / charPolyC α ω (saddlePlus α ω μ)) +
        (2 * saddlePlus α ω μ + (α : ℂ)) ^ 2 / charPolyC α ω (saddlePlus α ω μ) ^ 2 =
      ((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) * ((saddleNu α ω μ : ℂ) + I) := by
    rw [hquot1, hquot2]
    have hlhs : -((μ : ℂ) ^ 2 / w) + (μ : ℂ) ^ 2 = ((μ : ℂ) ^ 2 * (w - 1)) / w := by
      field_simp [hw_ne]
      ring
    rw [hlhs, div_eq_iff hw_ne]
    have hw_prod : ((saddleNu α ω μ : ℂ) + I) * w =
        I * (1 + (saddleNu α ω μ : ℂ) ^ 2) := by
      dsimp only [w]
      calc
        ((saddleNu α ω μ : ℂ) + I) * (1 + I * (saddleNu α ω μ : ℂ)) =
          I + (1 + I ^ 2) * (saddleNu α ω μ : ℂ) + I * (saddleNu α ω μ : ℂ) ^ 2 := by ring
        _ = I * (1 + (saddleNu α ω μ : ℂ) ^ 2) := by rw [I_sq]; ring
    have hw_sub : w - 1 = I * (saddleNu α ω μ : ℂ) := by dsimp [w]; ring
    rw [hw_sub]
    calc
      (μ : ℂ) ^ 2 * (I * (saddleNu α ω μ : ℂ))
        = ((saddleNu α ω μ : ℂ) / (underdampedTau α ω : ℂ) ^ 2) *
            (I * ((μ : ℂ) ^ 2 * (underdampedTau α ω : ℂ) ^ 2)) := by
          field_simp [hτC]
      _ = ((saddleNu α ω μ : ℂ) / (underdampedTau α ω : ℂ) ^ 2) *
            (I * (1 + (saddleNu α ω μ : ℂ) ^ 2)) := by rw [← h1]
      _ = ((saddleNu α ω μ : ℂ) / (underdampedTau α ω : ℂ) ^ 2) *
            (((saddleNu α ω μ : ℂ) + I) * w) := by rw [← hw_prod]
      _ = (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) *
            ((saddleNu α ω μ : ℂ) + I)) * w := by push_cast; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, add_im, zero_mul, sub_zero, add_zero]
  positivity

/-- Exact complex derivative of `deriv (saddleAction α ω μ)` at `saddlePlus α ω μ`. -/
theorem hasDerivAt_deriv_saddleAction_saddlePlus {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) :
    HasDerivAt (deriv (saddleAction α ω μ))
      (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) *
        ((saddleNu α ω μ : ℂ) + I))
      (saddlePlus α ω μ) := by
  have hz_re : -α / 2 < (saddlePlus α ω μ).re := by
    simpa [saddlePlus_apply] using
      neg_half_lt_saddleLineReal α (pos_of_inv_underdampedTau_lt hα0 hα hμ)
  exact (hasDerivAt_deriv_saddleAction hα0 hα hz_re).congr_deriv
    (deriv2_saddleAction_saddlePlus hα0 hα hμ).1

/-! ### Exact Parabolic/Quartic Profile Along the Vertical Saddle Contour -/

/-- Exact quartic identity `‖P(a(μ) + i y)‖^2 = (y^2 - (ν / μ)^2)^2 + 4 τ^2 / μ^2` along the
vertical saddle contour. -/
theorem norm_sq_charPolyC_saddleLine {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) (y : ℝ) :
    ‖charPolyC α ω ((saddleLineReal α μ : ℂ) + I * (y : ℂ))‖ ^ 2 =
      (y ^ 2 - (saddleNu α ω μ / μ) ^ 2) ^ 2 + 4 * underdampedTau α ω ^ 2 / μ ^ 2 := by
  have hμ0 : μ ≠ 0 := (pos_of_inv_underdampedTau_lt hα0 hα hμ).ne'
  have hν2 : saddleNu α ω μ ^ 2 = μ ^ 2 * underdampedTau α ω ^ 2 - 1 :=
    saddleNu_sq hα0 hα hμ
  rw [← Complex.normSq_eq_norm_sq, charPolyC_eq_shift_sq_add_tau_sq hα0 hα]
  have hshift :
      (saddleLineReal α μ : ℂ) + I * (y : ℂ) + (α : ℂ) / 2 =
        ((1 / μ : ℝ) : ℂ) + I * (y : ℂ) := by
    rw [saddleLineReal_apply]
    push_cast
    ring
  rw [hshift]
  have hval :
      (((1 / μ : ℝ) : ℂ) + I * (y : ℂ)) ^ 2 + (underdampedTau α ω : ℂ) ^ 2 =
        (((1 / μ ^ 2 - y ^ 2 + underdampedTau α ω ^ 2 : ℝ) : ℂ) +
          ((2 * y / μ : ℝ) : ℂ) * I) := by
    push_cast
    calc
      (1 / (μ : ℂ) + I * (y : ℂ)) ^ 2 + (underdampedTau α ω : ℂ) ^ 2 =
        1 / (μ : ℂ) ^ 2 + 2 * (y : ℂ) / (μ : ℂ) * I + I ^ 2 * (y : ℂ) ^ 2 +
          (underdampedTau α ω : ℂ) ^ 2 := by ring
      _ = _ := by rw [I_sq]; ring
  rw [hval, Complex.normSq_add_mul_I]
  simp only [div_pow]
  rw [hν2]
  field_simp [hμ0]
  ring

/-- Exact real-part profile along `z(y) = a(μ) + i y`:
`Re S(a(μ) + i y) - f(μ) = -(1 / 2) log(1 + (μ^2 / (4 τ^2)) (y^2 - (ν / μ)^2)^2)`. -/
theorem re_saddleAction_sub_saddleRate {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) (y : ℝ) :
    (saddleAction α ω μ ((saddleLineReal α μ : ℂ) + I * (y : ℂ))).re - saddleRate α ω μ =
      -(1 / 2) * Real.log (1 + (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) *
        (y ^ 2 - (saddleNu α ω μ / μ) ^ 2) ^ 2) := by
  have hω : 0 < ω := by linarith
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  let z : ℂ := (saddleLineReal α μ : ℂ) + I * (y : ℂ)
  have hz_re : -α / 2 < z.re := by simpa [z] using neg_half_lt_saddleLineReal α hμ_pos
  have hP_pos : 0 < ‖charPolyC α ω z‖ := norm_pos_iff.mpr (charPolyC_ne_zero hα0 hα hz_re)
  have hlog_norm : Real.log ‖charPolyC α ω z‖ = (1 / 2) * Real.log (‖charPolyC α ω z‖ ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  have hlog_rate :
      Real.log (2 * underdampedTau α ω / (μ * ω ^ 2)) =
        (1 / 2) * Real.log (4 * underdampedTau α ω ^ 2 / μ ^ 2) - Real.log (ω ^ 2) := by
    have hdiv :
        2 * underdampedTau α ω / (μ * ω ^ 2) = (2 * underdampedTau α ω / μ) / ω ^ 2 := by ring
    have hsq : 4 * underdampedTau α ω ^ 2 / μ ^ 2 = (2 * underdampedTau α ω / μ) ^ 2 := by ring
    have hpow :
        Real.log (4 * underdampedTau α ω ^ 2 / μ ^ 2) =
          2 * Real.log (2 * underdampedTau α ω / μ) := by
      rw [hsq, Real.log_pow, Nat.cast_ofNat]
    rw [hdiv, Real.log_div (x := 2 * underdampedTau α ω / μ) (y := ω ^ 2)
      (by positivity) (by positivity), hpow]
    ring
  have hre :
      (saddleAction α ω μ z).re =
        -(α * μ) / 2 + 1 - Real.log ‖charPolyC α ω z‖ + Real.log (ω ^ 2) := by
    simp only [z, saddleAction_apply, saddleLineReal_apply, add_re, sub_re, mul_re, ofReal_re,
      ofReal_im, I_re, I_im, Complex.log_re]
    have hmul : μ * (-α / 2 + 1 / μ) = -(α * μ) / 2 + 1 := by field_simp [hμ_pos.ne']
    linarith
  have hratio :
      ‖charPolyC α ω z‖ ^ 2 / (4 * underdampedTau α ω ^ 2 / μ ^ 2) =
        1 + (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) * (y ^ 2 - (saddleNu α ω μ / μ) ^ 2) ^ 2 := by
    rw [norm_sq_charPolyC_saddleLine hα0 hα hμ y]
    field_simp [hτ.ne', hμ_pos.ne']
    ring
  rw [hre, saddleRate_apply, hlog_norm, hlog_rate, ← hratio,
    Real.log_div (x := ‖charPolyC α ω z‖ ^ 2) (y := 4 * underdampedTau α ω ^ 2 / μ ^ 2)
      (by positivity) (by positivity)]
  ring

/-- Along `z(y) = a(μ) + i y`, `Re S(z(y)) ≤ f(μ)` everywhere, with equality if and only if
`y = ± ν / μ`. -/
theorem re_saddleAction_le_saddleRate_and_eq_iff {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hμ : 1 / underdampedTau α ω < μ) (y : ℝ) :
    (saddleAction α ω μ ((saddleLineReal α μ : ℂ) + I * (y : ℂ))).re - saddleRate α ω μ ≤ 0 ∧
      ((saddleAction α ω μ ((saddleLineReal α μ : ℂ) + I * (y : ℂ))).re -
          saddleRate α ω μ = 0 ↔
        y = saddleNu α ω μ / μ ∨ y = -(saddleNu α ω μ / μ)) := by
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  rw [re_saddleAction_sub_saddleRate hα0 hα hμ y]
  let X : ℝ := (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) * (y ^ 2 - (saddleNu α ω μ / μ) ^ 2) ^ 2
  have hX_nonneg : 0 ≤ X := by positivity
  have hlog_nonneg : 0 ≤ Real.log (1 + X) := Real.log_nonneg (by linarith)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h0
    have hlog0 : Real.log (1 + X) = 0 := by linarith
    have h1X : 1 + X = 1 := by
      have := congr_arg Real.exp hlog0
      rwa [Real.exp_log (by linarith), Real.exp_zero] at this
    have hX0 : X = 0 := by linarith
    have hc_pos : 0 < μ ^ 2 / (4 * underdampedTau α ω ^ 2) := by positivity
    have hsq0 : (y ^ 2 - (saddleNu α ω μ / μ) ^ 2) ^ 2 = 0 :=
      (mul_eq_zero.mp hX0).resolve_left hc_pos.ne'
    have hdiff : y ^ 2 = (saddleNu α ω μ / μ) ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hdiff
  · rintro (rfl | rfl) <;> simp

/-! ### Helper Lemmas for Vertical-Line Steepest Descent -/

private lemma log_one_add_ge_div {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    x / (1 + M) ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  calc
    x / (1 + M) ≤ x / (1 + x) := div_le_div_of_nonneg_left hx0 h1x (by linarith)
    _ = 1 - (1 + x)⁻¹ := by field_simp [h1x.ne']; ring
    _ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos h1x

private lemma tendsto_div_sq_of_hasDerivAt_deriv {ψ ψ' : ℝ → ℂ} {L : ℂ}
    (hψ0 : ψ 0 = 0) (hψ'0 : ψ' 0 = 0)
    (hψ : ∀ w : ℝ, HasDerivAt ψ (ψ' w) w)
    (hψ' : HasDerivAt ψ' L 0) :
    Tendsto (fun w : ℝ ↦ ψ w / (w : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (L / 2)) := by
  let g : ℝ → ℂ := fun w ↦ ψ w - (L / 2) * (w : ℂ) ^ 2
  let g' : ℝ → ℂ := fun w ↦ ψ' w - L * (w : ℂ)
  have hg0 : g 0 = 0 := by simp [g, hψ0]
  have hg_deriv : ∀ w : ℝ, HasDerivAt g (g' w) w := by
    intro w
    have h_ofReal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 w := Complex.ofRealCLM.hasDerivAt
    have h_sq : HasDerivAt (fun x : ℝ ↦ (L / 2) * (x : ℂ) ^ 2) (L * (w : ℂ)) w := by
      have hp := (h_ofReal.pow 2).const_mul (L / 2)
      exact hp.congr_deriv (by ring)
    exact (hψ w).sub h_sq
  have hg'_lim : Tendsto (fun w : ℝ ↦ ‖g' w‖ / |w|) (𝓝 0) (𝓝 0) := by
    have hd := hasDerivAt_iff_tendsto.mp hψ'
    refine hd.congr fun w ↦ ?_
    simp [g', hψ'0, mul_comm L, inv_mul_eq_div]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hev := (Metric.tendsto_nhds.mp hg'_lim) (ε / 2) hε2
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hbound⟩ := hev
  have hg'_le : ∀ t : ℝ, |t| < η → ‖g' t‖ ≤ (ε / 2) * |t| := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [g', hψ'0]
    · have h1 := hbound (by simpa [Real.dist_eq] using ht)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))] at h1
      exact le_of_lt ((div_lt_iff₀ (abs_pos.mpr ht0)).mp h1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨η, hη, fun w hw hw0 ↦ ?_⟩
  have hw_abs_pos : 0 < |w| := abs_pos.mpr hw0
  have hw_lt : |w| < η := by simpa [Real.dist_eq] using hw
  have h_mvt : ‖g w - g 0‖ ≤ ((ε / 2) * |w|) * ‖w - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Icc (-|w|) |w|)
      (fun t _ ↦ (hg_deriv t).differentiableAt)
      (fun t ht ↦ ?_)
      (convex_Icc _ _)
      ⟨neg_nonpos.mpr (abs_nonneg w), abs_nonneg w⟩
      ⟨neg_abs_le w, le_abs_self w⟩
    rw [(hg_deriv t).deriv]
    have ht_abs : |t| ≤ |w| := abs_le.mpr ht
    exact le_trans (hg'_le t (lt_of_le_of_lt ht_abs hw_lt))
      (mul_le_mul_of_nonneg_left ht_abs hε2.le)
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at h_mvt
  have hdiff : ψ w / (w : ℂ) ^ 2 - L / 2 = g w / (w : ℂ) ^ 2 := by
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0
    dsimp only [g]
    field_simp [hwC]
  rw [dist_eq_norm, hdiff, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hdiv_le : ‖g w‖ / |w| ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hw_abs_pos)]
    nlinarith [h_mvt]
  linarith

private lemma tail_quartic_lower_bound {yPlus y : ℝ} (hy_pos : 0 < yPlus)
    (h_not_plus : y ∉ Icc (yPlus - yPlus / 2) (yPlus + yPlus / 2))
    (h_not_minus : y ∉ Icc (-yPlus - yPlus / 2) (-yPlus + yPlus / 2)) :
    (yPlus ^ 2 / 2) ^ 2 ≤ (y ^ 2 - yPlus ^ 2) ^ 2 := by
  suffices haux : ∀ t : ℝ, 0 ≤ t → t ∉ Icc (yPlus - yPlus / 2) (yPlus + yPlus / 2) →
      (yPlus ^ 2 / 2) ^ 2 ≤ (t ^ 2 - yPlus ^ 2) ^ 2 by
    rcases le_or_gt 0 y with hy | hy
    · exact haux y hy h_not_plus
    · have hneg : -y ∉ Icc (yPlus - yPlus / 2) (yPlus + yPlus / 2) := by
        intro hmem
        exact h_not_minus ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      simpa using haux (-y) (by linarith) hneg
  intro t ht0 hnot
  rcases lt_or_ge t (yPlus - yPlus / 2) with hlt | hge
  · have ht_sq : t ^ 2 < (yPlus / 2) ^ 2 := by nlinarith
    have hdiff : yPlus ^ 2 / 2 ≤ yPlus ^ 2 - t ^ 2 := by nlinarith
    nlinarith
  · have hgt : yPlus + yPlus / 2 < t := lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩
    have ht_sq : (3 * yPlus / 2) ^ 2 < t ^ 2 := by nlinarith
    have hdiff : yPlus ^ 2 / 2 ≤ t ^ 2 - yPlus ^ 2 := by nlinarith
    nlinarith

private lemma tendsto_sqrt_mul_exp_neg_nat {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k : ℕ ↦ √(k : ℝ) * Real.exp (-((k - 3 : ℕ) : ℝ) * η)) atTop (𝓝 0) := by
  have h_exp : Tendsto (fun k : ℕ ↦ (2 / η) * Real.exp (3 * η) * Real.exp (-(η / 2) * (k : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ -(η / 2) * (k : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((2 / η) * Real.exp (3 * η))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ h_exp
  filter_upwards [eventually_ge_atTop 3] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hsqrt_le : √(k : ℝ) ≤ (k : ℝ) := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ)), Real.sqrt_nonneg (k : ℝ)]
  have h_lin_exp : (η / 2) * (k : ℝ) ≤ Real.exp ((η / 2) * (k : ℝ)) := by
    linarith [Real.add_one_le_exp ((η / 2) * (k : ℝ))]
  have hk_le : (k : ℝ) ≤ (2 / η) * Real.exp ((η / 2) * (k : ℝ)) := by
    have hpos : 0 < η / 2 := half_pos hη
    calc
      (k : ℝ) = (2 / η) * ((η / 2) * (k : ℝ)) := by field_simp [hη.ne']
      _ ≤ (2 / η) * Real.exp ((η / 2) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left h_lin_exp (by positivity)
  have hsub : -((k - 3 : ℕ) : ℝ) * η = 3 * η - η * (k : ℝ) := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  calc
    √(k : ℝ) * Real.exp (-((k - 3 : ℕ) : ℝ) * η)
      ≤ (k : ℝ) * Real.exp (3 * η - η * (k : ℝ)) := by
        rw [hsub]
        exact mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
    _ ≤ ((2 / η) * Real.exp ((η / 2) * (k : ℝ))) * Real.exp (3 * η - η * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_le (Real.exp_pos _).le
    _ = (2 / η) * Real.exp (3 * η) * Real.exp (-(η / 2) * (k : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma local_gaussian_exponent_bound {α ω μ : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ)
    {k : ℕ} (hk : 1 ≤ k) {u : ℝ}
    (hu : u ∈ Icc (-(saddleNu α ω μ / μ / 2) * √(k : ℝ))
      ((saddleNu α ω μ / μ / 2) * √(k : ℝ))) :
    let yPlus : ℝ := saddleNu α ω μ / μ
    let M_loc : ℝ := (μ ^ 2 / underdampedTau α ω ^ 2) * yPlus ^ 4
    let γ : ℝ := (9 * μ ^ 2 * yPlus ^ 2) / (32 * underdampedTau α ω ^ 2 * (1 + M_loc))
    ((k : ℂ) *
      (saddleAction α ω μ (saddlePlus α ω μ + I * ((u / √(k : ℝ) : ℝ) : ℂ)) -
        saddleAction α ω μ (saddlePlus α ω μ))).re ≤ -γ * u ^ 2 := by
  intro yPlus M_loc γ
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hν_pos : 0 < saddleNu α ω μ := saddleNu_pos hα0 hα hμ
  have hyPlus_pos : 0 < yPlus := div_pos hν_pos hμ_pos
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  let w : ℝ := u / √(k : ℝ)
  let y : ℝ := yPlus + w
  have hw_bounds : -(yPlus / 2) ≤ w ∧ w ≤ yPlus / 2 :=
    ⟨(le_div_iff₀ hsqrt_pos).mpr hu.1, (div_le_iff₀ hsqrt_pos).mpr hu.2⟩
  have hy_bounds : yPlus / 2 ≤ y ∧ y ≤ 3 * yPlus / 2 := by
    dsimp [y] at hw_bounds ⊢
    exact ⟨by linarith, by linarith⟩
  have hz_eq : saddlePlus α ω μ + I * (w : ℂ) = (saddleLineReal α μ : ℂ) + I * (y : ℂ) := by
    simp [saddlePlus_apply, y, yPlus]
    ring
  have hS_re : (saddleAction α ω μ (saddlePlus α ω μ)).re = saddleRate α ω μ := by
    rw [saddleAction_saddlePlus hα0 hα hμ]
    simp
  have hre_ψ :
      ((k : ℂ) * (saddleAction α ω μ (saddlePlus α ω μ + I * (w : ℂ)) -
          saddleAction α ω μ (saddlePlus α ω μ))).re =
        -((k : ℝ) / 2) * Real.log (1 + (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) *
          (y ^ 2 - yPlus ^ 2) ^ 2) := by
    have hsub := re_saddleAction_sub_saddleRate hα0 hα hμ y
    simp only [hz_eq, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, sub_re, hS_re]
    dsimp only [yPlus] at hsub ⊢
    rw [hsub]
    ring
  let X : ℝ := (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) * (y ^ 2 - yPlus ^ 2) ^ 2
  have hX0 : 0 ≤ X := by positivity
  have hX_le : X ≤ M_loc := by
    have hdiff_abs : (y ^ 2 - yPlus ^ 2) ^ 2 ≤ 4 * yPlus ^ 4 := by
      have h1 : -2 * yPlus ^ 2 ≤ y ^ 2 - yPlus ^ 2 := by nlinarith [hy_bounds.1, hyPlus_pos]
      have h2 : y ^ 2 - yPlus ^ 2 ≤ 2 * yPlus ^ 2 := by nlinarith [hy_bounds.2, hyPlus_pos]
      nlinarith
    calc
      (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) * (y ^ 2 - yPlus ^ 2) ^ 2
        ≤ (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) * (4 * yPlus ^ 4) := by gcongr
      _ = M_loc := by dsimp [M_loc]; field_simp [hτ.ne']
  have hX_ge :
      (9 * μ ^ 2 * yPlus ^ 2) / (16 * underdampedTau α ω ^ 2) * (u ^ 2 / (k : ℝ)) ≤ X := by
    have hsum_sq : (3 * yPlus / 2) ^ 2 ≤ (y + yPlus) ^ 2 := by nlinarith [hy_bounds.1, hyPlus_pos]
    have hw_sq : w ^ 2 = u ^ 2 / (k : ℝ) := by dsimp [w]; rw [div_pow, Real.sq_sqrt hk_pos.le]
    have hprod : (9 / 4) * yPlus ^ 2 * (u ^ 2 / (k : ℝ)) ≤ (y ^ 2 - yPlus ^ 2) ^ 2 := by
      have hfac : (y ^ 2 - yPlus ^ 2) ^ 2 = w ^ 2 * (y + yPlus) ^ 2 := by dsimp [y]; ring
      rw [hfac, hw_sq]
      nlinarith [sq_nonneg u, hk_pos]
    calc
      (9 * μ ^ 2 * yPlus ^ 2) / (16 * underdampedTau α ω ^ 2) * (u ^ 2 / (k : ℝ))
        = (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) *
            ((9 / 4) * yPlus ^ 2 * (u ^ 2 / (k : ℝ))) := by ring
      _ ≤ X := by dsimp [X]; gcongr
  have hlog_ge : X / (1 + M_loc) ≤ Real.log (1 + X) := log_one_add_ge_div hX0 hX_le
  have h1M_pos : 0 < 1 + M_loc := by positivity
  have hk_mul : γ * u ^ 2 ≤ ((k : ℝ) / 2) * (X / (1 + M_loc)) := by
    calc
      γ * u ^ 2
        = ((k : ℝ) / 2) *
            (((9 * μ ^ 2 * yPlus ^ 2) / (16 * underdampedTau α ω ^ 2) *
              (u ^ 2 / (k : ℝ))) / (1 + M_loc)) := by
          dsimp [γ]
          field_simp [hk_pos.ne', hτ.ne', h1M_pos.ne']
          ring
      _ ≤ ((k : ℝ) / 2) * (X / (1 + M_loc)) := by gcongr
  have hlog_mul : ((k : ℝ) / 2) * (X / (1 + M_loc)) ≤ ((k : ℝ) / 2) * Real.log (1 + X) := by
    gcongr
  change ((k : ℂ) * (saddleAction α ω μ (saddlePlus α ω μ + I * (w : ℂ)) -
    saddleAction α ω μ (saddlePlus α ω μ))).re ≤ -γ * u ^ 2
  rw [hre_ψ]
  dsimp only [X] at hk_mul hlog_mul
  linarith

/-! ### General Vertical-Line Steepest-Descent Asymptotic Theorem -/

/-- General 1D steepest-descent asymptotic limit along the vertical saddle line
`z(y) = a(μ) + i y` for any continuous conjugate-symmetric amplitude `G : ℝ → ℂ` of at most
linear growth `‖G(y)‖ ≤ C_G (1 + |y|)`. -/
theorem tendsto_saddleIntegral_scaled {α ω μ : ℝ} {G : ℝ → ℂ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ)
    (hG_cont : Continuous G)
    (hG_conj : ∀ y : ℝ, G (-y) = starRingEnd ℂ (G y))
    (hG_bound : ∃ C_G ≥ 0, ∀ y : ℝ, ‖G y‖ ≤ C_G * (1 + |y|)) :
    let yPlus : ℝ := saddleNu α ω μ / μ
    let b : ℂ := (1 / 2 : ℂ) *
      (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) *
        ((saddleNu α ω μ : ℂ) + I))
    Tendsto (fun k : ℕ ↦
      √(k : ℝ) * Real.exp (-(k : ℝ) * saddleRate α ω μ) *
        (∫ y : ℝ, G y * Complex.exp ((k : ℂ) *
          saddleAction α ω μ ((saddleLineReal α μ : ℂ) + I * (y : ℂ)))).re -
      2 * (G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
        Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ))).re)
      atTop (𝓝 0) := by
  intro yPlus b
  have hω : 0 < ω := by linarith
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hν_pos : 0 < saddleNu α ω μ := saddleNu_pos hα0 hα hμ
  have hyPlus_pos : 0 < yPlus := div_pos hν_pos hμ_pos
  have ha : -α / 2 < saddleLineReal α μ := neg_half_lt_saddleLineReal α hμ_pos
  obtain ⟨C_G, hCG0, hG_le⟩ := hG_bound
  let a : ℝ := saddleLineReal α μ
  let fRate : ℝ := saddleRate α ω μ
  let freq : ℝ := saddleFreq α ω μ
  let zLine : ℝ → ℂ := fun y ↦ (a : ℂ) + I * (y : ℂ)
  let F : ℕ → ℝ → ℂ := fun k y ↦ G y * Complex.exp ((k : ℂ) * saddleAction α ω μ (zLine y))
  have hzLine_re : ∀ y : ℝ, -α / 2 < (zLine y).re := fun y ↦ by simpa [zLine, a] using ha
  have hS_cont : Continuous (fun y : ℝ ↦ saddleAction α ω μ (zLine y)) := by
    have hz_cont : Continuous zLine :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    have hlog_cont : Continuous (fun y : ℝ ↦ Complex.log (charPolyC α ω (zLine y))) :=
      (differentiableOn_log_charPolyC hα0 hα).continuousOn.comp_continuous hz_cont hzLine_re
    have heq : (fun y : ℝ ↦ saddleAction α ω μ (zLine y)) =
        fun y ↦ (μ : ℂ) * zLine y - Complex.log (charPolyC α ω (zLine y)) +
          (Real.log (ω ^ 2) : ℂ) := by
      ext y; exact saddleAction_apply α ω μ (zLine y)
    rw [heq]
    exact ((continuous_const.mul hz_cont).sub hlog_cont).add continuous_const
  have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k ↦
    hG_cont.mul (Complex.continuous_exp.comp (continuous_const.mul hS_cont))
  have hF_conj : ∀ (k : ℕ) (y : ℝ), F k (-y) = starRingEnd ℂ (F k y) := by
    intro k y
    have hz_conj : zLine (-y) = starRingEnd ℂ (zLine y) := by simp [zLine, mul_neg]
    dsimp only [F]
    rw [map_mul, ← Complex.exp_conj, map_mul, hG_conj y, hz_conj,
      saddleAction_conj hα0 hα (hzLine_re y)]
    simp
  obtain ⟨cP, hcP_pos, hcP_le⟩ := exists_pos_le_norm_charPolyC_line hα0 hα ha
  let C_base : ℝ := 2 * C_G * Real.exp (3 * μ * a) * (ω ^ 2 / cP) ^ 3
  have hC_base_nonneg : 0 ≤ C_base := by positivity
  have h_cubic_bound : ∀ y : ℝ,
      ‖G y‖ * Real.exp (3 * (saddleAction α ω μ (zLine y)).re) ≤
        C_base * (1 + y ^ 2)⁻¹ := by
    intro y
    have h1_abs : 1 + |y| ≤ 2 * (1 + y ^ 2) := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
    have h3 :
        Real.exp (3 * (saddleAction α ω μ (zLine y)).re) =
          Real.exp (3 * μ * a) * (ω ^ 2 / ‖charPolyC α ω (zLine y)‖) ^ 3 := by
      have hcexp := congr_arg norm (cexp_mul_saddleAction (μ := μ) hα0 hα (hzLine_re y) 3)
      rw [Complex.norm_exp, norm_mul, Complex.norm_exp, norm_pow, resolventPhi_eq_div_charPolyC,
        norm_div, Nat.cast_ofNat] at hcexp
      have hω_norm : ‖(ω ^ 2 : ℂ)‖ = ω ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hre_lhs : ((3 : ℂ) * saddleAction α ω μ (zLine y)).re =
          3 * (saddleAction α ω μ (zLine y)).re := by
        simp
      have hre_z : ((3 : ℂ) * (μ : ℂ) * zLine y).re = 3 * μ * a := by
        simp [zLine]
      rw [hre_lhs, hre_z, hω_norm] at hcexp
      exact hcexp
    have hP_bound : cP * (1 + y ^ 2) ≤ ‖charPolyC α ω (zLine y)‖ := hcP_le y
    have h1y_pos : 0 < 1 + y ^ 2 := by positivity
    have hdiv_le : ω ^ 2 / ‖charPolyC α ω (zLine y)‖ ≤ (ω ^ 2 / cP) * (1 + y ^ 2)⁻¹ := by
      calc
        ω ^ 2 / ‖charPolyC α ω (zLine y)‖ ≤ ω ^ 2 / (cP * (1 + y ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hP_bound
        _ = (ω ^ 2 / cP) * (1 + y ^ 2)⁻¹ := by field_simp [hcP_pos.ne', h1y_pos.ne']
    have hpow_le :
        (ω ^ 2 / ‖charPolyC α ω (zLine y)‖) ^ 3 ≤ (ω ^ 2 / cP) ^ 3 * ((1 + y ^ 2)⁻¹) ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hdiv_le 3
    have hinv_cube : (1 + y ^ 2) * ((1 + y ^ 2)⁻¹) ^ 3 ≤ (1 + y ^ 2)⁻¹ := by
      have hsq : (1 + y ^ 2) * ((1 + y ^ 2)⁻¹) ^ 3 = ((1 + y ^ 2)⁻¹) ^ 2 := by
        field_simp [h1y_pos.ne']
      rw [hsq]
      have hinv_le_one : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
      nlinarith [inv_pos.mpr h1y_pos]
    rw [h3]
    calc
      ‖G y‖ * (Real.exp (3 * μ * a) * (ω ^ 2 / ‖charPolyC α ω (zLine y)‖) ^ 3)
        ≤ (C_G * (1 + |y|)) *
            (Real.exp (3 * μ * a) * ((ω ^ 2 / cP) ^ 3 * ((1 + y ^ 2)⁻¹) ^ 3)) :=
          mul_le_mul (hG_le y) (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ ≤ (C_G * (2 * (1 + y ^ 2))) *
            (Real.exp (3 * μ * a) * ((ω ^ 2 / cP) ^ 3 * ((1 + y ^ 2)⁻¹) ^ 3)) := by gcongr
      _ = C_base * ((1 + y ^ 2) * ((1 + y ^ 2)⁻¹) ^ 3) := by dsimp [C_base]; ring
      _ ≤ C_base * (1 + y ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_cube hC_base_nonneg
  have hF_int : ∀ {k : ℕ}, 3 ≤ k → Integrable (F k) volume := by
    intro k hk
    let K_k : ℝ := Real.exp (((k - 3 : ℕ) : ℝ) * fRate) * C_base
    refine (integrable_inv_one_add_sq.const_mul K_k).mono' (hF_cont k).aestronglyMeasurable ?_
    filter_upwards with y
    have hre_le : (saddleAction α ω μ (zLine y)).re ≤ fRate := by
      linarith [(re_saddleAction_le_saddleRate_and_eq_iff hα0 hα hμ y).1]
    have hnormF : ‖F k y‖ =
        Real.exp (((k - 3 : ℕ) : ℝ) * (saddleAction α ω μ (zLine y)).re) *
          (‖G y‖ * Real.exp (3 * (saddleAction α ω μ (zLine y)).re)) := by
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp]
      have hre_k : ((k : ℂ) * saddleAction α ω μ (zLine y)).re =
          (((k - 3 : ℕ) : ℝ) + 3) * (saddleAction α ω μ (zLine y)).re := by
        simp [Nat.cast_sub hk]
      rw [hre_k, add_mul, Real.exp_add]
      ring
    rw [hnormF]
    calc
      Real.exp (((k - 3 : ℕ) : ℝ) * (saddleAction α ω μ (zLine y)).re) *
          (‖G y‖ * Real.exp (3 * (saddleAction α ω μ (zLine y)).re))
        ≤ Real.exp (((k - 3 : ℕ) : ℝ) * fRate) * (C_base * (1 + y ^ 2)⁻¹) :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre_le (Nat.cast_nonneg _)))
            (h_cubic_bound y) (by positivity) (Real.exp_pos _).le
      _ = K_k * (1 + y ^ 2)⁻¹ := by dsimp [K_k]; ring
  let δ : ℝ := yPlus / 2
  have hδ_pos : 0 < δ := half_pos hyPlus_pos
  let Ipos : Set ℝ := Icc (yPlus - δ) (yPlus + δ)
  let Ineg : Set ℝ := Icc (-yPlus - δ) (-yPlus + δ)
  let T : Set ℝ := (Ipos ∪ Ineg)ᶜ
  have hdisj : Disjoint Ipos Ineg := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    dsimp [Ipos, Ineg, δ] at hy1 hy2
    linarith [hy1.1, hy2.2]
  have hIneg_eq_conj : ∀ {k : ℕ}, ∫ y in Ineg, F k y = starRingEnd ℂ (∫ y in Ipos, F k y) := by
    intro k
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_conj]
    calc
      ∫ y : ℝ, Ineg.indicator (F k) y
        = ∫ y : ℝ, Ineg.indicator (F k) (-y) :=
            (MeasureTheory.integral_neg_eq_self (Ineg.indicator (F k)) volume).symm
      _ = ∫ y : ℝ, starRingEnd ℂ (Ipos.indicator (F k) y) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            have hmem : -y ∈ Ineg ↔ y ∈ Ipos := by
              simp only [Ineg, Ipos, mem_Icc]
              constructor <;> intro h <;> constructor <;> linarith
            dsimp only
            by_cases hy : y ∈ Ipos
            · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy, hF_conj]
            · rw [indicator_of_notMem (mt hmem.mp hy), indicator_of_notMem hy, map_zero]
  have hsplit_re : ∀ {k : ℕ}, 3 ≤ k →
      (∫ y : ℝ, F k y).re = 2 * (∫ y in Ipos, F k y).re + (∫ y in T, F k y).re := by
    intro k hk
    have hint := hF_int hk
    have h1 := (integral_add_compl (s := Ipos ∪ Ineg)
      (measurableSet_Icc.union measurableSet_Icc) hint).symm
    have h2 := setIntegral_union hdisj measurableSet_Icc hint.integrableOn hint.integrableOn
    rw [h1, h2, hIneg_eq_conj, Complex.add_re, Complex.add_re, Complex.conj_re]
    dsimp only [T]
    ring
  -- Tail convergence to `0`
  let ηT : ℝ := (1 / 2) * Real.log (1 + (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) *
    (yPlus ^ 2 / 2) ^ 2)
  have hηT_pos : 0 < ηT := by
    dsimp only [ηT]
    have hpos : 0 < (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) * (yPlus ^ 2 / 2) ^ 2 := by positivity
    exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  have htail_lim :
      Tendsto (fun k : ℕ ↦ √(k : ℝ) * Real.exp (-(k : ℝ) * fRate) * (∫ y in T, F k y).re)
        atTop (𝓝 0) := by
    let C_tail : ℝ := Real.exp (-3 * fRate) * C_base * ∫ y : ℝ, (1 + y ^ 2)⁻¹
    have h_zero : Tendsto (fun k : ℕ ↦
        C_tail * (√(k : ℝ) * Real.exp (-((k - 3 : ℕ) : ℝ) * ηT))) atTop (𝓝 0) := by
      simpa using (tendsto_sqrt_mul_exp_neg_nat hηT_pos).const_mul C_tail
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_zero
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hpoint : ∀ y ∈ T,
        Real.exp (-(k : ℝ) * fRate) * ‖F k y‖ ≤
          Real.exp (-((k - 3 : ℕ) : ℝ) * ηT) *
            (Real.exp (-3 * fRate) * C_base * (1 + y ^ 2)⁻¹) := by
      intro y hyT
      have hquart := tail_quartic_lower_bound hyPlus_pos (fun h ↦ hyT (Or.inl h))
        (fun h ↦ hyT (Or.inr h))
      have hre_sub : (saddleAction α ω μ (zLine y)).re - fRate ≤ -ηT := by
        rw [re_saddleAction_sub_saddleRate hα0 hα hμ y]
        dsimp only [ηT, yPlus]
        have hmono :
            Real.log (1 + (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) * (yPlus ^ 2 / 2) ^ 2) ≤
              Real.log (1 + (μ ^ 2 / (4 * underdampedTau α ω ^ 2)) *
                (y ^ 2 - (saddleNu α ω μ / μ) ^ 2) ^ 2) :=
          Real.log_le_log (by positivity) (by gcongr)
        linarith
      have hexp_split :
          Real.exp (-(k : ℝ) * fRate) * ‖F k y‖ =
            Real.exp (((k - 3 : ℕ) : ℝ) * ((saddleAction α ω μ (zLine y)).re - fRate)) *
              (Real.exp (-3 * fRate) * (‖G y‖ *
                Real.exp (3 * (saddleAction α ω μ (zLine y)).re))) := by
        dsimp only [F]
        rw [norm_mul, Complex.norm_exp]
        have hre_k : ((k : ℂ) * saddleAction α ω μ (zLine y)).re =
            (((k - 3 : ℕ) : ℝ) + 3) * (saddleAction α ω μ (zLine y)).re := by
          simp [Nat.cast_sub hk]
        have hcast : (k : ℝ) = ((k - 3 : ℕ) : ℝ) + 3 := by rw [Nat.cast_sub hk]; ring
        rw [hre_k, hcast]
        have h1 :
            Real.exp (-(((k - 3 : ℕ) : ℝ) + 3) * fRate) *
                (‖G y‖ * Real.exp ((((k - 3 : ℕ) : ℝ) + 3) *
                  (saddleAction α ω μ (zLine y)).re)) =
              ‖G y‖ * Real.exp (-(((k - 3 : ℕ) : ℝ) + 3) * fRate +
                (((k - 3 : ℕ) : ℝ) + 3) * (saddleAction α ω μ (zLine y)).re) := by
          rw [Real.exp_add]; ring
        have h2 :
            Real.exp (((k - 3 : ℕ) : ℝ) * ((saddleAction α ω μ (zLine y)).re - fRate)) *
                (Real.exp (-3 * fRate) *
                  (‖G y‖ * Real.exp (3 * (saddleAction α ω μ (zLine y)).re))) =
              ‖G y‖ * Real.exp (((k - 3 : ℕ) : ℝ) * ((saddleAction α ω μ (zLine y)).re - fRate) +
                (-3 * fRate + 3 * (saddleAction α ω μ (zLine y)).re)) := by
          rw [Real.exp_add, Real.exp_add]; ring
        rw [h1, h2]
        congr 2
        ring
      rw [hexp_split]
      have hexp_le :
          Real.exp (((k - 3 : ℕ) : ℝ) * ((saddleAction α ω μ (zLine y)).re - fRate)) ≤
            Real.exp (-((k - 3 : ℕ) : ℝ) * ηT) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hre_sub (Nat.cast_nonneg (k - 3))
        linarith
      calc
        Real.exp (((k - 3 : ℕ) : ℝ) * ((saddleAction α ω μ (zLine y)).re - fRate)) *
            (Real.exp (-3 * fRate) * (‖G y‖ * Real.exp (3 * (saddleAction α ω μ (zLine y)).re)))
          ≤ Real.exp (-((k - 3 : ℕ) : ℝ) * ηT) *
              (Real.exp (-3 * fRate) * (C_base * (1 + y ^ 2)⁻¹)) :=
            mul_le_mul hexp_le
              (mul_le_mul_of_nonneg_left (h_cubic_bound y) (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-((k - 3 : ℕ) : ℝ) * ηT) *
              (Real.exp (-3 * fRate) * C_base * (1 + y ^ 2)⁻¹) := by ring
    have hmeasT : MeasurableSet T := (measurableSet_Icc.union measurableSet_Icc).compl
    have hint_norm :
        Real.exp (-(k : ℝ) * fRate) * ‖∫ y in T, F k y‖ ≤
          Real.exp (-((k - 3 : ℕ) : ℝ) * ηT) * C_tail := by
      calc
        Real.exp (-(k : ℝ) * fRate) * ‖∫ y in T, F k y‖
          ≤ Real.exp (-(k : ℝ) * fRate) * ∫ y in T, ‖F k y‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.exp_pos _).le
        _ = ∫ y in T, Real.exp (-(k : ℝ) * fRate) * ‖F k y‖ :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ y in T, Real.exp (-((k - 3 : ℕ) : ℝ) * ηT) *
              (Real.exp (-3 * fRate) * C_base * (1 + y ^ 2)⁻¹) :=
            setIntegral_mono_on ((hF_int hk).norm.const_mul _).integrableOn
              ((integrable_inv_one_add_sq.const_mul _).const_mul _).integrableOn hmeasT hpoint
        _ ≤ ∫ y : ℝ, Real.exp (-((k - 3 : ℕ) : ℝ) * ηT) *
              (Real.exp (-3 * fRate) * C_base * (1 + y ^ 2)⁻¹) :=
            setIntegral_le_integral
              ((integrable_inv_one_add_sq.const_mul _).const_mul _)
              (Filter.Eventually.of_forall fun _ ↦ by positivity)
        _ = Real.exp (-((k - 3 : ℕ) : ℝ) * ηT) * C_tail := by
            rw [integral_const_mul, integral_const_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
    calc
      √(k : ℝ) * Real.exp (-(k : ℝ) * fRate) * |(∫ y in T, F k y).re|
        ≤ √(k : ℝ) * (Real.exp (-(k : ℝ) * fRate) * ‖∫ y in T, F k y‖) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.exp_pos _).le)
            (Real.sqrt_nonneg _)
      _ ≤ √(k : ℝ) * (Real.exp (-((k - 3 : ℕ) : ℝ) * ηT) * C_tail) :=
          mul_le_mul_of_nonneg_left hint_norm (Real.sqrt_nonneg _)
      _ = C_tail * (√(k : ℝ) * Real.exp (-((k - 3 : ℕ) : ℝ) * ηT)) := by ring
  -- Local saddle rescaling on `Ipos` via dominated convergence
  let zPlus : ℂ := saddlePlus α ω μ
  let ψ : ℝ → ℂ := fun w ↦ saddleAction α ω μ (zPlus + I * (w : ℂ)) - saddleAction α ω μ zPlus
  let H : ℕ → ℝ → ℂ := fun k ↦
    if k = 0 then 0
    else (Icc (-δ * √(k : ℝ)) (δ * √(k : ℝ))).indicator
      (fun v ↦ G (yPlus + v / √(k : ℝ)) * Complex.exp ((k : ℂ) * ψ (v / √(k : ℝ))))
  have hHk_ne : ∀ {k : ℕ}, k ≠ 0 →
      H k = (Icc (-δ * √(k : ℝ)) (δ * √(k : ℝ))).indicator
        (fun v ↦ G (yPlus + v / √(k : ℝ)) * Complex.exp ((k : ℂ) * ψ (v / √(k : ℝ)))) :=
    fun hk0 ↦ ite_eq_right_iff.mpr fun hk ↦ absurd hk hk0
  have hIpos_rescale : ∀ {k : ℕ}, 1 ≤ k →
      ((√(k : ℝ) * Real.exp (-(k : ℝ) * fRate) : ℝ) : ℂ) * (∫ y in Ipos, F k y) =
        (∫ u : ℝ, H k u) * Complex.exp (I * ((k : ℝ) * freq)) := by
    intro k hk1
    have hk0 : k ≠ 0 := by omega
    have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
    rw [← integral_indicator measurableSet_Icc]
    have hcomp :
        ∫ u : ℝ, Ipos.indicator (F k) (yPlus + u / √(k : ℝ)) =
          (√(k : ℝ) : ℂ) * ∫ y : ℝ, Ipos.indicator (F k) y := by
      have h1 := Measure.integral_comp_div (fun w : ℝ ↦ Ipos.indicator (F k) (yPlus + w)) √(k : ℝ)
      have h2 := integral_add_left_eq_self (μ := volume) (Ipos.indicator (F k)) yPlus
      rw [h1, abs_of_pos hsqrt_pos, h2, Complex.real_smul]
    have hS_zPlus := saddleAction_saddlePlus hα0 hα hμ
    have hpoint_eq : ∀ u : ℝ,
        ((Real.exp (-(k : ℝ) * fRate) : ℝ) : ℂ) *
            Ipos.indicator (F k) (yPlus + u / √(k : ℝ)) =
          H k u * Complex.exp (I * ((k : ℝ) * freq)) := by
      intro u
      have hmem : yPlus + u / √(k : ℝ) ∈ Ipos ↔ u ∈ Icc (-δ * √(k : ℝ)) (δ * √(k : ℝ)) := by
        simp only [Ipos, mem_Icc]
        rw [show yPlus - δ ≤ yPlus + u / √(k : ℝ) ↔ -δ ≤ u / √(k : ℝ) by
              exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
          show yPlus + u / √(k : ℝ) ≤ yPlus + δ ↔ u / √(k : ℝ) ≤ δ by
              exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
          le_div_iff₀ hsqrt_pos, div_le_iff₀ hsqrt_pos]
      rw [hHk_ne hk0]
      by_cases hu : u ∈ Icc (-δ * √(k : ℝ)) (δ * √(k : ℝ))
      · rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu]
        dsimp only [F]
        have hz_shift : zLine (yPlus + u / √(k : ℝ)) = zPlus + I * ((u / √(k : ℝ) : ℝ) : ℂ) := by
          simp [zLine, zPlus, saddlePlus_apply, a, yPlus]
          ring
        rw [hz_shift]
        have hexp_eq :
            ((Real.exp (-(k : ℝ) * fRate) : ℝ) : ℂ) *
                Complex.exp ((k : ℂ) *
                  saddleAction α ω μ (zPlus + I * ((u / √(k : ℝ) : ℝ) : ℂ))) =
              Complex.exp ((k : ℂ) * ψ (u / √(k : ℝ))) *
                Complex.exp (I * ((k : ℝ) * freq)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          dsimp only [ψ]
          rw [hS_zPlus]
          push_cast
          ring
        calc
          ((Real.exp (-(k : ℝ) * fRate) : ℝ) : ℂ) *
              (G (yPlus + u / √(k : ℝ)) *
                Complex.exp ((k : ℂ) *
                  saddleAction α ω μ (zPlus + I * ((u / √(k : ℝ) : ℝ) : ℂ))))
            = G (yPlus + u / √(k : ℝ)) *
                (((Real.exp (-(k : ℝ) * fRate) : ℝ) : ℂ) *
                  Complex.exp ((k : ℂ) *
                    saddleAction α ω μ (zPlus + I * ((u / √(k : ℝ) : ℝ) : ℂ)))) := by ring
          _ = G (yPlus + u / √(k : ℝ)) *
                (Complex.exp ((k : ℂ) * ψ (u / √(k : ℝ))) *
                  Complex.exp (I * ((k : ℝ) * freq))) := by rw [hexp_eq]
          _ = _ := by ring
      · rw [indicator_of_notMem (mt hmem.mp hu), indicator_of_notMem hu, mul_zero, zero_mul]
    calc
      ((√(k : ℝ) * Real.exp (-(k : ℝ) * fRate) : ℝ) : ℂ) * ∫ y : ℝ, Ipos.indicator (F k) y
        = ((Real.exp (-(k : ℝ) * fRate) : ℝ) : ℂ) *
            ((√(k : ℝ) : ℂ) * ∫ y : ℝ, Ipos.indicator (F k) y) := by push_cast; ring
      _ = ((Real.exp (-(k : ℝ) * fRate) : ℝ) : ℂ) *
            ∫ u : ℝ, Ipos.indicator (F k) (yPlus + u / √(k : ℝ)) := by rw [← hcomp]
      _ = ∫ u : ℝ, ((Real.exp (-(k : ℝ) * fRate) : ℝ) : ℂ) *
            Ipos.indicator (F k) (yPlus + u / √(k : ℝ)) := (integral_const_mul _ _).symm
      _ = ∫ u : ℝ, H k u * Complex.exp (I * ((k : ℝ) * freq)) := by simp_rw [hpoint_eq]
      _ = (∫ u : ℝ, H k u) * Complex.exp (I * ((k : ℝ) * freq)) := integral_mul_const _ _
  -- Uniform Gaussian bound and measurability of `H k`
  let M_loc : ℝ := (μ ^ 2 / underdampedTau α ω ^ 2) * yPlus ^ 4
  let γ : ℝ := (9 * μ ^ 2 * yPlus ^ 2) / (32 * underdampedTau α ω ^ 2 * (1 + M_loc))
  have hγ_pos : 0 < γ := by positivity
  let C_loc : ℝ := C_G * (1 + 3 * yPlus / 2)
  have hH_meas : ∀ k : ℕ, AEStronglyMeasurable (H k) volume := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      change AEStronglyMeasurable (0 : ℝ → ℂ) volume
      exact aestronglyMeasurable_const
    · rw [hHk_ne hk0]
      have hv : Continuous (fun v : ℝ ↦ yPlus + v / √(k : ℝ)) :=
        continuous_const.add (continuous_id.div_const _)
      have hψ_v : Continuous (fun v : ℝ ↦ ψ (v / √(k : ℝ))) := by
        have heq : (fun v : ℝ ↦ ψ (v / √(k : ℝ))) =
            fun v ↦ saddleAction α ω μ (zLine (yPlus + v / √(k : ℝ))) -
              saddleAction α ω μ zPlus := by
          ext v
          dsimp only [ψ]
          congr 2
          simp [zLine, zPlus, saddlePlus_apply, a, yPlus]
          ring
        rw [heq]
        exact (hS_cont.comp hv).sub continuous_const
      exact ((hG_cont.comp hv).mul
        (Complex.continuous_exp.comp (continuous_const.mul hψ_v))).aestronglyMeasurable.indicator
        measurableSet_Icc
  have hH_bound : ∀ (k : ℕ) (u : ℝ), ‖H k u‖ ≤ C_loc * Real.exp (-γ * u ^ 2) := by
    intro k u
    have hbound_nonneg : 0 ≤ C_loc * Real.exp (-γ * u ^ 2) := by positivity
    by_cases hk0 : k = 0
    · subst hk0
      change ‖(0 : ℝ → ℂ) u‖ ≤ C_loc * Real.exp (-γ * u ^ 2)
      simpa using hbound_nonneg
    · rw [hHk_ne hk0]
      by_cases hu : u ∈ Icc (-δ * √(k : ℝ)) (δ * √(k : ℝ))
      · rw [indicator_of_mem hu, norm_mul, Complex.norm_exp]
        have hk1 : 1 ≤ k := by omega
        have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
        have hw1 : -δ ≤ u / √(k : ℝ) := (le_div_iff₀ hsqrt_pos).mpr hu.1
        have hw2 : u / √(k : ℝ) ≤ δ := (div_le_iff₀ hsqrt_pos).mpr hu.2
        have habs_y : |yPlus + u / √(k : ℝ)| ≤ 3 * yPlus / 2 :=
          abs_le.mpr ⟨by dsimp [δ] at hw1; linarith [hyPlus_pos], by dsimp [δ] at hw2; linarith⟩
        have hGy : ‖G (yPlus + u / √(k : ℝ))‖ ≤ C_loc :=
          le_trans (hG_le _) (mul_le_mul_of_nonneg_left (by linarith) hCG0)
        have hexp_le := local_gaussian_exponent_bound hα0 hα hμ hk1 hu
        exact mul_le_mul hGy (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
      · rw [indicator_of_notMem hu, norm_zero]
        exact hbound_nonneg
  -- Pointwise convergence `H k u → G yPlus * cexp (-b * u ^ 2)` via quadratic Taylor limit
  have hψ_quad : Tendsto (fun w : ℝ ↦ ψ w / (w : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (-b)) := by
    let ψ' : ℝ → ℂ := fun w ↦ I * deriv (saddleAction α ω μ) (zPlus + I * (w : ℂ))
    have h_line_d : ∀ w : ℝ, HasDerivAt (fun x : ℝ ↦ zPlus + I * (x : ℂ)) I w := by
      intro w
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := w)).const_mul I).const_add zPlus
    have hψ_d : ∀ w : ℝ, HasDerivAt ψ (ψ' w) w := by
      intro w
      have hz_re : -α / 2 < (zPlus + I * (w : ℂ)).re := by
        simpa [zPlus, saddlePlus_apply, a] using ha
      have hdS := hasDerivAt_saddleAction (μ := μ) hα0 hα hz_re
      have hcomp := (hdS.scomp w (h_line_d w)).sub_const (saddleAction α ω μ zPlus)
      exact hcomp.congr_deriv (by simp [ψ', hdS.deriv, smul_eq_mul])
    have hψ'0 : ψ' 0 = 0 := by
      dsimp only [ψ', zPlus]
      rw [Complex.ofReal_zero, mul_zero, add_zero, deriv_saddleAction_saddlePlus hα0 hα hμ,
        mul_zero]
    have hψ'_d : HasDerivAt ψ' (-2 * b) 0 := by
      have hd2 := hasDerivAt_deriv_saddleAction_saddlePlus hα0 hα hμ
      have hz0 : zPlus + I * ((0 : ℝ) : ℂ) = zPlus := by simp
      change HasDerivAt (deriv (saddleAction α ω μ))
        (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) *
          ((saddleNu α ω μ : ℂ) + I)) zPlus at hd2
      rw [← hz0] at hd2
      have hcomp := (hd2.scomp (0 : ℝ) (h_line_d 0)).const_mul I
      refine hcomp.congr_deriv ?_
      dsimp only [b]
      simp only [smul_eq_mul]
      calc
        I * (I * (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) *
            ((saddleNu α ω μ : ℂ) + I)))
          = I ^ 2 * (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) *
              ((saddleNu α ω μ : ℂ) + I)) := by ring
        _ = -2 * ((1 / 2 : ℂ) * (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) *
              ((saddleNu α ω μ : ℂ) + I))) := by rw [I_sq]; ring
    have hlim := tendsto_div_sq_of_hasDerivAt_deriv (by simp [ψ]) hψ'0 hψ_d hψ'_d
    have h2b : (-2 * b) / 2 = -b := by ring
    rwa [h2b] at hlim
  have hH_tendsto : ∀ u : ℝ,
      Tendsto (fun k : ℕ ↦ H k u) atTop (𝓝 (G yPlus * Complex.exp (-b * (u : ℂ) ^ 2))) := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hk0 : k ≠ 0 := by omega
      have h0_mem : (0 : ℝ) ∈ Icc (-δ * √(k : ℝ)) (δ * √(k : ℝ)) := by
        refine ⟨?_, ?_⟩ <;> nlinarith [hδ_pos, Real.sqrt_nonneg (k : ℝ)]
      rw [hHk_ne hk0, indicator_of_mem h0_mem]
      simp [ψ]
    · have hsqrt_top : Tendsto (fun k : ℕ ↦ √(k : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hw_zero : Tendsto (fun k : ℕ ↦ u / √(k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_top
      have hw_nhdsWithin : Tendsto (fun k : ℕ ↦ u / √(k : ℝ)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hw_zero, ?_⟩
        filter_upwards [eventually_ge_atTop 1] with k _
        have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
        exact div_ne_zero hu0 hsqrt_pos.ne'
      have hG_lim : Tendsto (fun k : ℕ ↦ G (yPlus + u / √(k : ℝ))) atTop (𝓝 (G yPlus)) := by
        have hy_lim : Tendsto (fun k : ℕ ↦ yPlus + u / √(k : ℝ)) atTop (𝓝 yPlus) := by
          simpa using tendsto_const_nhds.add hw_zero
        exact (hG_cont.continuousAt.tendsto).comp hy_lim
      have hexp_lim :
          Tendsto (fun k : ℕ ↦ Complex.exp ((k : ℂ) * ψ (u / √(k : ℝ)))) atTop
            (𝓝 (Complex.exp (-b * (u : ℂ) ^ 2))) := by
        have harg_lim :
            Tendsto (fun k : ℕ ↦ (u : ℂ) ^ 2 * (ψ (u / √(k : ℝ)) / ((u / √(k : ℝ) : ℝ) : ℂ) ^ 2))
              atTop (𝓝 (-b * (u : ℂ) ^ 2)) := by
          have := (hψ_quad.comp hw_nhdsWithin).const_mul ((u : ℂ) ^ 2)
          simpa [mul_comm] using this
        have harg_eq :
            ∀ᶠ k : ℕ in atTop,
              (u : ℂ) ^ 2 * (ψ (u / √(k : ℝ)) / ((u / √(k : ℝ) : ℝ) : ℂ) ^ 2) =
                (k : ℂ) * ψ (u / √(k : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with k _
          have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
          have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
          have hsq : (((u / √(k : ℝ) : ℝ) : ℂ) ^ 2) = (u : ℂ) ^ 2 / (k : ℂ) := by
            have hreal : (u / √(k : ℝ)) ^ 2 = u ^ 2 / (k : ℝ) := by
              rw [div_pow, Real.sq_sqrt hk_pos.le]
            exact_mod_cast hreal
          rw [hsq]
          field_simp [hkC, huC]
        exact (Complex.continuous_exp.continuousAt.tendsto).comp (harg_lim.congr' harg_eq)
      have hprod_lim := hG_lim.mul hexp_lim
      refine hprod_lim.congr' ?_
      have hδ_top : Tendsto (fun k : ℕ ↦ δ * √(k : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop hδ_pos hsqrt_top
      filter_upwards [eventually_ge_atTop 1, hδ_top.eventually_ge_atTop |u|] with k _ hku
      have hk0 : k ≠ 0 := by omega
      have hu_mem : u ∈ Icc (-δ * √(k : ℝ)) (δ * √(k : ℝ)) :=
        ⟨by linarith [neg_abs_le u], le_trans (le_abs_self u) hku⟩
      rw [hHk_ne hk0, indicator_of_mem hu_mem]
  -- Dominated convergence + complex Gaussian evaluation
  have hb_re : 0 < b.re := by
    have hb_eq : b.re = (1 / 2) * (saddleNu α ω μ ^ 2 / underdampedTau α ω ^ 2) := by
      dsimp only [b]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
      ring
    rw [hb_eq]
    positivity
  have h_gauss :
      ∫ u : ℝ, G yPlus * Complex.exp (-b * (u : ℂ) ^ 2) =
        G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) := by
    rw [integral_const_mul, integral_gaussian_complex hb_re]
  have hH_int_lim :
      Tendsto (fun k : ℕ ↦ ∫ u : ℝ, H k u) atTop
        (𝓝 (G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ))) := by
    rw [← h_gauss]
    exact tendsto_integral_of_dominated_convergence
      (fun u ↦ C_loc * Real.exp (-γ * u ^ 2))
      hH_meas
      ((integrable_exp_neg_mul_sq hγ_pos).const_mul C_loc)
      (fun k ↦ Filter.Eventually.of_forall (hH_bound k))
      (Filter.Eventually.of_forall hH_tendsto)
  -- Combine `2 * Ipos` and `T`
  have hmain_lim :
      Tendsto (fun k : ℕ ↦
        2 * (((∫ u : ℝ, H k u) - G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)) *
          Complex.exp (I * ((k : ℝ) * freq))).re) atTop (𝓝 0) := by
    have hdiff_norm :
        Tendsto (fun k : ℕ ↦ 2 * ‖(∫ u : ℝ, H k u) - G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)‖)
          atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hH_int_lim)
        |>.const_mul 2)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdiff_norm
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnorm_cexp : ‖Complex.exp (I * ((k : ℝ) * freq))‖ = 1 := by
      have : I * ((k : ℝ) * (freq : ℂ)) = (((k : ℝ) * freq : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    calc
      2 * |(((∫ u : ℝ, H k u) - G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)) *
          Complex.exp (I * ((k : ℝ) * freq))).re|
        ≤ 2 * ‖((∫ u : ℝ, H k u) - G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)) *
            Complex.exp (I * ((k : ℝ) * freq))‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ = 2 * ‖(∫ u : ℝ, H k u) - G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)‖ := by
          rw [norm_mul, hnorm_cexp, mul_one]
  have hsum_lim :
      Tendsto (fun k : ℕ ↦
        2 * (((∫ u : ℝ, H k u) - G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)) *
          Complex.exp (I * ((k : ℝ) * freq))).re +
        √(k : ℝ) * Real.exp (-(k : ℝ) * fRate) * (∫ y in T, F k y).re) atTop (𝓝 0) := by
    simpa using hmain_lim.add htail_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  have hsplit := hsplit_re hk
  have hres := congr_arg Complex.re (hIpos_rescale (by omega : 1 ≤ k))
  rw [Complex.re_ofReal_mul] at hres
  dsimp only [F, zLine, a, fRate, freq] at hsplit hres ⊢
  have hre_sub :
      (((∫ u : ℝ, H k u) - G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)) *
          Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ))).re =
        ((∫ u : ℝ, H k u) * Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ))).re -
          (G yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
            Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ))).re := by
    rw [sub_mul, sub_re]
  have hmul :
      √(k : ℝ) * Real.exp (-(k : ℝ) * saddleRate α ω μ) *
          (2 * (∫ y in Ipos, G y * Complex.exp ((k : ℂ) *
            saddleAction α ω μ ((saddleLineReal α μ : ℂ) + I * (y : ℂ)))).re +
          (∫ y in T, G y * Complex.exp ((k : ℂ) *
            saddleAction α ω μ ((saddleLineReal α μ : ℂ) + I * (y : ℂ)))).re) =
        2 * (√(k : ℝ) * Real.exp (-(k : ℝ) * saddleRate α ω μ) *
          (∫ y in Ipos, G y * Complex.exp ((k : ℂ) *
            saddleAction α ω μ ((saddleLineReal α μ : ℂ) + I * (y : ℂ)))).re) +
        √(k : ℝ) * Real.exp (-(k : ℝ) * saddleRate α ω μ) *
          (∫ y in T, G y * Complex.exp ((k : ℂ) *
            saddleAction α ω μ ((saddleLineReal α μ : ℂ) + I * (y : ℂ)))).re := by
    ring
  rw [hsplit, hmul, hres, hre_sub]
  ring

end Papers.arxiv_1512_08185
