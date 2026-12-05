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

public import Papers.arxiv_1512_08185.ODE
public import Papers.arxiv_1512_08185.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bromwich Integral Representations and Holomorphic Saddle Action

This module establishes the vertical-line Bromwich integral representations for single-particle
velocity and position perturbations of stationary motion in the underdamped regime
`0 ≤ α < 2ω`, together with the holomorphic principal-logarithm branch of the complex action
`S(z) = μ z - log(z^2 + α z + ω^2) + log(ω^2)` on the open right half-plane `Re(z) > -α / 2`.

## Main declarations

- `Papers.arxiv_1512_08185.charPolyC`: complex characteristic polynomial
  `z^2 + α z + ω^2`, its shifted-square factorization, slit-plane membership on
  `Re(z) > -α / 2`, quadratic lower norm bounds, and holomorphic logarithm
  `differentiableOn_log_charPolyC`.
- `Papers.arxiv_1512_08185.saddleAction`: complex saddle action
  `S(z) = μ z - log(z^2 + α z + ω^2) + log(ω^2)`, the exponential-power identity
  `cexp_mul_saddleAction`, and first and second complex derivative formulas
  `hasDerivAt_saddleAction` and `hasDerivAt_deriv_saddleAction`.
- `Papers.arxiv_1512_08185.bromwichKernelC`, `Papers.arxiv_1512_08185.bromwichKernel`:
  complex and real vertical-line Bromwich integrals on `z = a₀ + i y` (`a₀ > -α / 2`), with
  vanishing imaginary part `bromwichKernelC_im_eq_zero` proved by conjugate reflection `y ↦ -y`.
- `Papers.arxiv_1512_08185.velPerturb_eq_bromwich`,
  `Papers.arxiv_1512_08185.velPerturb_eq_saddleIntegral`,
  `Papers.arxiv_1512_08185.velPerturb_sub_eq_saddleIntegral`: exact Bromwich and saddle-action
  integral representations for velocity perturbations (`q_1(0) = 0, q_1'(0) = ε`) proved via
  Fourier inversion at `k = 0`, Cauchy's theorem on `[a₀, a₀ + R] × [-R, R]`, parametric
  differentiation under the integral sign, and second-order ODE uniqueness.
- `Papers.arxiv_1512_08185.posPerturb_eq_bromwich`,
  `Papers.arxiv_1512_08185.posPerturb_eq_saddleIntegral`,
  `Papers.arxiv_1512_08185.posPerturb_sub_eq_saddleIntegral`: exact Bromwich and saddle-action
  integral representations for position perturbations (`q_1(0) = ε₁, q_1'(0) = 0`) deduced via
  the differential operator `(α + ∂_t)` and auxiliary-chain uniqueness.

## Source correspondence

Corresponds to Section 4.2 (Equations (46)–(47), lines 1166–1193) and the general initial-data
remark following Corollary 2 (lines 568–573) of `arXiv:1512.08185v1` (`main.tex`).

## Formalization Notes

In `main.tex` (lines 1170–1184, Equations (46)–(47)), substituting
`l_1(z) = -ε / (z^2 + α z + ω^2)` (`q_1(0) = 0, \dot{q}_1(0) = ε`, `q_m(0) = \dot{q}_m(0) = 0`
for `m ≥ 2`) into `q_{k+1}(t) = -(1/(2π i)) ∑_{j=0}^k ∫_Γ φ(z)^j l_{k+1-j}(z) e^{t z} dz`
retains the `j = k` factor `l_1(z)` and cancels the outer minus sign, yielding
`q_{k+1}(t) = (ε / (2π i)) ∫_Γ e^{z t} φ(z)^k / (z^2 + α z + ω^2) dz`
`= (ε / (2π)) ∫_{-∞}^∞ e^{t(a₀ + i y)} φ(a₀ + i y)^k / ((a₀ + i y)^2 + α(a₀ + i y) + ω^2) dy`
for every `a₀ > -α / 2`, rather than `-(ε / (2π i)) ∫ e^{z t} φ(z)^k dz`.
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace

/-! ### Complex Characteristic Polynomial and Holomorphic Logarithm Branch -/

/-- Complex characteristic polynomial `P(z) = z^2 + α z + ω^2` of the scalar damped harmonic
oscillator. -/
def charPolyC (α ω : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)

/-- Function-level definition of `charPolyC`. -/
theorem charPolyC_def (α ω : ℝ) :
    charPolyC α ω = fun z ↦ z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) := by
  rfl

@[simp]
theorem charPolyC_apply (α ω : ℝ) (z : ℂ) :
    charPolyC α ω z = z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) := by
  rfl

/-- Relation between `resolventPhi` and `charPolyC`. -/
theorem resolventPhi_eq_div_charPolyC (α ω : ℝ) (z : ℂ) :
    resolventPhi α ω z = (ω ^ 2 : ℂ) / charPolyC α ω z := by
  rw [resolventPhi_def, charPolyC_apply]

/-- Complex conjugation commutes with `charPolyC` for real parameters `α, ω`. -/
theorem charPolyC_conj (α ω : ℝ) (z : ℂ) :
    charPolyC α ω (starRingEnd ℂ z) = starRingEnd ℂ (charPolyC α ω z) := by
  simp [charPolyC_apply]

/-- Complex conjugation commutes with `resolventPhi` for real parameters `α, ω`. -/
theorem resolventPhi_conj (α ω : ℝ) (z : ℂ) :
    resolventPhi α ω (starRingEnd ℂ z) = starRingEnd ℂ (resolventPhi α ω z) := by
  rw [resolventPhi_eq_div_charPolyC, resolventPhi_eq_div_charPolyC, map_div₀, charPolyC_conj]
  simp

/-- Shifted-square identity `z^2 + α z + ω^2 = (z + α/2)^2 + τ^2` in the underdamped regime
`0 ≤ α < 2ω`. -/
theorem charPolyC_eq_shift_sq_add_tau_sq {α ω : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) (z : ℂ) :
    charPolyC α ω z = (z + (α : ℂ) / 2) ^ 2 + (underdampedTau α ω : ℂ) ^ 2 := by
  have hτ : ((underdampedTau α ω : ℂ) ^ 2) = ((ω ^ 2 - α ^ 2 / 4 : ℝ) : ℂ) := by
    exact_mod_cast underdampedTau_sq hα0 hα
  rw [charPolyC_apply, hτ]
  push_cast
  ring

private lemma charPolyC_factor_im {α ω : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) (z : ℂ) :
    charPolyC α ω z =
      (((z.re + α / 2 : ℝ) : ℂ) + ((z.im + underdampedTau α ω : ℝ) : ℂ) * I) *
        (((z.re + α / 2 : ℝ) : ℂ) + ((z.im - underdampedTau α ω : ℝ) : ℂ) * I) := by
  rw [charPolyC_eq_shift_sq_add_tau_sq hα0 hα z]
  have hz : z + (α : ℂ) / 2 = ((z.re + α / 2 : ℝ) : ℂ) + (z.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hz]
  calc (((z.re + α / 2 : ℝ) : ℂ) + (z.im : ℂ) * I) ^ 2 + (underdampedTau α ω : ℂ) ^ 2
      = (((z.re + α / 2 : ℝ) : ℂ) + (z.im : ℂ) * I) ^ 2 -
          ((underdampedTau α ω : ℂ) * I) ^ 2 := by rw [mul_pow, I_sq]; ring
    _ = _ := by push_cast; ring

private lemma charPolyC_normSq_eq {α ω : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) (z : ℂ) :
    ‖charPolyC α ω z‖ ^ 2 =
      ((z.re + α / 2) ^ 2 + (z.im + underdampedTau α ω) ^ 2) *
        ((z.re + α / 2) ^ 2 + (z.im - underdampedTau α ω) ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, charPolyC_factor_im hα0 hα z, map_mul,
    Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]

/-- In the underdamped regime `0 ≤ α < 2ω`, `charPolyC α ω` maps the open right half-plane
`{z : ℂ | -α / 2 < z.re}` into `Complex.slitPlane` (`Re > 0` or `Im ≠ 0`). -/
theorem charPolyC_mem_slitPlane {α ω : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) {z : ℂ}
    (hz : -α / 2 < z.re) : charPolyC α ω z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hu : 0 < z.re + α / 2 := by linarith
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hre : (charPolyC α ω z).re =
      (z.re + α / 2) ^ 2 - z.im ^ 2 + underdampedTau α ω ^ 2 := by
    rw [charPolyC_eq_shift_sq_add_tau_sq hα0 hα z]; simp [sq]
  have him : (charPolyC α ω z).im = 2 * (z.re + α / 2) * z.im := by
    rw [charPolyC_eq_shift_sq_add_tau_sq hα0 hα z]; simp [sq]; ring
  by_cases hy : z.im = 0
  · left; rw [hre, hy]; nlinarith
  · right; rw [him]; exact mul_ne_zero (mul_ne_zero two_ne_zero hu.ne') hy

/-- On `Re(z) > -α / 2` in the underdamped regime, `charPolyC α ω z ≠ 0`. -/
theorem charPolyC_ne_zero {α ω : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) {z : ℂ}
    (hz : -α / 2 < z.re) : charPolyC α ω z ≠ 0 :=
  Complex.slitPlane_ne_zero (charPolyC_mem_slitPlane hα0 hα hz)

/-- Complex derivative of `charPolyC α ω`. -/
theorem hasDerivAt_charPolyC (α ω : ℝ) (z : ℂ) :
    HasDerivAt (charPolyC α ω) (2 * z + (α : ℂ)) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h2 : HasDerivAt (fun w : ℂ ↦ (α : ℂ) * w) (α : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (α : ℂ)
  exact ((h1.add h2).add_const (ω ^ 2 : ℂ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Complex derivative of `z ↦ Complex.log (charPolyC α ω z)` on `Re(z) > -α / 2`. -/
theorem hasDerivAt_log_charPolyC {α ω : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) {z : ℂ}
    (hz : -α / 2 < z.re) :
    HasDerivAt (fun w ↦ Complex.log (charPolyC α ω w))
      ((2 * z + (α : ℂ)) / charPolyC α ω z) z := by
  have hd := (Complex.hasDerivAt_log (charPolyC_mem_slitPlane hα0 hα hz)).comp z
    (hasDerivAt_charPolyC α ω z)
  exact hd.congr_deriv (by rw [div_eq_mul_inv, mul_comm])

/-- Complex differentiability of the principal logarithm branch `z ↦ Complex.log (charPolyC α ω z)`
on the open half-plane `{z : ℂ | -α / 2 < z.re}`. -/
theorem differentiableOn_log_charPolyC {α ω : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) :
    DifferentiableOn ℂ (fun z ↦ Complex.log (charPolyC α ω z)) {z : ℂ | -α / 2 < z.re} :=
  fun _ hz ↦ (hasDerivAt_log_charPolyC hα0 hα hz).differentiableAt.differentiableWithinAt

private lemma shift_sq_lower_bound {u₀ τ u y s : ℝ} (hu₀ : 0 < u₀) (hτ : 0 < τ)
    (hu : u₀ ≤ u) (hs : s ^ 2 = τ ^ 2) :
    min (1 / 4) (u₀ ^ 2 / (8 * τ ^ 2)) * (u ^ 2 + y ^ 2) ≤ u ^ 2 + (y + s) ^ 2 := by
  let δ := min (1 / 4) (u₀ ^ 2 / (8 * τ ^ 2))
  have hδ0 : 0 ≤ δ := le_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ ≤ u₀ ^ 2 / (8 * τ ^ 2) := min_le_right _ _
  by_cases hy : y ^ 2 ≤ 4 * τ ^ 2
  · have hδy : δ * y ^ 2 ≤ u₀ ^ 2 / 2 := by
      calc δ * y ^ 2 ≤ (u₀ ^ 2 / (8 * τ ^ 2)) * (4 * τ ^ 2) :=
            mul_le_mul hδ2 hy (sq_nonneg y) (by positivity)
        _ = u₀ ^ 2 / 2 := by field_simp [hτ.ne']; ring
    have hu_sq : u₀ ^ 2 ≤ u ^ 2 := by nlinarith
    have hδu : δ * u ^ 2 ≤ u ^ 2 / 4 := by nlinarith [sq_nonneg u]
    nlinarith [sq_nonneg (y + s)]
  · push Not at hy
    have h4 : y ^ 2 ≤ 4 * (y + s) ^ 2 := by
      have hid : 4 * (y + s) ^ 2 - y ^ 2 = 2 * (y + 2 * s) ^ 2 + (y ^ 2 - 4 * s ^ 2) := by ring
      rw [hs] at hid
      nlinarith [sq_nonneg (y + 2 * s)]
    nlinarith [sq_nonneg u, sq_nonneg y]

/-- Uniform quadratic lower bound on `‖charPolyC α ω z‖` across any closed right half-plane
`{z : ℂ | a₀ ≤ z.re}` with `a₀ > -α / 2`. -/
theorem exists_pos_le_norm_charPolyC_halfPlane {α ω a₀ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (ha₀ : -α / 2 < a₀) :
    ∃ c > 0, ∀ z : ℂ, a₀ ≤ z.re → c * (1 + ‖z‖ ^ 2) ≤ ‖charPolyC α ω z‖ := by
  let u₀ := a₀ + α / 2
  let τ := underdampedTau α ω
  have hu₀ : 0 < u₀ := by dsimp [u₀]; linarith
  have hτ : 0 < τ := underdampedTau_pos hα0 hα
  let δ := min (1 / 4) (u₀ ^ 2 / (8 * τ ^ 2))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let κ := min (1 / 4) (u₀ ^ 2 / (2 * (1 + α ^ 2 / 2)))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  refine ⟨δ * κ, mul_pos hδ hκ, fun z hz ↦ ?_⟩
  have hu : u₀ ≤ z.re + α / 2 := by dsimp [u₀]; linarith
  have hb1 : δ * ((z.re + α / 2) ^ 2 + z.im ^ 2) ≤
      (z.re + α / 2) ^ 2 + (z.im + τ) ^ 2 :=
    shift_sq_lower_bound hu₀ hτ hu rfl
  have hb2 : δ * ((z.re + α / 2) ^ 2 + z.im ^ 2) ≤
      (z.re + α / 2) ^ 2 + (z.im - τ) ^ 2 := by
    rw [sub_eq_add_neg]
    exact shift_sq_lower_bound (y := z.im) (s := -τ) hu₀ hτ hu (by ring)
  have hPsq : (δ * ((z.re + α / 2) ^ 2 + z.im ^ 2)) ^ 2 ≤ ‖charPolyC α ω z‖ ^ 2 := by
    rw [sq, charPolyC_normSq_eq hα0 hα z]
    exact mul_le_mul hb1 hb2 (by positivity) (by positivity)
  have hP : δ * ((z.re + α / 2) ^ 2 + z.im ^ 2) ≤ ‖charPolyC α ω z‖ := by
    nlinarith [norm_nonneg (charPolyC α ω z),
      mul_nonneg hδ.le (add_nonneg (sq_nonneg (z.re + α / 2)) (sq_nonneg z.im))]
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre_le : z.re ^ 2 ≤ 2 * (z.re + α / 2) ^ 2 + α ^ 2 / 2 := by
    nlinarith [sq_nonneg (z.re + α)]
  have hu₀_sq : u₀ ^ 2 ≤ (z.re + α / 2) ^ 2 := by nlinarith
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκ2 : κ * (1 + α ^ 2 / 2) ≤ u₀ ^ 2 / 2 := by
    have hpos : 0 < 2 * (1 + α ^ 2 / 2) := by positivity
    have := (le_div_iff₀ hpos).mp (min_le_right (1 / 4) (u₀ ^ 2 / (2 * (1 + α ^ 2 / 2))))
    linarith
  have hcomp : κ * (1 + ‖z‖ ^ 2) ≤ (z.re + α / 2) ^ 2 + z.im ^ 2 := by
    rw [hnorm]
    calc κ * (1 + (z.re ^ 2 + z.im ^ 2))
        ≤ κ * (1 + (2 * (z.re + α / 2) ^ 2 + α ^ 2 / 2 + z.im ^ 2)) := by gcongr
      _ = κ * (1 + α ^ 2 / 2) + 2 * κ * (z.re + α / 2) ^ 2 + κ * z.im ^ 2 := by ring
      _ ≤ u₀ ^ 2 / 2 + 2 * (1 / 4) * (z.re + α / 2) ^ 2 + (1 / 4) * z.im ^ 2 := by gcongr
      _ ≤ (z.re + α / 2) ^ 2 + z.im ^ 2 := by linarith [sq_nonneg z.im]
  calc δ * κ * (1 + ‖z‖ ^ 2) = δ * (κ * (1 + ‖z‖ ^ 2)) := by ring
    _ ≤ δ * ((z.re + α / 2) ^ 2 + z.im ^ 2) := mul_le_mul_of_nonneg_left hcomp hδ.le
    _ ≤ ‖charPolyC α ω z‖ := hP

/-- Quadratic lower bound `c * (1 + y^2) ≤ ‖charPolyC α ω (a₀ + I * y)‖` along any vertical line
`a₀ > -α / 2`. -/
theorem exists_pos_le_norm_charPolyC_line {α ω a₀ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (ha₀ : -α / 2 < a₀) :
    ∃ c > 0, ∀ y : ℝ, c * (1 + y ^ 2) ≤ ‖charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))‖ := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_le_norm_charPolyC_halfPlane hα0 hα ha₀
  refine ⟨c, hc, fun y ↦ ?_⟩
  let z : ℂ := (a₀ : ℂ) + I * (y : ℂ)
  have hzre : a₀ ≤ z.re := by simp [z]
  have hznorm : y ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : z.re = a₀ := by simp [z]
    have him : z.im = y := by simp [z]
    rw [hre, him]; nlinarith [sq_nonneg a₀]
  calc c * (1 + y ^ 2) ≤ c * (1 + ‖z‖ ^ 2) := by gcongr
    _ ≤ ‖charPolyC α ω z‖ := hbound z hzre

/-! ### Holomorphic Saddle Action `S(z)` -/

/-- Complex saddle-point action `S(z) = μ z - log(z^2 + α z + ω^2) + log(ω^2)` defined using the
principal branch `Complex.log` on `Re(z) > -α / 2`. -/
noncomputable def saddleAction (α ω μ : ℝ) (z : ℂ) : ℂ :=
  (μ : ℂ) * z - Complex.log (charPolyC α ω z) + (Real.log (ω ^ 2) : ℂ)

/-- Function-level definition of `saddleAction`. -/
theorem saddleAction_def (α ω μ : ℝ) :
    saddleAction α ω μ =
      fun z ↦ (μ : ℂ) * z - Complex.log (charPolyC α ω z) + (Real.log (ω ^ 2) : ℂ) := by
  rfl

@[simp]
theorem saddleAction_apply (α ω μ : ℝ) (z : ℂ) :
    saddleAction α ω μ z =
      (μ : ℂ) * z - Complex.log (charPolyC α ω z) + (Real.log (ω ^ 2) : ℂ) := by
  rfl

/-- Conjugate symmetry `S(conj z) = conj (S(z))` on the open right half-plane `Re(z) > -α / 2`. -/
theorem saddleAction_conj {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) {z : ℂ}
    (hz : -α / 2 < z.re) :
    saddleAction α ω μ (starRingEnd ℂ z) = starRingEnd ℂ (saddleAction α ω μ z) := by
  have hslit := charPolyC_mem_slitPlane hα0 hα hz
  have harg : (charPolyC α ω z).arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp hslit).1
  rw [saddleAction_apply, saddleAction_apply, charPolyC_conj, Complex.log_conj _ harg]
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal]

/-- Exponential identity `exp(k S(z)) = exp(k μ z) φ(z)^k` on `Re(z) > -α / 2` in the underdamped
regime `0 ≤ α < 2ω`. -/
theorem cexp_mul_saddleAction {α ω μ : ℝ} {z : ℂ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (hz : -α / 2 < z.re) (k : ℕ) :
    Complex.exp ((k : ℂ) * saddleAction α ω μ z) =
      Complex.exp ((k : ℂ) * (μ : ℂ) * z) * resolventPhi α ω z ^ k := by
  have hω : 0 < ω := by linarith
  have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
  have hP : charPolyC α ω z ≠ 0 := charPolyC_ne_zero hα0 hα hz
  have h1 : Complex.exp (saddleAction α ω μ z) =
      Complex.exp ((μ : ℂ) * z) * resolventPhi α ω z := by
    rw [saddleAction_apply, Complex.exp_add, Complex.exp_sub, Complex.exp_log hP,
      ← Complex.ofReal_exp, Real.exp_log hω2, resolventPhi_eq_div_charPolyC]
    push_cast
    ring
  rw [Complex.exp_nat_mul, h1, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  ring

/-- First complex derivative `S'(z) = μ - (2z + α) / (z^2 + α z + ω^2)` on `Re(z) > -α / 2`. -/
theorem hasDerivAt_saddleAction {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) {z : ℂ}
    (hz : -α / 2 < z.re) :
    HasDerivAt (saddleAction α ω μ) ((μ : ℂ) - (2 * z + (α : ℂ)) / charPolyC α ω z) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (μ : ℂ) * w) (μ : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (μ : ℂ)
  have hlog := hasDerivAt_log_charPolyC hα0 hα hz
  exact ((hlin.sub hlog).add_const (Real.log (ω ^ 2) : ℂ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Value of `deriv (saddleAction α ω μ) z` on `Re(z) > -α / 2`. -/
theorem deriv_saddleAction {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) {z : ℂ}
    (hz : -α / 2 < z.re) :
    deriv (saddleAction α ω μ) z = (μ : ℂ) - (2 * z + (α : ℂ)) / charPolyC α ω z :=
  (hasDerivAt_saddleAction hα0 hα hz).deriv

/-- Second complex derivative `S''(z) = -2 / P(z) + (2z + α)^2 / P(z)^2` on `Re(z) > -α / 2`. -/
theorem hasDerivAt_deriv_saddleAction {α ω μ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) {z : ℂ}
    (hz : -α / 2 < z.re) :
    HasDerivAt (deriv (saddleAction α ω μ))
      (-(2 / charPolyC α ω z) + (2 * z + (α : ℂ)) ^ 2 / charPolyC α ω z ^ 2) z := by
  have hP : charPolyC α ω z ≠ 0 := charPolyC_ne_zero hα0 hα hz
  have hnum : HasDerivAt (fun w : ℂ ↦ 2 * w + (α : ℂ)) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).add_const (α : ℂ)
  have hquot := hnum.div (hasDerivAt_charPolyC α ω z) hP
  have hrhs := (hasDerivAt_const z (μ : ℂ)).sub hquot
  have hopen : IsOpen {w : ℂ | -α / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : deriv (saddleAction α ω μ) =ᶠ[𝓝 z]
      fun w ↦ (μ : ℂ) - (2 * w + (α : ℂ)) / charPolyC α ω w := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact deriv_saddleAction hα0 hα hw
  refine (hrhs.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hP]
  ring

/-! ### Vertical-Line Bromwich Kernel and Conjugate Symmetry -/

/-- Complex vertical-line Bromwich kernel `(1 / (2π)) ∫_{ℝ} e^{t(a₀ + i y)} φ(a₀ + i y)^k /
P(a₀ + i y) dy`. -/
noncomputable def bromwichKernelC (α ω a₀ : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) *
    ∫ y : ℝ, Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
      resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k / charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))

/-- Function-level definition of `bromwichKernelC`. -/
theorem bromwichKernelC_def (α ω a₀ : ℝ) (k : ℕ) :
    bromwichKernelC α ω a₀ k = fun (t : ℝ) ↦
      (1 / (2 * Real.pi)) *
        ∫ y : ℝ, Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
          resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)) := by
  rfl

@[simp]
theorem bromwichKernelC_apply (α ω a₀ : ℝ) (k : ℕ) (t : ℝ) :
    bromwichKernelC α ω a₀ k t =
      (1 / (2 * Real.pi)) *
        ∫ y : ℝ, Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
          resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)) := by
  rfl

/-- Real vertical-line Bromwich kernel `Re (bromwichKernelC α ω a₀ k t)`. -/
noncomputable def bromwichKernel (α ω a₀ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (bromwichKernelC α ω a₀ k t).re

/-- Function-level definition of `bromwichKernel`. -/
theorem bromwichKernel_def (α ω a₀ : ℝ) (k : ℕ) :
    bromwichKernel α ω a₀ k = fun t ↦ (bromwichKernelC α ω a₀ k t).re := by
  rfl

@[simp]
theorem bromwichKernel_apply (α ω a₀ : ℝ) (k : ℕ) (t : ℝ) :
    bromwichKernel α ω a₀ k t =
      ((1 / (2 * Real.pi)) *
        ∫ y : ℝ, Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
          resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))).re := by
  rfl

/-- The complex Bromwich kernel is purely real (`Im = 0`) by reflection symmetry `y ↦ -y`. -/
theorem bromwichKernelC_im_eq_zero (α ω a₀ : ℝ) (k : ℕ) (t : ℝ) :
    (bromwichKernelC α ω a₀ k t).im = 0 := by
  let F : ℝ → ℂ := fun y ↦
    Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
      resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k / charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))
  have hF_neg : ∀ y : ℝ, F (-y) = starRingEnd ℂ (F y) := by
    intro y
    have hz : (a₀ : ℂ) + I * ((-y : ℝ) : ℂ) = starRingEnd ℂ ((a₀ : ℂ) + I * (y : ℂ)) := by
      simp [mul_neg]
    dsimp only [F]
    rw [hz, map_div₀, map_mul, map_pow, ← Complex.exp_conj, resolventPhi_conj, charPolyC_conj]
    congr 3; simp
  have hint : ∫ y : ℝ, F y = starRingEnd ℂ (∫ y : ℝ, F y) := by
    calc ∫ y : ℝ, F y = ∫ y : ℝ, F (-y) := (MeasureTheory.integral_neg_eq_self F volume).symm
      _ = ∫ y : ℝ, starRingEnd ℂ (F y) := by simp_rw [hF_neg]
      _ = starRingEnd ℂ (∫ y : ℝ, F y) := integral_conj
  have hconj : starRingEnd ℂ (bromwichKernelC α ω a₀ k t) = bromwichKernelC α ω a₀ k t := by
    change starRingEnd ℂ ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F y) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F y
    rw [map_mul, ← hint]
    simp [map_ofNat]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Coercing `bromwichKernel` to `ℂ` recovers `bromwichKernelC`. -/
theorem ofReal_bromwichKernel (α ω a₀ : ℝ) (k : ℕ) (t : ℝ) :
    (bromwichKernel α ω a₀ k t : ℂ) = bromwichKernelC α ω a₀ k t := by
  apply Complex.ext
  · rfl
  · simpa using (bromwichKernelC_im_eq_zero α ω a₀ k t).symm

/-! ### Integrability, Parametric Differentiation, and Rectangle Cauchy Vanishing -/

private noncomputable def bromwichDerivIntegrand (α ω a₀ : ℝ) (k p : ℕ) (t y : ℝ) : ℂ :=
  ((a₀ : ℂ) + I * (y : ℂ)) ^ p * Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
    resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k / charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))

private lemma norm_line_pow_le (a₀ y : ℝ) {p : ℕ} (hp : p ≤ 2) :
    ‖((a₀ : ℂ) + I * (y : ℂ)) ^ p‖ ≤ (a₀ ^ 2 + 1) * (1 + y ^ 2) := by
  let z : ℂ := (a₀ : ℂ) + I * (y : ℂ)
  have hz2 : ‖z‖ ^ 2 = a₀ ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : z.re = a₀ := by simp [z]
    have him : z.im = y := by simp [z]
    rw [hre, him]; ring
  rw [norm_pow]
  interval_cases p
  · simp only [pow_zero]; nlinarith [sq_nonneg a₀, sq_nonneg y]
  · simp only [pow_one]
    have h1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
    rw [hz2] at h1; nlinarith [sq_nonneg a₀, sq_nonneg y]
  · rw [hz2]; nlinarith [sq_nonneg a₀, sq_nonneg y]

private lemma bromwichDerivIntegrand_norm_le {α ω a₀ : ℝ}
    {k p : ℕ} (hkp : p = 0 ∨ (1 ≤ k ∧ p ≤ 2)) {c : ℝ} (hc : 0 < c)
    (hline : ∀ y : ℝ, c * (1 + y ^ 2) ≤ ‖charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))‖)
    {t B : ℝ} (htB : |t * a₀| ≤ B) (y : ℝ) :
    ‖bromwichDerivIntegrand α ω a₀ k p t y‖ ≤
      ((a₀ ^ 2 + 1) * Real.exp B * (ω ^ 2) ^ k / c ^ (k + 1)) * (1 + y ^ 2)⁻¹ := by
  let z : ℂ := (a₀ : ℂ) + I * (y : ℂ)
  have h1y : 1 ≤ 1 + y ^ 2 := by linarith [sq_nonneg y]
  have h1y_pos : 0 < 1 + y ^ 2 := by positivity
  have hcy : 0 < c * (1 + y ^ 2) := mul_pos hc h1y_pos
  have hPz : c * (1 + y ^ 2) ≤ ‖charPolyC α ω z‖ := hline y
  have hPpos : 0 < ‖charPolyC α ω z‖ := lt_of_lt_of_le hcy hPz
  have hexp : ‖Complex.exp ((t : ℂ) * z)‖ ≤ Real.exp B := by
    rw [Complex.norm_exp]
    have hre : ((t : ℂ) * z).re = t * a₀ := by simp [z]
    rw [hre]; exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) htB)
  have hωnorm : ‖(ω ^ 2 : ℂ)‖ = ω ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrew : bromwichDerivIntegrand α ω a₀ k p t y =
      z ^ p * Complex.exp ((t : ℂ) * z) * (ω ^ 2 : ℂ) ^ k / charPolyC α ω z ^ (k + 1) := by
    dsimp only [bromwichDerivIntegrand, z]
    rw [resolventPhi_eq_div_charPolyC, div_pow]
    field_simp [norm_pos_iff.mp hPpos]
    rw [← pow_succ]
  rw [hrew, norm_div, norm_mul, norm_mul, norm_pow (ω ^ 2 : ℂ),
    norm_pow (charPolyC α ω z), hωnorm]
  have hden : c ^ (k + 1) * (1 + y ^ 2) ^ (k + 1) ≤ ‖charPolyC α ω z‖ ^ (k + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hcy.le hPz (k + 1)
  rcases hkp with rfl | ⟨hk1, hp2⟩
  · have hzp : ‖z ^ 0‖ ≤ a₀ ^ 2 + 1 := by
      simp only [pow_zero, norm_one]; nlinarith [sq_nonneg a₀]
    have hnum : ‖z ^ 0‖ * ‖Complex.exp ((t : ℂ) * z)‖ * (ω ^ 2) ^ k ≤
        (a₀ ^ 2 + 1) * Real.exp B * (ω ^ 2) ^ k := by gcongr
    have hpow1 : 1 + y ^ 2 ≤ (1 + y ^ 2) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ h1y (Nat.succ_le_succ (Nat.zero_le k))
    have hden' : c ^ (k + 1) * (1 + y ^ 2) ≤ ‖charPolyC α ω z‖ ^ (k + 1) :=
      le_trans (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hden
    calc ‖z ^ 0‖ * ‖Complex.exp ((t : ℂ) * z)‖ * (ω ^ 2) ^ k / ‖charPolyC α ω z‖ ^ (k + 1)
        ≤ ((a₀ ^ 2 + 1) * Real.exp B * (ω ^ 2) ^ k) / (c ^ (k + 1) * (1 + y ^ 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden'
      _ = ((a₀ ^ 2 + 1) * Real.exp B * (ω ^ 2) ^ k / c ^ (k + 1)) * (1 + y ^ 2)⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]
  · have hzp : ‖z ^ p‖ ≤ (a₀ ^ 2 + 1) * (1 + y ^ 2) := norm_line_pow_le a₀ y hp2
    have hnum : ‖z ^ p‖ * ‖Complex.exp ((t : ℂ) * z)‖ * (ω ^ 2) ^ k ≤
        (a₀ ^ 2 + 1) * (1 + y ^ 2) * Real.exp B * (ω ^ 2) ^ k := by gcongr
    have hpow2 : (1 + y ^ 2) ^ 2 ≤ (1 + y ^ 2) ^ (k + 1) :=
      pow_le_pow_right₀ h1y (Nat.succ_le_succ hk1)
    have hden' : c ^ (k + 1) * (1 + y ^ 2) ^ 2 ≤ ‖charPolyC α ω z‖ ^ (k + 1) :=
      le_trans (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hden
    calc ‖z ^ p‖ * ‖Complex.exp ((t : ℂ) * z)‖ * (ω ^ 2) ^ k / ‖charPolyC α ω z‖ ^ (k + 1)
        ≤ ((a₀ ^ 2 + 1) * (1 + y ^ 2) * Real.exp B * (ω ^ 2) ^ k) /
            (c ^ (k + 1) * (1 + y ^ 2) ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden'
      _ = ((a₀ ^ 2 + 1) * Real.exp B * (ω ^ 2) ^ k / c ^ (k + 1)) * (1 + y ^ 2)⁻¹ := by
          field_simp [h1y_pos.ne']

private lemma continuous_bromwichDerivIntegrand {α ω a₀ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (ha₀ : -α / 2 < a₀) (k p : ℕ) (t : ℝ) :
    Continuous (bromwichDerivIntegrand α ω a₀ k p t) := by
  have hPne : ∀ y : ℝ, charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)) ≠ 0 := fun y ↦
    charPolyC_ne_zero hα0 hα (by simp [ha₀])
  change Continuous fun y : ℝ ↦
    ((a₀ : ℂ) + I * (y : ℂ)) ^ p * Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
      resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k / charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))
  simp_rw [resolventPhi_eq_div_charPolyC]
  refine Continuous.div ?_ ?_ hPne
  · refine Continuous.mul (Continuous.mul (by fun_prop) (by fun_prop)) ?_
    refine Continuous.pow (Continuous.div continuous_const ?_ hPne) k
    simp_rw [charPolyC_apply]; fun_prop
  · simp_rw [charPolyC_apply]; fun_prop

private lemma integrable_bromwichDerivIntegrand {α ω a₀ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (ha₀ : -α / 2 < a₀) {k p : ℕ} (hkp : p = 0 ∨ (1 ≤ k ∧ p ≤ 2)) (t : ℝ) :
    Integrable (bromwichDerivIntegrand α ω a₀ k p t) volume := by
  obtain ⟨c, hc, hline⟩ := exists_pos_le_norm_charPolyC_line hα0 hα ha₀
  let C := (a₀ ^ 2 + 1) * Real.exp |t * a₀| * (ω ^ 2) ^ k / c ^ (k + 1)
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_bromwichDerivIntegrand hα0 hα ha₀ k p t).aestronglyMeasurable ?_
  filter_upwards with y
  exact bromwichDerivIntegrand_norm_le hkp hc hline le_rfl y

/-- Integrability of the vertical-line Bromwich integrand for all `k : ℕ`, `t : ℝ`, and
`a₀ > -α / 2`. -/
theorem integrable_bromwichIntegrand {α ω a₀ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (ha₀ : -α / 2 < a₀) (k : ℕ) (t : ℝ) :
    Integrable (fun y : ℝ ↦
      Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
        resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k /
          charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))) volume := by
  refine (integrable_bromwichDerivIntegrand hα0 hα ha₀ (k := k) (p := 0) (Or.inl rfl) t).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [bromwichDerivIntegrand, pow_zero, one_mul]

private lemma hasDerivAt_integral_bromwichDeriv {α ω a₀ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (ha₀ : -α / 2 < a₀) {k p : ℕ} (hk : 1 ≤ k) (hp : p ≤ 1) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ y : ℝ, bromwichDerivIntegrand α ω a₀ k p t y)
      (∫ y : ℝ, bromwichDerivIntegrand α ω a₀ k (p + 1) t₀ y) t₀ := by
  obtain ⟨c, hc, hline⟩ := exists_pos_le_norm_charPolyC_line hα0 hα ha₀
  let B := (|t₀| + 1) * |a₀|
  let M := (a₀ ^ 2 + 1) * Real.exp B * (ω ^ 2) ^ k / c ^ (k + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball t₀ 1)
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦
      (continuous_bromwichDerivIntegrand hα0 hα ha₀ k p t).aestronglyMeasurable)
    (integrable_bromwichDerivIntegrand hα0 hα ha₀ (Or.inr ⟨hk, by omega⟩) t₀)
    (continuous_bromwichDerivIntegrand hα0 hα ha₀ k (p + 1) t₀).aestronglyMeasurable
    ?_ (integrable_inv_one_add_sq.const_mul M) ?_).2
  · filter_upwards with y t ht
    have ht_abs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    have htB : |t * a₀| ≤ B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht_abs (abs_nonneg a₀)
    exact bromwichDerivIntegrand_norm_le (Or.inr ⟨hk, by omega⟩) hc hline htB y
  · filter_upwards with y t _
    let z : ℂ := (a₀ : ℂ) + I * (y : ℂ)
    let constFactor : ℂ := resolventPhi α ω z ^ k / charPolyC α ω z
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have hprod := (hlin.cexp.const_mul (z ^ p)).mul_const constFactor
    refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      dsimp only [bromwichDerivIntegrand, z, constFactor]; ring
    · dsimp only [bromwichDerivIntegrand, z, constFactor]; rw [pow_succ]; ring

private lemma integral_line_pow_div_charPolyC_eq_zero {α ω a₀ : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (ha₀ : -α / 2 < a₀) {k p : ℕ} (hk : 1 ≤ k) (hp : p ≤ 1) :
    ∫ y : ℝ, ((a₀ : ℂ) + I * (y : ℂ)) ^ p /
      charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ (k + 1) = 0 := by
  obtain ⟨c, hc, hhalf⟩ := exists_pos_le_norm_charPolyC_halfPlane hα0 hα ha₀
  let f : ℂ → ℂ := fun z ↦ z ^ p / charPolyC α ω z ^ (k + 1)
  let C := 1 / c ^ (k + 1)
  have hC0 : 0 ≤ C := by positivity
  have hf_bound : ∀ z : ℂ, a₀ ≤ z.re → ‖f z‖ ≤ C / (1 + ‖z‖ ^ 2) := by
    intro z hz
    have h1z : 1 ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
    have h1z_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hcz : 0 < c * (1 + ‖z‖ ^ 2) := mul_pos hc h1z_pos
    have hPz := hhalf z hz
    have hzp : ‖z ^ p‖ ≤ 1 + ‖z‖ ^ 2 := by
      rw [norm_pow]
      interval_cases p
      · simp only [pow_zero]; linarith [sq_nonneg ‖z‖]
      · simp only [pow_one]; nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
    have hden : c ^ (k + 1) * (1 + ‖z‖ ^ 2) ^ 2 ≤ ‖charPolyC α ω z‖ ^ (k + 1) := by
      calc c ^ (k + 1) * (1 + ‖z‖ ^ 2) ^ 2
          ≤ c ^ (k + 1) * (1 + ‖z‖ ^ 2) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1z (Nat.succ_le_succ hk)) (by positivity)
        _ = (c * (1 + ‖z‖ ^ 2)) ^ (k + 1) := (mul_pow ..).symm
        _ ≤ ‖charPolyC α ω z‖ ^ (k + 1) := pow_le_pow_left₀ hcz.le hPz (k + 1)
    rw [show ‖f z‖ = ‖z ^ p‖ / ‖charPolyC α ω z‖ ^ (k + 1) by simp [f]]
    calc ‖z ^ p‖ / ‖charPolyC α ω z‖ ^ (k + 1)
        ≤ (1 + ‖z‖ ^ 2) / (c ^ (k + 1) * (1 + ‖z‖ ^ 2) ^ 2) :=
          div_le_div₀ (by positivity) hzp (by positivity) hden
      _ = C / (1 + ‖z‖ ^ 2) := by dsimp only [C]; field_simp [h1z_pos.ne']
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | -α / 2 < z.re} := by
    intro z hz
    have hP : charPolyC α ω z ≠ 0 := charPolyC_ne_zero hα0 hα hz
    exact ((differentiableAt_pow p).div
      ((hasDerivAt_charPolyC α ω z).differentiableAt.pow (k + 1))
      (pow_ne_zero (k + 1) hP)).differentiableWithinAt
  have hrect : ∀ R : ℝ, 0 < R →
      I * (∫ y : ℝ in (-R)..R, f ((a₀ : ℂ) + (y : ℂ) * I)) =
        (∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + (-R : ℝ) * I)) -
          (∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, f (((a₀ + R : ℝ) : ℂ) + (y : ℂ) * I)) := by
    intro R hR
    let z₁ : ℂ := (a₀ : ℂ) + ((-R : ℝ) : ℂ) * I
    let w₁ : ℂ := ((a₀ + R : ℝ) : ℂ) + (R : ℂ) * I
    have hz₁_re : z₁.re = a₀ := by simp [z₁]
    have hw₁_re : w₁.re = a₀ + R := by simp [w₁]
    have hz₁_im : z₁.im = -R := by simp [z₁]
    have hw₁_im : w₁.im = R := by simp [w₁]
    have hsub : (uIcc z₁.re w₁.re ×ℂ uIcc z₁.im w₁.im) ⊆ {z : ℂ | -α / 2 < z.re} := by
      intro z hz
      rw [hz₁_re, hw₁_re, uIcc_of_le (by linarith)] at hz
      exact lt_of_lt_of_le ha₀ hz.1.1
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₁ w₁
      (hf_diff.mono hsub)
    rw [hz₁_re, hw₁_re, hz₁_im, hw₁_im] at hcauchy
    simp only [smul_eq_mul] at hcauchy
    linear_combination -hcauchy
  have htend_rhs : Tendsto (fun R : ℝ ↦
      (∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + (-R : ℝ) * I)) -
        (∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + (R : ℂ) * I)) +
        I * (∫ y : ℝ in (-R)..R, f (((a₀ + R : ℝ) : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    refine ⟨max (max 1 (2 * |a₀|)) (10 * C / ε + 1), fun R hR ↦ ?_⟩
    have hR1 : 1 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hRa : 2 * |a₀| ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
    have hRε : 10 * C / ε + 1 ≤ R := le_trans (le_max_right _ _) hR
    have hhoriz : ∀ s : ℝ, s ^ 2 = R ^ 2 →
        ‖∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + (s : ℂ) * I)‖ ≤ C / R := by
      intro s hs
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₀) (b := a₀ + R)
        (C := C / R ^ 2) (f := fun x : ℝ ↦ f ((x : ℂ) + (s : ℂ) * I)) fun x hx ↦ ?_
      · rw [add_sub_cancel_left, abs_of_pos hR0] at hle
        calc ‖∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + (s : ℂ) * I)‖
            ≤ C / R ^ 2 * R := hle
          _ = C / R := by field_simp [hR0.ne']
      · rw [uIoc_of_le (by linarith)] at hx
        let z : ℂ := (x : ℂ) + (s : ℂ) * I
        have hzre : a₀ ≤ z.re := by simp [z]; linarith [hx.1]
        have hzim : R ^ 2 ≤ 1 + ‖z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have : z.im = s := by simp [z]
          rw [this]; nlinarith [sq_nonneg z.re, hs]
        exact le_trans (hf_bound z hzre) (div_le_div_of_nonneg_left hC0 (by positivity) hzim)
    have hb_bot := hhoriz (-R) (by ring)
    have hb_top := hhoriz R rfl
    have hb_right : ‖I * ∫ y : ℝ in (-R)..R, f (((a₀ + R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        8 * C / R := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
        (C := 4 * C / R ^ 2) (f := fun y : ℝ ↦ f (((a₀ + R : ℝ) : ℂ) + (y : ℂ) * I)) fun y _ ↦ ?_
      · rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at hle
        calc ‖∫ y : ℝ in (-R)..R, f (((a₀ + R : ℝ) : ℂ) + (y : ℂ) * I)‖
            ≤ 4 * C / R ^ 2 * (2 * R) := hle
          _ = 8 * C / R := by field_simp [hR0.ne']; ring
      · let z : ℂ := ((a₀ + R : ℝ) : ℂ) + (y : ℂ) * I
        have hzre : a₀ ≤ z.re := by simp [z]; linarith
        have haR : R / 2 ≤ a₀ + R := by linarith [neg_abs_le a₀]
        have hz_sq : R ^ 2 / 4 ≤ 1 + ‖z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have : z.re = a₀ + R := by simp [z]
          rw [this]; nlinarith [sq_nonneg z.im, haR]
        calc ‖f z‖ ≤ C / (1 + ‖z‖ ^ 2) := hf_bound z hzre
          _ ≤ C / (R ^ 2 / 4) := div_le_div_of_nonneg_left hC0 (by positivity) hz_sq
          _ = 4 * C / R ^ 2 := by ring
    rw [dist_zero_right]
    have htot : ‖(∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + (R : ℂ) * I)) +
        I * (∫ y : ℝ in (-R)..R, f (((a₀ + R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 10 * C / R := by
      calc _ ≤ ‖(∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + (R : ℂ) * I))‖ +
            ‖I * (∫ y : ℝ in (-R)..R, f (((a₀ + R : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
        _ ≤ ‖∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
            ‖∫ x : ℝ in a₀..(a₀ + R), f ((x : ℂ) + (R : ℂ) * I)‖ +
            ‖I * (∫ y : ℝ in (-R)..R, f (((a₀ + R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
              gcongr; exact norm_sub_le _ _
        _ ≤ C / R + C / R + 8 * C / R := by gcongr
        _ = 10 * C / R := by ring
    have hlt : 10 * C / R < ε := by
      rw [div_lt_iff₀ hR0]
      have h2 := (div_lt_iff₀ hε).mp (show 10 * C / ε < R by linarith)
      linarith
    simpa only [Complex.ofReal_neg] using lt_of_le_of_lt htot hlt
  have hf_int : Integrable (fun y : ℝ ↦ f ((a₀ : ℂ) + (y : ℂ) * I)) volume := by
    have hcont : Continuous (fun y : ℝ ↦ f ((a₀ : ℂ) + (y : ℂ) * I)) := by
      refine Continuous.div (by fun_prop) ?_ fun y ↦
        pow_ne_zero (k + 1) (charPolyC_ne_zero hα0 hα (by simp [ha₀]))
      simp_rw [charPolyC_apply]; fun_prop
    refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with y
    let z : ℂ := (a₀ : ℂ) + (y : ℂ) * I
    have hzre : a₀ ≤ z.re := by simp [z]
    have hzy : 1 + y ^ 2 ≤ 1 + ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have : z.im = y := by simp [z]
      rw [this]; nlinarith [sq_nonneg z.re]
    calc ‖f z‖ ≤ C / (1 + ‖z‖ ^ 2) := hf_bound z hzre
      _ ≤ C / (1 + y ^ 2) := div_le_div_of_nonneg_left hC0 (by positivity) hzy
      _ = C * (1 + y ^ 2)⁻¹ := div_eq_mul_inv _ _
  have htend_lhs : Tendsto (fun R : ℝ ↦ I * ∫ y : ℝ in (-R)..R, f ((a₀ : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (I * ∫ y : ℝ, f ((a₀ : ℂ) + (y : ℂ) * I))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot
      tendsto_id).const_mul I
  have htend_zero : Tendsto (fun R : ℝ ↦ I * ∫ y : ℝ in (-R)..R, f ((a₀ : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) := by
    refine htend_rhs.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    exact (hrect R hR).symm
  have hmul0 : I * (∫ y : ℝ, f ((a₀ : ℂ) + (y : ℂ) * I)) = 0 :=
    tendsto_nhds_unique htend_lhs htend_zero
  have hint0 : ∫ y : ℝ, f ((a₀ : ℂ) + (y : ℂ) * I) = 0 :=
    (mul_eq_zero.mp hmul0).resolve_left I_ne_zero
  simpa only [f, mul_comm I] using hint0

/-! ### Base Case `k = 0` via Fourier Inversion -/

private lemma bromwichKernelC_zero_eq {α ω a₀ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (ha₀ : -α / 2 < a₀) {t : ℝ} (ht : 0 ≤ t) :
    bromwichKernelC α ω a₀ 0 t =
      (((1 / underdampedTau α ω) * Real.exp (-(α / 2) * t) *
        Real.sin (underdampedTau α ω * t) : ℝ) : ℂ) := by
  let τ := underdampedTau α ω
  let u := a₀ + α / 2
  have hτ : 0 < τ := underdampedTau_pos hα0 hα
  have hu : 0 < u := by dsimp [u]; linarith
  let gR : ℝ → ℝ := fun s ↦ if 0 ≤ s then (1 / τ) * Real.exp (-u * s) * Real.sin (τ * s) else 0
  let g : ℝ → ℂ := fun s ↦ (gR s : ℂ)
  have hgR_cont : Continuous gR := by
    refine continuous_if_le continuous_const continuous_id
      (Continuous.continuousOn (by fun_prop)) continuousOn_const fun s hs ↦ ?_
    subst hs; simp
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp hgR_cont
  have hgR_int_Ioi : IntegrableOn (fun s : ℝ ↦ (1 / τ) * Real.exp (-u * s) * Real.sin (τ * s))
      (Ioi 0) volume := by
    have hexp := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).const_mul (1 / τ)
    refine hexp.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hτ),
      abs_of_pos (Real.exp_pos _)]
    calc (1 / τ) * Real.exp (-u * s) * |Real.sin (τ * s)|
        ≤ (1 / τ) * Real.exp (-u * s) * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = (1 / τ) * Real.exp (-u * s) := mul_one _
  have hgR_eq_ind : gR = Set.indicator (Ioi 0)
      (fun s : ℝ ↦ (1 / τ) * Real.exp (-u * s) * Real.sin (τ * s)) := by
    ext s
    by_cases hs : 0 < s
    · simp [gR, hs, hs.le]
    · rcases lt_or_eq_of_le (not_lt.mp hs) with hlt | rfl
      · simp [gR, hs, not_le.mpr hlt]
      · simp [gR]
  have hgR_int : Integrable gR volume := by
    rw [hgR_eq_ind]; exact (integrable_indicator_iff measurableSet_Ioi).mpr hgR_int_Ioi
  have hg_int : Integrable g volume := Complex.ofRealCLM.integrable_comp hgR_int
  have hFg_eq : ∀ ξ : ℝ, 𝓕 g ξ =
      (charPolyC α ω ((a₀ : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)))⁻¹ := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    let w : ℂ := (u : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I
    let μp : ℂ := -w + (τ : ℂ) * I
    let μm : ℂ := -w - (τ : ℂ) * I
    have hμp_re : μp.re < 0 := by
      have hre : μp.re = -u := by simp [μp, w]
      linarith
    have hμm_re : μm.re < 0 := by
      have hre : μm.re = -u := by simp [μm, w]
      linarith
    have hμp_ne : μp ≠ 0 := fun h0 ↦ by simp [h0] at hμp_re
    have hμm_ne : μm ≠ 0 := fun h0 ↦ by simp [h0] at hμm_re
    have hind : (fun s : ℝ ↦ Complex.exp (((-2 * Real.pi * s * ξ : ℝ) : ℂ) * I) • g s) =
        Set.indicator (Ioi 0) (fun s : ℝ ↦
          (((1 / τ : ℝ) : ℂ) / (2 * I)) *
            (Complex.exp (μp * (s : ℂ)) - Complex.exp (μm * (s : ℂ)))) := by
      ext s
      simp only [smul_eq_mul, g, hgR_eq_ind]
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · simp only [indicator_of_mem hs]
        push_cast
        rw [Complex.sin]
        have he1 : Complex.exp ((-2 * Real.pi * s * ξ : ℝ) * I) *
            Complex.exp (-u * s : ℝ) * Complex.exp ((τ * s : ℝ) * I) =
            Complex.exp (μp * (s : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
          simp only [μp, w]; push_cast; ring
        have he2 : Complex.exp ((-2 * Real.pi * s * ξ : ℝ) * I) *
            Complex.exp (-u * s : ℝ) * Complex.exp (-(τ * s : ℝ) * I) =
            Complex.exp (μm * (s : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
          simp only [μm, w]; push_cast; ring
        have hdivI : (1 / (τ : ℂ)) / (2 * I) = -(1 / (τ : ℂ)) * I / 2 := by
          have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
          field_simp [hτC, I_ne_zero]; rw [I_sq]; ring
        rw [← he1, ← he2, hdivI]
        push_cast
        ring
      · simp [Set.indicator_of_notMem hs]
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_sub (integrableOn_exp_mul_complex_Ioi hμp_re 0)
        (integrableOn_exp_mul_complex_Ioi hμm_re 0),
      integral_exp_mul_complex_Ioi hμp_re 0, integral_exp_mul_complex_Ioi hμm_re 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hw_sq : charPolyC α ω ((a₀ : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) =
        w ^ 2 + (τ : ℂ) ^ 2 := by
      rw [charPolyC_eq_shift_sq_add_tau_sq hα0 hα]
      congr 2; simp only [w, u]; push_cast; ring
    have hw_prod : μp * μm = w ^ 2 + (τ : ℂ) ^ 2 := by
      simp only [μp, μm]
      calc (-w + (τ : ℂ) * I) * (-w - (τ : ℂ) * I)
          = w ^ 2 - (τ : ℂ) ^ 2 * I ^ 2 := by ring
        _ = w ^ 2 + (τ : ℂ) ^ 2 := by rw [I_sq]; ring
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    rw [hw_sq, ← hw_prod]
    push_cast
    field_simp [hτC, I_ne_zero, hμp_ne, hμm_ne]
    simp only [μp, μm]; ring
  have hFg_int : Integrable (𝓕 g) volume := by
    have hbase : Integrable (fun y : ℝ ↦ (charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)))⁻¹) volume := by
      refine (integrable_bromwichIntegrand hα0 hα ha₀ 0 0).congr
        (Filter.Eventually.of_forall fun y ↦ ?_)
      simp
    rw [funext hFg_eq]
    exact hbase.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)
  have hinv : 𝓕⁻ (𝓕 g) t = g t :=
    congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) t
  rw [Real.fourierInv_eq'] at hinv
  let H : ℝ → ℂ := fun y ↦
    Complex.exp ((t : ℂ) * I * (y : ℂ)) / charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))
  have hinv' : ∫ ξ : ℝ, H (2 * Real.pi * ξ) = g t := by
    rw [← hinv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [H]
    rw [hFg_eq ξ]
    have hinner : ⟪ξ, t⟫ = t * ξ := by simp [inner]
    rw [hinner, smul_eq_mul, div_eq_mul_inv]
    push_cast
    congr 2; ring
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hchg := MeasureTheory.Measure.integral_comp_mul_left H (2 * Real.pi)
  rw [hinv', abs_of_pos (inv_pos.mpr h2pi_pos), Complex.real_smul] at hchg
  have hker : bromwichKernelC α ω a₀ 0 t = Complex.exp ((t : ℂ) * (a₀ : ℂ)) * g t := by
    rw [bromwichKernelC_apply]
    simp only [pow_zero, mul_one]
    have hint_eq : (∫ y : ℝ, Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) /
        charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))) =
        Complex.exp ((t : ℂ) * (a₀ : ℂ)) * ∫ y : ℝ, H y := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [H]
      rw [mul_div_assoc', ← Complex.exp_add]; congr 2; ring
    rw [hint_eq]
    have hchg' : ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, H y) = g t := by
      push_cast at hchg; linear_combination -hchg
    linear_combination Complex.exp ((t : ℂ) * (a₀ : ℂ)) * hchg'
  rw [hker]
  simp only [g, gR, ht, ↓reduceIte]
  have hexp_combine : Complex.exp ((t : ℂ) * (a₀ : ℂ)) * Complex.exp ((-u * t : ℝ) : ℂ) =
      Complex.exp ((-(α / 2) * t : ℝ) : ℂ) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [u]; push_cast; ring
  calc Complex.exp ((t : ℂ) * (a₀ : ℂ)) *
        (((1 / τ) * Real.exp (-u * t) * Real.sin (τ * t) : ℝ) : ℂ)
      = ((1 / τ : ℝ) : ℂ) * (Complex.exp ((t : ℂ) * (a₀ : ℂ)) *
          Complex.exp ((-u * t : ℝ) : ℂ)) * (Real.sin (τ * t) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]; ring
    _ = ((1 / τ : ℝ) : ℂ) * Complex.exp ((-(α / 2) * t : ℝ) : ℂ) *
          (Real.sin (τ * t) : ℂ) := by rw [hexp_combine]
    _ = (((1 / underdampedTau α ω) * Real.exp (-(α / 2) * t) *
          Real.sin (underdampedTau α ω * t) : ℝ) : ℂ) := by
        dsimp only [τ]; push_cast; ring

/-! ### Inductive ODE Step for `bromwichKernel` (`k ≥ 1`) -/

private lemma hasDerivAt_bromwichKernel_succ {α ω a₀ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (ha₀ : -α / 2 < a₀) (j : ℕ) (t : ℝ) :
    HasDerivAt (bromwichKernel α ω a₀ (j + 1))
      (((1 / (2 * Real.pi)) * ∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 1 t y).re) t := by
  have hdC := (hasDerivAt_integral_bromwichDeriv hα0 hα ha₀
    (Nat.succ_le_succ (Nat.zero_le j)) (Nat.zero_le 1) t).const_mul (1 / (2 * (Real.pi : ℂ)))
  have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdC
  refine hd_re.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Function.comp_apply, Complex.reCLM_apply, bromwichKernel_def, bromwichKernelC_def,
    bromwichDerivIntegrand, pow_zero, one_mul]

private lemma bromwichKernel_succ_isSecondOrderSol {α ω a₀ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω)
    (ha₀ : -α / 2 < a₀) (j : ℕ) :
    IsSecondOrderSol α ω (fun t ↦ ω ^ 2 * bromwichKernel α ω a₀ j t)
      (bromwichKernel α ω a₀ (j + 1)) ∧
      bromwichKernel α ω a₀ (j + 1) 0 = 0 ∧
      derivWithin (bromwichKernel α ω a₀ (j + 1)) (Ici 0) 0 = 0 := by
  let d1 : ℝ → ℝ := fun t ↦
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 1 t y).re
  let d2 : ℝ → ℝ := fun t ↦
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 2 t y).re
  have hd1 : ∀ t : ℝ, HasDerivAt (bromwichKernel α ω a₀ (j + 1)) (d1 t) t :=
    hasDerivAt_bromwichKernel_succ hα0 hα ha₀ j
  have hd2 : ∀ t : ℝ, HasDerivAt d1 (d2 t) t := by
    intro t
    have hdC := (hasDerivAt_integral_bromwichDeriv hα0 hα ha₀
      (Nat.succ_le_succ (Nat.zero_le j)) (le_refl 1) t).const_mul (1 / (2 * (Real.pi : ℂ)))
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdC
  have hd1_eq : EqOn (derivWithin (bromwichKernel α ω a₀ (j + 1)) (Ici 0)) d1 (Ici 0) :=
    fun t ht ↦ (hd1 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hode_eq : ∀ t : ℝ,
      d2 t = ω ^ 2 * bromwichKernel α ω a₀ j t - α * d1 t -
        ω ^ 2 * bromwichKernel α ω a₀ (j + 1) t := by
    intro t
    have hi0 := integrable_bromwichDerivIntegrand hα0 hα ha₀
      (k := j + 1) (p := 0) (Or.inl rfl) t
    have hi1 := integrable_bromwichDerivIntegrand hα0 hα ha₀
      (k := j + 1) (p := 1) (Or.inr ⟨Nat.succ_le_succ (Nat.zero_le j), by omega⟩) t
    have hi2 := integrable_bromwichDerivIntegrand hα0 hα ha₀
      (k := j + 1) (p := 2) (Or.inr ⟨Nat.succ_le_succ (Nat.zero_le j), by omega⟩) t
    have hpoint : ∀ y : ℝ,
        bromwichDerivIntegrand α ω a₀ (j + 1) 2 t y +
          (α : ℂ) * bromwichDerivIntegrand α ω a₀ (j + 1) 1 t y +
          (ω ^ 2 : ℂ) * bromwichDerivIntegrand α ω a₀ (j + 1) 0 t y =
        (ω ^ 2 : ℂ) * bromwichDerivIntegrand α ω a₀ j 0 t y := by
      intro y
      let z : ℂ := (a₀ : ℂ) + I * (y : ℂ)
      have hP : charPolyC α ω z ≠ 0 := charPolyC_ne_zero hα0 hα (by simp [z, ha₀])
      have hφ : resolventPhi α ω z ^ (j + 1) =
          resolventPhi α ω z ^ j * ((ω ^ 2 : ℂ) / charPolyC α ω z) := by
        rw [pow_succ, resolventPhi_eq_div_charPolyC]
      dsimp only [bromwichDerivIntegrand]
      change z ^ 2 * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ (j + 1) / charPolyC α ω z +
        (α : ℂ) * (z ^ 1 * Complex.exp ((t : ℂ) * z) *
          resolventPhi α ω z ^ (j + 1) / charPolyC α ω z) +
        (ω ^ 2 : ℂ) * (z ^ 0 * Complex.exp ((t : ℂ) * z) *
          resolventPhi α ω z ^ (j + 1) / charPolyC α ω z) =
        (ω ^ 2 : ℂ) * (z ^ 0 * Complex.exp ((t : ℂ) * z) *
          resolventPhi α ω z ^ j / charPolyC α ω z)
      rw [hφ]
      calc _ = ((z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) / charPolyC α ω z) *
              ((ω ^ 2 : ℂ) * (z ^ 0 * Complex.exp ((t : ℂ) * z) *
                resolventPhi α ω z ^ j / charPolyC α ω z)) := by ring
        _ = (charPolyC α ω z / charPolyC α ω z) *
              ((ω ^ 2 : ℂ) * (z ^ 0 * Complex.exp ((t : ℂ) * z) *
                resolventPhi α ω z ^ j / charPolyC α ω z)) := by rw [← charPolyC_apply]
        _ = _ := by rw [div_self hP, one_mul]
    have hint_comb :
        (∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 2 t y) +
          (α : ℂ) * (∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 1 t y) +
          (ω ^ 2 : ℂ) * (∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 0 t y) =
        (ω ^ 2 : ℂ) * (∫ y : ℝ, bromwichDerivIntegrand α ω a₀ j 0 t y) := by
      have hi12 : Integrable (fun y ↦ bromwichDerivIntegrand α ω a₀ (j + 1) 2 t y +
          (α : ℂ) * bromwichDerivIntegrand α ω a₀ (j + 1) 1 t y) volume :=
        hi2.add (hi1.const_mul _)
      rw [← integral_const_mul (α : ℂ), ← integral_const_mul (ω ^ 2 : ℂ)
          (bromwichDerivIntegrand α ω a₀ (j + 1) 0 t),
        ← integral_add hi2 (hi1.const_mul _),
        ← integral_add hi12 (hi0.const_mul _),
        ← integral_const_mul (ω ^ 2 : ℂ)]
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    have h0_eq : ∀ m : ℕ,
        (∫ y : ℝ, Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
          resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ m /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))) =
        ∫ y : ℝ, bromwichDerivIntegrand α ω a₀ m 0 t y := by
      intro m; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [bromwichDerivIntegrand, pow_zero, one_mul]
    have hsumC :
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 2 t y) +
          ((α : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
            ∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 1 t y)) +
          (((ω ^ 2 : ℝ) : ℂ) * bromwichKernelC α ω a₀ (j + 1) t) =
        ((ω ^ 2 : ℝ) : ℂ) * bromwichKernelC α ω a₀ j t := by
      rw [bromwichKernelC_apply, bromwichKernelC_apply, h0_eq (j + 1), h0_eq j,
        Complex.ofReal_pow]
      linear_combination (1 / (2 * (Real.pi : ℂ))) * hint_comb
    have hmul_re : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w).re = r * w.re := fun r w ↦ by
      simp [Complex.mul_re]
    have hre := congrArg Complex.re hsumC
    simp only [Complex.add_re, hmul_re] at hre
    dsimp only [d1, d2, bromwichKernel] at hre ⊢
    linarith
  refine ⟨isSecondOrderSol_def.mpr fun t ht ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hd1_eq ht]; exact (hd1 t).hasDerivWithinAt
  · rw [hd1_eq ht, ← hode_eq t]
    exact (hd2 t).hasDerivWithinAt.congr hd1_eq (hd1_eq ht)
  · have h0 := integral_line_pow_div_charPolyC_eq_zero hα0 hα ha₀
      (Nat.succ_le_succ (Nat.zero_le j)) (Nat.zero_le 1)
    have hrew : bromwichKernelC α ω a₀ (j + 1) 0 =
        (1 / (2 * (Real.pi : ℂ))) * ((ω ^ 2 : ℂ) ^ (j + 1) *
          ∫ y : ℝ, ((a₀ : ℂ) + I * (y : ℂ)) ^ 0 /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ (j + 2)) := by
      rw [bromwichKernelC_apply]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, pow_zero,
        resolventPhi_eq_div_charPolyC, div_pow, pow_succ]
      ring
    rw [bromwichKernel, hrew, h0, mul_zero, mul_zero, Complex.zero_re]
  · rw [hd1_eq self_mem_Ici]
    have h1 := integral_line_pow_div_charPolyC_eq_zero hα0 hα ha₀
      (Nat.succ_le_succ (Nat.zero_le j)) (le_refl 1)
    have hrew : (∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 1 0 y) =
        (ω ^ 2 : ℂ) ^ (j + 1) *
          ∫ y : ℝ, ((a₀ : ℂ) + I * (y : ℂ)) ^ 1 /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ (j + 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [bromwichDerivIntegrand]
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        resolventPhi_eq_div_charPolyC, div_pow, pow_succ]
      ring
    dsimp only [d1]
    rw [hrew, h1, mul_zero, mul_zero, Complex.zero_re]

/-! ### Main Velocity-Perturbation Bromwich Theorems -/

/-- Exact vertical-line Bromwich integral representation (real form) for a single-particle velocity
perturbation in the underdamped regime `0 ≤ α < 2ω`. -/
theorem velPerturb_eq_bromwich_real {α ω a₀ ε : ℝ} {q : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (ha₀ : -α / 2 < a₀)
    (hq : IsAuxiliarySolution α ω q)
    (hq0 : ∀ t, 0 ≤ t → q 0 t = 0)
    (hq_init : ∀ m, 1 ≤ m → q m 0 = 0)
    (hv1 : derivWithin (q 1) (Ici 0) 0 = ε)
    (hvm : ∀ m, 2 ≤ m → derivWithin (q m) (Ici 0) 0 = 0)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    q (k + 1) t = ε * bromwichKernel α ω a₀ k t := by
  have hq' := isAuxiliarySolution_def.mp hq
  induction k generalizing t with
  | zero =>
    have hsol1 : IsSecondOrderSol α ω (fun _ ↦ 0) (q 1) := by
      refine isSecondOrderSol_def.mpr fun s hs ↦ ?_
      have h := isSecondOrderSol_def.mp (hq' 1 (le_refl 1)) s hs
      simpa [hq0 s hs] using h
    have hduh := underdampedDuhamel_eq hα0 hα continuousOn_const hsol1 ht
    rw [hq_init 1 (le_refl 1), hv1, underdampedDuhamel_integral_eq continuousOn_const ht] at hduh
    have hq1_val : q 1 t = ε * ((1 / underdampedTau α ω) * Real.exp (-(α / 2) * t) *
        Real.sin (underdampedTau α ω * t)) := by
      rw [hduh]
      simp only [zero_mul, mul_zero, add_zero, intervalIntegral.integral_zero]
      ring
    have hb0 := congrArg Complex.re (bromwichKernelC_zero_eq hα0 hα ha₀ ht)
    simp only [Complex.ofReal_re] at hb0
    rw [hq1_val, bromwichKernel, hb0]
  | succ j ih =>
    have hsol_q : IsSecondOrderSol α ω
        (fun s ↦ ω ^ 2 * (ε * bromwichKernel α ω a₀ j s)) (q (j + 2)) := by
      refine isSecondOrderSol_def.mpr fun s hs ↦ ?_
      have h := isSecondOrderSol_def.mp (hq' (j + 2) (by omega)) s hs
      rw [show j + 2 - 1 = j + 1 from rfl, ih hs] at h
      exact h
    obtain ⟨hsol_B, hB0, hBv0⟩ := bromwichKernel_succ_isSecondOrderSol hα0 hα ha₀ j
    have hsol_εB : IsSecondOrderSol α ω
        (fun s ↦ ω ^ 2 * (ε * bromwichKernel α ω a₀ j s))
        (fun s ↦ ε * bromwichKernel α ω a₀ (j + 1) s) := by
      have hB' := isSecondOrderSol_def.mp hsol_B
      have hd_eq : EqOn (derivWithin (fun s ↦ ε * bromwichKernel α ω a₀ (j + 1) s) (Ici 0))
          (fun s ↦ ε * derivWithin (bromwichKernel α ω a₀ (j + 1)) (Ici 0) s) (Ici 0) :=
        fun s hs ↦ ((hB' s hs).1.const_mul ε).derivWithin (uniqueDiffOn_Ici 0 s hs)
      refine isSecondOrderSol_def.mpr fun s hs ↦ ⟨?_, ?_⟩
      · rw [hd_eq hs]; exact (hB' s hs).1.const_mul ε
      · have h2 := ((hB' s hs).2.const_mul ε).congr hd_eq (hd_eq hs)
        convert h2 using 1; rw [hd_eq hs]; ring
    have hic0 : q (j + 2) 0 = (fun s ↦ ε * bromwichKernel α ω a₀ (j + 1) s) 0 := by
      dsimp only
      rw [hq_init (j + 2) (by omega), hB0, mul_zero]
    have hic1 : derivWithin (q (j + 2)) (Ici 0) 0 =
        derivWithin (fun s ↦ ε * bromwichKernel α ω a₀ (j + 1) s) (Ici 0) 0 := by
      have hd0 : derivWithin (fun s ↦ ε * bromwichKernel α ω a₀ (j + 1) s) (Ici 0) 0 =
          ε * derivWithin (bromwichKernel α ω a₀ (j + 1)) (Ici 0) 0 :=
        (((isSecondOrderSol_def.mp hsol_B 0 le_rfl).1).const_mul ε).derivWithin
          (uniqueDiffOn_Ici 0 0 le_rfl)
      rw [hvm (j + 2) (by omega), hd0, hBv0, mul_zero]
    exact (secondOrderSol_unique hsol_q hsol_εB hic0 hic1 t ht).1

/-- Exact vertical-line Bromwich integral representation (complex form) for a single-particle
velocity perturbation in the underdamped regime `0 ≤ α < 2ω`. -/
theorem velPerturb_eq_bromwich {α ω a₀ ε : ℝ} {q : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (ha₀ : -α / 2 < a₀)
    (hq : IsAuxiliarySolution α ω q)
    (hq0 : ∀ t, 0 ≤ t → q 0 t = 0)
    (hq_init : ∀ m, 1 ≤ m → q m 0 = 0)
    (hv1 : derivWithin (q 1) (Ici 0) 0 = ε)
    (hvm : ∀ m, 2 ≤ m → derivWithin (q m) (Ici 0) 0 = 0)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((q (k + 1) t : ℝ) : ℂ) = (ε : ℂ) * bromwichKernelC α ω a₀ k t := by
  rw [velPerturb_eq_bromwich_real hα0 hα ha₀ hq hq0 hq_init hv1 hvm k ht,
    Complex.ofReal_mul, ofReal_bromwichKernel]

/-- Saddle-action integral representation along rays `t = μ k` (`μ ≥ 0`) for a velocity
perturbation. -/
theorem velPerturb_eq_saddleIntegral {α ω a₀ ε μ : ℝ} {q : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (ha₀ : -α / 2 < a₀) (hμ : 0 ≤ μ)
    (hq : IsAuxiliarySolution α ω q)
    (hq0 : ∀ t, 0 ≤ t → q 0 t = 0)
    (hq_init : ∀ m, 1 ≤ m → q m 0 = 0)
    (hv1 : derivWithin (q 1) (Ici 0) 0 = ε)
    (hvm : ∀ m, 2 ≤ m → derivWithin (q m) (Ici 0) 0 = 0)
    (k : ℕ) :
    ((q (k + 1) (μ * (k : ℝ)) : ℝ) : ℂ) =
      ((ε : ℂ) / (2 * Real.pi)) *
        ∫ y : ℝ, (charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)))⁻¹ *
          Complex.exp ((k : ℂ) * saddleAction α ω μ ((a₀ : ℂ) + I * (y : ℂ))) := by
  have ht : 0 ≤ μ * (k : ℝ) := mul_nonneg hμ (Nat.cast_nonneg k)
  rw [velPerturb_eq_bromwich hα0 hα ha₀ hq hq0 hq_init hv1 hvm k ht, bromwichKernelC_apply,
    ← mul_assoc, mul_one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hz : -α / 2 < ((a₀ : ℂ) + I * (y : ℂ)).re := by simp [ha₀]
  rw [cexp_mul_saddleAction hα0 hα hz k]
  push_cast
  ring

private lemma resolventPhi_sub_step {α ω : ℝ} {z : ℂ} (hω : (ω : ℂ) ≠ 0)
    (hP : charPolyC α ω z ≠ 0) :
    (1 - resolventPhi α ω z) / charPolyC α ω z =
      ((z ^ 2 + (α : ℂ) * z) / ((ω ^ 2 : ℂ) * charPolyC α ω z)) * resolventPhi α ω z := by
  rw [resolventPhi_eq_div_charPolyC]
  field_simp [hω, hP]
  rw [charPolyC_apply]
  ring

/-- Spacing-difference saddle-action integral representation `q_k(μ k) - q_{k+1}(μ k)` (`k ≥ 1`,
`μ ≥ 0`) for a velocity perturbation. -/
theorem velPerturb_sub_eq_saddleIntegral {α ω a₀ ε μ : ℝ} {q : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (ha₀ : -α / 2 < a₀) (hμ : 0 ≤ μ)
    (hq : IsAuxiliarySolution α ω q)
    (hq0 : ∀ t, 0 ≤ t → q 0 t = 0)
    (hq_init : ∀ m, 1 ≤ m → q m 0 = 0)
    (hv1 : derivWithin (q 1) (Ici 0) 0 = ε)
    (hvm : ∀ m, 2 ≤ m → derivWithin (q m) (Ici 0) 0 = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ((q k (μ * (k : ℝ)) - q (k + 1) (μ * (k : ℝ)) : ℝ) : ℂ) =
      ((ε : ℂ) / (2 * Real.pi)) *
        ∫ y : ℝ,
          ((((a₀ : ℂ) + I * (y : ℂ)) ^ 2 + (α : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) /
            ((ω ^ 2 : ℂ) * charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)))) *
          Complex.exp ((k : ℂ) * saddleAction α ω μ ((a₀ : ℂ) + I * (y : ℂ))) := by
  have hω : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have ht : 0 ≤ μ * (k : ℝ) := mul_nonneg hμ (Nat.cast_nonneg k)
  have hqk : ((q k (μ * (k : ℝ)) : ℝ) : ℂ) =
      (ε : ℂ) * bromwichKernelC α ω a₀ (k - 1) (μ * (k : ℝ)) := by
    have := velPerturb_eq_bromwich hα0 hα ha₀ hq hq0 hq_init hv1 hvm (k - 1) ht
    rwa [Nat.sub_add_cancel hk] at this
  have hqk1 := velPerturb_eq_bromwich hα0 hα ha₀ hq hq0 hq_init hv1 hvm k ht
  rw [Complex.ofReal_sub, hqk, hqk1, bromwichKernelC_apply, bromwichKernelC_apply]
  have hi_prev := integrable_bromwichIntegrand hα0 hα ha₀ (k - 1) (μ * (k : ℝ))
  have hi_curr := integrable_bromwichIntegrand hα0 hα ha₀ k (μ * (k : ℝ))
  have hsub_outer :
      (ε : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
        Complex.exp (((μ * (k : ℝ) : ℝ) : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
          resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ (k - 1) /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))) -
      (ε : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
        Complex.exp (((μ * (k : ℝ) : ℝ) : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
          resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))) =
      ((ε : ℂ) / (2 * (Real.pi : ℂ))) *
        ((∫ y : ℝ, Complex.exp (((μ * (k : ℝ) : ℝ) : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
            resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ (k - 1) /
              charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))) -
         (∫ y : ℝ, Complex.exp (((μ * (k : ℝ) : ℝ) : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
            resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k /
              charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)))) := by ring
  rw [hsub_outer, ← integral_sub hi_prev hi_curr]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  let z : ℂ := (a₀ : ℂ) + I * (y : ℂ)
  have hz : -α / 2 < z.re := by simp [z, ha₀]
  have hP : charPolyC α ω z ≠ 0 := charPolyC_ne_zero hα0 hα hz
  have hk_pow : resolventPhi α ω z ^ k = resolventPhi α ω z ^ (k - 1) * resolventPhi α ω z := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hstep := resolventPhi_sub_step hω hP
  rw [cexp_mul_saddleAction hα0 hα hz k]
  change Complex.exp (((μ * (k : ℝ) : ℝ) : ℂ) * z) *
        resolventPhi α ω z ^ (k - 1) / charPolyC α ω z -
      Complex.exp (((μ * (k : ℝ) : ℝ) : ℂ) * z) * resolventPhi α ω z ^ k / charPolyC α ω z =
    ((z ^ 2 + (α : ℂ) * z) / ((ω ^ 2 : ℂ) * charPolyC α ω z)) *
      (Complex.exp ((k : ℂ) * (μ : ℂ) * z) * resolventPhi α ω z ^ k)
  have hmk : ((μ * (k : ℝ) : ℝ) : ℂ) * z = (k : ℂ) * (μ : ℂ) * z := by push_cast; ring
  rw [hmk, hk_pow]
  calc Complex.exp ((k : ℂ) * (μ : ℂ) * z) * resolventPhi α ω z ^ (k - 1) / charPolyC α ω z -
        Complex.exp ((k : ℂ) * (μ : ℂ) * z) *
          (resolventPhi α ω z ^ (k - 1) * resolventPhi α ω z) / charPolyC α ω z
      = Complex.exp ((k : ℂ) * (μ : ℂ) * z) * resolventPhi α ω z ^ (k - 1) *
          ((1 - resolventPhi α ω z) / charPolyC α ω z) := by ring
    _ = Complex.exp ((k : ℂ) * (μ : ℂ) * z) * resolventPhi α ω z ^ (k - 1) *
          (((z ^ 2 + (α : ℂ) * z) / ((ω ^ 2 : ℂ) * charPolyC α ω z)) *
            resolventPhi α ω z) := by rw [hstep]
    _ = _ := by ring

/-! ### Position-Perturbation Bromwich Representations -/

/-- Exact vertical-line Bromwich integral representation for a single-particle position
perturbation (`q_1(0) = ε₁, q_1'(0) = 0`) for all `k ≥ 1` and `t ≥ 0`. -/
theorem posPerturb_eq_bromwich {α ω a₀ ε₁ : ℝ} {q : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (ha₀ : -α / 2 < a₀)
    (hq : IsAuxiliarySolution α ω q)
    (hq0 : ∀ t, 0 ≤ t → q 0 t = 0)
    (hq1 : q 1 0 = ε₁)
    (hqm : ∀ m, 2 ≤ m → q m 0 = 0)
    (hv_init : ∀ m, 1 ≤ m → derivWithin (q m) (Ici 0) 0 = 0)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ((q (k + 1) t : ℝ) : ℂ) =
      ((ε₁ : ℂ) / (2 * Real.pi)) *
        ∫ y : ℝ,
          (((α : ℂ) + ((a₀ : ℂ) + I * (y : ℂ))) /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))) *
          Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
          resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ k := by
  have hω : 0 < ω := by linarith
  obtain ⟨v, hv0, hv_aux, hv_ic⟩ := exists_isAuxiliarySolution hα0 hω
    (x₀ := fun _ ↦ 0) continuousOn_const (fun _ ↦ 0) (fun m ↦ if m = 1 then 1 else 0)
  have hv_aux' := isAuxiliarySolution_def.mp hv_aux
  have hv_pos0 : ∀ m, 1 ≤ m → v m 0 = 0 := fun m hm ↦ (hv_ic m hm).1
  have hv_vel1 : derivWithin (v 1) (Ici 0) 0 = 1 := by simpa using (hv_ic 1 (le_refl 1)).2
  have hv_velm : ∀ m, 2 ≤ m → derivWithin (v m) (Ici 0) 0 = 0 := by
    intro m hm; have hne : m ≠ 1 := by omega
    simpa [hne] using (hv_ic m (by omega)).2
  let w : ℕ → ℝ → ℝ := fun m s ↦
    if m = 0 then 0 else ε₁ * (derivWithin (v m) (Ici 0) s + α * v m s)
  have hw_deriv1 : ∀ m, 1 ≤ m → ∀ s, 0 ≤ s →
      HasDerivWithinAt (w m) (ε₁ * ω ^ 2 * (v (m - 1) s - v m s)) (Ici 0) s := by
    intro m hm s hs
    have hm0 : m ≠ 0 := by omega
    have hw_eq : w m = fun r ↦ ε₁ * (derivWithin (v m) (Ici 0) r + α * v m r) := by
      ext r; simp [w, hm0]
    rw [hw_eq]
    have hvm_sol := isSecondOrderSol_def.mp (hv_aux' m hm) s hs
    convert (hvm_sol.2.add (hvm_sol.1.const_mul α)).const_mul ε₁ using 1
    ring
  have hw_deriv_eq : ∀ m, 1 ≤ m →
      EqOn (derivWithin (w m) (Ici 0)) (fun s ↦ ε₁ * ω ^ 2 * (v (m - 1) s - v m s)) (Ici 0) :=
    fun m hm s hs ↦ (hw_deriv1 m hm s hs).derivWithin (uniqueDiffOn_Ici 0 s hs)
  have hw_aux : IsAuxiliarySolution α ω w := by
    refine isAuxiliarySolution_def.mpr fun m hm ↦ isSecondOrderSol_def.mpr fun s hs ↦ ⟨?_, ?_⟩
    · rw [hw_deriv_eq m hm hs]; exact hw_deriv1 m hm s hs
    · have hv_prev_d : HasDerivWithinAt (v (m - 1))
          (if m = 1 then 0 else derivWithin (v (m - 1)) (Ici 0) s) (Ici 0) s := by
        by_cases hm1 : m = 1
        · subst hm1; simp only [Nat.sub_self, ↓reduceIte, hv0]
          exact hasDerivWithinAt_const s (Ici 0) 0
        · simp only [hm1, ↓reduceIte]
          exact (isSecondOrderSol_def.mp (hv_aux' (m - 1) (by omega)) s hs).1
      have hvm_d := (isSecondOrderSol_def.mp (hv_aux' m hm) s hs).1
      have h2 := ((hv_prev_d.sub hvm_d).const_mul (ε₁ * ω ^ 2)).congr
        (hw_deriv_eq m hm) (hw_deriv_eq m hm hs)
      convert h2 using 1
      rw [hw_deriv_eq m hm hs]
      by_cases hm1 : m = 1
      · subst hm1; simp only [w, Nat.sub_self, ↓reduceIte, one_ne_zero, hv0]; ring
      · have hm1_ne0 : m - 1 ≠ 0 := by omega
        have hm_ne0 : m ≠ 0 := by omega
        simp only [w, hm1, hm1_ne0, hm_ne0, ↓reduceIte]; ring
  have hqw : ∀ m s, 0 ≤ s → q m s = w m s := by
    refine auxiliarySolution_unique hq hw_aux (fun s hs ↦ ?_) (fun m hm ↦ ⟨?_, ?_⟩)
    · simp [w, hq0 s hs]
    · by_cases hm1 : m = 1
      · subst hm1; simp [w, hq1, hv_vel1, hv_pos0 1 (le_refl 1)]
      · have hm0 : m ≠ 0 := by omega
        simp [w, hm0, hqm m (by omega), hv_velm m (by omega), hv_pos0 m hm]
    · rw [hv_init m hm, hw_deriv_eq m hm self_mem_Ici]
      by_cases hm1 : m = 1
      · subst hm1; simp [hv0, hv_pos0 1 (le_refl 1)]
      · simp [hv_pos0 (m - 1) (by omega), hv_pos0 m hm]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one] at hj
  subst hj
  have hv_eq_B : EqOn (v (j + 2)) (bromwichKernel α ω a₀ (j + 1)) (Ici 0) := by
    intro s hs
    have hv0_s : ∀ r, 0 ≤ r → v 0 r = 0 := fun r _ ↦ by simp [hv0]
    exact velPerturb_eq_bromwich_real hα0 hα ha₀ hv_aux hv0_s hv_pos0 hv_vel1 hv_velm (j + 1) hs
      |>.trans (one_mul _)
  have hB_d := (hasDerivAt_bromwichKernel_succ hα0 hα ha₀ j t).hasDerivWithinAt (s := Ici 0)
  have hdv_val : derivWithin (v (j + 2)) (Ici 0) t =
      (((1 / (2 * Real.pi)) * ∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 1 t y).re) :=
    (hB_d.congr hv_eq_B (hv_eq_B ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hq_val : q (j + 2) t = ε₁ * (derivWithin (v (j + 2)) (Ici 0) t + α * v (j + 2) t) := by
    simpa [w] using hqw (j + 2) t ht
  let dC : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 1 t y
  have hdC_im : dC.im = 0 := by
    let G : ℝ → ℂ := bromwichDerivIntegrand α ω a₀ (j + 1) 1 t
    have hG_neg : ∀ y : ℝ, G (-y) = starRingEnd ℂ (G y) := by
      intro y
      have hz : (a₀ : ℂ) + I * ((-y : ℝ) : ℂ) = starRingEnd ℂ ((a₀ : ℂ) + I * (y : ℂ)) := by
        simp [mul_neg]
      dsimp only [G, bromwichDerivIntegrand]
      rw [hz, map_div₀, map_mul, map_mul, map_pow, map_pow, ← Complex.exp_conj,
        resolventPhi_conj, charPolyC_conj]
      congr 4; simp
    have hint : ∫ y : ℝ, G y = starRingEnd ℂ (∫ y : ℝ, G y) := by
      calc ∫ y : ℝ, G y = ∫ y : ℝ, G (-y) := (MeasureTheory.integral_neg_eq_self G volume).symm
        _ = ∫ y : ℝ, starRingEnd ℂ (G y) := by simp_rw [hG_neg]
        _ = starRingEnd ℂ (∫ y : ℝ, G y) := integral_conj
    have hconj : starRingEnd ℂ dC = dC := by
      change starRingEnd ℂ ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, G y) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, G y
      rw [map_mul, ← hint]
      simp [map_ofNat]
    exact Complex.conj_eq_iff_im.mp hconj
  have hdC_coe : ((dC.re : ℝ) : ℂ) = dC := by
    apply Complex.ext
    · rfl
    · simpa using hdC_im.symm
  rw [hq_val, hv_eq_B ht, hdv_val]
  push_cast
  change (ε₁ : ℂ) * (((dC.re : ℝ) : ℂ) + (α : ℂ) * (bromwichKernel α ω a₀ (j + 1) t : ℂ)) = _
  rw [hdC_coe, ofReal_bromwichKernel]
  dsimp only [dC, bromwichKernelC]
  have hi1 := integrable_bromwichDerivIntegrand hα0 hα ha₀
    (k := j + 1) (p := 1) (Or.inr ⟨Nat.succ_le_succ (Nat.zero_le j), by omega⟩) t
  have hi0 := integrable_bromwichIntegrand hα0 hα ha₀ (j + 1) t
  have hlin : (ε₁ : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
        (∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 1 t y) +
      (α : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
          resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ (j + 1) /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)))) =
      ((ε₁ : ℂ) / (2 * (Real.pi : ℂ))) *
        ((∫ y : ℝ, bromwichDerivIntegrand α ω a₀ (j + 1) 1 t y) +
         (α : ℂ) * (∫ y : ℝ, Complex.exp ((t : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
            resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ (j + 1) /
              charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)))) := by ring
  rw [hlin, ← integral_const_mul, ← integral_add hi1 (hi0.const_mul _)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [bromwichDerivIntegrand, pow_one]
  ring

/-- Saddle-action integral representation along rays `t = μ k` (`k ≥ 1`, `μ ≥ 0`) for a position
perturbation (`q_1(0) = ε₁, q_1'(0) = 0`). -/
theorem posPerturb_eq_saddleIntegral {α ω a₀ ε₁ μ : ℝ} {q : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (ha₀ : -α / 2 < a₀) (hμ : 0 ≤ μ)
    (hq : IsAuxiliarySolution α ω q)
    (hq0 : ∀ t, 0 ≤ t → q 0 t = 0)
    (hq1 : q 1 0 = ε₁)
    (hqm : ∀ m, 2 ≤ m → q m 0 = 0)
    (hv_init : ∀ m, 1 ≤ m → derivWithin (q m) (Ici 0) 0 = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ((q (k + 1) (μ * (k : ℝ)) : ℝ) : ℂ) =
      ((ε₁ : ℂ) / (2 * Real.pi)) *
        ∫ y : ℝ,
          (((α : ℂ) + ((a₀ : ℂ) + I * (y : ℂ))) /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))) *
          Complex.exp ((k : ℂ) * saddleAction α ω μ ((a₀ : ℂ) + I * (y : ℂ))) := by
  have ht : 0 ≤ μ * (k : ℝ) := mul_nonneg hμ (Nat.cast_nonneg k)
  rw [posPerturb_eq_bromwich hα0 hα ha₀ hq hq0 hq1 hqm hv_init hk ht]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hz : -α / 2 < ((a₀ : ℂ) + I * (y : ℂ)).re := by simp [ha₀]
  rw [cexp_mul_saddleAction hα0 hα hz k]
  push_cast
  ring

/-- Spacing-difference saddle-action integral representation `q_k(μ k) - q_{k+1}(μ k)` (`k ≥ 2`,
`μ ≥ 0`) for a position perturbation (`q_1(0) = ε₁, q_1'(0) = 0`). -/
theorem posPerturb_sub_eq_saddleIntegral {α ω a₀ ε₁ μ : ℝ} {q : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (ha₀ : -α / 2 < a₀) (hμ : 0 ≤ μ)
    (hq : IsAuxiliarySolution α ω q)
    (hq0 : ∀ t, 0 ≤ t → q 0 t = 0)
    (hq1 : q 1 0 = ε₁)
    (hqm : ∀ m, 2 ≤ m → q m 0 = 0)
    (hv_init : ∀ m, 1 ≤ m → derivWithin (q m) (Ici 0) 0 = 0)
    {k : ℕ} (hk : 2 ≤ k) :
    ((q k (μ * (k : ℝ)) - q (k + 1) (μ * (k : ℝ)) : ℝ) : ℂ) =
      ((ε₁ : ℂ) / (2 * Real.pi)) *
        ∫ y : ℝ,
          ((((α : ℂ) + ((a₀ : ℂ) + I * (y : ℂ))) *
            (((a₀ : ℂ) + I * (y : ℂ)) ^ 2 + (α : ℂ) * ((a₀ : ℂ) + I * (y : ℂ)))) /
            ((ω ^ 2 : ℂ) * charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ)))) *
          Complex.exp ((k : ℂ) * saddleAction α ω μ ((a₀ : ℂ) + I * (y : ℂ))) := by
  have hω : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have ht : 0 ≤ μ * (k : ℝ) := mul_nonneg hμ (Nat.cast_nonneg k)
  have hk1 : 1 ≤ k - 1 := by omega
  have hqk : ((q k (μ * (k : ℝ)) : ℝ) : ℂ) =
      ((ε₁ : ℂ) / (2 * Real.pi)) *
        ∫ y : ℝ,
          (((α : ℂ) + ((a₀ : ℂ) + I * (y : ℂ))) /
            charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))) *
          Complex.exp (((μ * (k : ℝ) : ℝ) : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
          resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ (k - 1) := by
    have := posPerturb_eq_bromwich hα0 hα ha₀ hq hq0 hq1 hqm hv_init hk1 ht
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
  have hqk1 := posPerturb_eq_bromwich hα0 hα ha₀ hq hq0 hq1 hqm hv_init (by omega : 1 ≤ k) ht
  have hint_pos : ∀ m : ℕ, 1 ≤ m →
      Integrable (fun y : ℝ ↦
        (((α : ℂ) + ((a₀ : ℂ) + I * (y : ℂ))) /
          charPolyC α ω ((a₀ : ℂ) + I * (y : ℂ))) *
        Complex.exp (((μ * (k : ℝ) : ℝ) : ℂ) * ((a₀ : ℂ) + I * (y : ℂ))) *
        resolventPhi α ω ((a₀ : ℂ) + I * (y : ℂ)) ^ m) volume := by
    intro m hm
    have hi1 := integrable_bromwichDerivIntegrand hα0 hα ha₀
      (k := m) (p := 1) (Or.inr ⟨hm, by omega⟩) (μ * (k : ℝ))
    have hi0 := integrable_bromwichIntegrand hα0 hα ha₀ m (μ * (k : ℝ))
    refine (hi1.add (hi0.const_mul (α : ℂ))).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, bromwichDerivIntegrand, pow_one]
    ring
  rw [Complex.ofReal_sub, hqk, hqk1, ← mul_sub,
    ← integral_sub (hint_pos (k - 1) hk1) (hint_pos k (by omega))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  let z : ℂ := (a₀ : ℂ) + I * (y : ℂ)
  have hz : -α / 2 < z.re := by simp [z, ha₀]
  have hP : charPolyC α ω z ≠ 0 := charPolyC_ne_zero hα0 hα hz
  have hk_pow : resolventPhi α ω z ^ k = resolventPhi α ω z ^ (k - 1) * resolventPhi α ω z := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
  have hstep := resolventPhi_sub_step hω hP
  rw [cexp_mul_saddleAction hα0 hα hz k]
  change (((α : ℂ) + z) / charPolyC α ω z) *
        Complex.exp (((μ * (k : ℝ) : ℝ) : ℂ) * z) * resolventPhi α ω z ^ (k - 1) -
      (((α : ℂ) + z) / charPolyC α ω z) *
        Complex.exp (((μ * (k : ℝ) : ℝ) : ℂ) * z) * resolventPhi α ω z ^ k =
    ((((α : ℂ) + z) * (z ^ 2 + (α : ℂ) * z)) / ((ω ^ 2 : ℂ) * charPolyC α ω z)) *
      (Complex.exp ((k : ℂ) * (μ : ℂ) * z) * resolventPhi α ω z ^ k)
  have hmk : ((μ * (k : ℝ) : ℝ) : ℂ) * z = (k : ℂ) * (μ : ℂ) * z := by push_cast; ring
  rw [hmk, hk_pow]
  calc (((α : ℂ) + z) / charPolyC α ω z) *
        Complex.exp ((k : ℂ) * (μ : ℂ) * z) * resolventPhi α ω z ^ (k - 1) -
      (((α : ℂ) + z) / charPolyC α ω z) *
        Complex.exp ((k : ℂ) * (μ : ℂ) * z) *
        (resolventPhi α ω z ^ (k - 1) * resolventPhi α ω z)
      = ((α : ℂ) + z) * Complex.exp ((k : ℂ) * (μ : ℂ) * z) *
          resolventPhi α ω z ^ (k - 1) * ((1 - resolventPhi α ω z) / charPolyC α ω z) := by ring
    _ = ((α : ℂ) + z) * Complex.exp ((k : ℂ) * (μ : ℂ) * z) *
          resolventPhi α ω z ^ (k - 1) *
          (((z ^ 2 + (α : ℂ) * z) / ((ω ^ 2 : ℂ) * charPolyC α ω z)) *
            resolventPhi α ω z) := by rw [hstep]
    _ = _ := by ring

end Papers.arxiv_1512_08185
