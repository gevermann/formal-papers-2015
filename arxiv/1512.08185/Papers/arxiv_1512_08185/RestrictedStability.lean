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

public import Papers.arxiv_1512_08185.Defs
public import Papers.arxiv_1512_08185.RestrictedContour
public import Papers.arxiv_1512_08185.RestrictedKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Stability in the Restricted Damping Band (`√2 ω ≤ α ≤ 2ω`)

This module derives sharp uniform-in-time and uniform-in-particle bounds on the contour kernels
`gammaKernel`, `gammaLinearTerm`, and `gammaForcingTerm` in the restricted stability band
`√2 ω ≤ α ≤ 2ω`, proving the key uniform bound (`norm_gammaKernel_zero_le`,
`norm_gammaKernel_comb_le`, `isAuxiliarySolution_restricted_bound`) with sharp constants
`6 / π < 2` and `1 + √2 / π < 2`, and formalizes Theorems 5 and 6.

## Main declarations

- `Papers.arxiv_1512_08185.norm_gammaKernel_zero_le`: sharp uniform bound `(1 + √2 / π) / ω` on
  `gammaKernel α ω m 0 t`.
- `Papers.arxiv_1512_08185.norm_gammaKernel_comb_le`: sharp uniform bound `6 / π` on
  `α * gammaKernel α ω m 0 t + gammaKernel α ω m 1 t`.
- `Papers.arxiv_1512_08185.norm_gammaLinearTerm_le`,
  `Papers.arxiv_1512_08185.norm_gammaForcingTerm_le`,
  `Papers.arxiv_1512_08185.isAuxiliarySolution_restricted_bound`: uniform `ℓ¹`/`L¹` amplitude
  bounds for `q_k(t)` (`k ≥ 1`, `t ≥ 0`).
- `Papers.arxiv_1512_08185.th_stability_4_tail`,
  `Papers.arxiv_1512_08185.th_stability_4_general`, `Papers.arxiv_1512_08185.th_stability_4`,
  `Papers.arxiv_1512_08185.th_stability_4_safety`,
  `Papers.arxiv_1512_08185.th_stability_4_tail_safety`: unconditional tail (`k ≥ 2`) bounds,
  leader-bounded global spacing bounds, and safety conditions for Theorem 5.
- `Papers.arxiv_1512_08185.th_stability_5`, `Papers.arxiv_1512_08185.th_stability_5_strict`,
  `Papers.arxiv_1512_08185.th_stability_5_safety`: global spacing stability and sharp strict
  bounds under positive perturbations for Theorem 6.

## Source correspondence

Corresponds to Section 2.1 (Theorem 5 on lines 456–480, Theorem 6 on lines 483–506) and
Section 3.4 (Lemma 3, Equation (32), and its contour proof on lines 823–930) of
`arXiv:1512.08185v1` (`main.tex`).

## Formalization Notes

- Lemma 3 (`main.tex:836`) omits `ω` on the lower bound (`\sqrt{2} ≤ α ≤ 2ω`); the intended
  condition `√2 * ω ≤ α` is used here (counterexample when `ω = 10, α = 2` is proved in
  `ErrataCounterexamples.lean`).
- Theorem 5 (`main.tex:456–474`) omits an `L^∞` bound on the leader perturbation
  `|z_0(t) - v t|`; without it, `r_1(t)` can violate `[(1 - 2η)a, (1 + 2η)a]` while all `k ≥ 2`
  remain unconditionally bounded (`th_stability_4_tail`). Adding the leader `L^∞` hypothesis
  yields `th_stability_4_general` and `th_stability_4`.
- Theorem 6 (`main.tex:483–501`) asserts strict bounds `(1 - η)d < I` and `S < (1 + η)d`, which
  fail when `θ = β = σ = 0` (`η = 0`, stationary flow). The non-strict bounds hold unconditionally
  (`th_stability_5`), and the strict inequalities hold whenever `0 < θ + β / (ω * d) + σ` via
  `max (6 / π) (1 + √2 / π) < 2` (`th_stability_5_strict`).
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory intervalIntegral Complex

/-! ### Sharp Contour Norm Bounds for `√2 ω ≤ α ≤ 2ω` -/

private lemma norm_gammaIntegral_le {α ω : ℝ} (hω : 0 < ω) {f : ℂ → ℂ} {gU gL gV : ℝ → ℝ}
    (hf : GammaCont α ω f)
    (hgU_int : IntervalIntegrable gU volume (gammaTheta α ω) (Real.pi + gammaTheta α ω))
    (hgL_int : IntervalIntegrable gL volume (Real.pi - gammaTheta α ω)
      (2 * Real.pi - gammaTheta α ω))
    (hgV_int : IntervalIntegrable gV volume (-2 * underdampedTau α ω) (2 * underdampedTau α ω))
    (hgU : ∀ θ ∈ Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω),
      ω * ‖f (zUpper α ω θ)‖ ≤ gU θ)
    (hgL : ∀ θ ∈ Set.Icc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω),
      ω * ‖f (zLower α ω θ)‖ ≤ gL θ)
    (hgV : ∀ y ∈ Set.Icc (-2 * underdampedTau α ω) (2 * underdampedTau α ω),
      ‖f (zVert y)‖ ≤ gV y) :
    ‖gammaIntegral α ω f‖ ≤
      (∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω), gU θ) +
      (∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω), gL θ) +
      (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), gV y) := by
  obtain ⟨hiU, hiL, hiV⟩ := gammaIntegral_pieces_integrable hf
  have h1 : gammaTheta α ω ≤ Real.pi + gammaTheta α ω := by linarith [Real.pi_pos]
  have h2 : Real.pi - gammaTheta α ω ≤ 2 * Real.pi - gammaTheta α ω := by linarith [Real.pi_pos]
  have h3 : -2 * underdampedTau α ω ≤ 2 * underdampedTau α ω := by
    linarith [underdampedTau_nonneg α ω]
  have hdz : ∀ θ : ℝ, ‖I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))‖ = ω := fun θ ↦ by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hω, show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hbU : ‖∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ)‖ ≤
      ∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω), gU θ := by
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm h1) ?_
    refine intervalIntegral.integral_mono_on h1 hiU.norm hgU_int fun θ hθ ↦ ?_
    rw [norm_mul, hdz θ]
    exact hgU θ hθ
  have hbL : ‖∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ)‖ ≤
      ∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω), gL θ := by
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm h2) ?_
    refine intervalIntegral.integral_mono_on h2 hiL.norm hgL_int fun θ hθ ↦ ?_
    rw [norm_mul, hdz θ]
    exact hgL θ hθ
  have hbV : ‖∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), I * f (zVert y)‖ ≤
      ∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), gV y := by
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm h3) ?_
    refine intervalIntegral.integral_mono_on h3 hiV.norm hgV_int fun y hy ↦ ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hgV y hy
  simp only [gammaIntegral_apply, ← gammaTheta_apply]
  exact le_trans (norm_add_le _ _)
    (add_le_add (le_trans (norm_add_le _ _) (add_le_add hbU hbL)) hbV)

/-- Sharp bound `‖gammaKernel α ω m 0 t‖ ≤ (1 + √2 / π) / ω` for `√2 ω ≤ α ≤ 2ω` and `t ≥ 0`.
-/
theorem norm_gammaKernel_zero_le {α ω : ℝ} (hω : 0 < ω) (hα_low : √2 * ω ≤ α)
    (hα_high : α ≤ 2 * ω) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖gammaKernel α ω m 0 t‖ ≤ (1 + √2 / Real.pi) / ω := by
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  let f : ℂ → ℂ := fun z ↦
    z ^ 0 * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ m / charPolyC α ω z
  have hf := gammaCont_kernel hα0 hω hα_high m 0 t
  have hnorm_pre : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hle : ‖gammaIntegral α ω f‖ ≤ (2 * Real.pi + 2 * √2) / ω := by
    have hU : ∀ θ ∈ Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω),
        ω * ‖f (zUpper α ω θ)‖ ≤ 1 / ω := by
      intro θ hθ
      rw [gammaTheta_apply] at hθ
      have hexp : ‖Complex.exp ((t : ℂ) * zUpper α ω θ)‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : ((t : ℂ) * zUpper α ω θ).re = t * (zUpper α ω θ).re := by simp
        rw [hre]
        exact mul_nonpos_of_nonneg_of_nonpos ht (zUpper_re_nonpos hα0 hω hα_high hθ)
      have hphi : ‖resolventPhi α ω (zUpper α ω θ) ^ m‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _)
          (norm_resolventPhi_zUpper_le_one hα0 hω hα_high hθ)
      have hP := norm_charPolyC_zUpper_ge hα0 hω hα_high hθ
      dsimp only [f]
      rw [pow_zero, one_mul, norm_div, norm_mul]
      calc ω * (‖Complex.exp ((t : ℂ) * zUpper α ω θ)‖ *
              ‖resolventPhi α ω (zUpper α ω θ) ^ m‖ / ‖charPolyC α ω (zUpper α ω θ)‖)
          ≤ ω * (1 * 1 / ω ^ 2) := by gcongr
        _ = 1 / ω := by field_simp [hω.ne']
    have hL : ∀ θ ∈ Set.Icc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω),
        ω * ‖f (zLower α ω θ)‖ ≤ 1 / ω := by
      intro θ hθ
      rw [gammaTheta_apply] at hθ
      have hexp : ‖Complex.exp ((t : ℂ) * zLower α ω θ)‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : ((t : ℂ) * zLower α ω θ).re = t * (zLower α ω θ).re := by simp
        rw [hre]
        exact mul_nonpos_of_nonneg_of_nonpos ht (zLower_re_nonpos hα0 hω hα_high hθ)
      have hphi : ‖resolventPhi α ω (zLower α ω θ) ^ m‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _)
          (norm_resolventPhi_zLower_le_one hα0 hω hα_high hθ)
      have hP := norm_charPolyC_zLower_ge hα0 hω hα_high hθ
      dsimp only [f]
      rw [pow_zero, one_mul, norm_div, norm_mul]
      calc ω * (‖Complex.exp ((t : ℂ) * zLower α ω θ)‖ *
              ‖resolventPhi α ω (zLower α ω θ) ^ m‖ / ‖charPolyC α ω (zLower α ω θ)‖)
          ≤ ω * (1 * 1 / ω ^ 2) := by gcongr
        _ = 1 / ω := by field_simp [hω.ne']
    have hV : ∀ y ∈ Set.Icc (-2 * underdampedTau α ω) (2 * underdampedTau α ω),
        ‖f (zVert y)‖ ≤ 1 / ω ^ 2 := by
      intro y _
      have hexp : ‖Complex.exp ((t : ℂ) * zVert y)‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp
      have hphi : ‖resolventPhi α ω (zVert y) ^ m‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _)
          (norm_resolventPhi_zVert_le_one hω hα_low y)
      have hP := norm_charPolyC_zVert_ge hω hα_low y
      dsimp only [f]
      rw [pow_zero, one_mul, norm_div, norm_mul]
      exact div_le_div₀ zero_le_one
        (by nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * zVert y)),
          norm_nonneg (resolventPhi α ω (zVert y) ^ m)]) (sq_pos_of_pos hω) hP
    have hgi := norm_gammaIntegral_le hω hf intervalIntegrable_const intervalIntegrable_const
      intervalIntegrable_const hU hL hV
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hgi
    have hr := underdampedTau_le_div_sqrt_two hω hα_low hα_high
    have hV_le : (2 * underdampedTau α ω - -2 * underdampedTau α ω) * (1 / ω ^ 2) ≤ 2 * √2 / ω := by
      have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (2 * underdampedTau α ω - -2 * underdampedTau α ω) * (1 / ω ^ 2)
          = 4 * underdampedTau α ω / ω ^ 2 := by ring
        _ ≤ 4 * (ω / √2) / ω ^ 2 := by gcongr
        _ = 2 * √2 / ω := by
            have hs2 : √2 ≠ 0 := by positivity
            field_simp [hω.ne', hs2]; nlinarith
    calc ‖gammaIntegral α ω f‖
        ≤ (Real.pi + gammaTheta α ω - gammaTheta α ω) * (1 / ω) +
            (2 * Real.pi - gammaTheta α ω - (Real.pi - gammaTheta α ω)) * (1 / ω) +
            (2 * underdampedTau α ω - -2 * underdampedTau α ω) * (1 / ω ^ 2) := hgi
      _ ≤ Real.pi * (1 / ω) + Real.pi * (1 / ω) + 2 * √2 / ω := by
          have hpi1 : Real.pi + gammaTheta α ω - gammaTheta α ω = Real.pi := by ring
          have hpi2 : 2 * Real.pi - gammaTheta α ω - (Real.pi - gammaTheta α ω) = Real.pi := by
            ring
          rw [hpi1, hpi2]; linarith
      _ = (2 * Real.pi + 2 * √2) / ω := by ring
  rw [gammaKernel_apply, norm_mul, hnorm_pre]
  calc (1 / (2 * Real.pi)) * ‖gammaIntegral α ω f‖
      ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi + 2 * √2) / ω) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (1 + √2 / Real.pi) / ω := by field_simp [Real.pi_pos.ne', hω.ne']

private lemma zUpper_shift_add_alpha_norm {α ω ψ : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hψ : ψ ∈ Set.Icc 0 Real.pi) :
    ‖zUpper α ω (gammaTheta α ω + ψ) + (α : ℂ)‖ = 2 * ω * Real.cos (ψ / 2) := by
  have h1 : zPolePlus α ω + (α : ℂ) = (ω : ℂ) * Complex.exp (I * (gammaTheta α ω : ℂ)) := by
    rw [omega_mul_cexp_gammaTheta hα0 hω hα, zPolePlus_apply]
    push_cast; ring
  have h2 : zUpper α ω (gammaTheta α ω + ψ) + (α : ℂ) =
      (ω : ℂ) * Complex.exp (I * (gammaTheta α ω : ℂ)) * (1 + Complex.exp (I * (ψ : ℂ))) := by
    rw [zUpper_apply]
    have hadd : (ω : ℂ) * Complex.exp (I * ((gammaTheta α ω + ψ : ℝ) : ℂ)) =
        (ω : ℂ) * Complex.exp (I * (gammaTheta α ω : ℂ)) * Complex.exp (I * (ψ : ℂ)) := by
      push_cast; rw [mul_add, Complex.exp_add]; ring
    calc (((-(α / 2) : ℝ) : ℂ) + I * (underdampedTau α ω : ℂ) +
            (ω : ℂ) * Complex.exp (I * ((gammaTheta α ω + ψ : ℝ) : ℂ))) + (α : ℂ)
        = (zPolePlus α ω + (α : ℂ)) +
            (ω : ℂ) * Complex.exp (I * ((gammaTheta α ω + ψ : ℝ) : ℂ)) := by
            rw [zPolePlus_apply]; ring
      _ = _ := by rw [h1, hadd]; ring
  have hsq : ‖1 + Complex.exp (I * (ψ : ℂ))‖ ^ 2 = (2 * Real.cos (ψ / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (1 + Complex.exp (I * (ψ : ℂ))).re = 1 + Real.cos ψ := by
      rw [Complex.add_re, Complex.one_re, mul_comm I, Complex.exp_ofReal_mul_I_re]
    have him : (1 + Complex.exp (I * (ψ : ℂ))).im = Real.sin ψ := by
      rw [Complex.add_im, Complex.one_im, zero_add, mul_comm I, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hid1 : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
    have hid2 : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
      simpa [two_mul] using Real.cos_two_mul (ψ / 2)
    calc (1 + Real.cos ψ) * (1 + Real.cos ψ) + Real.sin ψ * Real.sin ψ
        = 1 + 2 * Real.cos ψ + (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
      _ = 2 + 2 * Real.cos ψ := by rw [hid1]; ring
      _ = (2 * Real.cos (ψ / 2)) ^ 2 := by rw [hid2]; ring
  have hcos_nn : 0 ≤ Real.cos (ψ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2]⟩
  have hnorm1 : ‖1 + Complex.exp (I * (ψ : ℂ))‖ = 2 * Real.cos (ψ / 2) := by
    nlinarith [norm_nonneg (1 + Complex.exp (I * (ψ : ℂ)))]
  rw [h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω,
    show I * (gammaTheta α ω : ℂ) = (gammaTheta α ω : ℂ) * I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, hnorm1]
  ring

private lemma zUpper_shift_sub_poleMinus_norm_ge {α ω ψ : ℝ} (hω : 0 < ω) (hα_low : √2 * ω ≤ α)
    (hα_high : α ≤ 2 * ω) (hψ : ψ ∈ Set.Icc 0 (Real.pi / 2)) :
    √(ω ^ 2 + 4 * underdampedTau α ω ^ 2) ≤
      ‖zUpper α ω (gammaTheta α ω + ψ) - zPoleMinus α ω‖ := by
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  have hθ_nn : 0 ≤ gammaTheta α ω := gammaTheta_nonneg hω
  have hθ_pi4 : gammaTheta α ω ≤ Real.pi / 4 := gammaTheta_le_pi_div_four hω hα_low hα_high
  have hsin_ge : underdampedTau α ω / ω ≤ Real.sin (gammaTheta α ω + ψ) := by
    rcases le_or_gt (gammaTheta α ω + ψ) (Real.pi / 2) with hle | hgt
    · have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle
        (by linarith [hψ.1] : gammaTheta α ω ≤ gammaTheta α ω + ψ)
      rwa [sin_gammaTheta hα0 hω hα_high] at hs
    · have hsub1 : -(Real.pi / 2) ≤ gammaTheta α ω := by linarith [Real.pi_pos]
      have hsub2 : Real.pi - (gammaTheta α ω + ψ) ≤ Real.pi / 2 := by linarith
      have hle' : gammaTheta α ω ≤ Real.pi - (gammaTheta α ω + ψ) := by linarith [hψ.2]
      have hs := Real.sin_le_sin_of_le_of_le_pi_div_two hsub1 hsub2 hle'
      rwa [Real.sin_pi_sub, sin_gammaTheta hα0 hω hα_high] at hs
  have hmul : underdampedTau α ω ≤ ω * Real.sin (gammaTheta α ω + ψ) := by
    calc underdampedTau α ω = ω * (underdampedTau α ω / ω) := by field_simp [hω.ne']
      _ ≤ ω * Real.sin (gammaTheta α ω + ψ) := mul_le_mul_of_nonneg_left hsin_ge hω.le
  have hsq : ω ^ 2 + 4 * underdampedTau α ω ^ 2 ≤
      ‖zUpper α ω (gammaTheta α ω + ψ) - zPoleMinus α ω‖ ^ 2 := by
    rw [zUpper_sub_poleMinus_norm_sq]
    have hτ := underdampedTau_nonneg α ω
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩

private lemma integral_two_cos_half (a b : ℝ) :
    ∫ ψ in a..b, 2 * Real.cos (ψ / 2) = 4 * Real.sin (b / 2) - 4 * Real.sin (a / 2) := by
  have hd : ∀ x ∈ uIcc a b,
      HasDerivAt (fun ψ : ℝ ↦ 4 * Real.sin (ψ / 2)) (2 * Real.cos (x / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun ψ : ℝ ↦ ψ / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 := h1.sin.const_mul 4
    convert h2 using 1; ring
  have hi : IntervalIntegrable (fun ψ : ℝ ↦ 2 * Real.cos (ψ / 2)) volume a b :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

/-- Sharp bound `‖α * gammaKernel α ω m 0 t + gammaKernel α ω m 1 t‖ ≤ 6 / π` for
`√2 ω ≤ α ≤ 2ω` and `t ≥ 0`. -/
theorem norm_gammaKernel_comb_le {α ω : ℝ} (hω : 0 < ω) (hα_low : √2 * ω ≤ α)
    (hα_high : α ≤ 2 * ω) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(α : ℂ) * gammaKernel α ω m 0 t + gammaKernel α ω m 1 t‖ ≤ 6 / Real.pi := by
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  let f : ℂ → ℂ := fun z ↦
    (z + (α : ℂ)) * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ m / charPolyC α ω z
  have hf : GammaCont α ω f := by
    have hc1 := gammaCont_kernel hα0 hω hα_high m 1 t
    have hc0 := gammaCont_kernel hα0 hω hα_high m 0 t
    refine GammaCont.mk ?_ ?_ ?_
    · refine (hc1.upper.add ((continuousOn_const (c := (α : ℂ))).mul hc0.upper)).congr
        fun θ _ ↦ ?_
      dsimp only [f, Pi.add_apply, Pi.mul_apply]; ring
    · refine (hc1.lower.add ((continuousOn_const (c := (α : ℂ))).mul hc0.lower)).congr
        fun θ _ ↦ ?_
      dsimp only [f, Pi.add_apply, Pi.mul_apply]; ring
    · refine (hc1.vert.add ((continuousOn_const (c := (α : ℂ))).mul hc0.vert)).congr
        fun y _ ↦ ?_
      dsimp only [f, Pi.add_apply, Pi.mul_apply]; ring
  have hcomb : (α : ℂ) * gammaKernel α ω m 0 t + gammaKernel α ω m 1 t =
      (1 / (2 * Real.pi * I)) * gammaIntegral α ω f := by
    have hc0 := gammaCont_kernel hα0 hω hα_high m 0 t
    have hc1 := gammaCont_kernel hα0 hω hα_high m 1 t
    have hc0' : GammaCont α ω (fun z ↦ (α : ℂ) *
        (z ^ 0 * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ m / charPolyC α ω z)) :=
      hc0.const_mul (α : ℂ)
    simp only [gammaKernel_apply]
    rw [mul_left_comm (α : ℂ), ← gammaIntegral_const_mul, ← mul_add, ← gammaIntegral_add hc0' hc1]
    congr 1
    refine gammaIntegral_congr (g := f) (fun θ _ ↦ ?_) (fun θ _ ↦ ?_) (fun y _ ↦ ?_) <;>
    · dsimp only [f]; ring
  let gU : ℝ → ℝ := fun θ ↦ ω * ‖zUpper α ω θ + (α : ℂ)‖ / ‖charPolyC α ω (zUpper α ω θ)‖
  let gL : ℝ → ℝ := fun θ ↦ ω * ‖zLower α ω θ + (α : ℂ)‖ / ‖charPolyC α ω (zLower α ω θ)‖
  have hgU_int : IntervalIntegrable gU volume (gammaTheta α ω) (Real.pi + gammaTheta α ω) := by
    have hc : ContinuousOn gU (Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω)) :=
      (Continuous.continuousOn (f := fun θ : ℝ ↦ ω * ‖zUpper α ω θ + (α : ℂ)‖)
        (by fun_prop)).div
        (Continuous.continuousOn (f := fun θ : ℝ ↦ ‖charPolyC α ω (zUpper α ω θ)‖)
          (by simp_rw [charPolyC_apply]; fun_prop))
        fun θ hθ ↦ by
          rw [gammaTheta_apply] at hθ
          exact norm_ne_zero_iff.mpr (charPolyC_zUpper_ne_zero hα0 hω hα_high hθ)
    exact hc.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  have hgL_int : IntervalIntegrable gL volume (Real.pi - gammaTheta α ω)
      (2 * Real.pi - gammaTheta α ω) := by
    have hc : ContinuousOn gL (Set.Icc (Real.pi - gammaTheta α ω)
        (2 * Real.pi - gammaTheta α ω)) :=
      (Continuous.continuousOn (f := fun θ : ℝ ↦ ω * ‖zLower α ω θ + (α : ℂ)‖)
        (by fun_prop)).div
        (Continuous.continuousOn (f := fun θ : ℝ ↦ ‖charPolyC α ω (zLower α ω θ)‖)
          (by simp_rw [charPolyC_apply]; fun_prop))
        fun θ hθ ↦ by
          rw [gammaTheta_apply] at hθ
          exact norm_ne_zero_iff.mpr (charPolyC_zLower_ne_zero hα0 hω hα_high hθ)
    exact hc.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  have hU_pt : ∀ θ ∈ Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω),
      ω * ‖f (zUpper α ω θ)‖ ≤ gU θ := by
    intro θ hθ
    rw [gammaTheta_apply] at hθ
    have hexp : ‖Complex.exp ((t : ℂ) * zUpper α ω θ)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : ((t : ℂ) * zUpper α ω θ).re = t * (zUpper α ω θ).re := by simp
      rw [hre]
      exact mul_nonpos_of_nonneg_of_nonpos ht (zUpper_re_nonpos hα0 hω hα_high hθ)
    have hphi : ‖resolventPhi α ω (zUpper α ω θ) ^ m‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _)
        (norm_resolventPhi_zUpper_le_one hα0 hω hα_high hθ)
    dsimp only [f, gU]
    rw [norm_div, norm_mul, norm_mul, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    calc ω * (‖zUpper α ω θ + (α : ℂ)‖ * ‖Complex.exp ((t : ℂ) * zUpper α ω θ)‖ *
            ‖resolventPhi α ω (zUpper α ω θ) ^ m‖)
        ≤ ω * (‖zUpper α ω θ + (α : ℂ)‖ * 1 * 1) := by gcongr
      _ = ω * ‖zUpper α ω θ + (α : ℂ)‖ := by ring
  have hL_pt : ∀ θ ∈ Set.Icc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω),
      ω * ‖f (zLower α ω θ)‖ ≤ gL θ := by
    intro θ hθ
    rw [gammaTheta_apply] at hθ
    have hexp : ‖Complex.exp ((t : ℂ) * zLower α ω θ)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : ((t : ℂ) * zLower α ω θ).re = t * (zLower α ω θ).re := by simp
      rw [hre]
      exact mul_nonpos_of_nonneg_of_nonpos ht (zLower_re_nonpos hα0 hω hα_high hθ)
    have hphi : ‖resolventPhi α ω (zLower α ω θ) ^ m‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _)
        (norm_resolventPhi_zLower_le_one hα0 hω hα_high hθ)
    dsimp only [f, gL]
    rw [norm_div, norm_mul, norm_mul, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    calc ω * (‖zLower α ω θ + (α : ℂ)‖ * ‖Complex.exp ((t : ℂ) * zLower α ω θ)‖ *
            ‖resolventPhi α ω (zLower α ω θ) ^ m‖)
        ≤ ω * (‖zLower α ω θ + (α : ℂ)‖ * 1 * 1) := by gcongr
      _ = ω * ‖zLower α ω θ + (α : ℂ)‖ := by ring
  have hV_pt : ∀ y ∈ Set.Icc (-2 * underdampedTau α ω) (2 * underdampedTau α ω),
      ‖f (zVert y)‖ ≤ 2 / ω := by
    intro y hy
    have hnum_sq : ‖zVert y + (α : ℂ)‖ ^ 2 ≤ (2 * ω) ^ 2 := by
      have hval : zVert y + (α : ℂ) = (α : ℂ) + (y : ℂ) * I := by simp [zVert_apply]; ring
      rw [hval, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      have hy2 : y ^ 2 ≤ 4 * underdampedTau α ω ^ 2 := by nlinarith [hy.1, hy.2]
      rw [underdampedTau_sq_of_le hα0.le hω.le hα_high] at hy2
      linarith
    have hnum : ‖zVert y + (α : ℂ)‖ ≤ 2 * ω := by
      nlinarith [norm_nonneg (zVert y + (α : ℂ)), hω.le]
    have hexp : ‖Complex.exp ((t : ℂ) * zVert y)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]; simp
    have hphi : ‖resolventPhi α ω (zVert y) ^ m‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_resolventPhi_zVert_le_one hω hα_low y)
    have hP := norm_charPolyC_zVert_ge hω hα_low y
    dsimp only [f]
    rw [norm_div, norm_mul, norm_mul]
    calc ‖zVert y + (α : ℂ)‖ * ‖Complex.exp ((t : ℂ) * zVert y)‖ *
            ‖resolventPhi α ω (zVert y) ^ m‖ / ‖charPolyC α ω (zVert y)‖
        ≤ (2 * ω * 1 * 1) / ω ^ 2 := by gcongr
      _ = 2 / ω := by field_simp [hω.ne']
  have hL_eq_U : ∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω), gL θ =
      ∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω), gU θ := by
    have hsub := intervalIntegral.integral_comp_sub_left gU (2 * Real.pi)
      (a := Real.pi - gammaTheta α ω) (b := 2 * Real.pi - gammaTheta α ω)
    rw [show 2 * Real.pi - (2 * Real.pi - gammaTheta α ω) = gammaTheta α ω by ring,
      show 2 * Real.pi - (Real.pi - gammaTheta α ω) = Real.pi + gammaTheta α ω by ring] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [gL, gU]
    rw [← conj_zLower α ω θ]
    have h1 : ‖starRingEnd ℂ (zLower α ω θ) + (α : ℂ)‖ = ‖zLower α ω θ + (α : ℂ)‖ := by
      conv_lhs => rw [← Complex.conj_ofReal α, ← map_add, norm_conj]
    have h2 : ‖charPolyC α ω (starRingEnd ℂ (zLower α ω θ))‖ =
        ‖charPolyC α ω (zLower α ω θ)‖ := by
      rw [charPolyC_conj, norm_conj]
    rw [h1, h2]
  have hU_shift : ∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω), gU θ =
      ∫ ψ in (0 : ℝ)..Real.pi, gU (gammaTheta α ω + ψ) := by
    have hadd := intervalIntegral.integral_comp_add_left gU (gammaTheta α ω) (a := 0) (b := Real.pi)
    rw [add_comm (gammaTheta α ω) Real.pi] at hadd
    simpa only [add_zero] using hadd.symm
  have hgU_shift_int : IntervalIntegrable (fun ψ ↦ gU (gammaTheta α ω + ψ)) volume 0 Real.pi := by
    have hc : ContinuousOn (fun ψ ↦ gU (gammaTheta α ω + ψ)) (Set.Icc 0 Real.pi) :=
      (Continuous.continuousOn (f := fun ψ : ℝ ↦
        ω * ‖zUpper α ω (gammaTheta α ω + ψ) + (α : ℂ)‖) (by fun_prop)).div
        (Continuous.continuousOn (f := fun ψ : ℝ ↦
          ‖charPolyC α ω (zUpper α ω (gammaTheta α ω + ψ))‖)
          (by simp_rw [charPolyC_apply]; fun_prop))
        fun ψ hψ ↦ by
          have hθ : gammaTheta α ω + ψ ∈ Set.Icc (Real.arcsin (underdampedTau α ω / ω))
              (Real.pi + Real.arcsin (underdampedTau α ω / ω)) := by
            rw [← gammaTheta_apply]
            exact ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
          exact norm_ne_zero_iff.mpr (charPolyC_zUpper_ne_zero hα0 hω hα_high hθ)
    exact hc.intervalIntegrable_of_Icc Real.pi_pos.le
  have hV_int : (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), (2 / ω : ℝ)) =
      8 * (underdampedTau α ω / ω) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hω.ne']; ring
  have hcos_pt : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi,
      gU (gammaTheta α ω + ψ) ≤ 2 * Real.cos (ψ / 2) := by
    intro ψ hψ
    have hθ : gammaTheta α ω + ψ ∈ Set.Icc (Real.arcsin (underdampedTau α ω / ω))
        (Real.pi + Real.arcsin (underdampedTau α ω / ω)) := by
      rw [← gammaTheta_apply]
      exact ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
    have hnum := zUpper_shift_add_alpha_norm hα0 hω hα_high hψ
    have hden := norm_charPolyC_zUpper_ge hα0 hω hα_high hθ
    dsimp only [gU]
    rw [hnum]
    calc ω * (2 * ω * Real.cos (ψ / 2)) / ‖charPolyC α ω (zUpper α ω (gammaTheta α ω + ψ))‖
        ≤ ω * (2 * ω * Real.cos (ψ / 2)) / ω ^ 2 := by
          have hcos : 0 ≤ Real.cos (ψ / 2) := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2]⟩
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hω) hden
      _ = 2 * Real.cos (ψ / 2) := by field_simp [hω.ne']
  have hgi := norm_gammaIntegral_le hω hf hgU_int hgL_int intervalIntegrable_const hU_pt hL_pt
    hV_pt
  rw [hL_eq_U, hU_shift, hV_int] at hgi
  have htot12 : ‖gammaIntegral α ω f‖ ≤ 12 := by
    rcases le_or_gt (underdampedTau α ω / ω) (1 / 2) with hr_le | hr_gt
    · have hU_le : ∫ ψ in (0 : ℝ)..Real.pi, gU (gammaTheta α ω + ψ) ≤ 4 := by
        have hi_cos : IntervalIntegrable (fun ψ : ℝ ↦ 2 * Real.cos (ψ / 2)) volume 0 Real.pi :=
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        refine le_trans (intervalIntegral.integral_mono_on Real.pi_pos.le hgU_shift_int hi_cos
          hcos_pt) ?_
        rw [integral_two_cos_half]
        simp [Real.sin_pi_div_two]
      linarith
    · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hgU_shift_int.mono_set (by
          rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
            uIcc_of_le Real.pi_pos.le]
          exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])))
        (hgU_shift_int.mono_set (by
          rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi),
            uIcc_of_le Real.pi_pos.le]
          exact Set.Icc_subset_Icc_left (by linarith [Real.pi_pos])))).symm
      have hleft_pt : ∀ ψ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
          gU (gammaTheta α ω + ψ) ≤ √2 * Real.cos (ψ / 2) := by
        intro ψ hψ
        have hψ_pi : ψ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hψ.1, by linarith [hψ.2, Real.pi_pos]⟩
        have hnum := zUpper_shift_add_alpha_norm hα0 hω hα_high hψ_pi
        have hden2 := zUpper_shift_sub_poleMinus_norm_ge hω hα_low hα_high hψ
        have hr_sq : ω ^ 2 / 4 ≤ underdampedTau α ω ^ 2 := by
          have : ω / 2 ≤ underdampedTau α ω := by
            have := mul_lt_mul_of_pos_right hr_gt hω
            have hdiv : underdampedTau α ω / ω * ω = underdampedTau α ω := by field_simp [hω.ne']
            linarith
          nlinarith [underdampedTau_nonneg α ω]
        have hsqrt_ge : √2 * ω ≤ √(ω ^ 2 + 4 * underdampedTau α ω ^ 2) := by
          have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          refine Real.le_sqrt_of_sq_le ?_
          rw [mul_pow, hsq2]
          linarith
        have hdenP : √2 * ω ^ 2 ≤ ‖charPolyC α ω (zUpper α ω (gammaTheta α ω + ψ))‖ := by
          rw [charPolyC_eq_mul_poles hα0.le hω.le hα_high, norm_mul,
            zUpper_sub_polePlus_norm hω]
          calc √2 * ω ^ 2 = ω * (√2 * ω) := by ring
            _ ≤ ω * ‖zUpper α ω (gammaTheta α ω + ψ) - zPoleMinus α ω‖ :=
                mul_le_mul_of_nonneg_left (le_trans hsqrt_ge hden2) hω.le
        have hcos_nn : 0 ≤ Real.cos (ψ / 2) :=
          Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, Real.pi_pos]⟩
        dsimp only [gU]
        rw [hnum]
        have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc ω * (2 * ω * Real.cos (ψ / 2)) / ‖charPolyC α ω (zUpper α ω (gammaTheta α ω + ψ))‖
            ≤ ω * (2 * ω * Real.cos (ψ / 2)) / (√2 * ω ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hdenP
          _ = √2 * Real.cos (ψ / 2) := by
              have hs2 : √2 ≠ 0 := by positivity
              field_simp [hω.ne', hs2]; nlinarith
      have hleft_int : ∫ ψ in (0 : ℝ)..(Real.pi / 2), gU (gammaTheta α ω + ψ) ≤ 2 := by
        have hi_c : IntervalIntegrable (fun ψ : ℝ ↦ √2 * Real.cos (ψ / 2)) volume 0 (Real.pi / 2) :=
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        have hmono := intervalIntegral.integral_mono_on (by positivity)
          (hgU_shift_int.mono_set (by
            rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
              uIcc_of_le Real.pi_pos.le]
            exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))) hi_c hleft_pt
        have heval : ∫ ψ in (0 : ℝ)..(Real.pi / 2), √2 * Real.cos (ψ / 2) = 2 := by
          have heq : (∫ ψ in (0 : ℝ)..(Real.pi / 2), √2 * Real.cos (ψ / 2)) =
              (√2 / 2) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), 2 * Real.cos (ψ / 2) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun ψ _ ↦ by ring
          rw [heq, integral_two_cos_half]
          simp only [zero_div, Real.sin_zero, mul_zero, sub_zero, div_div,
            show (2 : ℝ) * 2 = 4 by norm_num, Real.sin_pi_div_four]
          have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          nlinarith
        linarith
      have hright_int : ∫ ψ in (Real.pi / 2)..Real.pi, gU (gammaTheta α ω + ψ) ≤ 4 - 2 * √2 := by
        have hi_c : IntervalIntegrable (fun ψ : ℝ ↦ 2 * Real.cos (ψ / 2))
            volume (Real.pi / 2) Real.pi :=
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (hgU_shift_int.mono_set (by
            rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi),
              uIcc_of_le Real.pi_pos.le]
            exact Set.Icc_subset_Icc_left (by linarith [Real.pi_pos]))) hi_c
          fun ψ hψ ↦ hcos_pt ψ ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
        rw [integral_two_cos_half] at hmono
        simp only [Real.sin_pi_div_two, div_div, show (2 : ℝ) * 2 = 4 by norm_num,
          Real.sin_pi_div_four] at hmono
        linarith
      have hr_le_sq : 8 * (underdampedTau α ω / ω) ≤ 4 * √2 := by
        have h1 := underdampedTau_le_div_sqrt_two hω hα_low hα_high
        have hs2 : √2 ≠ 0 := by positivity
        have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hdiv : underdampedTau α ω / ω ≤ 1 / √2 := by
          calc underdampedTau α ω / ω ≤ (ω / √2) / ω := div_le_div_of_nonneg_right h1 hω.le
            _ = 1 / √2 := by field_simp [hω.ne']
        calc 8 * (underdampedTau α ω / ω) ≤ 8 * (1 / √2) := by linarith
          _ = 4 * √2 := by field_simp [hs2]; nlinarith
      linarith
  have hnorm_pre : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [hcomb, norm_mul, hnorm_pre]
  calc (1 / (2 * Real.pi)) * ‖gammaIntegral α ω f‖
      ≤ (1 / (2 * Real.pi)) * 12 := mul_le_mul_of_nonneg_left htot12 (by positivity)
    _ = 6 / Real.pi := by ring

/-- Strict upper bound `6 / π < 2`. -/
theorem six_div_pi_lt_two : (6 : ℝ) / Real.pi < 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [div_lt_iff₀ Real.pi_pos]
  linarith

/-- Strict upper bound `1 + √2 / π < 2`. -/
theorem one_add_sqrt_two_div_pi_lt_two : 1 + √2 / Real.pi < 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs2 : √2 < 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlt : √2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
  linarith

/-- Uniform-in-time and uniform-in-particle norm bound on `gammaLinearTerm` when `√2 ω ≤ α ≤ 2ω`
and initial data are `ℓ¹`-summable. -/
theorem norm_gammaLinearTerm_le {α ω : ℝ} (hω : 0 < ω) (hα_low : √2 * ω ≤ α)
    (hα_high : α ≤ 2 * ω) {qInit vInit : ℕ → ℝ}
    (hqInit : Summable fun m : ℕ ↦ |qInit (m + 1)|)
    (hvInit : Summable fun m : ℕ ↦ |vInit (m + 1)|)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖gammaLinearTerm α ω qInit vInit k t‖ ≤
      (6 / Real.pi) * (∑' m : ℕ, |qInit (m + 1)|) +
        ((1 + √2 / Real.pi) / ω) * (∑' m : ℕ, |vInit (m + 1)|) := by
  have hfin : ‖gammaLinearTerm α ω qInit vInit k t‖ ≤
      (6 / Real.pi) * (∑ j ∈ Finset.range k, |qInit (k - j)|) +
        ((1 + √2 / Real.pi) / ω) * (∑ j ∈ Finset.range k, |vInit (k - j)|) := by
    rw [gammaLinearTerm_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
    have h1 := norm_gammaKernel_comb_le hω hα_low hα_high j ht
    have h0 := norm_gammaKernel_zero_le hω hα_low hα_high j ht
    calc ‖((α : ℂ) * gammaKernel α ω j 0 t + gammaKernel α ω j 1 t) * (qInit (k - j) : ℂ) +
            gammaKernel α ω j 0 t * (vInit (k - j) : ℂ)‖
        ≤ ‖((α : ℂ) * gammaKernel α ω j 0 t + gammaKernel α ω j 1 t) * (qInit (k - j) : ℂ)‖ +
            ‖gammaKernel α ω j 0 t * (vInit (k - j) : ℂ)‖ := norm_add_le _ _
      _ = ‖(α : ℂ) * gammaKernel α ω j 0 t + gammaKernel α ω j 1 t‖ * |qInit (k - j)| +
            ‖gammaKernel α ω j 0 t‖ * |vInit (k - j)| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ 6 / Real.pi * |qInit (k - j)| + (1 + √2 / Real.pi) / ω * |vInit (k - j)| := by
          gcongr
  have hq_sum : ∑ j ∈ Finset.range k, |qInit (k - j)| =
      ∑ m ∈ Finset.range k, |qInit (m + 1)| := by
    rw [← Finset.sum_range_reflect (fun m ↦ |qInit (m + 1)|) k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    rw [show k - 1 - j + 1 = k - j by omega]
  have hv_sum : ∑ j ∈ Finset.range k, |vInit (k - j)| =
      ∑ m ∈ Finset.range k, |vInit (m + 1)| := by
    rw [← Finset.sum_range_reflect (fun m ↦ |vInit (m + 1)|) k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    rw [show k - 1 - j + 1 = k - j by omega]
  have hq_tsum : ∑ m ∈ Finset.range k, |qInit (m + 1)| ≤ ∑' m : ℕ, |qInit (m + 1)| :=
    hqInit.sum_le_tsum (Finset.range k) fun m _ ↦ abs_nonneg _
  have hv_tsum : ∑ m ∈ Finset.range k, |vInit (m + 1)| ≤ ∑' m : ℕ, |vInit (m + 1)| :=
    hvInit.sum_le_tsum (Finset.range k) fun m _ ↦ abs_nonneg _
  have h6nn : (0 : ℝ) ≤ 6 / Real.pi := by positivity
  have h1nn : (0 : ℝ) ≤ (1 + √2 / Real.pi) / ω := by positivity
  rw [hq_sum, hv_sum] at hfin
  calc ‖gammaLinearTerm α ω qInit vInit k t‖
      ≤ 6 / Real.pi * (∑ m ∈ Finset.range k, |qInit (m + 1)|) +
          (1 + √2 / Real.pi) / ω * (∑ m ∈ Finset.range k, |vInit (m + 1)|) := hfin
    _ ≤ 6 / Real.pi * (∑' m : ℕ, |qInit (m + 1)|) +
          (1 + √2 / Real.pi) / ω * (∑' m : ℕ, |vInit (m + 1)|) := by gcongr

/-- Uniform-in-time and uniform-in-particle norm bound on `gammaForcingTerm` when `√2 ω ≤ α ≤ 2ω`
and `q₀` is continuous and `L¹`-integrable on `[0, ∞)`. -/
theorem norm_gammaForcingTerm_le {α ω : ℝ} (hω : 0 < ω) (hα_low : √2 * ω ≤ α)
    (hα_high : α ≤ 2 * ω) {q₀ : ℝ → ℝ}
    (hq₀_cont : ContinuousOn q₀ (Set.Ici 0)) (hq₀_int : IntegrableOn q₀ (Set.Ici 0) volume)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖gammaForcingTerm α ω q₀ k t‖ ≤
      ω * (1 + √2 / Real.pi) * ∫ u in Set.Ici (0 : ℝ), |q₀ u| := by
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  rw [gammaForcingTerm_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint_norm : IntervalIntegrable
      (fun u ↦ ‖gammaKernel α ω (k - 1) 0 (t - u) * (q₀ u : ℂ)‖) volume 0 t := by
    have hc : ContinuousOn (fun u ↦ ‖gammaKernel α ω (k - 1) 0 (t - u) * (q₀ u : ℂ)‖)
        (Set.Ici 0) :=
      (((continuous_gammaKernel hα0 hω hα_high (k - 1) 0).comp
        (continuous_const.sub continuous_id)).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn hq₀_cont)).norm
    exact (hc.mono (by rw [uIcc_of_le ht]; exact fun u hu ↦ hu.1)).intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun u ↦ ((1 + √2 / Real.pi) / ω) * |q₀ u|) volume 0 t :=
    ((continuousOn_const.mul hq₀_cont.abs).mono
      (by rw [uIcc_of_le ht]; exact fun u hu ↦ hu.1)).intervalIntegrable
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun u ↦ gammaKernel α ω (k - 1) 0 (t - u) * (q₀ u : ℂ)) ht
  have h2 : ∫ u in (0 : ℝ)..t, ‖gammaKernel α ω (k - 1) 0 (t - u) * (q₀ u : ℂ)‖ ≤
      ∫ u in (0 : ℝ)..t, ((1 + √2 / Real.pi) / ω) * |q₀ u| := by
    refine intervalIntegral.integral_mono_on ht hint_norm hint_rhs fun u hu ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (norm_gammaKernel_zero_le hω hα_low hα_high (k - 1) (sub_nonneg.mpr hu.2)) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul] at h2
  have hIoc_le : ∫ u in (0 : ℝ)..t, |q₀ u| ≤ ∫ u in Set.Ici (0 : ℝ), |q₀ u| := by
    rw [intervalIntegral.integral_of_le ht]
    exact MeasureTheory.setIntegral_mono_set hq₀_int.norm
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun _ hx ↦ hx.1.le)
  have hc_nn : 0 ≤ (1 + √2 / Real.pi) / ω := by positivity
  calc ω ^ 2 * ‖∫ u in (0 : ℝ)..t, gammaKernel α ω (k - 1) 0 (t - u) * (q₀ u : ℂ)‖
      ≤ ω ^ 2 * (((1 + √2 / Real.pi) / ω) * ∫ u in (0 : ℝ)..t, |q₀ u|) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) (sq_nonneg ω)
    _ ≤ ω ^ 2 * (((1 + √2 / Real.pi) / ω) * ∫ u in Set.Ici (0 : ℝ), |q₀ u|) := by gcongr
    _ = ω * (1 + √2 / Real.pi) * ∫ u in Set.Ici (0 : ℝ), |q₀ u| := by
        field_simp [hω.ne']

/-- Sharp uniform-in-particle and uniform-in-time bound for an auxiliary solution `q` in the
restricted stability regime `√2 ω ≤ α ≤ 2ω`, together with the `< 2`-factor Lemma 3 bound. -/
theorem isAuxiliarySolution_restricted_bound {α ω : ℝ} {q : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω)
    (hq : IsAuxiliarySolution α ω q)
    (hq₀_cont : ContinuousOn (q 0) (Set.Ici 0)) (hq₀_int : IntegrableOn (q 0) (Set.Ici 0) volume)
    (hq_init : Summable fun m : ℕ ↦ |q (m + 1) 0|)
    (hv_init : Summable fun m : ℕ ↦ |derivWithin (q (m + 1)) (Set.Ici 0) 0|)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    |q k t| ≤
      (6 / Real.pi) * (∑' m : ℕ, |q (m + 1) 0|) +
        ((1 + √2 / Real.pi) / ω) * (∑' m : ℕ, |derivWithin (q (m + 1)) (Set.Ici 0) 0|) +
        ω * (1 + √2 / Real.pi) * ∫ u in Set.Ici (0 : ℝ), |q 0 u| ∧
    |q k t| ≤
      2 * (∑' m : ℕ, |q (m + 1) 0|) +
        (2 / ω) * (∑' m : ℕ, |derivWithin (q (m + 1)) (Set.Ici 0) 0|) +
        2 * ω * ∫ u in Set.Ici (0 : ℝ), |q 0 u| := by
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  have hrep := isAuxiliarySolution_eq_gammaContour hα0 hω hα_high hq hq₀_cont hk ht
  have hlin := norm_gammaLinearTerm_le hω hα_low hα_high
    (qInit := fun m ↦ q m 0) (vInit := fun m ↦ derivWithin (q m) (Ici 0) 0) hq_init hv_init k ht
  have hfrc := norm_gammaForcingTerm_le hω hα_low hα_high hq₀_cont hq₀_int k ht
  have hsharp : |q k t| ≤
      (6 / Real.pi) * (∑' m : ℕ, |q (m + 1) 0|) +
        ((1 + √2 / Real.pi) / ω) * (∑' m : ℕ, |derivWithin (q (m + 1)) (Set.Ici 0) 0|) +
        ω * (1 + √2 / Real.pi) * ∫ u in Set.Ici (0 : ℝ), |q 0 u| := by
    have hq_norm : |q k t| = ‖((q k t : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hq_norm, hrep]
    exact le_trans (norm_add_le _ _) (add_le_add hlin hfrc)
  refine ⟨hsharp, le_trans hsharp ?_⟩
  have h6 := six_div_pi_lt_two.le
  have h1 := one_add_sqrt_two_div_pi_lt_two.le
  have hq_nn : 0 ≤ ∑' m : ℕ, |q (m + 1) 0| := tsum_nonneg fun _ ↦ abs_nonneg _
  have hv_nn : 0 ≤ ∑' m : ℕ, |derivWithin (q (m + 1)) (Set.Ici 0) 0| :=
    tsum_nonneg fun _ ↦ abs_nonneg _
  have hI_nn : 0 ≤ ∫ u in Set.Ici (0 : ℝ), |q 0 u| :=
    MeasureTheory.integral_nonneg (fun _ ↦ abs_nonneg _)
  have hterm1 : (6 / Real.pi) * (∑' m : ℕ, |q (m + 1) 0|) ≤ 2 * (∑' m : ℕ, |q (m + 1) 0|) :=
    mul_le_mul_of_nonneg_right h6 hq_nn
  have hterm2 : ((1 + √2 / Real.pi) / ω) * (∑' m : ℕ, |derivWithin (q (m + 1)) (Set.Ici 0) 0|) ≤
      (2 / ω) * (∑' m : ℕ, |derivWithin (q (m + 1)) (Set.Ici 0) 0|) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hω.le) hv_nn
  have hterm3 : ω * (1 + √2 / Real.pi) * ∫ u in Set.Ici (0 : ℝ), |q 0 u| ≤
      2 * ω * ∫ u in Set.Ici (0 : ℝ), |q 0 u| :=
    mul_le_mul_of_nonneg_right
      (by rw [mul_comm (2 : ℝ) ω]; exact mul_le_mul_of_nonneg_left h1 hω.le) hI_nn
  exact add_le_add (add_le_add hterm1 hterm2) hterm3

/-! ### Derivative Helpers for Deviations -/

private lemma derivWithin_deviation_zero {α ω d v : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) {k : ℕ} (hk : 1 ≤ k) :
    derivWithin (fun t ↦ z k t - (v * t - (k : ℝ) * eqSpacing α ω d v)) (Ici 0) 0 =
      derivWithin (z k) (Ici 0) 0 - v := by
  have h1 := (isTrafficSolution_def.mp hz k hk 0 le_rfl).1
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ v * t - (k : ℝ) * eqSpacing α ω d v) v (Ici 0) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul v).sub_const
      ((k : ℝ) * eqSpacing α ω d v)).hasDerivWithinAt (s := Ici 0)
    simpa using this
  exact (h1.sub h2).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)

private lemma derivWithin_spacingDeviation_zero {α ω d : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) 0) (Ici 0) 0)
    {k : ℕ} (hk : 1 ≤ k) :
    derivWithin (fun t ↦ spacing z k t - d) (Ici 0) 0 =
      derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0 := by
  have hprev : HasDerivWithinAt (z (k - 1)) (derivWithin (z (k - 1)) (Ici 0) 0) (Ici 0) 0 := by
    by_cases hk1 : k = 1
    · subst hk1; exact hz₀
    · exact (isTrafficSolution_def.mp hz (k - 1) (by omega) 0 le_rfl).1
  have hcur := (isTrafficSolution_def.mp hz k hk 0 le_rfl).1
  have hfun : (fun t ↦ spacing z k t - d) = fun t ↦ z (k - 1) t - z k t - d := by
    ext t; simp [spacing_apply]
  rw [hfun]
  exact ((hprev.sub hcur).sub_const d).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)

/-! ### Theorem 5: Stationary-Perturbation Stability in `√2 ω ≤ α ≤ 2ω` -/

private lemma eqSpacing_pos {α ω d v : ℝ} (hα : 0 ≤ α) (hd : 0 < d) (hv : 0 ≤ v) :
    0 < eqSpacing α ω d v := by
  rw [eqSpacing_apply]
  have hnn : 0 ≤ α / ω ^ 2 * v := by positivity
  linarith

private lemma deviation_restricted_le {α ω d v σ θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω) (hd : 0 < d) (hv : 0 ≤ v)
    (hz : IsTrafficSolution α ω d z) (hz₀ : ContinuousOn (z 0) (Ici 0))
    (hq₀_int : IntegrableOn (fun t ↦ z 0 t - v * t) (Ici 0) volume)
    (hσ : ω * ∫ t in Ici (0 : ℝ), |z 0 t - v * t| ≤ σ * eqSpacing α ω d v)
    (hq_init_sum : Summable fun m : ℕ ↦ |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v|)
    (hθ : ∑' m : ℕ, |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v| ≤
      θ * eqSpacing α ω d v)
    (hv_init_sum : Summable fun m : ℕ ↦ |derivWithin (z (m + 1)) (Ici 0) 0 - v|)
    (hβ : ∑' m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - v| ≤ β * v) :
    let a := eqSpacing α ω d v
    let η := 2 * (θ + β * v / (a * ω) + σ)
    0 ≤ η ∧ ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → |z k t - (v * t - (k : ℝ) * a)| ≤ η * a := by
  intro a η
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  have ha : 0 < a := eqSpacing_pos hα0.le hd hv
  have hθ0 : 0 ≤ θ :=
    nonneg_of_mul_nonneg_left (le_trans (tsum_nonneg fun _ ↦ abs_nonneg _) hθ) ha
  have hβv0 : 0 ≤ β * v := le_trans (tsum_nonneg fun _ ↦ abs_nonneg _) hβ
  have hσ0 : 0 ≤ σ :=
    nonneg_of_mul_nonneg_left
      (le_trans (mul_nonneg hω.le (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)) hσ) ha
  have hη0 : 0 ≤ η := by
    dsimp only [η]
    have hdiv : 0 ≤ β * v / (a * ω) := div_nonneg hβv0 (mul_pos ha hω).le
    linarith
  refine ⟨hη0, fun k hk t ht ↦ ?_⟩
  let q : ℕ → ℝ → ℝ := fun m s ↦ z m s - (v * s - (m : ℝ) * a)
  have hq : IsAuxiliarySolution α ω q := isAuxiliarySolution_deviation hω.ne' hz
  have hq0_eq : q 0 = fun s ↦ z 0 s - v * s := by ext s; simp [q]
  have hq0_cont : ContinuousOn (q 0) (Ici 0) := by
    rw [hq0_eq]
    exact hz₀.sub (continuousOn_const.mul continuousOn_id)
  have hq0_int : IntegrableOn (q 0) (Ici 0) volume := by rwa [hq0_eq]
  have hq_init' : Summable fun m : ℕ ↦ |q (m + 1) 0| := by
    refine hq_init_sum.congr fun m ↦ ?_
    dsimp only [q, a]
    rw [mul_zero, zero_sub, sub_neg_eq_add]
  have hv_init' : Summable fun m : ℕ ↦ |derivWithin (q (m + 1)) (Ici 0) 0| := by
    refine hv_init_sum.congr fun m ↦ ?_
    dsimp only [q]
    rw [derivWithin_deviation_zero hz (by omega)]
  have hbound := (isAuxiliarySolution_restricted_bound hω hα_low hα_high hq hq0_cont hq0_int
    hq_init' hv_init' hk ht).2
  have hq_sum_le : ∑' m : ℕ, |q (m + 1) 0| ≤ θ * a := by
    have heq : (fun m : ℕ ↦ |q (m + 1) 0|) =
        fun m : ℕ ↦ |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * a| := by
      ext m; dsimp only [q]; rw [mul_zero, zero_sub, sub_neg_eq_add]
    rw [heq]; exact hθ
  have hv_sum_le : ∑' m : ℕ, |derivWithin (q (m + 1)) (Ici 0) 0| ≤ β * v := by
    have heq : (fun m : ℕ ↦ |derivWithin (q (m + 1)) (Ici 0) 0|) =
        fun m : ℕ ↦ |derivWithin (z (m + 1)) (Ici 0) 0 - v| := by
      ext m; dsimp only [q]; rw [derivWithin_deviation_zero hz (by omega)]
    rw [heq]; exact hβ
  have hI_le : 2 * ω * ∫ u in Ici (0 : ℝ), |q 0 u| ≤ 2 * σ * a := by
    rw [hq0_eq]
    calc 2 * ω * ∫ u in Ici (0 : ℝ), |z 0 u - v * u|
        = 2 * (ω * ∫ u in Ici (0 : ℝ), |z 0 u - v * u|) := by ring
      _ ≤ 2 * (σ * a) := mul_le_mul_of_nonneg_left hσ (by norm_num)
      _ = 2 * σ * a := by ring
  have h1 : 2 * ∑' m : ℕ, |q (m + 1) 0| ≤ 2 * (θ * a) :=
    mul_le_mul_of_nonneg_left hq_sum_le (by norm_num)
  have h2 : (2 / ω) * ∑' m : ℕ, |derivWithin (q (m + 1)) (Ici 0) 0| ≤ (2 / ω) * (β * v) :=
    mul_le_mul_of_nonneg_left hv_sum_le (by positivity)
  have hrhs_eq : 2 * (θ * a) + (2 / ω) * (β * v) + 2 * σ * a = η * a := by
    dsimp only [η]
    field_simp [ha.ne', hω.ne']
  exact le_trans hbound (hrhs_eq ▸ add_le_add (add_le_add h1 h2) hI_le)

/-- Unconditional tail stability (`k ≥ 2`) in the restricted band `√2 ω ≤ α ≤ 2ω`: even without
an `L^∞` bound on `z_0(t) - v t`, every following spacing `r_k(t)` (`k ≥ 2`, `t ≥ 0`) stays
within `[(1 - 2η)a, (1 + 2η)a]`. -/
theorem th_stability_4_tail {α ω d v σ θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω) (hd : 0 < d) (hv : 0 ≤ v)
    (hz : IsTrafficSolution α ω d z) (hz₀ : ContinuousOn (z 0) (Ici 0))
    (hq₀_int : IntegrableOn (fun t ↦ z 0 t - v * t) (Ici 0) volume)
    (hσ : ω * ∫ t in Ici (0 : ℝ), |z 0 t - v * t| ≤ σ * eqSpacing α ω d v)
    (hq_init_sum : Summable fun m : ℕ ↦ |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v|)
    (hθ : ∑' m : ℕ, |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v| ≤
      θ * eqSpacing α ω d v)
    (hv_init_sum : Summable fun m : ℕ ↦ |derivWithin (z (m + 1)) (Ici 0) 0 - v|)
    (hβ : ∑' m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - v| ≤ β * v) :
    let a := eqSpacing α ω d v
    let η := 2 * (θ + β * v / (a * ω) + σ)
    ∀ k, 2 ≤ k → ∀ t, 0 ≤ t →
      (1 - 2 * η) * a ≤ spacing z k t ∧ spacing z k t ≤ (1 + 2 * η) * a := by
  intro a η k hk t ht
  have hdev := (deviation_restricted_le hω hα_low hα_high hd hv hz hz₀ hq₀_int hσ hq_init_sum hθ
    hv_init_sum hβ).2
  have h1 := abs_le.mp (hdev (k - 1) (by omega) t ht)
  have h2 := abs_le.mp (hdev k (by omega) t ht)
  have hsp : spacing z k t = a + (z (k - 1) t - (v * t - ((k - 1 : ℕ) : ℝ) * a)) -
      (z k t - (v * t - (k : ℝ) * a)) := by
    rw [spacing_apply, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  rw [hsp]
  constructor <;> linarith

/-- General leader-bounded restricted stability (`√2 ω ≤ α ≤ 2ω`): given an additional leader
`L^∞` bound `∀ t ≥ 0, |z_0(t) - v t| ≤ δ a`, every spacing `r_k(t)` (`k ≥ 1`, `t ≥ 0`) satisfies
`1 - (max δ η + η) ≤ r_k(t) / a ≤ 1 + (max δ η + η)`. -/
theorem th_stability_4_general {α ω d v σ θ β δ : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω) (hd : 0 < d) (hv : 0 ≤ v)
    (hz : IsTrafficSolution α ω d z) (hz₀ : ContinuousOn (z 0) (Ici 0))
    (hq₀_int : IntegrableOn (fun t ↦ z 0 t - v * t) (Ici 0) volume)
    (hσ : ω * ∫ t in Ici (0 : ℝ), |z 0 t - v * t| ≤ σ * eqSpacing α ω d v)
    (hq_init_sum : Summable fun m : ℕ ↦ |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v|)
    (hθ : ∑' m : ℕ, |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v| ≤
      θ * eqSpacing α ω d v)
    (hv_init_sum : Summable fun m : ℕ ↦ |derivWithin (z (m + 1)) (Ici 0) 0 - v|)
    (hβ : ∑' m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - v| ≤ β * v)
    (hlead : ∀ t, 0 ≤ t → |z 0 t - v * t| ≤ δ * eqSpacing α ω d v) :
    let a := eqSpacing α ω d v
    let η := 2 * (θ + β * v / (a * ω) + σ)
    (∀ k, 1 ≤ k → ∀ t, 0 ≤ t →
      (1 - (max δ η + η)) * a ≤ spacing z k t ∧ spacing z k t ≤ (1 + (max δ η + η)) * a) ∧
    (((1 - (max δ η + η)) * a : ℝ) : EReal) ≤ infSpacing z ∧
      infSpacing z ≤ supSpacing z ∧
      supSpacing z ≤ (((1 + (max δ η + η)) * a : ℝ) : EReal) ∧
      supSpacing z < ⊤ := by
  intro a η
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  have ha : 0 < a := eqSpacing_pos hα0.le hd hv
  have ⟨_, hdev⟩ := deviation_restricted_le hω hα_low hα_high hd hv hz hz₀ hq₀_int hσ
    hq_init_sum hθ hv_init_sum hβ
  have hr : ∀ k, 1 ≤ k → ∀ t, 0 ≤ t →
      (1 - (max δ η + η)) * a ≤ spacing z k t ∧ spacing z k t ≤ (1 + (max δ η + η)) * a := by
    intro k hk t ht
    have hprev : |z (k - 1) t - (v * t - ((k - 1 : ℕ) : ℝ) * a)| ≤ max δ η * a := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · have h0 : |z (1 - 1) t - (v * t - ((1 - 1 : ℕ) : ℝ) * a)| ≤ δ * a := by
          simpa only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero] using hlead t ht
        exact le_trans h0 (mul_le_mul_of_nonneg_right (le_max_left δ η) ha.le)
      · exact le_trans (hdev (k - 1) (by omega) t ht)
          (mul_le_mul_of_nonneg_right (le_max_right δ η) ha.le)
    have hcur := abs_le.mp (hdev k hk t ht)
    have hprev' := abs_le.mp hprev
    have hsp : spacing z k t = a + (z (k - 1) t - (v * t - ((k - 1 : ℕ) : ℝ) * a)) -
        (z k t - (v * t - (k : ℝ) * a)) := by
      rw [spacing_apply, Nat.cast_sub hk, Nat.cast_one]
      ring
    rw [hsp]
    constructor <;> linarith
  have hsup : supSpacing z ≤ (((1 + (max δ η + η)) * a : ℝ) : EReal) :=
    supSpacing_le_iff.mpr fun k hk t ht ↦ (hr k hk t ht).2
  exact ⟨hr, le_infSpacing_iff.mpr fun k hk t ht ↦ (hr k hk t ht).1, infSpacing_le_supSpacing z,
    hsup, lt_of_le_of_lt hsup (EReal.coe_lt_top _)⟩

/-- Repaired Theorem 5 (`√2 ω ≤ α ≤ 2ω`): when the leader additionally
satisfies `|z_0(t) - v t| ≤ η a` for all `t ≥ 0`, all spacings satisfy `(1 - 2η)a ≤ I ≤ S ≤
(1 + 2η)a` and `S < ∞`. -/
theorem th_stability_4 {α ω d v σ θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω) (hd : 0 < d) (hv : 0 ≤ v)
    (hz : IsTrafficSolution α ω d z) (hz₀ : ContinuousOn (z 0) (Ici 0))
    (hq₀_int : IntegrableOn (fun t ↦ z 0 t - v * t) (Ici 0) volume)
    (hσ : ω * ∫ t in Ici (0 : ℝ), |z 0 t - v * t| ≤ σ * eqSpacing α ω d v)
    (hq_init_sum : Summable fun m : ℕ ↦ |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v|)
    (hθ : ∑' m : ℕ, |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v| ≤
      θ * eqSpacing α ω d v)
    (hv_init_sum : Summable fun m : ℕ ↦ |derivWithin (z (m + 1)) (Ici 0) 0 - v|)
    (hβ : ∑' m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - v| ≤ β * v)
    (hlead : ∀ t, 0 ≤ t →
      |z 0 t - v * t| ≤ 2 * (θ + β * v / (eqSpacing α ω d v * ω) + σ) * eqSpacing α ω d v) :
    let a := eqSpacing α ω d v
    let η := 2 * (θ + β * v / (a * ω) + σ)
    (((1 - 2 * η) * a : ℝ) : EReal) ≤ infSpacing z ∧
      infSpacing z ≤ supSpacing z ∧
      supSpacing z ≤ (((1 + 2 * η) * a : ℝ) : EReal) ∧
      supSpacing z < ⊤ := by
  intro a η
  have hgen := th_stability_4_general hω hα_low hα_high hd hv hz hz₀ hq₀_int hσ hq_init_sum hθ
    hv_init_sum hβ hlead
  dsimp only at hgen
  rw [max_self, show η + η = 2 * η by ring] at hgen
  exact hgen.2

/-- Safety corollary to `th_stability_4`: under the leader `L^∞` bound `|z_0(t) - v t| ≤ η a`,
the smallness condition `θ + β v / (a ω) + σ < 1 / 4` implies collision-freeness `0 < I` and
uniform boundedness `S < ∞`. -/
theorem th_stability_4_safety {α ω d v σ θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω) (hd : 0 < d) (hv : 0 ≤ v)
    (hz : IsTrafficSolution α ω d z) (hz₀ : ContinuousOn (z 0) (Ici 0))
    (hq₀_int : IntegrableOn (fun t ↦ z 0 t - v * t) (Ici 0) volume)
    (hσ : ω * ∫ t in Ici (0 : ℝ), |z 0 t - v * t| ≤ σ * eqSpacing α ω d v)
    (hq_init_sum : Summable fun m : ℕ ↦ |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v|)
    (hθ : ∑' m : ℕ, |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v| ≤
      θ * eqSpacing α ω d v)
    (hv_init_sum : Summable fun m : ℕ ↦ |derivWithin (z (m + 1)) (Ici 0) 0 - v|)
    (hβ : ∑' m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - v| ≤ β * v)
    (hlead : ∀ t, 0 ≤ t →
      |z 0 t - v * t| ≤ 2 * (θ + β * v / (eqSpacing α ω d v * ω) + σ) * eqSpacing α ω d v)
    (hsmall : θ + β * v / (eqSpacing α ω d v * ω) + σ < 1 / 4) :
    (0 : EReal) < infSpacing z ∧ supSpacing z < ⊤ := by
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  have ha : 0 < eqSpacing α ω d v := eqSpacing_pos hα0.le hd hv
  have hstab := th_stability_4 hω hα_low hα_high hd hv hz hz₀ hq₀_int hσ hq_init_sum hθ
    hv_init_sum hβ hlead
  dsimp only at hstab
  set a := eqSpacing α ω d v
  set η := 2 * (θ + β * v / (a * ω) + σ)
  have hpos : (0 : ℝ) < (1 - 2 * η) * a := mul_pos (by dsimp [η]; linarith) ha
  exact ⟨lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hpos) hstab.1, hstab.2.2.2⟩

/-- Unconditional tail safety corollary to `th_stability_4_tail`: without any leader `L^∞`
assumption, `θ + β v / (a ω) + σ < 1 / 4` guarantees a positive uniform lower bound on `r_k(t)`
for all `k ≥ 2` and `t ≥ 0`. -/
theorem th_stability_4_tail_safety {α ω d v σ θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω) (hd : 0 < d) (hv : 0 ≤ v)
    (hz : IsTrafficSolution α ω d z) (hz₀ : ContinuousOn (z 0) (Ici 0))
    (hq₀_int : IntegrableOn (fun t ↦ z 0 t - v * t) (Ici 0) volume)
    (hσ : ω * ∫ t in Ici (0 : ℝ), |z 0 t - v * t| ≤ σ * eqSpacing α ω d v)
    (hq_init_sum : Summable fun m : ℕ ↦ |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v|)
    (hθ : ∑' m : ℕ, |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v| ≤
      θ * eqSpacing α ω d v)
    (hv_init_sum : Summable fun m : ℕ ↦ |derivWithin (z (m + 1)) (Ici 0) 0 - v|)
    (hβ : ∑' m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - v| ≤ β * v)
    (hsmall : θ + β * v / (eqSpacing α ω d v * ω) + σ < 1 / 4) :
    let a := eqSpacing α ω d v
    let η := 2 * (θ + β * v / (a * ω) + σ)
    0 < (1 - 2 * η) * a ∧
      ∀ k, 2 ≤ k → ∀ t, 0 ≤ t →
        (1 - 2 * η) * a ≤ spacing z k t ∧ spacing z k t ≤ (1 + 2 * η) * a := by
  intro a η
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  have ha : 0 < a := eqSpacing_pos hα0.le hd hv
  have htail := th_stability_4_tail hω hα_low hα_high hd hv hz hz₀ hq₀_int hσ hq_init_sum hθ
    hv_init_sum hβ
  exact ⟨mul_pos (by dsimp [η]; linarith) ha, htail⟩

/-! ### Theorem 6: Non-Stationary Restricted Stability (`√2 ω ≤ α ≤ 2ω`) -/

private lemma spacingDeviation_restricted_sharp {α ω d σ θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω) (hd : 0 < d)
    (hz : IsTrafficSolution α ω d z) (hz₀ : IsC2OnIci (z 0))
    (hz₀_int : IntegrableOn (fun t ↦
      derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t)
      (Ici 0) volume)
    (hσ : (1 / ω) * ∫ t in Ici (0 : ℝ),
      |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t| ≤
      σ * d)
    (hr_init_sum : Summable fun m : ℕ ↦ |spacing z (m + 1) 0 - d|)
    (hθ : ∑' m : ℕ, |spacing z (m + 1) 0 - d| ≤ θ * d)
    (hv_init_sum : Summable fun m : ℕ ↦
      |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0|)
    (hβ : ∑' m : ℕ, |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0| ≤ β) :
    let M : ℝ := max (6 / Real.pi) (1 + √2 / Real.pi)
    let η : ℝ := 2 * (θ + β / (ω * d) + σ)
    0 ≤ θ + β / (ω * d) + σ ∧
      0 < M ∧ M < 2 ∧
      ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → |spacing z k t - d| ≤ (M / 2) * η * d := by
  intro M η
  have hθ0 : 0 ≤ θ :=
    nonneg_of_mul_nonneg_left (le_trans (tsum_nonneg fun _ ↦ abs_nonneg _) hθ) hd
  have hβ0 : 0 ≤ β := le_trans (tsum_nonneg fun _ ↦ abs_nonneg _) hβ
  have hσ0 : 0 ≤ σ :=
    nonneg_of_mul_nonneg_left
      (le_trans (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _))
        hσ) hd
  have htot0 : 0 ≤ θ + β / (ω * d) + σ := by
    have hdiv : 0 ≤ β / (ω * d) := div_nonneg hβ0 (mul_pos hω hd).le
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hM_lt2 : M < 2 := max_lt six_div_pi_lt_two one_add_sqrt_two_div_pi_lt_two
  refine ⟨htot0, hM_pos, hM_lt2, fun k hk t ht ↦ ?_⟩
  let x : ℕ → ℝ → ℝ := fun m s ↦
    if m = 0 then
      (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) s + α * derivWithin (z 0) (Ici 0) s) /
        ω ^ 2
    else spacing z m s - d
  have hx : IsAuxiliarySolution α ω x := isAuxiliarySolution_spacingDeviation hω.ne' hz hz₀
  have hx0_eq : x 0 = fun s ↦
      (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) s + α * derivWithin (z 0) (Ici 0) s) /
        ω ^ 2 := by
    ext s; simp [x]
  have hx0_cont : ContinuousOn (x 0) (Ici 0) := by
    rw [hx0_eq]
    exact ((isC2OnIci_def.mp hz₀).2.2.add
      (continuousOn_const.mul hz₀.continuousOn_derivWithin)).div_const (ω ^ 2)
  have hx0_int : IntegrableOn (x 0) (Ici 0) volume := by
    rw [hx0_eq]
    exact hz₀_int.div_const (ω ^ 2)
  have hx_init_sum : Summable fun m : ℕ ↦ |x (m + 1) 0| := by
    refine hr_init_sum.congr fun m ↦ ?_
    simp [x]
  have hv_init_sum' : Summable fun m : ℕ ↦ |derivWithin (x (m + 1)) (Ici 0) 0| := by
    refine hv_init_sum.congr fun m ↦ ?_
    have hfun : x (m + 1) = fun s ↦ spacing z (m + 1) s - d := by ext s; simp [x]
    rw [hfun, derivWithin_spacingDeviation_zero hz ((isC2OnIci_def.mp hz₀).1 0 le_rfl)
      (by omega)]
    simp
  have hsharp := (isAuxiliarySolution_restricted_bound hω hα_low hα_high hx hx0_cont hx0_int
    hx_init_sum hv_init_sum' hk ht).1
  have hk0 : k ≠ 0 := by omega
  have hxk_eq : x k t = spacing z k t - d := by simp [x, hk0]
  have hq_sum_le : ∑' m : ℕ, |x (m + 1) 0| ≤ θ * d := by
    have heq : (fun m : ℕ ↦ |x (m + 1) 0|) = fun m : ℕ ↦ |spacing z (m + 1) 0 - d| := by
      ext m; simp [x]
    rw [heq]; exact hθ
  have hv_sum_le : ∑' m : ℕ, |derivWithin (x (m + 1)) (Ici 0) 0| ≤ β := by
    have heq : (fun m : ℕ ↦ |derivWithin (x (m + 1)) (Ici 0) 0|) =
        fun m : ℕ ↦ |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0| := by
      ext m
      have hfun : x (m + 1) = fun s ↦ spacing z (m + 1) s - d := by ext s; simp [x]
      rw [hfun, derivWithin_spacingDeviation_zero hz ((isC2OnIci_def.mp hz₀).1 0 le_rfl)
        (by omega)]
      simp
    rw [heq]; exact hβ
  have hI_eq : ω * ∫ u in Ici (0 : ℝ), |x 0 u| =
      (1 / ω) * ∫ u in Ici (0 : ℝ),
        |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) u + α * derivWithin (z 0) (Ici 0) u| := by
    have hfun : (fun u ↦ |x 0 u|) = fun u ↦
        (ω ^ 2)⁻¹ *
          |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) u +
            α * derivWithin (z 0) (Ici 0) u| := by
      ext u
      rw [hx0_eq]
      dsimp only
      rw [abs_div, abs_of_pos (sq_pos_of_pos hω), div_eq_inv_mul]
    rw [hfun, MeasureTheory.integral_const_mul, ← mul_assoc]
    congr 1
    field_simp [hω.ne']
  have hI_le : ω * ∫ u in Ici (0 : ℝ), |x 0 u| ≤ σ * d := by
    rw [hI_eq]; exact hσ
  have hM1 : 6 / Real.pi ≤ M := le_max_left _ _
  have hM2 : 1 + √2 / Real.pi ≤ M := le_max_right _ _
  have h1 : (6 / Real.pi) * ∑' m : ℕ, |x (m + 1) 0| ≤ M * (θ * d) :=
    mul_le_mul hM1 hq_sum_le (tsum_nonneg fun _ ↦ abs_nonneg _) hM_pos.le
  have h2 : ((1 + √2 / Real.pi) / ω) * ∑' m : ℕ, |derivWithin (x (m + 1)) (Ici 0) 0| ≤
      (M / ω) * β :=
    mul_le_mul (div_le_div_of_nonneg_right hM2 hω.le) hv_sum_le
      (tsum_nonneg fun _ ↦ abs_nonneg _) (by positivity)
  have h3 : ω * (1 + √2 / Real.pi) * ∫ u in Ici (0 : ℝ), |x 0 u| ≤ M * (σ * d) := by
    have hrew : ω * (1 + √2 / Real.pi) * ∫ u in Ici (0 : ℝ), |x 0 u| =
        (1 + √2 / Real.pi) * (ω * ∫ u in Ici (0 : ℝ), |x 0 u|) := by ring
    rw [hrew]
    exact mul_le_mul hM2 hI_le
      (mul_nonneg hω.le (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)) hM_pos.le
  have hrhs_eq : M * (θ * d) + (M / ω) * β + M * (σ * d) = (M / 2) * η * d := by
    dsimp only [η]
    field_simp [hω.ne', hd.ne']
  rw [← hxk_eq]
  exact le_trans hsharp (hrhs_eq ▸ add_le_add (add_le_add h1 h2) h3)

/-- Non-strict boundary version of Theorem 6 (`√2 ω ≤ α ≤ 2ω`): valid
for all nonnegative `θ, β, σ` (including exact stationary flow `η = 0`), yielding
`(1 - η)d ≤ I ≤ S ≤ (1 + η)d` and `S < ∞`. -/
theorem th_stability_5 {α ω d σ θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω) (hd : 0 < d)
    (hz : IsTrafficSolution α ω d z) (hz₀ : IsC2OnIci (z 0))
    (hz₀_int : IntegrableOn (fun t ↦
      derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t)
      (Ici 0) volume)
    (hσ : (1 / ω) * ∫ t in Ici (0 : ℝ),
      |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t| ≤
      σ * d)
    (hr_init_sum : Summable fun m : ℕ ↦ |spacing z (m + 1) 0 - d|)
    (hθ : ∑' m : ℕ, |spacing z (m + 1) 0 - d| ≤ θ * d)
    (hv_init_sum : Summable fun m : ℕ ↦
      |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0|)
    (hβ : ∑' m : ℕ, |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0| ≤ β) :
    let η := 2 * (θ + β / (ω * d) + σ)
    (((1 - η) * d : ℝ) : EReal) ≤ infSpacing z ∧
      infSpacing z ≤ supSpacing z ∧
      supSpacing z ≤ (((1 + η) * d : ℝ) : EReal) ∧
      supSpacing z < ⊤ := by
  intro η
  obtain ⟨htot0, _, hM_lt2, hpt⟩ := spacingDeviation_restricted_sharp hω hα_low hα_high hd hz hz₀
    hz₀_int hσ hr_init_sum hθ hv_init_sum hβ
  have hle : ∀ k, 1 ≤ k → ∀ t, 0 ≤ t →
      (1 - η) * d ≤ spacing z k t ∧ spacing z k t ≤ (1 + η) * d := by
    intro k hk t ht
    have h1 := hpt k hk t ht
    have hη_nn : 0 ≤ η * d := mul_nonneg (by dsimp [η]; linarith) hd.le
    have hhalf : max (6 / Real.pi) (1 + √2 / Real.pi) / 2 ≤ 1 := by linarith
    have h2 : max (6 / Real.pi) (1 + √2 / Real.pi) / 2 * η * d ≤ η * d := by
      calc max (6 / Real.pi) (1 + √2 / Real.pi) / 2 * η * d
          = (max (6 / Real.pi) (1 + √2 / Real.pi) / 2) * (η * d) := by ring
        _ ≤ 1 * (η * d) := mul_le_mul_of_nonneg_right hhalf hη_nn
        _ = η * d := one_mul _
    have habs := abs_le.mp (le_trans h1 h2)
    constructor <;> linarith
  have hsup : supSpacing z ≤ (((1 + η) * d : ℝ) : EReal) :=
    supSpacing_le_iff.mpr fun k hk t ht ↦ (hle k hk t ht).2
  exact ⟨le_infSpacing_iff.mpr fun k hk t ht ↦ (hle k hk t ht).1, infSpacing_le_supSpacing z, hsup,
    lt_of_le_of_lt hsup (EReal.coe_lt_top _)⟩

/-- Strict form of Theorem 6 (`√2 ω ≤ α ≤ 2ω`): whenever at least one
perturbation is nonzero (`0 < θ + β / (ω d) + σ`), the sharp contour constants `< 2` yield the
strict bounds `(1 - η)d < I ≤ S < (1 + η)d`. -/
theorem th_stability_5_strict {α ω d σ θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω) (hd : 0 < d)
    (hz : IsTrafficSolution α ω d z) (hz₀ : IsC2OnIci (z 0))
    (hz₀_int : IntegrableOn (fun t ↦
      derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t)
      (Ici 0) volume)
    (hσ : (1 / ω) * ∫ t in Ici (0 : ℝ),
      |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t| ≤
      σ * d)
    (hr_init_sum : Summable fun m : ℕ ↦ |spacing z (m + 1) 0 - d|)
    (hθ : ∑' m : ℕ, |spacing z (m + 1) 0 - d| ≤ θ * d)
    (hv_init_sum : Summable fun m : ℕ ↦
      |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0|)
    (hβ : ∑' m : ℕ, |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0| ≤ β)
    (hpos : 0 < θ + β / (ω * d) + σ) :
    let η := 2 * (θ + β / (ω * d) + σ)
    (((1 - η) * d : ℝ) : EReal) < infSpacing z ∧
      infSpacing z ≤ supSpacing z ∧
      supSpacing z < (((1 + η) * d : ℝ) : EReal) := by
  intro η
  obtain ⟨_, _, hM_lt2, hpt⟩ := spacingDeviation_restricted_sharp hω hα_low hα_high hd hz hz₀
    hz₀_int hσ hr_init_sum hθ hv_init_sum hβ
  set M : ℝ := max (6 / Real.pi) (1 + √2 / Real.pi)
  have hηd : 0 < η * d := mul_pos (by dsimp [η]; linarith) hd
  have hhalf_lt : M / 2 < 1 := by linarith
  have hgap : (M / 2) * η * d < η * d := by
    calc (M / 2) * η * d = (M / 2) * (η * d) := by ring
      _ < 1 * (η * d) := mul_lt_mul_of_pos_right hhalf_lt hηd
      _ = η * d := one_mul _
  have hlo : (1 - η) * d < (1 - (M / 2) * η) * d := by nlinarith
  have hhi : (1 + (M / 2) * η) * d < (1 + η) * d := by nlinarith
  have hinf : (((1 - (M / 2) * η) * d : ℝ) : EReal) ≤ infSpacing z :=
    le_infSpacing_iff.mpr fun k hk t ht ↦ by linarith [(abs_le.mp (hpt k hk t ht)).1]
  have hsup : supSpacing z ≤ (((1 + (M / 2) * η) * d : ℝ) : EReal) :=
    supSpacing_le_iff.mpr fun k hk t ht ↦ by linarith [(abs_le.mp (hpt k hk t ht)).2]
  exact ⟨lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlo) hinf, infSpacing_le_supSpacing z,
    lt_of_le_of_lt hsup (EReal.coe_lt_coe_iff.mpr hhi)⟩

/-- Safety corollary to `th_stability_5`: when `θ + β / (ω d) + σ < 1 / 2`, all spacings stay
strictly positive and uniformly bounded (`0 < I` and `S < ∞`). -/
theorem th_stability_5_safety {α ω d σ θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (hα_high : α ≤ 2 * ω) (hd : 0 < d)
    (hz : IsTrafficSolution α ω d z) (hz₀ : IsC2OnIci (z 0))
    (hz₀_int : IntegrableOn (fun t ↦
      derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t)
      (Ici 0) volume)
    (hσ : (1 / ω) * ∫ t in Ici (0 : ℝ),
      |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t| ≤
      σ * d)
    (hr_init_sum : Summable fun m : ℕ ↦ |spacing z (m + 1) 0 - d|)
    (hθ : ∑' m : ℕ, |spacing z (m + 1) 0 - d| ≤ θ * d)
    (hv_init_sum : Summable fun m : ℕ ↦
      |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0|)
    (hβ : ∑' m : ℕ, |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0| ≤ β)
    (hsmall : θ + β / (ω * d) + σ < 1 / 2) :
    (0 : EReal) < infSpacing z ∧ supSpacing z < ⊤ := by
  have hstab := th_stability_5 hω hα_low hα_high hd hz hz₀ hz₀_int hσ hr_init_sum hθ
    hv_init_sum hβ
  dsimp only at hstab
  set η := 2 * (θ + β / (ω * d) + σ)
  have hpos : (0 : ℝ) < (1 - η) * d := mul_pos (by dsimp [η]; linarith) hd
  exact ⟨lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hpos) hstab.1, hstab.2.2.2⟩

end Papers.arxiv_1512_08185
