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

public import Papers.arxiv_1512_08185.SaddlePointMethod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Saddle-Point Instability for Underdamped One-Way Traffic Flow

This module establishes the steepest-descent asymptotic formula (`th_instab_2`), its ratio and
spacing-difference counterparts (`th_instab_2_ratio`, `th_instab_2_spacing`,
`posPerturb_spacing_asymptotic`), the positive-growth-rate lemma (`lemma_f_mu`), and global
spacing instability (`I = -∞`, `S = +∞`) for `0 ≤ α < √2 ω` (`corollary_2`,
`corollary_2_posPerturb`, `corollary_2_general_ic`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1512_08185.th_instab_2`, `Papers.arxiv_1512_08185.th_instab_2_ratio`:
  ray asymptotics along `t = μ k` (`μ > 1 / τ`) for a single-particle velocity perturbation in
  the underdamped regime `0 ≤ α < 2ω`.
- `Papers.arxiv_1512_08185.th_instab_2_spacing`,
  `Papers.arxiv_1512_08185.posPerturb_spacing_asymptotic`: ray asymptotics for spacing
  deviations `r_{k+1}(μ k) - a` under velocity and position perturbations, with nonzero complex
  saddle amplitudes.
- `Papers.arxiv_1512_08185.lemma_f_mu`: positivity of `saddleRate α ω μ` on a right
  neighborhood `(1 / τ, 1 / τ + δ)` whenever `0 ≤ α < √2 ω`.
- `Papers.arxiv_1512_08185.exists_freq_cos_pos_neg`: existence of arbitrarily large indices
  `k, k'` with `cos(k Ω + φ) ≥ √2 / 2` and `cos(k' Ω + φ) ≤ -(√2 / 2)` for `Ω ∈ (0, π / 2)`.
- `Papers.arxiv_1512_08185.corollary_2`, `Papers.arxiv_1512_08185.corollary_2_posPerturb`,
  `Papers.arxiv_1512_08185.corollary_2_general_ic`: unbounded spacing oscillations
  `infSpacing z = ⊥ ∧ supSpacing z = ⊤` for `0 ≤ α < √2 ω`.
- `Papers.arxiv_1512_08185.exists_velPerturb_trafficSolution`: non-vacuity witness for
  `th_instab_2` and `corollary_2`.

## Source correspondence

Corresponds to Section 2.2 (Theorem 8, Equation (20), and Corollary 2 on lines 537–574) and
Section 4.2 (Equation (51) and Lemma 6 on lines 1290–1380) of `arXiv:1512.08185v1` (`main.tex`).

## Formalization Notes

- In `main.tex` (lines 1170, 1316, 1323–1328), the derivation omits the factor
  `-(z^2 + α z + ω^2)^{-1}` inside Equations (46)–(47) and drops the factor `1 / 2` in
  `φ_+ = π / 2 - (1 / 2) arg S''(z_+)`. Retaining both gives the true amplitude
  `saddleAmp ε α ω μ = ε √(μ / (2 π τ ν))` and phase
  `saddlePhase α ω μ = π / 4 - (1 / 2) arctan(ν)`, while `saddleRate` (`f(μ)`) and `saddleFreq`
  (`Ω(μ)`) match lines 552–555 verbatim.
- Lemma 6 (`main.tex:1337–1338`) states `α ≤ √2 ω` and writes `1 / r` in the open interval
  `(1 / r, 1 / r + δ)`. At the boundary `α = √2 ω`, `f(1 / τ) = 0` and `f(μ) < 0` for all
  `μ > 1 / τ`; `lemma_f_mu` assumes the sharp strict inequality `α < √2 ω` and uses `1 / τ`.
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory Complex

/-! ### Stationary Deviation Initial Data and Polar Saddle Algebra -/

/-- Right-derivative shift for `q_m(t) = z_m(t) - (v t - m a)` at `t = 0`. -/
private lemma deviation_derivWithin_zero {α ω d v : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) {m : ℕ} (hm : 1 ≤ m) :
    derivWithin (fun t ↦ z m t - (v * t - (m : ℝ) * eqSpacing α ω d v)) (Ici 0) 0 =
      derivWithin (z m) (Ici 0) 0 - v := by
  have hzm := (isTrafficSolution_def.mp hz m hm 0 le_rfl).1
  have hstat : HasDerivWithinAt (fun t ↦ v * t - (m : ℝ) * eqSpacing α ω d v) v (Ici 0) 0 := by
    have hd : HasDerivAt (fun t ↦ v * t - (m : ℝ) * eqSpacing α ω d v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul v).sub_const
        ((m : ℝ) * eqSpacing α ω d v)
    exact hd.hasDerivWithinAt
  exact (hzm.sub hstat).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)

/-- Stationary deviation `q_k(t) = z_k(t) - (v t - k a)` for a velocity perturbation satisfies
`IsAuxiliarySolution` with `q_0 ≡ 0`, `q_m(0) = 0`, `q_1'(0) = ε`, and `q_m'(0) = 0` (`m ≥ 2`). -/
private lemma deviation_velPerturb_init {α ω d v ε : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hz : IsTrafficSolution α ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t)
    (hz_init : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v)
    (hv1 : derivWithin (z 1) (Ici 0) 0 = v + ε)
    (hvm : ∀ m, 2 ≤ m → derivWithin (z m) (Ici 0) 0 = v) :
    let q : ℕ → ℝ → ℝ := fun k t ↦ z k t - (v * t - (k : ℝ) * eqSpacing α ω d v)
    IsAuxiliarySolution α ω q ∧ (∀ t, 0 ≤ t → q 0 t = 0) ∧ (∀ m, 1 ≤ m → q m 0 = 0) ∧
      derivWithin (q 1) (Ici 0) 0 = ε ∧
      (∀ m, 2 ≤ m → derivWithin (q m) (Ici 0) 0 = 0) := by
  refine ⟨isAuxiliarySolution_deviation (v := v) hω.ne' hz, ?_, ?_, ?_, ?_⟩
  · intro t ht; simp [hz₀ t ht]
  · intro m _; simp [hz_init m]
  · rw [deviation_derivWithin_zero hz le_rfl, hv1]; ring
  · intro m hm; rw [deviation_derivWithin_zero hz (by omega), hvm m hm, sub_self]

/-- Stationary deviation `q_k(t) = z_k(t) - (v t - k a)` for a position perturbation satisfies
`IsAuxiliarySolution` with `q_0 ≡ 0`, `q_1(0) = ε₁`, `q_m(0) = 0` (`m ≥ 2`), and
`q_m'(0) = 0` (`m ≥ 1`). -/
private lemma deviation_posPerturb_init {α ω d v ε₁ : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hz : IsTrafficSolution α ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t)
    (hz1_init : z 1 0 = -eqSpacing α ω d v + ε₁)
    (hzm_init : ∀ m, 2 ≤ m → z m 0 = -(m : ℝ) * eqSpacing α ω d v)
    (hv_init : ∀ m, 1 ≤ m → derivWithin (z m) (Ici 0) 0 = v) :
    let q : ℕ → ℝ → ℝ := fun k t ↦ z k t - (v * t - (k : ℝ) * eqSpacing α ω d v)
    IsAuxiliarySolution α ω q ∧ (∀ t, 0 ≤ t → q 0 t = 0) ∧ q 1 0 = ε₁ ∧
      (∀ m, 2 ≤ m → q m 0 = 0) ∧
      (∀ m, 1 ≤ m → derivWithin (q m) (Ici 0) 0 = 0) := by
  refine ⟨isAuxiliarySolution_deviation (v := v) hω.ne' hz, ?_, ?_, ?_, ?_⟩
  · intro t ht; simp [hz₀ t ht]
  · simp [hz1_init]
  · intro m hm; simp [hzm_init m hm]
  · intro m hm; rw [deviation_derivWithin_zero hz hm, hv_init m hm, sub_self]

/-- Algebraic identity relating spacing deviation `r_{k+1}(t) - a` to `q_k(t) - q_{k+1}(t)`. -/
private lemma spacing_sub_eqSpacing_eq_deviation_sub (z : ℕ → ℝ → ℝ) (α ω d v : ℝ)
    (k : ℕ) (t : ℝ) :
    spacing z (k + 1) t - eqSpacing α ω d v =
      (z k t - (v * t - (k : ℝ) * eqSpacing α ω d v)) -
        (z (k + 1) t - (v * t - ((k + 1 : ℕ) : ℝ) * eqSpacing α ω d v)) := by
  simp only [spacing_apply, Nat.add_sub_cancel]
  push_cast
  ring

/-- Polar factorization `1 + i ν = μ τ exp(i arctan ν)` for `μ > 1 / τ`. -/
private lemma one_add_I_mul_saddleNu_polar {α ω μ : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ) :
    (1 : ℂ) + I * (saddleNu α ω μ : ℂ) =
      ((μ * underdampedTau α ω : ℝ) : ℂ) *
        Complex.exp (I * (Real.arctan (saddleNu α ω μ) : ℂ)) := by
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hsqrt : √(1 + saddleNu α ω μ ^ 2) = μ * underdampedTau α ω := by
    rw [one_add_saddleNu_sq hα0 hα hμ,
      show μ ^ 2 * underdampedTau α ω ^ 2 = (μ * underdampedTau α ω) ^ 2 by ring,
      Real.sqrt_sq (mul_pos hμ_pos hτ).le]
  rw [mul_comm I (Real.arctan (saddleNu α ω μ) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan, hsqrt]
  push_cast
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
  have hτC : (underdampedTau α ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  field_simp [hμC, hτC]

/-- Polar factorization `ν + i = μ τ exp(i (π / 2 - arctan ν))` for `μ > 1 / τ`. -/
private lemma saddleNu_add_I_polar {α ω μ : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ) :
    (saddleNu α ω μ : ℂ) + I =
      ((μ * underdampedTau α ω : ℝ) : ℂ) *
        Complex.exp (I * ((Real.pi / 2 - Real.arctan (saddleNu α ω μ) : ℝ) : ℂ)) := by
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hsqrt : √(1 + saddleNu α ω μ ^ 2) = μ * underdampedTau α ω := by
    rw [one_add_saddleNu_sq hα0 hα hμ,
      show μ ^ 2 * underdampedTau α ω ^ 2 = (μ * underdampedTau α ω) ^ 2 by ring,
      Real.sqrt_sq (mul_pos hμ_pos hτ).le]
  rw [mul_comm I ((Real.pi / 2 - Real.arctan (saddleNu α ω μ) : ℝ) : ℂ), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.sin_arctan, Real.cos_arctan, hsqrt]
  push_cast
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
  have hτC : (underdampedTau α ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  field_simp [hμC, hτC]

/-- Exact polar evaluation of `(P(z_+))^{-1} (π / b)^{1/2}` arising in
`tendsto_saddleIntegral_scaled`, yielding amplitude `π √(μ / (2 π τ ν))` and angle
`φ_0(μ) - π / 2`. -/
private lemma saddle_prefactor_polar {α ω μ : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ) :
    let b : ℂ := (1 / 2 : ℂ) *
      (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) *
        ((saddleNu α ω μ : ℂ) + I))
    (charPolyC α ω (saddlePlus α ω μ))⁻¹ * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) =
      ((Real.pi * √(μ / (2 * Real.pi * underdampedTau α ω * saddleNu α ω μ)) : ℝ) : ℂ) *
        Complex.exp (I * ((saddlePhase α ω μ - Real.pi / 2 : ℝ) : ℂ)) := by
  intro b
  set τ := underdampedTau α ω
  set ν := saddleNu α ω μ
  set θ := Real.arctan ν
  have hτ : 0 < τ := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hν_pos : 0 < ν := saddleNu_pos hα0 hα hμ
  have hθ_pos : 0 < θ := by
    dsimp [θ]; rw [← Real.arctan_zero]; exact Real.arctan_lt_arctan_iff.mpr hν_pos
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two ν
  have hP_polar :
      (charPolyC α ω (saddlePlus α ω μ))⁻¹ =
        ((μ / (2 * τ) : ℝ) : ℂ) * Complex.exp (-(I * (θ : ℂ))) := by
    rw [charPolyC_saddlePlus hα0 hα hμ, one_add_I_mul_saddleNu_polar hα0 hα hμ]
    have hcoeff : ((2 / μ ^ 2 : ℝ) : ℂ) * ((μ * τ : ℝ) : ℂ) = ((2 * τ / μ : ℝ) : ℂ) := by
      push_cast; field_simp [hμ_pos.ne']
    rw [← mul_assoc, hcoeff, mul_inv, ← Complex.exp_neg]
    push_cast
    rw [inv_div]
  have hb_polar :
      b = ((μ * ν / (2 * τ) : ℝ) : ℂ) *
        Complex.exp (I * ((Real.pi / 2 - θ : ℝ) : ℂ)) := by
    have hcoeff :
        (1 / 2 : ℂ) * (((ν / τ ^ 2 : ℝ) : ℂ) * ((μ * τ : ℝ) : ℂ)) =
          ((μ * ν / (2 * τ) : ℝ) : ℂ) := by
      push_cast; field_simp [hτ.ne']
    calc
      b = (1 / 2 : ℂ) * (((ν / τ ^ 2 : ℝ) : ℂ) * (((μ * τ : ℝ) : ℂ) *
            Complex.exp (I * ((Real.pi / 2 - θ : ℝ) : ℂ)))) := by
          dsimp only [b]; rw [saddleNu_add_I_polar hα0 hα hμ]
      _ = ((1 / 2 : ℂ) * (((ν / τ ^ 2 : ℝ) : ℂ) * ((μ * τ : ℝ) : ℂ))) *
            Complex.exp (I * ((Real.pi / 2 - θ : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hcoeff]
  set r : ℝ := 2 * Real.pi * τ / (μ * ν)
  have hr_pos : 0 < r := by positivity
  have hpi_div_b :
      (Real.pi : ℂ) / b = (r : ℂ) * Complex.exp (I * ((θ - Real.pi / 2 : ℝ) : ℂ)) := by
    have hexp_eq : -(I * ((Real.pi / 2 - θ : ℝ) : ℂ)) = I * ((θ - Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hr_eq : (Real.pi : ℂ) * ((μ * ν / (2 * τ) : ℝ) : ℂ)⁻¹ = (r : ℂ) := by
      dsimp only [r]; push_cast; field_simp [hμ_pos.ne', hν_pos.ne', hτ.ne']
    calc
      (Real.pi : ℂ) / b
          = (Real.pi : ℂ) * (((μ * ν / (2 * τ) : ℝ) : ℂ)⁻¹ *
              Complex.exp (-(I * ((Real.pi / 2 - θ : ℝ) : ℂ)))) := by
            rw [hb_polar, div_eq_mul_inv, mul_inv, ← Complex.exp_neg]
      _ = ((Real.pi : ℂ) * ((μ * ν / (2 * τ) : ℝ) : ℂ)⁻¹) *
            Complex.exp (I * ((θ - Real.pi / 2 : ℝ) : ℂ)) := by rw [hexp_eq]; ring
      _ = _ := by rw [hr_eq]
  have hpi_div_b_exp :
      (Real.pi : ℂ) / b =
        Complex.exp ((Real.log r : ℂ) + I * ((θ - Real.pi / 2 : ℝ) : ℂ)) := by
    rw [hpi_div_b, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos]
  have him_gt : -Real.pi < ((Real.log r : ℂ) + I * ((θ - Real.pi / 2 : ℝ) : ℂ)).im := by
    simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add]
    linarith [Real.pi_pos]
  have him_le : ((Real.log r : ℂ) + I * ((θ - Real.pi / 2 : ℝ) : ℂ)).im ≤ Real.pi := by
    simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add]
    linarith [Real.pi_pos]
  have hne : (Real.pi : ℂ) / b ≠ 0 := by rw [hpi_div_b_exp]; exact Complex.exp_ne_zero _
  have hcpow :
      ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) =
        (√r : ℂ) * Complex.exp (I * (((θ - Real.pi / 2) / 2 : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hne, hpi_div_b_exp, Complex.log_exp him_gt him_le]
    have hmul :
        ((Real.log r : ℂ) + I * ((θ - Real.pi / 2 : ℝ) : ℂ)) * (1 / 2 : ℂ) =
          ((Real.log r / 2 : ℝ) : ℂ) + I * (((θ - Real.pi / 2) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hsqrt_exp : Real.exp (Real.log r / 2) = √r := by
      have hsq : Real.exp (Real.log r / 2) ^ 2 = r := by
        rw [← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * (Real.log r / 2) = Real.log r by norm_num; ring,
          Real.exp_log hr_pos]
      nlinarith [Real.exp_pos (Real.log r / 2), Real.sqrt_nonneg r, Real.sq_sqrt hr_pos.le]
    rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, hsqrt_exp]
  rw [hP_polar, hcpow]
  have hmag :
      (μ / (2 * τ)) * √r = Real.pi * √(μ / (2 * Real.pi * τ * ν)) := by
    have hsq : ((μ / (2 * τ)) * √r) ^ 2 = (Real.pi * √(μ / (2 * Real.pi * τ * ν))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le, Real.sq_sqrt (by positivity)]
      dsimp only [r]
      field_simp [hτ.ne', hμ_pos.ne', hν_pos.ne', Real.pi_ne_zero]
    have hA_nn : 0 ≤ (μ / (2 * τ)) * √r :=
      mul_nonneg (div_nonneg hμ_pos.le (mul_pos two_pos hτ).le) (Real.sqrt_nonneg r)
    have hB_nn : 0 ≤ Real.pi * √(μ / (2 * Real.pi * τ * ν)) := by positivity
    exact (sq_eq_sq₀ hA_nn hB_nn).mp hsq
  have hphase :
      -(I * (θ : ℂ)) + I * (((θ - Real.pi / 2) / 2 : ℝ) : ℂ) =
        I * ((saddlePhase α ω μ - Real.pi / 2 : ℝ) : ℂ) := by
    rw [saddlePhase_apply]; push_cast; ring
  calc
    (((μ / (2 * τ) : ℝ) : ℂ) * Complex.exp (-(I * (θ : ℂ)))) *
        ((√r : ℂ) * Complex.exp (I * (((θ - Real.pi / 2) / 2 : ℝ) : ℂ)))
      = (((μ / (2 * τ)) * √r : ℝ) : ℂ) *
          (Complex.exp (-(I * (θ : ℂ))) *
            Complex.exp (I * (((θ - Real.pi / 2) / 2 : ℝ) : ℂ))) := by push_cast; ring
    _ = ((Real.pi * √(μ / (2 * Real.pi * τ * ν)) : ℝ) : ℂ) *
          Complex.exp (-(I * (θ : ℂ)) + I * (((θ - Real.pi / 2) / 2 : ℝ) : ℂ)) := by
        rw [hmag, ← Complex.exp_add]
    _ = _ := by rw [hphase]

/-! ### Kernel Continuity, Conjugate Symmetry, and Growth Bounds -/

private lemma zLine_neg (a y : ℝ) :
    (a : ℂ) + I * ((-y : ℝ) : ℂ) = starRingEnd ℂ ((a : ℂ) + I * (y : ℂ)) := by
  apply Complex.ext <;> simp

private lemma saddle_b_cpow_ne_zero {α ω μ : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ) :
    let b : ℂ := (1 / 2 : ℂ) *
      (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) *
        ((saddleNu α ω μ : ℂ) + I))
    ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) ≠ 0 := by
  intro b
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hν_pos : 0 < saddleNu α ω μ := saddleNu_pos hα0 hα hμ
  have hb_ne : b ≠ 0 := by
    intro h0
    have hre : 0 < b.re := by
      dsimp only [b]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      simp only [add_re, ofReal_re, I_re, add_zero]
      positivity
    rw [h0, zero_re] at hre
    linarith
  exact Complex.cpow_ne_zero_iff.mpr
    (Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hb_ne))

private lemma diffKernel_props {α ω μ : ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ) :
    let zLine : ℝ → ℂ := fun y ↦ (saddleLineReal α μ : ℂ) + I * (y : ℂ)
    let G_diff : ℝ → ℂ := fun y ↦
      (zLine y ^ 2 + (α : ℂ) * zLine y) / ((ω ^ 2 : ℂ) * charPolyC α ω (zLine y))
    Continuous G_diff ∧ (∀ y : ℝ, G_diff (-y) = starRingEnd ℂ (G_diff y)) ∧
      ∃ C_diff ≥ 0, ∀ y : ℝ, ‖G_diff y‖ ≤ C_diff := by
  intro zLine G_diff
  have hω : 0 < ω := by linarith
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have ha : -α / 2 < saddleLineReal α μ := neg_half_lt_saddleLineReal α hμ_pos
  have hzLine_cont : Continuous zLine :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hωC : (ω ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω.ne')
  have hden_ne : ∀ y : ℝ, (ω ^ 2 : ℂ) * charPolyC α ω (zLine y) ≠ 0 := fun y ↦
    mul_ne_zero hωC (charPolyC_ne_zero hα0 hα (by
      dsimp only [zLine]
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      linarith))
  have hchar_cont : Continuous (fun y : ℝ ↦ charPolyC α ω (zLine y)) := by
    have hpoly : Continuous (fun z : ℂ ↦ z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) :=
      ((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add continuous_const
    have heq : (fun y : ℝ ↦ charPolyC α ω (zLine y)) =
        (fun z : ℂ ↦ z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) ∘ zLine := by
      ext y; exact charPolyC_apply α ω (zLine y)
    rw [heq]
    exact hpoly.comp hzLine_cont
  refine ⟨?_, ?_, ?_⟩
  · exact Continuous.div ((hzLine_cont.pow 2).add (continuous_const.mul hzLine_cont))
      (continuous_const.mul hchar_cont) hden_ne
  · intro y
    dsimp only [G_diff]
    rw [show zLine (-y) = starRingEnd ℂ (zLine y) from zLine_neg _ y]
    simp only [map_div₀, map_add, map_pow, map_mul, Complex.conj_ofReal, charPolyC_conj]
  · obtain ⟨cP, hcP_pos, hcP_le⟩ := exists_pos_le_norm_charPolyC_line hα0 hα ha
    let a : ℝ := saddleLineReal α μ
    let C_diff : ℝ := ((a ^ 2 + 1) + |α| * (a ^ 2 + 2)) / (ω ^ 2 * cP)
    refine ⟨C_diff, by positivity, fun y ↦ ?_⟩
    have hz_sq : ‖zLine y‖ ^ 2 = a ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (zLine y).re = a := by simp [zLine, a]
      have him : (zLine y).im = y := by simp [zLine]
      rw [hre, him]; ring
    have h1y : 0 < 1 + y ^ 2 := by positivity
    have hnum_le : ‖zLine y ^ 2 + (α : ℂ) * zLine y‖ ≤
        ((a ^ 2 + 1) + |α| * (a ^ 2 + 2)) * (1 + y ^ 2) := by
      have h1 : ‖zLine y‖ ^ 2 ≤ (a ^ 2 + 1) * (1 + y ^ 2) := by
        rw [hz_sq]; nlinarith [sq_nonneg a, sq_nonneg y]
      have h2 : ‖zLine y‖ ≤ (a ^ 2 + 2) * (1 + y ^ 2) := by
        have hself : ‖zLine y‖ ≤ 1 + ‖zLine y‖ ^ 2 := by nlinarith [sq_nonneg (‖zLine y‖ - 1 / 2)]
        rw [hz_sq] at hself
        nlinarith [sq_nonneg a, sq_nonneg y]
      calc
        ‖zLine y ^ 2 + (α : ℂ) * zLine y‖
          ≤ ‖zLine y ^ 2‖ + ‖(α : ℂ) * zLine y‖ := norm_add_le _ _
        _ = ‖zLine y‖ ^ 2 + |α| * ‖zLine y‖ := by rw [norm_pow, norm_mul, Complex.norm_real]; rfl
        _ ≤ (a ^ 2 + 1) * (1 + y ^ 2) + |α| * ((a ^ 2 + 2) * (1 + y ^ 2)) := by gcongr
        _ = ((a ^ 2 + 1) + |α| * (a ^ 2 + 2)) * (1 + y ^ 2) := by ring
    have hden_ge : (ω ^ 2 * cP) * (1 + y ^ 2) ≤ ‖(ω ^ 2 : ℂ) * charPolyC α ω (zLine y)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have := mul_le_mul_of_nonneg_left (hcP_le y) (sq_nonneg ω)
      linarith
    dsimp only [G_diff]
    rw [norm_div]
    calc
      ‖zLine y ^ 2 + (α : ℂ) * zLine y‖ / ‖(ω ^ 2 : ℂ) * charPolyC α ω (zLine y)‖
        ≤ (((a ^ 2 + 1) + |α| * (a ^ 2 + 2)) * (1 + y ^ 2)) / ((ω ^ 2 * cP) * (1 + y ^ 2)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = C_diff := by dsimp [C_diff]; field_simp [h1y.ne']

/-! ### Steepest-Descent Asymptotics for Velocity and Position Perturbations -/

/-- Asymptotic formula along rays `t = μ k` (`μ > 1 / τ`) for a single-particle velocity
perturbation (`q_1(0) = 0`, `q_1'(0) = ε`) in the underdamped regime `0 ≤ α < 2ω`. -/
theorem th_instab_2 {α ω d v ε μ : ℝ} {z : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ)
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t)
    (hz_init : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v)
    (hv1 : derivWithin (z 1) (Ici 0) 0 = v + ε)
    (hvm : ∀ m, 2 ≤ m → derivWithin (z m) (Ici 0) 0 = v) :
    Tendsto (fun k : ℕ ↦
      √(k : ℝ) * Real.exp (-(k : ℝ) * saddleRate α ω μ) *
        (z (k + 1) (μ * (k : ℝ)) -
          (v * (μ * (k : ℝ)) - ((k + 1 : ℕ) : ℝ) * eqSpacing α ω d v)) -
      saddleAmp ε α ω μ * Real.sin (saddleFreq α ω μ * (k : ℝ) + saddlePhase α ω μ))
      atTop (𝓝 0) := by
  have hω : 0 < ω := by linarith
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have ha : -α / 2 < saddleLineReal α μ := neg_half_lt_saddleLineReal α hμ_pos
  obtain ⟨hq_aux, hq0, hq_init, hqv1, hqvm⟩ :=
    deviation_velPerturb_init hω hz hz₀ hz_init hv1 hvm
  let q : ℕ → ℝ → ℝ := fun k t ↦ z k t - (v * t - (k : ℝ) * eqSpacing α ω d v)
  let G : ℝ → ℂ := fun y ↦ (charPolyC α ω ((saddleLineReal α μ : ℂ) + I * (y : ℂ)))⁻¹
  have hG_cont : Continuous G := by
    refine Continuous.inv₀ ?_ fun y ↦ charPolyC_ne_zero hα0 hα (by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      linarith)
    have hz_cont : Continuous (fun y : ℝ ↦ (saddleLineReal α μ : ℂ) + I * (y : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    have hpoly : Continuous (fun w : ℂ ↦ w ^ 2 + (α : ℂ) * w + (ω ^ 2 : ℂ)) :=
      ((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add continuous_const
    have heq : (fun y : ℝ ↦ charPolyC α ω ((saddleLineReal α μ : ℂ) + I * (y : ℂ))) =
        (fun w : ℂ ↦ w ^ 2 + (α : ℂ) * w + (ω ^ 2 : ℂ)) ∘
          (fun y : ℝ ↦ (saddleLineReal α μ : ℂ) + I * (y : ℂ)) := by
      ext y; exact charPolyC_apply α ω _
    rw [heq]
    exact hpoly.comp hz_cont
  have hG_conj : ∀ y : ℝ, G (-y) = starRingEnd ℂ (G y) := fun y ↦ by
    dsimp only [G]
    rw [zLine_neg _ y, charPolyC_conj, map_inv₀]
  obtain ⟨cP, hcP_pos, hcP_le⟩ := exists_pos_le_norm_charPolyC_line hα0 hα ha
  have hG_bound : ∃ C_G ≥ 0, ∀ y : ℝ, ‖G y‖ ≤ C_G * (1 + |y|) := by
    refine ⟨cP⁻¹, (inv_pos.mpr hcP_pos).le, fun y ↦ ?_⟩
    have hP : cP ≤ ‖charPolyC α ω ((saddleLineReal α μ : ℂ) + I * (y : ℂ))‖ := by
      have h1 : cP * 1 ≤ cP * (1 + y ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg y]) hcP_pos.le
      linarith [hcP_le y]
    have hinv : ‖G y‖ ≤ cP⁻¹ := by dsimp only [G]; rw [norm_inv]; exact inv_anti₀ hcP_pos hP
    have h1y : cP⁻¹ * 1 ≤ cP⁻¹ * (1 + |y|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg y]) (inv_pos.mpr hcP_pos).le
    linarith
  have hsad :=
    (tendsto_saddleIntegral_scaled hα0 hα hμ hG_cont hG_conj hG_bound).const_mul
      (ε / (2 * Real.pi))
  rw [mul_zero] at hsad
  refine hsad.congr fun k ↦ ?_
  have hrep := congr_arg Complex.re
    (velPerturb_eq_saddleIntegral hα0 hα ha hμ_pos.le hq_aux hq0 hq_init hqv1 hqvm k)
  have hcoeff : ((ε : ℂ) / (2 * (Real.pi : ℂ))) = ((ε / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.ofReal_re, hcoeff, Complex.re_ofReal_mul] at hrep
  have hG_yPlus : G (saddleNu α ω μ / μ) = (charPolyC α ω (saddlePlus α ω μ))⁻¹ := by
    dsimp only [G]; rw [← saddlePlus_apply]
  have hpref := saddle_prefactor_polar hα0 hα hμ
  dsimp only at hpref ⊢
  rw [hG_yPlus, hpref]
  have hexp_mul :
      ((Real.pi * √(μ / (2 * Real.pi * underdampedTau α ω * saddleNu α ω μ)) : ℝ) : ℂ) *
          Complex.exp (I * ((saddlePhase α ω μ - Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ)) =
        ((Real.pi * √(μ / (2 * Real.pi * underdampedTau α ω * saddleNu α ω μ)) : ℝ) : ℂ) *
          Complex.exp (((saddleFreq α ω μ * (k : ℝ) + saddlePhase α ω μ -
            Real.pi / 2 : ℝ) : ℂ) * I) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hexp_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two]
  rw [hrep, saddleAmp_apply]
  dsimp only [G]
  have hpi : (ε / (2 * Real.pi)) * (2 * (Real.pi *
      √(μ / (2 * Real.pi * underdampedTau α ω * saddleNu α ω μ)) *
      Real.sin (saddleFreq α ω μ * (k : ℝ) + saddlePhase α ω μ))) =
      ε * √(μ / (2 * Real.pi * underdampedTau α ω * saddleNu α ω μ)) *
      Real.sin (saddleFreq α ω μ * (k : ℝ) + saddlePhase α ω μ) := by
    field_simp [Real.pi_ne_zero]
  rw [mul_sub, hpi]
  ring

/-- Asymptotic ratio / oscillation form of `th_instab_2` for `ε ≠ 0`: dividing by the
envelope `(c / √k) e^{k f(μ)}` leaves `sin(Ω(μ) k + φ_0(μ)) + o(1)`. -/
theorem th_instab_2_ratio {α ω d v ε μ : ℝ} {z : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ) (hε : ε ≠ 0)
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t)
    (hz_init : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v)
    (hv1 : derivWithin (z 1) (Ici 0) 0 = v + ε)
    (hvm : ∀ m, 2 ≤ m → derivWithin (z m) (Ici 0) 0 = v) :
    Tendsto (fun k : ℕ ↦
      (z (k + 1) (μ * (k : ℝ)) -
          (v * (μ * (k : ℝ)) - ((k + 1 : ℕ) : ℝ) * eqSpacing α ω d v)) /
        (saddleAmp ε α ω μ * Real.exp ((k : ℝ) * saddleRate α ω μ) / √(k : ℝ)) -
      Real.sin (saddleFreq α ω μ * (k : ℝ) + saddlePhase α ω μ))
      atTop (𝓝 0) := by
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hν_pos : 0 < saddleNu α ω μ := saddleNu_pos hα0 hα hμ
  have hamp_ne : saddleAmp ε α ω μ ≠ 0 := by
    rw [saddleAmp_apply]
    exact mul_ne_zero hε (Real.sqrt_pos.mpr (by positivity)).ne'
  have hbase := (th_instab_2 hα0 hα hμ hz hz₀ hz_init hv1 hvm).div_const (saddleAmp ε α ω μ)
  rw [zero_div] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hsqrt_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))).ne'
  have hexp_eq : Real.exp (-(k : ℝ) * saddleRate α ω μ) =
      (Real.exp ((k : ℝ) * saddleRate α ω μ))⁻¹ := by
    rw [show -(k : ℝ) * saddleRate α ω μ = -((k : ℝ) * saddleRate α ω μ) by ring, Real.exp_neg]
  have hexp_ne : Real.exp ((k : ℝ) * saddleRate α ω μ) ≠ 0 := (Real.exp_pos _).ne'
  rw [hexp_eq]
  field_simp [hamp_ne, hsqrt_ne, hexp_ne]

/-- Spacing-difference asymptotic formula along rays `t = μ k` (`μ > 1 / τ`) for a velocity
perturbation (`q_1'(0) = ε`), with nonzero complex prefactor `A_diff`. -/
theorem th_instab_2_spacing {α ω d v ε μ : ℝ} {z : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ)
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t)
    (hz_init : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v)
    (hv1 : derivWithin (z 1) (Ici 0) 0 = v + ε)
    (hvm : ∀ m, 2 ≤ m → derivWithin (z m) (Ici 0) 0 = v) :
    ∃ A_diff : ℂ, A_diff ≠ 0 ∧
      Tendsto (fun k : ℕ ↦
        √(k : ℝ) * Real.exp (-(k : ℝ) * saddleRate α ω μ) *
          (spacing z (k + 1) (μ * (k : ℝ)) - eqSpacing α ω d v) -
        (ε / Real.pi) * (A_diff * Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ))).re)
      atTop (𝓝 0) := by
  have hω : 0 < ω := by linarith
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hν_pos : 0 < saddleNu α ω μ := saddleNu_pos hα0 hα hμ
  have ha : -α / 2 < saddleLineReal α μ := neg_half_lt_saddleLineReal α hμ_pos
  obtain ⟨hq_aux, hq0, hq_init, hqv1, hqvm⟩ :=
    deviation_velPerturb_init hω hz hz₀ hz_init hv1 hvm
  let zLine : ℝ → ℂ := fun y ↦ (saddleLineReal α μ : ℂ) + I * (y : ℂ)
  let G_diff : ℝ → ℂ := fun y ↦
    (zLine y ^ 2 + (α : ℂ) * zLine y) / ((ω ^ 2 : ℂ) * charPolyC α ω (zLine y))
  obtain ⟨hG_cont, hG_conj, C_diff, hC_diff_nn, hG_le⟩ := diffKernel_props hα0 hα hμ
  have hG_bound : ∃ C_G ≥ 0, ∀ y : ℝ, ‖G_diff y‖ ≤ C_G * (1 + |y|) :=
    ⟨C_diff, hC_diff_nn, fun y ↦ le_trans (hG_le y)
      (le_mul_of_one_le_right hC_diff_nn (by linarith [abs_nonneg y]))⟩
  let yPlus : ℝ := saddleNu α ω μ / μ
  let b : ℂ := (1 / 2 : ℂ) *
    (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) * ((saddleNu α ω μ : ℂ) + I))
  let A_diff : ℂ := G_diff yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)
  have hA_ne : A_diff ≠ 0 := by
    have hzP : zLine yPlus = saddlePlus α ω μ := by simp [zLine, saddlePlus_apply, yPlus]
    have him_pos : 0 < (saddlePlus α ω μ).im := by
      simp only [saddlePlus_apply, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul,
        one_mul, zero_add]
      exact div_pos hν_pos hμ_pos
    have hz_ne : saddlePlus α ω μ ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.im h0; simp only [zero_im] at this; linarith
    have hza_ne : saddlePlus α ω μ + (α : ℂ) ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.im h0; simp only [add_im, ofReal_im, add_zero, zero_im] at this
      linarith
    have hnum_ne : zLine yPlus ^ 2 + (α : ℂ) * zLine yPlus ≠ 0 := by
      rw [hzP, show saddlePlus α ω μ ^ 2 + (α : ℂ) * saddlePlus α ω μ =
          saddlePlus α ω μ * (saddlePlus α ω μ + (α : ℂ)) by ring]
      exact mul_ne_zero hz_ne hza_ne
    have hden_ne : (ω ^ 2 : ℂ) * charPolyC α ω (zLine yPlus) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω.ne'))
        (charPolyC_ne_zero hα0 hα (by
          dsimp only [zLine]
          rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im]
          linarith))
    exact mul_ne_zero (div_ne_zero hnum_ne hden_ne) (saddle_b_cpow_ne_zero hα0 hα hμ)
  refine ⟨A_diff, hA_ne, ?_⟩
  have hsad :=
    (tendsto_saddleIntegral_scaled hα0 hα hμ hG_cont hG_conj hG_bound).const_mul
      (ε / (2 * Real.pi))
  rw [mul_zero] at hsad
  refine hsad.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hrep := congr_arg Complex.re
    (velPerturb_sub_eq_saddleIntegral hα0 hα ha hμ_pos.le hq_aux hq0 hq_init hqv1 hqvm hk)
  have hcoeff : ((ε : ℂ) / (2 * (Real.pi : ℂ))) = ((ε / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.ofReal_re, hcoeff, Complex.re_ofReal_mul] at hrep
  have hrep' : spacing z (k + 1) (μ * (k : ℝ)) - eqSpacing α ω d v =
      (ε / (2 * Real.pi)) *
        (∫ y : ℝ, G_diff y * Complex.exp ((k : ℂ) * saddleAction α ω μ (zLine y))).re := by
    rw [spacing_sub_eqSpacing_eq_deviation_sub]; exact hrep
  rw [hrep']
  have hhalf : (ε / (2 * Real.pi)) *
      (2 * (A_diff * Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ))).re) =
      (ε / Real.pi) * (A_diff * Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ))).re := by
    field_simp [Real.pi_ne_zero]
  rw [mul_sub, hhalf]
  dsimp only [G_diff, zLine]
  ring

/-- Spacing-difference asymptotic formula along rays `t = μ k` (`μ > 1 / τ`) for a pure
position perturbation (`q_1(0) = ε₁`, `q_m(0) = 0` for `m ≥ 2`, `q_m'(0) = 0` for `m ≥ 1`), with
strictly positive complex amplitude `‖A_pos‖ > 0`. -/
theorem posPerturb_spacing_asymptotic {α ω d v ε₁ μ : ℝ} {z : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hμ : 1 / underdampedTau α ω < μ)
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t)
    (hz1_init : z 1 0 = -eqSpacing α ω d v + ε₁)
    (hzm_init : ∀ m, 2 ≤ m → z m 0 = -(m : ℝ) * eqSpacing α ω d v)
    (hv_init : ∀ m, 1 ≤ m → derivWithin (z m) (Ici 0) 0 = v) :
    ∃ A_pos : ℂ, 0 < ‖A_pos‖ ∧
      Tendsto (fun k : ℕ ↦
        √(k : ℝ) * Real.exp (-(k : ℝ) * saddleRate α ω μ) *
          (spacing z (k + 1) (μ * (k : ℝ)) - eqSpacing α ω d v) -
        (ε₁ / Real.pi) * (A_pos * Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ))).re)
      atTop (𝓝 0) := by
  have hω : 0 < ω := by linarith
  have hμ_pos : 0 < μ := pos_of_inv_underdampedTau_lt hα0 hα hμ
  have hν_pos : 0 < saddleNu α ω μ := saddleNu_pos hα0 hα hμ
  have ha : -α / 2 < saddleLineReal α μ := neg_half_lt_saddleLineReal α hμ_pos
  obtain ⟨hq_aux, hq0, hq1, hqm, hqv⟩ :=
    deviation_posPerturb_init hω hz hz₀ hz1_init hzm_init hv_init
  let zLine : ℝ → ℂ := fun y ↦ (saddleLineReal α μ : ℂ) + I * (y : ℂ)
  let G_diff : ℝ → ℂ := fun y ↦
    (zLine y ^ 2 + (α : ℂ) * zLine y) / ((ω ^ 2 : ℂ) * charPolyC α ω (zLine y))
  let G_pos : ℝ → ℂ := fun y ↦
    (((α : ℂ) + zLine y) * (zLine y ^ 2 + (α : ℂ) * zLine y)) /
      ((ω ^ 2 : ℂ) * charPolyC α ω (zLine y))
  obtain ⟨hGd_cont, hGd_conj, C_diff, hC_diff_nn, hGd_le⟩ := diffKernel_props hα0 hα hμ
  have hzLine_cont : Continuous zLine :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hG_fac : G_pos = fun y ↦ ((α : ℂ) + zLine y) * G_diff y := by
    ext y; dsimp only [G_pos, G_diff]; ring
  have hG_cont : Continuous G_pos := by
    rw [hG_fac]; exact (continuous_const.add hzLine_cont).mul hGd_cont
  have hG_conj : ∀ y : ℝ, G_pos (-y) = starRingEnd ℂ (G_pos y) := by
    intro y
    rw [hG_fac]
    dsimp only
    rw [map_mul, ← hGd_conj y, map_add, Complex.conj_ofReal, ← zLine_neg]
  let a : ℝ := saddleLineReal α μ
  have hG_bound : ∃ C_G ≥ 0, ∀ y : ℝ, ‖G_pos y‖ ≤ C_G * (1 + |y|) := by
    refine ⟨(|α| + |a| + 1) * C_diff, by positivity, fun y ↦ ?_⟩
    have hlin_le : ‖(α : ℂ) + zLine y‖ ≤ (|α| + |a| + 1) * (1 + |y|) := by
      have hz_norm : ‖zLine y‖ ≤ |a| + |y| := by
        calc
          ‖(a : ℂ) + I * (y : ℂ)‖ ≤ ‖(a : ℂ)‖ + ‖I * (y : ℂ)‖ := norm_add_le _ _
          _ = |a| + |y| := by rw [norm_mul, Complex.norm_I, one_mul]; simp
      calc
        ‖(α : ℂ) + zLine y‖ ≤ ‖(α : ℂ)‖ + ‖zLine y‖ := norm_add_le _ _
        _ ≤ |α| + (|a| + |y|) := by simpa using hz_norm
        _ ≤ (|α| + |a| + 1) * (1 + |y|) := by nlinarith [abs_nonneg α, abs_nonneg a, abs_nonneg y]
    rw [hG_fac]
    dsimp only
    rw [norm_mul]
    calc
      ‖(α : ℂ) + zLine y‖ * ‖G_diff y‖
        ≤ ((|α| + |a| + 1) * (1 + |y|)) * C_diff :=
          mul_le_mul hlin_le (hGd_le y) (norm_nonneg _) (by positivity)
      _ = ((|α| + |a| + 1) * C_diff) * (1 + |y|) := by ring
  let yPlus : ℝ := saddleNu α ω μ / μ
  let b : ℂ := (1 / 2 : ℂ) *
    (((saddleNu α ω μ / underdampedTau α ω ^ 2 : ℝ) : ℂ) * ((saddleNu α ω μ : ℂ) + I))
  let A_pos : ℂ := G_pos yPlus * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)
  have hA_pos_norm : 0 < ‖A_pos‖ := by
    refine norm_pos_iff.mpr ?_
    have hzP : zLine yPlus = saddlePlus α ω μ := by simp [zLine, saddlePlus_apply, yPlus]
    have him_pos : 0 < (saddlePlus α ω μ).im := by
      simp only [saddlePlus_apply, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul,
        one_mul, zero_add]
      exact div_pos hν_pos hμ_pos
    have hz_ne : saddlePlus α ω μ ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.im h0; simp only [zero_im] at this; linarith
    have hza_ne : (α : ℂ) + saddlePlus α ω μ ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.im h0; simp only [add_im, ofReal_im, zero_add, zero_im] at this
      linarith
    have hnum_ne : ((α : ℂ) + zLine yPlus) * (zLine yPlus ^ 2 + (α : ℂ) * zLine yPlus) ≠ 0 := by
      rw [hzP, show saddlePlus α ω μ ^ 2 + (α : ℂ) * saddlePlus α ω μ =
          saddlePlus α ω μ * ((α : ℂ) + saddlePlus α ω μ) by ring]
      exact mul_ne_zero hza_ne (mul_ne_zero hz_ne hza_ne)
    have hden_ne : (ω ^ 2 : ℂ) * charPolyC α ω (zLine yPlus) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω.ne'))
        (charPolyC_ne_zero hα0 hα (by
          dsimp only [zLine]
          rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im]
          linarith))
    exact mul_ne_zero (div_ne_zero hnum_ne hden_ne) (saddle_b_cpow_ne_zero hα0 hα hμ)
  refine ⟨A_pos, hA_pos_norm, ?_⟩
  have hsad :=
    (tendsto_saddleIntegral_scaled hα0 hα hμ hG_cont hG_conj hG_bound).const_mul
      (ε₁ / (2 * Real.pi))
  rw [mul_zero] at hsad
  refine hsad.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hrep := congr_arg Complex.re
    (posPerturb_sub_eq_saddleIntegral hα0 hα ha hμ_pos.le hq_aux hq0 hq1 hqm hqv hk)
  have hcoeff : ((ε₁ : ℂ) / (2 * (Real.pi : ℂ))) = ((ε₁ / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.ofReal_re, hcoeff, Complex.re_ofReal_mul] at hrep
  have hrep' : spacing z (k + 1) (μ * (k : ℝ)) - eqSpacing α ω d v =
      (ε₁ / (2 * Real.pi)) *
        (∫ y : ℝ, G_pos y * Complex.exp ((k : ℂ) * saddleAction α ω μ (zLine y))).re := by
    rw [spacing_sub_eqSpacing_eq_deviation_sub]; exact hrep
  rw [hrep']
  have hhalf : (ε₁ / (2 * Real.pi)) *
      (2 * (A_pos * Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ))).re) =
      (ε₁ / Real.pi) * (A_pos * Complex.exp (I * ((k : ℝ) * saddleFreq α ω μ))).re := by
    field_simp [Real.pi_ne_zero]
  rw [mul_sub, hhalf]
  dsimp only [zLine]
  ring

/-! ### Growth-Rate Positivity (`Lemma f_mu`) and Unbounded Spacing Corollaries -/

/-- Whenever `0 ≤ α < √2 ω`, there exists `δ > 0` such that `f(μ) > 0` on
`(1 / τ, 1 / τ + δ)`. -/
theorem lemma_f_mu {α ω : ℝ} (hα0 : 0 ≤ α) (hω : 0 < ω) (hα : α < √2 * ω) :
    ∃ δ > 0, ∀ μ ∈ Ioo (1 / underdampedTau α ω) (1 / underdampedTau α ω + δ),
      0 < saddleRate α ω μ := by
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα2ω : α < 2 * ω := lt_trans hα (by nlinarith)
  set τ := underdampedTau α ω
  have hτ : 0 < τ := underdampedTau_pos hα0 hα2ω
  let x₀ : ℝ := α / (2 * ω)
  let x₁ : ℝ := 1 / √2
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; positivity
  have hx₁_sq : x₁ ^ 2 = 1 / 2 := by
    dsimp [x₁]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hx₀_nn : 0 ≤ x₀ := by dsimp [x₀]; positivity
  have hx₀_lt : x₀ < x₁ := by
    dsimp [x₀, x₁]
    rw [div_lt_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      α * √2 < (√2 * ω) * √2 := by gcongr
      _ = (√2 * √2) * ω := by ring
      _ = 1 * (2 * ω) := by rw [hsq]; ring
  let h : ℝ → ℝ := fun u ↦ 1 - Real.log 2 - u / √(1 - u ^ 2) - Real.log (1 - u ^ 2)
  have h_pos_inner : ∀ u ∈ Icc 0 x₁, 0 < 1 - u ^ 2 := fun u hu ↦ by
    have hu_sq : u ^ 2 ≤ x₁ ^ 2 := by nlinarith [hu.1, hu.2]
    linarith [hx₁_sq]
  have h_cont : ContinuousOn h (Icc 0 x₁) := by
    intro u hu
    have hpos := h_pos_inner u hu
    have h1 : ContinuousAt (fun _ : ℝ ↦ 1 - Real.log 2) u := continuousAt_const
    have hsub_cont : Continuous (fun t : ℝ ↦ 1 - t ^ 2) :=
      continuous_const.sub (continuous_id.pow 2)
    have h2 : ContinuousAt (fun t : ℝ ↦ t / √(1 - t ^ 2)) u :=
      continuousAt_id.div (hsub_cont.continuousAt.sqrt) (Real.sqrt_pos.mpr hpos).ne'
    have h3 : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t ^ 2)) u :=
      (Real.continuousAt_log hpos.ne').comp (f := fun t : ℝ ↦ 1 - t ^ 2) hsub_cont.continuousAt
    exact ((h1.sub h2).sub h3).continuousWithinAt
  have h_deriv_neg : ∀ u ∈ interior (Icc 0 x₁), deriv h u < 0 := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 < u := hu.1
    have hux₁ : u < x₁ := hu.2
    have hpos : 0 < 1 - u ^ 2 := h_pos_inner u (Ioo_subset_Icc_self hu)
    have hsqrt_pos : 0 < √(1 - u ^ 2) := Real.sqrt_pos.mpr hpos
    have hsqrt_sq : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hpos.le
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
    have hd_sqrt : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-u / √(1 - u ^ 2)) u := by
      refine (hd_sub.sqrt hpos.ne').congr_deriv ?_
      field_simp [hsqrt_pos.ne']
    have hd_quot :
        HasDerivAt (fun t : ℝ ↦ t / √(1 - t ^ 2)) (1 / ((1 - u ^ 2) * √(1 - u ^ 2))) u := by
      refine ((hasDerivAt_id' u).div hd_sqrt hsqrt_pos.ne').congr_deriv ?_
      field_simp [hsqrt_pos.ne']
      rw [hsqrt_sq]; ring
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t ^ 2)) (-2 * u / (1 - u ^ 2)) u :=
      hd_sub.log hpos.ne'
    have hd_h :
        HasDerivAt h (-(u - √(1 - u ^ 2)) ^ 2 / ((1 - u ^ 2) * √(1 - u ^ 2))) u := by
      refine (((hasDerivAt_const u (1 - Real.log 2)).sub hd_quot).sub hd_log).congr_deriv ?_
      field_simp [hpos.ne', hsqrt_pos.ne']
      nlinarith [hsqrt_sq]
    rw [hd_h.deriv]
    have hu_sq_lt : u ^ 2 < 1 / 2 := by
      have : u ^ 2 < x₁ ^ 2 := by nlinarith
      linarith [hx₁_sq]
    have hdiff_ne : u - √(1 - u ^ 2) ≠ 0 := by
      intro heq
      have hsq : u ^ 2 = √(1 - u ^ 2) ^ 2 := congr_arg (· ^ 2) (sub_eq_zero.mp heq)
      rw [hsqrt_sq] at hsq
      linarith
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hdiff_ne))
      (mul_pos hpos hsqrt_pos)
  have h_anti : StrictAntiOn h (Icc 0 x₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 x₁) h_cont h_deriv_neg
  have hx₁_zero : h x₁ = 0 := by
    dsimp only [h]
    rw [hx₁_sq]
    have hsqrt_half : √(1 - (1 / 2 : ℝ)) = x₁ := by
      dsimp [x₁]
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [hsqrt_half, div_self hx₁_pos.ne', show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv]
    ring
  have hx₀_pos : 0 < h x₀ := by
    rw [← hx₁_zero]
    exact h_anti ⟨hx₀_nn, hx₀_lt.le⟩ ⟨hx₁_pos.le, le_rfl⟩ hx₀_lt
  have htau_eq : τ = ω * √(1 - x₀ ^ 2) := by
    have hsq : τ ^ 2 = (ω * √(1 - x₀ ^ 2)) ^ 2 := by
      rw [underdampedTau_sq hα0 hα2ω, mul_pow,
        Real.sq_sqrt (h_pos_inner x₀ ⟨hx₀_nn, hx₀_lt.le⟩).le]
      dsimp only [x₀]; field_simp [hω.ne']; ring
    nlinarith [hτ, mul_nonneg hω.le (Real.sqrt_nonneg (1 - x₀ ^ 2))]
  have hf_eq : saddleRate α ω (1 / τ) = h x₀ := by
    have h1x_pos : 0 < 1 - x₀ ^ 2 := h_pos_inner x₀ ⟨hx₀_nn, hx₀_lt.le⟩
    have hsqrt_pos : 0 < √(1 - x₀ ^ 2) := Real.sqrt_pos.mpr h1x_pos
    have hterm1 : α * (1 / τ) / 2 = x₀ / √(1 - x₀ ^ 2) := by
      rw [htau_eq]; dsimp only [x₀]; field_simp [hω.ne', hsqrt_pos.ne']
    have hterm2 : 2 * τ / ((1 / τ) * ω ^ 2) = 2 * (1 - x₀ ^ 2) := by
      rw [htau_eq]
      have hsq : √(1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt h1x_pos.le
      field_simp [hω.ne', hsqrt_pos.ne']
      rw [hsq]
    rw [saddleRate_apply, show -(α * (1 / τ)) / 2 = -(α * (1 / τ) / 2) by ring, hterm1, hterm2,
      Real.log_mul (by norm_num) h1x_pos.ne']
    dsimp only [h]; ring
  have hf_pos : 0 < saddleRate α ω (1 / τ) := by rw [hf_eq]; exact hx₀_pos
  have hf_cont : ContinuousAt (saddleRate α ω) (1 / τ) := by
    rw [saddleRate_def]
    have hlog_arg : 2 * τ / ((1 / τ) * ω ^ 2) ≠ 0 := by positivity
    have hlin : ContinuousAt (fun μ : ℝ ↦ -(α * μ) / 2 + 1) (1 / τ) :=
      (((continuousAt_const.mul continuousAt_id).neg).div_const 2).add continuousAt_const
    have hquot : ContinuousAt (fun μ : ℝ ↦ 2 * τ / (μ * ω ^ 2)) (1 / τ) :=
      continuousAt_const.div (continuousAt_id.mul continuousAt_const) (by positivity)
    exact hlin.sub
      ((Real.continuousAt_log hlog_arg).comp (f := fun μ : ℝ ↦ 2 * τ / (μ * ω ^ 2)) hquot)
  have hev : ∀ᶠ μ in 𝓝 (1 / τ), 0 < saddleRate α ω μ := hf_cont.eventually (lt_mem_nhds hf_pos)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, fun μ hμ ↦ hδ ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hμ.1)]
  linarith [hμ.2]

/-- Auxiliary periodicity shift `cos (x - m * (2π)) = cos x`. -/
private lemma cos_sub_nat_mul_two_pi (x : ℝ) (m : ℕ) :
    Real.cos (x - (m : ℝ) * (2 * Real.pi)) = Real.cos x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, show x - ((m : ℝ) * (2 * Real.pi) + 2 * Real.pi) =
        (x - (m : ℝ) * (2 * Real.pi)) - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, ih]

/-- Elementary step-size hitting lemma: for `Ω ∈ (0, π / 2)` and any real phase `φ`,
there exist arbitrarily large `k, k' : ℕ` with `cos(k Ω + φ) ≥ √2 / 2` and
`cos(k' Ω + φ) ≤ -(√2 / 2)`. -/
theorem exists_freq_cos_pos_neg {Ω : ℝ} (hΩ : Ω ∈ Ioo 0 (Real.pi / 2)) (φ : ℝ) (N : ℕ) :
    (∃ k : ℕ, N ≤ k ∧ √2 / 2 ≤ Real.cos ((k : ℝ) * Ω + φ)) ∧
      (∃ k' : ℕ, N ≤ k' ∧ Real.cos ((k' : ℝ) * Ω + φ) ≤ -(√2 / 2)) := by
  have hΩ0 : 0 < Ω := hΩ.1
  have hΩ_lt : Ω < Real.pi / 2 := hΩ.2
  have hhit : ∀ B : ℝ, ∃ k : ℕ, N ≤ k ∧ ∃ m : ℕ,
      (k : ℝ) * Ω + φ ∈ Icc ((m : ℝ) * (2 * Real.pi) + B)
        ((m : ℝ) * (2 * Real.pi) + B + Real.pi / 2) := by
    intro B
    obtain ⟨m, hm⟩ := exists_nat_gt (((N : ℝ) * Ω + φ - B) / (2 * Real.pi))
    have hm_ineq : (N : ℝ) * Ω + φ < (m : ℝ) * (2 * Real.pi) + B := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hm; linarith
    let A : ℝ := (m : ℝ) * (2 * Real.pi) + B
    have hex : ∃ k : ℕ, A ≤ (k : ℝ) * Ω + φ := by
      obtain ⟨k, hk⟩ := exists_nat_gt ((A - φ) / Ω)
      have := (div_lt_iff₀ hΩ0).mp hk; exact ⟨k, by linarith⟩
    classical
    let k : ℕ := Nat.find hex
    have hk_ge : A ≤ (k : ℝ) * Ω + φ := Nat.find_spec hex
    have hk_gt_N : N < k := by
      by_contra hle; push Not at hle
      have hmul : (k : ℝ) * Ω ≤ (N : ℝ) * Ω :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hΩ0.le
      linarith [hm_ineq, hk_ge]
    have hk_prev : ((k - 1 : ℕ) : ℝ) * Ω + φ < A :=
      not_le.mp (Nat.find_min hex (by omega : k - 1 < k))
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hk_cast] at hk_prev
    exact ⟨k, hk_gt_N.le, m, hk_ge, by dsimp only [A] at hk_prev ⊢; linarith⟩
  have hcos_window : ∀ y : ℝ, |y| ≤ Real.pi / 4 → √2 / 2 ≤ Real.cos y := fun y hy ↦ by
    rw [← Real.cos_abs y, ← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg y, le_trans hy (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hy
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hkN, m, hkI⟩ := hhit (-Real.pi / 4)
    refine ⟨k, hkN, ?_⟩
    have hy : |((k : ℝ) * Ω + φ) - (m : ℝ) * (2 * Real.pi)| ≤ Real.pi / 4 :=
      abs_le.mpr ⟨by linarith [hkI.1], by linarith [hkI.2]⟩
    have hcos := hcos_window (((k : ℝ) * Ω + φ) - (m : ℝ) * (2 * Real.pi)) hy
    rwa [cos_sub_nat_mul_two_pi] at hcos
  · obtain ⟨k', hk'N, m, hk'I⟩ := hhit (Real.pi - Real.pi / 4)
    refine ⟨k', hk'N, ?_⟩
    have hy : |((k' : ℝ) * Ω + φ) - (m : ℝ) * (2 * Real.pi) - Real.pi| ≤ Real.pi / 4 :=
      abs_le.mpr ⟨by linarith [hk'I.1], by linarith [hk'I.2]⟩
    have hcos := hcos_window (((k' : ℝ) * Ω + φ) - (m : ℝ) * (2 * Real.pi) - Real.pi) hy
    rw [Real.cos_sub_pi, cos_sub_nat_mul_two_pi] at hcos
    linarith

/-- Lower bound `√k * f ≤ exp(k f) / √k` and unscaling identity for `k ≥ 1`. -/
private lemma unscale_exp_div_sqrt {k : ℕ} (hk : 1 ≤ k) {f : ℝ} :
    √(k : ℝ) * f ≤ Real.exp ((k : ℝ) * f) / √(k : ℝ) ∧
      ∀ x : ℝ, (Real.exp ((k : ℝ) * f) / √(k : ℝ)) *
        (√(k : ℝ) * Real.exp (-(k : ℝ) * f) * x) = x := by
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hexp_pos : 0 < Real.exp ((k : ℝ) * f) := Real.exp_pos _
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [le_div_iff₀ hsqrt_pos]
    calc
      √(k : ℝ) * f * √(k : ℝ) = √(k : ℝ) ^ 2 * f := by ring
      _ = (k : ℝ) * f := by rw [Real.sq_sqrt hk_pos.le]
      _ ≤ Real.exp ((k : ℝ) * f) := by linarith [Real.add_one_le_exp ((k : ℝ) * f)]
  · rw [show -(k : ℝ) * f = -((k : ℝ) * f) by ring, Real.exp_neg]
    field_simp [hsqrt_pos.ne', hexp_pos.ne']

/-- Helper: deduce `infSpacing z = ⊥ ∧ supSpacing z = ⊤` from any nonzero complex ray asymptotic
with `f > 0` and `Ω ∈ (0, π / 2)`. -/
private lemma infSpacing_eq_bot_and_supSpacing_eq_top_of_asymptotic
    {z : ℕ → ℝ → ℝ} (a : ℝ) {μ f Ω : ℝ} {C : ℂ}
    (hμ : 0 ≤ μ) (hf : 0 < f) (hΩ : Ω ∈ Ioo 0 (Real.pi / 2)) (hC : C ≠ 0)
    (hlim : Tendsto (fun k : ℕ ↦
      √(k : ℝ) * Real.exp (-(k : ℝ) * f) * (spacing z (k + 1) (μ * (k : ℝ)) - a) -
      (C * Complex.exp (I * ((k : ℝ) * Ω))).re) atTop (𝓝 0)) :
    infSpacing z = ⊥ ∧ supSpacing z = ⊤ := by
  let r : ℝ := ‖C‖
  let φ : ℝ := C.arg
  have hr_pos : 0 < r := norm_pos_iff.mpr hC
  have hcos_eq : ∀ k : ℕ,
      (C * Complex.exp (I * ((k : ℝ) * Ω))).re = r * Real.cos ((k : ℝ) * Ω + φ) := by
    intro k
    have hprod :
        C * Complex.exp (I * ((k : ℝ) * Ω)) =
          (r : ℂ) * Complex.exp ((((k : ℝ) * Ω + φ : ℝ) : ℂ) * I) := by
      conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I C).symm]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hlim' : Tendsto (fun k : ℕ ↦
      √(k : ℝ) * Real.exp (-(k : ℝ) * f) * (spacing z (k + 1) (μ * (k : ℝ)) - a) -
      r * Real.cos ((k : ℝ) * Ω + φ)) atTop (𝓝 0) :=
    hlim.congr (fun k ↦ by rw [hcos_eq k])
  rw [Metric.tendsto_atTop] at hlim'
  obtain ⟨K₀, hK₀⟩ := hlim' (r * √2 / 4) (by positivity)
  have hgrowth : Tendsto (fun N : ℕ ↦ √(N : ℝ) * f) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hf
  have hmag : ∀ B : ℝ, ∃ N : ℕ, 1 ≤ N ∧ K₀ ≤ N ∧
      ∀ k : ℕ, N ≤ k → B < (r * √2 / 4) * (Real.exp ((k : ℝ) * f) / √(k : ℝ)) := by
    intro B
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hgrowth.eventually_gt_atTop (B / (r * √2 / 4)))
    refine ⟨max (max K₀ K₁) 1, le_max_right _ _,
      le_trans (le_max_left _ _) (le_max_left _ _), fun k hk ↦ ?_⟩
    have h1 : B < (r * √2 / 4) * (√(k : ℝ) * f) :=
      (div_lt_iff₀' (by positivity : 0 < r * √2 / 4)).mp
        (hK₁ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk))
    have h2 := mul_le_mul_of_nonneg_left
      (unscale_exp_div_sqrt (f := f) (by omega : 1 ≤ k)).1
      (by positivity : 0 ≤ r * √2 / 4)
    linarith
  refine ⟨infSpacing_eq_bot_iff.mpr fun M ↦ ?_, supSpacing_eq_top_iff.mpr fun M ↦ ?_⟩
  · obtain ⟨N, hN1, hNK₀, hB⟩ := hmag (a - M)
    obtain ⟨_, ⟨k, hkN, hk_cos⟩⟩ := exists_freq_cos_pos_neg hΩ φ N
    have hk1 : 1 ≤ k := le_trans hN1 hkN
    have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
    have hclose := hK₀ k (le_trans hNK₀ hkN)
    rw [Real.dist_eq, sub_zero, abs_lt] at hclose
    have hscaled : √(k : ℝ) * Real.exp (-(k : ℝ) * f) *
        (spacing z (k + 1) (μ * (k : ℝ)) - a) < -(r * √2 / 4) := by
      have : r * Real.cos ((k : ℝ) * Ω + φ) ≤ -(r * √2 / 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hk_cos hr_pos.le]
      linarith [hclose.2]
    have hfac := mul_lt_mul_of_pos_left hscaled (div_pos (Real.exp_pos ((k : ℝ) * f)) hsqrt_pos)
    rw [(unscale_exp_div_sqrt hk1).2] at hfac
    have := hB k hkN
    exact ⟨k + 1, by omega, μ * (k : ℝ), mul_nonneg hμ (Nat.cast_nonneg k),
      by linarith [mul_comm (Real.exp ((k : ℝ) * f) / √(k : ℝ)) (-(r * √2 / 4))]⟩
  · obtain ⟨N, hN1, hNK₀, hB⟩ := hmag (M - a)
    obtain ⟨⟨k, hkN, hk_cos⟩, _⟩ := exists_freq_cos_pos_neg hΩ φ N
    have hk1 : 1 ≤ k := le_trans hN1 hkN
    have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
    have hclose := hK₀ k (le_trans hNK₀ hkN)
    rw [Real.dist_eq, sub_zero, abs_lt] at hclose
    have hscaled : r * √2 / 4 < √(k : ℝ) * Real.exp (-(k : ℝ) * f) *
        (spacing z (k + 1) (μ * (k : ℝ)) - a) := by
      have : r * √2 / 2 ≤ r * Real.cos ((k : ℝ) * Ω + φ) := by
        nlinarith [mul_le_mul_of_nonneg_left hk_cos hr_pos.le]
      linarith [hclose.1]
    have hfac := mul_lt_mul_of_pos_left hscaled (div_pos (Real.exp_pos ((k : ℝ) * f)) hsqrt_pos)
    rw [(unscale_exp_div_sqrt hk1).2] at hfac
    have := hB k hkN
    exact ⟨k + 1, by omega, μ * (k : ℝ), mul_nonneg hμ (Nat.cast_nonneg k),
      by linarith [mul_comm (Real.exp ((k : ℝ) * f) / √(k : ℝ)) (r * √2 / 4)]⟩

/-- Choice of ray slope `μ > 1 / τ` satisfying both `0 < saddleRate α ω μ` and
`saddleFreq α ω μ ∈ (0, π / 2)` whenever `0 ≤ α < √2 ω`. -/
private lemma exists_saddle_rate_pos_freq_mem_Ioo {α ω : ℝ}
    (hα0 : 0 ≤ α) (hω : 0 < ω) (hα : α < √2 * ω) :
    ∃ μ : ℝ, 1 / underdampedTau α ω < μ ∧
      0 < saddleRate α ω μ ∧ saddleFreq α ω μ ∈ Ioo 0 (Real.pi / 2) := by
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα2ω : α < 2 * ω := lt_trans hα (by nlinarith)
  have hτ : 0 < underdampedTau α ω := underdampedTau_pos hα0 hα2ω
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := lemma_f_mu hα0 hω hα
  have hfreq_zero : saddleFreq α ω (1 / underdampedTau α ω) = 0 := by
    rw [saddleFreq_apply, saddleNu_apply,
      show (1 / underdampedTau α ω) ^ 2 * underdampedTau α ω ^ 2 - 1 = 0 by
        field_simp [hτ.ne']; ring]
    simp
  have hfreq_cont : ContinuousAt (saddleFreq α ω) (1 / underdampedTau α ω) := by
    rw [saddleFreq_def, saddleNu_def]
    have hnu_cont :
        ContinuousAt (fun μ : ℝ ↦ √(μ ^ 2 * underdampedTau α ω ^ 2 - 1))
          (1 / underdampedTau α ω) :=
      (((continuous_id.pow 2).mul continuous_const).sub continuous_const).continuousAt.sqrt
    exact hnu_cont.sub (Real.continuous_arctan.continuousAt.comp hnu_cont)
  have hev : ∀ᶠ μ in 𝓝 (1 / underdampedTau α ω), saddleFreq α ω μ < Real.pi / 2 :=
    hfreq_cont.eventually (gt_mem_nhds (by rw [hfreq_zero]; positivity))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let μ : ℝ := 1 / underdampedTau α ω + δ / 2
  have hμ_gt : 1 / underdampedTau α ω < μ := by dsimp [μ]; linarith
  have hμ_lt1 : μ < 1 / underdampedTau α ω + δ₁ := by
    dsimp [μ, δ]; linarith [min_le_left δ₁ δ₂]
  have hμ_lt2 : dist μ (1 / underdampedTau α ω) < δ₂ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hμ_gt)]
    dsimp [μ, δ]; linarith [min_le_right δ₁ δ₂]
  have hrate : 0 < saddleRate α ω μ := hδ₁ μ ⟨hμ_gt, hμ_lt1⟩
  have hfreq_lt : saddleFreq α ω μ < Real.pi / 2 := hδ₂ hμ_lt2
  have hfreq_pos : 0 < saddleFreq α ω μ := by
    have hν : 0 < saddleNu α ω μ := saddleNu_pos hα0 hα2ω hμ_gt
    rw [saddleFreq_apply]
    linarith [Real.arctan_lt_self hν]
  exact ⟨μ, hμ_gt, hrate, hfreq_pos, hfreq_lt⟩

/-- Corollary 2 (velocity perturbation): for `0 ≤ α < √2 ω`, any nonzero single-particle velocity
perturbation (`ε ≠ 0`) with stationary leader `z_0(t) = v t` produces unbounded spacings
`I = -∞` (`infSpacing z = ⊥`) and `S = +∞` (`supSpacing z = ⊤`). -/
theorem corollary_2 {α ω d v ε : ℝ} {z : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hω : 0 < ω) (hα : α < √2 * ω) (hε : ε ≠ 0)
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t)
    (hz_init : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v)
    (hv1 : derivWithin (z 1) (Ici 0) 0 = v + ε)
    (hvm : ∀ m, 2 ≤ m → derivWithin (z m) (Ici 0) 0 = v) :
    infSpacing z = ⊥ ∧ supSpacing z = ⊤ := by
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα2ω : α < 2 * ω := lt_trans hα (by nlinarith)
  obtain ⟨μ, hμ_gt, hrate, hfreq⟩ := exists_saddle_rate_pos_freq_mem_Ioo hα0 hω hα
  have hμ_nn : 0 ≤ μ := (pos_of_inv_underdampedTau_lt hα0 hα2ω hμ_gt).le
  obtain ⟨A_diff, hA_ne, hlim⟩ :=
    th_instab_2_spacing hα0 hα2ω hμ_gt hz hz₀ hz_init hv1 hvm
  have hC_ne : ((ε / Real.pi : ℝ) : ℂ) * A_diff ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hε Real.pi_ne_zero)) hA_ne
  refine infSpacing_eq_bot_and_supSpacing_eq_top_of_asymptotic (eqSpacing α ω d v)
    hμ_nn hrate hfreq hC_ne ?_
  refine hlim.congr fun k ↦ ?_
  rw [mul_assoc ((ε / Real.pi : ℝ) : ℂ), Complex.re_ofReal_mul]

/-- Corollary 2 (pure position perturbation): for `0 ≤ α < √2 ω`, any nonzero single-particle
position perturbation (`ε₁ ≠ 0`) with stationary leader `z_0(t) = v t` produces unbounded spacings
`I = -∞` (`infSpacing z = ⊥`) and `S = +∞` (`supSpacing z = ⊤`). -/
theorem corollary_2_posPerturb {α ω d v ε₁ : ℝ} {z : ℕ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hω : 0 < ω) (hα : α < √2 * ω) (hε₁ : ε₁ ≠ 0)
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t)
    (hz1_init : z 1 0 = -eqSpacing α ω d v + ε₁)
    (hzm_init : ∀ m, 2 ≤ m → z m 0 = -(m : ℝ) * eqSpacing α ω d v)
    (hv_init : ∀ m, 1 ≤ m → derivWithin (z m) (Ici 0) 0 = v) :
    infSpacing z = ⊥ ∧ supSpacing z = ⊤ := by
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα2ω : α < 2 * ω := lt_trans hα (by nlinarith)
  obtain ⟨μ, hμ_gt, hrate, hfreq⟩ := exists_saddle_rate_pos_freq_mem_Ioo hα0 hω hα
  have hμ_nn : 0 ≤ μ := (pos_of_inv_underdampedTau_lt hα0 hα2ω hμ_gt).le
  obtain ⟨A_pos, hA_pos, hlim⟩ :=
    posPerturb_spacing_asymptotic hα0 hα2ω hμ_gt hz hz₀ hz1_init hzm_init hv_init
  have hC_ne : ((ε₁ / Real.pi : ℝ) : ℂ) * A_pos ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hε₁ Real.pi_ne_zero))
      (norm_pos_iff.mp hA_pos)
  refine infSpacing_eq_bot_and_supSpacing_eq_top_of_asymptotic (eqSpacing α ω d v)
    hμ_nn hrate hfreq hC_ne ?_
  refine hlim.congr fun k ↦ ?_
  rw [mul_assoc ((ε₁ / Real.pi : ℝ) : ℂ), Complex.re_ofReal_mul]

/-- General initial-bound instability: for `0 ≤ α < √2 ω` and any nonnegative initial tolerances
`ε₁, ε₂ ≥ 0` with `ε₁ + ε₂ > 0`, there exists a traffic solution with `z_0(t) = v t`,
`|z_k(0) + k a| ≤ ε₁`, and `|z_k'(0) - v| ≤ ε₂` satisfying `I = -∞` and `S = +∞`. -/
theorem corollary_2_general_ic {α ω d v ε₁ ε₂ : ℝ}
    (hα0 : 0 ≤ α) (hω : 0 < ω) (hα : α < √2 * ω)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε : 0 < ε₁ + ε₂) :
    ∃ z : ℕ → ℝ → ℝ,
      IsTrafficSolution α ω d z ∧
      (∀ t, 0 ≤ t → z 0 t = v * t) ∧
      (∀ k : ℕ, |z k 0 + (k : ℝ) * eqSpacing α ω d v| ≤ ε₁) ∧
      (∀ k, 1 ≤ k → |derivWithin (z k) (Ici 0) 0 - v| ≤ ε₂) ∧
      infSpacing z = ⊥ ∧ supSpacing z = ⊤ := by
  have hz₀_cont : ContinuousOn (fun t : ℝ ↦ v * t) (Ici 0) :=
    (continuous_const.mul continuous_id).continuousOn
  by_cases h2 : 0 < ε₂
  · obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (d := d) hα0 hω hz₀_cont
      (fun k ↦ -(k : ℝ) * eqSpacing α ω d v) (fun k ↦ if k = 1 then v + ε₂ else v)
    have hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t := fun t _ ↦ by rw [hz0_eq]
    have hz_init : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v := fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk
      · rw [hz0_eq]; simp
      · exact (hz_ic k (Nat.pos_of_ne_zero hk)).1
    have hv1 : derivWithin (z 1) (Ici 0) 0 = v + ε₂ := by simpa using (hz_ic 1 le_rfl).2
    have hvm : ∀ m, 2 ≤ m → derivWithin (z m) (Ici 0) 0 = v := fun m hm ↦ by
      have hm1 : m ≠ 1 := by omega
      simpa [hm1] using (hz_ic m (by omega)).2
    obtain ⟨hbot, htop⟩ := corollary_2 hα0 hω hα h2.ne' hz_sol hz₀ hz_init hv1 hvm
    refine ⟨z, hz_sol, hz₀, ?_, ?_, hbot, htop⟩
    · intro k; rw [hz_init k]; simpa using hε₁
    · intro k hk
      rcases eq_or_ne k 1 with rfl | hk1
      · rw [hv1]; simp [abs_of_pos h2]
      · rw [hvm k (by omega)]; simpa using hε₂
  · have h1 : 0 < ε₁ := by linarith
    obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (d := d) hα0 hω hz₀_cont
      (fun k ↦ if k = 1 then -eqSpacing α ω d v + ε₁ else -(k : ℝ) * eqSpacing α ω d v)
      (fun _ ↦ v)
    have hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t := fun t _ ↦ by rw [hz0_eq]
    have hz1_init : z 1 0 = -eqSpacing α ω d v + ε₁ := by simpa using (hz_ic 1 le_rfl).1
    have hzm_init : ∀ m, 2 ≤ m → z m 0 = -(m : ℝ) * eqSpacing α ω d v := fun m hm ↦ by
      have hm1 : m ≠ 1 := by omega
      simpa [hm1] using (hz_ic m (by omega)).1
    have hv_init : ∀ m, 1 ≤ m → derivWithin (z m) (Ici 0) 0 = v := fun m hm ↦ (hz_ic m hm).2
    obtain ⟨hbot, htop⟩ :=
      corollary_2_posPerturb hα0 hω hα h1.ne' hz_sol hz₀ hz1_init hzm_init hv_init
    refine ⟨z, hz_sol, hz₀, ?_, ?_, hbot, htop⟩
    · intro k
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [hz0_eq]; simpa using hε₁
      · rcases eq_or_ne k 1 with rfl | hk1
        · rw [hz1_init, show -eqSpacing α ω d v + ε₁ + ((1 : ℕ) : ℝ) * eqSpacing α ω d v = ε₁ by
            rw [Nat.cast_one, one_mul]; ring, abs_of_pos h1]
        · rw [hzm_init k (by omega)]; simpa using hε₁
    · intro k hk; rw [hv_init k hk]; simpa using hε₂

/-- Joint non-vacuity witness for `th_instab_2` and `corollary_2`: for any `0 ≤ α < √2 ω` and
`ε ≠ 0`, there exists a global solution `z` satisfying all velocity-perturbation initial data and
exhibiting `infSpacing z = ⊥` and `supSpacing z = ⊤`. -/
theorem exists_velPerturb_trafficSolution {α ω d v ε : ℝ}
    (hα0 : 0 ≤ α) (hω : 0 < ω) (hα : α < √2 * ω) (hε : ε ≠ 0) :
    ∃ z : ℕ → ℝ → ℝ,
      IsTrafficSolution α ω d z ∧
      (∀ t, 0 ≤ t → z 0 t = v * t) ∧
      (∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v) ∧
      derivWithin (z 1) (Ici 0) 0 = v + ε ∧
      (∀ m, 2 ≤ m → derivWithin (z m) (Ici 0) 0 = v) ∧
      infSpacing z = ⊥ ∧ supSpacing z = ⊤ := by
  have hz₀_cont : ContinuousOn (fun t : ℝ ↦ v * t) (Ici 0) :=
    (continuous_const.mul continuous_id).continuousOn
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (d := d) hα0 hω hz₀_cont
    (fun k ↦ -(k : ℝ) * eqSpacing α ω d v) (fun k ↦ if k = 1 then v + ε else v)
  have hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t := fun t _ ↦ by rw [hz0_eq]
  have hz_init : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hz0_eq]; simp
    · exact (hz_ic k (Nat.pos_of_ne_zero hk)).1
  have hv1 : derivWithin (z 1) (Ici 0) 0 = v + ε := by simpa using (hz_ic 1 le_rfl).2
  have hvm : ∀ m, 2 ≤ m → derivWithin (z m) (Ici 0) 0 = v := fun m hm ↦ by
    have hm1 : m ≠ 1 := by omega
    simpa [hm1] using (hz_ic m (by omega)).2
  obtain ⟨hbot, htop⟩ := corollary_2 hα0 hω hα hε hz_sol hz₀ hz_init hv1 hvm
  exact ⟨z, hz_sol, hz₀, hz_init, hv1, hvm, hbot, htop⟩

end Papers.arxiv_1512_08185
