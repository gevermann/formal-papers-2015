module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Roberts, "A Robust Approximation to a
   Lambert-Type Function", arXiv:1504.01964v1, https://arxiv.org/abs/1504.01964. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_01964.HalleyConvergence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative Four-Iteration Error Bound on $e^{g(x)} \le 4$

Establishes refined single-step cubic contraction estimates for Halley's method and proves that
starting from `initialEstimate x`, four Halley iterations reduce $|y_4(x) - g(x)|$ below $10^{-80}$
whenever $e^{g(x)} \le 4$.

## Main declarations

* `Papers.arxiv_1504_01964.abs_halleyIter_four_of_le_four`: four iterations of Halley's method
  reduce the absolute error below $10^{-80}$ whenever $\exp(g(x)) \le 4$.

## Source correspondence

* `robust-lamw-approx.tex` (`arXiv:1504.01964v1`):
  - Section 3 (four-iteration $10^{-80}$ accuracy, regime $e^{g(x)} \le 4$).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_1504_01964

/-! ### Asymptotic initial-error refinement for large positive arguments -/

private lemma log_div_le_of_exp_one_le {u₀ u : ℝ} (hu₀ : Real.exp 1 ≤ u₀) (hu : u₀ ≤ u) :
    Real.log u / u ≤ Real.log u₀ / u₀ := by
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le (Real.exp_pos 1) hu₀
  have hu_pos : 0 < u := lt_of_lt_of_le hu₀_pos hu
  have hlog_u₀ : 1 ≤ Real.log u₀ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hu₀
  have hdiv_pos : 0 < u / u₀ := div_pos hu_pos hu₀_pos
  have hlog_u : Real.log u ≤ Real.log u₀ + (u / u₀ - 1) := by
    have hmul : u = u₀ * (u / u₀) := by field_simp [hu₀_pos.ne']
    conv_lhs => rw [hmul]
    rw [Real.log_mul hu₀_pos.ne' hdiv_pos.ne']
    linarith [Real.log_le_sub_one_of_pos hdiv_pos]
  calc Real.log u / u ≤ (Real.log u₀ + (u / u₀ - 1)) / u :=
        div_le_div_of_nonneg_right hlog_u hu_pos.le
    _ = 1 / u₀ + (Real.log u₀ - 1) / u := by
        field_simp [hu₀_pos.ne', hu_pos.ne']
        ring
    _ ≤ 1 / u₀ + (Real.log u₀ - 1) / u₀ := by
        gcongr
    _ = Real.log u₀ / u₀ := by ring

lemma abs_initialEstimate_sub_le_of_exp_le {x B₁ B₂ : ℝ} (h1 : 1 ≤ B₁)
    (hexp1 : Real.exp B₁ ≤ Real.exp (logLambertWExp x))
    (hratio : B₁ / Real.exp B₁ ≤ Real.exp B₂ - 1) :
    |initialEstimate x - logLambertWExp x| ≤ B₂ := by
  set yStar : ℝ := logLambertWExp x
  set u : ℝ := Real.exp yStar
  set u₀ : ℝ := Real.exp B₁
  have hu₀_ge : Real.exp 1 ≤ u₀ := Real.exp_le_exp.mpr h1
  have hy_ge_B₁ : B₁ ≤ yStar := Real.exp_le_exp.mp hexp1
  have hy_nonneg : 0 ≤ yStar := by linarith
  have hx_ge : Real.exp 1 ≤ x := by
    have he : x = yStar + u := (logLambertWExp_add_exp x).symm
    linarith
  have h0_bounds := initialEstimate_sub_logLambertWExp_of_ge_exp hx_ge
  rw [abs_of_nonneg h0_bounds.1, initialEstimate_of_ge_exp hx_ge]
  have hx_eq : x = u * (1 + yStar * Real.exp (-yStar)) := by
    have he := logLambertWExp_add_exp x
    dsimp [u]
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos yStar).ne']
    linarith
  have h1pos : 0 < 1 + yStar * Real.exp (-yStar) := by positivity
  have hlog : Real.log x = yStar + Real.log (1 + yStar * Real.exp (-yStar)) := by
    rw [hx_eq, Real.log_mul (Real.exp_ne_zero yStar) h1pos.ne', Real.log_exp]
  have hy_div : yStar * Real.exp (-yStar) ≤ Real.exp B₂ - 1 := by
    have heq : yStar * Real.exp (-yStar) = Real.log u / u := by
      rw [Real.log_exp, Real.exp_neg, div_eq_mul_inv]
    have hlog_u₀ : Real.log u₀ / u₀ = B₁ / Real.exp B₁ := by
      simp [u₀, Real.log_exp]
    rw [heq]
    exact (log_div_le_of_exp_one_le hu₀_ge hexp1).trans (hlog_u₀ ▸ hratio)
  have hlog_le : Real.log (1 + yStar * Real.exp (-yStar)) ≤ B₂ := by
    rw [← Real.log_exp B₂]
    exact Real.log_le_log h1pos (by linarith)
  linarith

/-! ### Sharp single-step contraction bounds for the first and subsequent steps -/

private lemma halleyDenomLogW_eq_expanded (x y : ℝ) :
    let yStar := logLambertWExp x
    let δ := y - yStar
    let u := Real.exp yStar
    halleyDenomLogW x y =
      2 + (4 - δ) * (u * Real.exp δ) + u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
  intro yStar δ u
  have hx_eq : x = yStar + u := (logLambertWExp_add_exp x).symm
  have hexp_y : Real.exp y = u * Real.exp δ := by
    have : y = yStar + δ := by ring
    rw [this, Real.exp_add]
  rw [halleyDenomLogW_def, hx_eq, hexp_y]
  dsimp [δ]
  ring

private lemma halleyDenomLogW_ge_nine_fifths_local {x y : ℝ}
    (hy : |y - logLambertWExp x| ≤ 1 / 50) :
    (9 / 5 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x y := by
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  set u : ℝ := Real.exp yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hδ_mem : δ ∈ Icc (-(1 / 50 : ℝ)) (1 / 50) := by
    have := abs_le.mp hy
    exact ⟨by linarith, this.2⟩
  obtain ⟨hexp_lo, _⟩ := exp_one_hundredth_bounds
  have hexpδ_lo : (96 / 100 : ℝ) ≤ Real.exp δ := by
    have hpow : (98 / 100 : ℝ) ^ 2 ≤ Real.exp (-(1 / 50 : ℝ)) := by
      rw [show (-(1 / 50 : ℝ)) = (-1 / 100 : ℝ) + (-1 / 100 : ℝ) by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (-1 / 100 : ℝ)]
    have htrans := hpow.trans (Real.exp_le_exp.mpr hδ_mem.1)
    linarith
  rw [halleyDenomLogW_eq_expanded]
  have hprod1 : (199 / 50 : ℝ) * (96 / 100) ≤ (4 - δ) * Real.exp δ :=
    mul_le_mul (by linarith [hδ_mem.2]) hexpδ_lo (by norm_num) (by linarith [hδ_mem.2])
  have h1 : (199 / 50 : ℝ) * (96 / 100) * u ≤ (4 - δ) * (u * Real.exp δ) := by
    calc _ ≤ ((4 - δ) * Real.exp δ) * u := mul_le_mul_of_nonneg_right hprod1 hu_pos.le
      _ = (4 - δ) * (u * Real.exp δ) := by ring
  have hsq_le : (96 / 100 : ℝ) ^ 2 ≤ Real.exp δ ^ 2 := by nlinarith
  have h2 : ((96 / 100 : ℝ) ^ 2 + 96 / 100) * u ^ 2 ≤
      u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    calc _ ≤ (Real.exp δ ^ 2 + Real.exp δ) * u ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      _ = u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by ring
  nlinarith

private lemma halleyDenomLogW_ge_of_nonneg_sub {x y : ℝ}
    (hy0 : 0 ≤ y - logLambertWExp x) (hy : y - logLambertWExp x ≤ 8 / 25) :
    (9 / 5 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x y := by
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  set u : ℝ := Real.exp yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hexpδ_ge : 1 ≤ Real.exp δ := Real.one_le_exp hy0
  rw [halleyDenomLogW_eq_expanded]
  have hprod1 : (92 / 25 : ℝ) * 1 ≤ (4 - δ) * Real.exp δ :=
    mul_le_mul (by linarith) hexpδ_ge zero_le_one (by linarith)
  have h1 : (92 / 25 : ℝ) * u ≤ (4 - δ) * (u * Real.exp δ) := by
    calc (92 / 25 : ℝ) * u ≤ ((4 - δ) * Real.exp δ) * u :=
          mul_le_mul_of_nonneg_right (by linarith) hu_pos.le
      _ = (4 - δ) * (u * Real.exp δ) := by ring
  have hsq_le : (1 : ℝ) ≤ Real.exp δ ^ 2 := by nlinarith
  have h2 : 2 * u ^ 2 ≤ u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    calc 2 * u ^ 2 ≤ (Real.exp δ ^ 2 + Real.exp δ) * u ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      _ = u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by ring
  nlinarith [sq_nonneg u]

private lemma halleyDenomLogW_ge_five_fourths_of_le_four {x y : ℝ}
    (hu4 : Real.exp (logLambertWExp x) ≤ 4) (hy : |y - logLambertWExp x| ≤ 8 / 25) :
    (5 / 4 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x y := by
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  set u : ℝ := Real.exp yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hδ_mem : δ ∈ Icc (-(8 / 25 : ℝ)) (8 / 25) := by
    have := abs_le.mp hy
    exact ⟨by linarith, this.2⟩
  obtain ⟨hexp_lo, _⟩ := exp_eight_twenty_fifths_bounds
  have hexpδ_lo : (18 / 25 : ℝ) ≤ Real.exp δ := by
    have hlo : (18 / 25 : ℝ) ≤ Real.exp (-(8 / 25 : ℝ)) := by
      convert hexp_lo.le using 2
      norm_num
    exact hlo.trans (Real.exp_le_exp.mpr hδ_mem.1)
  rw [halleyDenomLogW_eq_expanded]
  have hprod1 : (92 / 25 : ℝ) * (18 / 25) ≤ (4 - δ) * Real.exp δ :=
    mul_le_mul (by linarith [hδ_mem.2]) hexpδ_lo (by norm_num) (by linarith [hδ_mem.2])
  have h1 : (92 / 25 : ℝ) * (18 / 25) * u ≤ (4 - δ) * (u * Real.exp δ) := by
    calc _ ≤ ((4 - δ) * Real.exp δ) * u := mul_le_mul_of_nonneg_right hprod1 hu_pos.le
      _ = (4 - δ) * (u * Real.exp δ) := by ring
  have hsq_le : (18 / 25 : ℝ) ^ 2 ≤ Real.exp δ ^ 2 := by nlinarith
  have h2 : ((18 / 25 : ℝ) ^ 2 + 18 / 25) * u ^ 2 ≤
      u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    calc _ ≤ (Real.exp δ ^ 2 + Real.exp δ) * u ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      _ = u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by ring
  nlinarith [sq_nonneg (u - 2)]

lemma halleyDenomLogW_ge_forty_nine_twenty_fifths_of_eight_lt {x y : ℝ}
    (hu8 : 8 < Real.exp (logLambertWExp x))
    (hy0 : 0 ≤ y - logLambertWExp x) (hy : y - logLambertWExp x ≤ 8 / 25) :
    (49 / 25 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x y := by
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  set u : ℝ := Real.exp yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hexpδ_ge : 1 ≤ Real.exp δ := Real.one_le_exp hy0
  rw [halleyDenomLogW_eq_expanded]
  have hprod1 : (92 / 25 : ℝ) * 1 ≤ (4 - δ) * Real.exp δ :=
    mul_le_mul (by linarith) hexpδ_ge zero_le_one (by linarith)
  have h1 : (92 / 25 : ℝ) * u ≤ (4 - δ) * (u * Real.exp δ) := by
    calc (92 / 25 : ℝ) * u ≤ ((4 - δ) * Real.exp δ) * u :=
          mul_le_mul_of_nonneg_right (by linarith) hu_pos.le
      _ = (4 - δ) * (u * Real.exp δ) := by ring
  have hsq_le : (1 : ℝ) ≤ Real.exp δ ^ 2 := by nlinarith
  have h2 : 2 * u ^ 2 ≤ u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    calc 2 * u ^ 2 ≤ (Real.exp δ ^ 2 + Real.exp δ) * u ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      _ = u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by ring
  nlinarith [sq_nonneg (u - 8)]

lemma abs_halleyStepLogW_sub_of_one_plus_u_sq {x y d₀ c₁ c₂ : ℝ}
    (hd₀ : 0 < d₀)
    (hden_lower : d₀ * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x y)
    (hc₁ : |Real.exp (logLambertWExp x) * (Real.exp (logLambertWExp x) - 2)| / 6 ≤
      c₁ * (1 + Real.exp (logLambertWExp x)) ^ 2)
    (hc₂ : Real.exp (logLambertWExp x) ^ 2 ≤ c₂ * (1 + Real.exp (logLambertWExp x)) ^ 2)
    (hy : |y - logLambertWExp x| ≤ 8 / 25) :
    |halleyStepLogW x y - logLambertWExp x| ≤
      ((c₁ + (32 / 125) * c₂ + 1 / 25) / d₀) * |y - logLambertWExp x| ^ 3 := by
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  set u : ℝ := Real.exp yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hc₁_nn : 0 ≤ c₁ := by
    have h1 : 0 ≤ c₁ * (1 + u) ^ 2 := le_trans (by positivity) hc₁
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hc₂_nn : 0 ≤ c₂ := by
    have h1 : 0 ≤ c₂ * (1 + u) ^ 2 := le_trans (sq_nonneg u) hc₂
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hδ_mem : δ ∈ Icc (-(8 / 25 : ℝ)) (8 / 25) := by
    have := abs_le.mp hy
    exact ⟨by linarith, this.2⟩
  have hden_pos : 0 < halleyDenomLogW x y :=
    lt_of_lt_of_le (by positivity) hden_lower
  have hRA := halley_RA_bound (r := 8 / 25) (by norm_num) le_rfl hδ_mem
  have hRB := halley_RB_bound (r := 8 / 25) (by norm_num) hδ_mem
  obtain ⟨_, hexp_hi⟩ := exp_eight_twenty_fifths_bounds
  have hexp2 : Real.exp (2 * (8 / 25 : ℝ)) ≤ (25 / 18) ^ 2 := by
    rw [two_mul, Real.exp_add]
    nlinarith [Real.exp_pos (8 / 25 : ℝ)]
  have hCA : (16 * (8 / 25 : ℝ) * Real.exp (2 * (8 / 25)) +
      ((8 / 25) + 6) * Real.exp (8 / 25)) / 24 ≤ 4 / 5 := by linarith
  have hCB : ((8 / 25 : ℝ) ^ 2 + 6 * (8 / 25) + 6) * Real.exp (8 / 25) / 24 ≤ 1 / 2 := by
    linarith
  have hδ4 : δ ^ 4 ≤ (8 / 25 : ℝ) * |δ| ^ 3 := by
    have heq : δ ^ 4 = |δ| * |δ| ^ 3 := by
      calc δ ^ 4 = (δ ^ 2) ^ 2 := by ring
        _ = (|δ| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |δ| * |δ| ^ 3 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  rw [halleyStepLogW_sub_logLambertWExp_eq hden_pos.ne', abs_div, abs_of_pos hden_pos,
    div_le_iff₀ hden_pos]
  have hsplit : u * (u * Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) +
        ((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2)) =
      (u * (u - 2) / 6) * δ ^ 3 +
        u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
        u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3) := by
    ring
  rw [hsplit]
  have hmain : |(u * (u - 2) / 6) * δ ^ 3| ≤ c₁ * (1 + u) ^ 2 * |δ| ^ 3 := by
    rw [abs_mul, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact mul_le_mul_of_nonneg_right hc₁ (by positivity)
  have hrem1 : |u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6)| ≤
      (32 / 125 : ℝ) * c₂ * (1 + u) ^ 2 * |δ| ^ 3 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hu_pos)]
    have h1 : |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6| ≤
        (32 / 125 : ℝ) * |δ| ^ 3 :=
      hRA.trans ((mul_le_mul_of_nonneg_right hCA (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hδ4 (by norm_num)).trans (by
          have : (4 / 5 : ℝ) * ((8 / 25 : ℝ) * |δ| ^ 3) = (32 / 125 : ℝ) * |δ| ^ 3 := by ring
          linarith)))
    calc u ^ 2 * |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6|
        ≤ (c₂ * (1 + u) ^ 2) * ((32 / 125 : ℝ) * |δ| ^ 3) :=
          mul_le_mul hc₂ h1 (abs_nonneg _) (by positivity)
      _ = (32 / 125 : ℝ) * c₂ * (1 + u) ^ 2 * |δ| ^ 3 := by ring
  have hrem2 : |u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| ≤
      (1 / 25 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 := by
    rw [abs_mul, abs_of_pos hu_pos]
    have h1 : |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3| ≤
        (4 / 25 : ℝ) * |δ| ^ 3 :=
      hRB.trans ((mul_le_mul_of_nonneg_right hCB (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hδ4 (by norm_num)).trans (by
          have : (1 / 2 : ℝ) * ((8 / 25 : ℝ) * |δ| ^ 3) = (4 / 25 : ℝ) * |δ| ^ 3 := by ring
          linarith)))
    have hu_quad : u ≤ (1 / 4 : ℝ) * (1 + u) ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    calc u * |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3|
        ≤ ((1 / 4 : ℝ) * (1 + u) ^ 2) * ((4 / 25 : ℝ) * |δ| ^ 3) :=
          mul_le_mul hu_quad h1 (abs_nonneg _) (by positivity)
      _ = (1 / 25 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 := by ring
  have htot :
      |(u * (u - 2) / 6) * δ ^ 3 +
        u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
        u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| ≤
      (c₁ + (32 / 125) * c₂ + 1 / 25) * (1 + u) ^ 2 * |δ| ^ 3 := by
    have htri :
        |(u * (u - 2) / 6) * δ ^ 3 +
          u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
          u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| ≤
        |(u * (u - 2) / 6) * δ ^ 3| +
          |u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6)| +
          |u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| := by
      linarith [abs_add_le ((u * (u - 2) / 6) * δ ^ 3)
        (u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6)),
        abs_add_le ((u * (u - 2) / 6) * δ ^ 3 +
          u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6))
          (u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3))]
    have hsum := add_le_add (add_le_add hmain hrem1) hrem2
    have hcoeff : c₁ * (1 + u) ^ 2 * |δ| ^ 3 +
        (32 / 125 : ℝ) * c₂ * (1 + u) ^ 2 * |δ| ^ 3 +
        (1 / 25 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 ≤
        (c₁ + (32 / 125) * c₂ + 1 / 25) * (1 + u) ^ 2 * |δ| ^ 3 := by
      have : 0 ≤ (1 + u) ^ 2 * |δ| ^ 3 := by positivity
      linarith
    exact htri.trans (hsum.trans hcoeff)
  calc _ ≤ (c₁ + (32 / 125) * c₂ + 1 / 25) * (1 + u) ^ 2 * |δ| ^ 3 := htot
    _ = ((c₁ + (32 / 125) * c₂ + 1 / 25) / d₀) * |δ| ^ 3 * (d₀ * (1 + u) ^ 2) := by
        field_simp [hd₀.ne']
    _ ≤ ((c₁ + (32 / 125) * c₂ + 1 / 25) / d₀) * |δ| ^ 3 * halleyDenomLogW x y :=
        mul_le_mul_of_nonneg_left hden_lower (by positivity)

private lemma abs_halleyStepLogW_sub_le_thirtieth_cube_of_le_four {x y : ℝ}
    (hu4 : Real.exp (logLambertWExp x) ≤ 4) (hy : |y - logLambertWExp x| ≤ 1 / 200) :
    |halleyStepLogW x y - logLambertWExp x| ≤ (1 / 30 : ℝ) * |y - logLambertWExp x| ^ 3 := by
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  set u : ℝ := Real.exp yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hy50 : |y - logLambertWExp x| ≤ 1 / 50 := by linarith
  have hδ_mem : δ ∈ Icc (-(1 / 200 : ℝ)) (1 / 200) := by
    have := abs_le.mp hy
    exact ⟨by linarith, this.2⟩
  have hden_lower := halleyDenomLogW_ge_nine_fifths_local hy50
  have hden_pos : 0 < halleyDenomLogW x y :=
    lt_of_lt_of_le (by positivity) hden_lower
  obtain ⟨_, hexp_hi⟩ := exp_one_hundredth_bounds
  have hRA := halley_RA_bound (r := 1 / 200) (by norm_num) (by norm_num) hδ_mem
  have hRB := halley_RB_bound (r := 1 / 200) (by norm_num) hδ_mem
  have hexp1 : Real.exp (1 / 200 : ℝ) ≤ 102 / 100 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hexp_hi.le
  have hexp2 : Real.exp (2 * (1 / 200 : ℝ)) ≤ 102 / 100 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hexp_hi.le
  have hCA : (16 * (1 / 200 : ℝ) * Real.exp (2 * (1 / 200)) +
      ((1 / 200) + 6) * Real.exp (1 / 200)) / 24 ≤ 3 / 10 := by linarith
  have hCB : ((1 / 200 : ℝ) ^ 2 + 6 * (1 / 200) + 6) * Real.exp (1 / 200) / 24 ≤ 3 / 10 := by
    linarith
  have hδ4 : δ ^ 4 ≤ (1 / 200 : ℝ) * |δ| ^ 3 := by
    have heq : δ ^ 4 = |δ| * |δ| ^ 3 := by
      calc δ ^ 4 = (δ ^ 2) ^ 2 := by ring
        _ = (|δ| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |δ| * |δ| ^ 3 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  rw [halleyStepLogW_sub_logLambertWExp_eq hden_pos.ne', abs_div, abs_of_pos hden_pos,
    div_le_iff₀ hden_pos]
  have hsplit : u * (u * Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) +
        ((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2)) =
      (u * (u - 2) / 6) * δ ^ 3 +
        u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
        u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3) := by
    ring
  rw [hsplit]
  have hmain : |(u * (u - 2) / 6) * δ ^ 3| ≤ (1 / 18 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 := by
    rw [abs_mul, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have habs : |u * (u - 2)| ≤ (1 / 3 : ℝ) * (1 + u) ^ 2 := by
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (2 * u - 1)], by nlinarith⟩
    have hdiv : |u * (u - 2)| / 6 ≤ (1 / 18 : ℝ) * (1 + u) ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hrem1 : |u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6)| ≤
      (3 / 2000 : ℝ) * u ^ 2 * |δ| ^ 3 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hu_pos)]
    have hconst : (3 / 10 : ℝ) * ((1 / 200 : ℝ) * |δ| ^ 3) ≤ (3 / 2000 : ℝ) * |δ| ^ 3 := by
      have h3 : 0 ≤ |δ| ^ 3 := by positivity
      linarith
    have h1 : |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6| ≤
        (3 / 2000 : ℝ) * |δ| ^ 3 :=
      hRA.trans ((mul_le_mul_of_nonneg_right hCA (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hδ4 (by norm_num)).trans hconst))
    calc u ^ 2 * |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6|
        ≤ u ^ 2 * ((3 / 2000 : ℝ) * |δ| ^ 3) := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
      _ = (3 / 2000 : ℝ) * u ^ 2 * |δ| ^ 3 := by ring
  have hrem2 : |u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| ≤
      (3 / 2000 : ℝ) * u * |δ| ^ 3 := by
    rw [abs_mul, abs_of_pos hu_pos]
    have hconst : (3 / 10 : ℝ) * ((1 / 200 : ℝ) * |δ| ^ 3) ≤ (3 / 2000 : ℝ) * |δ| ^ 3 := by
      have h3 : 0 ≤ |δ| ^ 3 := by positivity
      linarith
    have h1 : |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3| ≤
        (3 / 2000 : ℝ) * |δ| ^ 3 :=
      hRB.trans ((mul_le_mul_of_nonneg_right hCB (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hδ4 (by norm_num)).trans hconst))
    calc u * |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3|
        ≤ u * ((3 / 2000 : ℝ) * |δ| ^ 3) := mul_le_mul_of_nonneg_left h1 hu_pos.le
      _ = (3 / 2000 : ℝ) * u * |δ| ^ 3 := by ring
  have h12 := abs_add_le ((u * (u - 2) / 6) * δ ^ 3)
    (u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6))
  have htri :
      |(u * (u - 2) / 6) * δ ^ 3 +
        u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
        u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| ≤
      |(u * (u - 2) / 6) * δ ^ 3| +
        |u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6)| +
        |u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| :=
    (abs_add_le _ _).trans (add_le_add h12 le_rfl)
  have htot :
      |(u * (u - 2) / 6) * δ ^ 3 +
        u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
        u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| ≤
      (3 / 50 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 := by
    have hsum := add_le_add (add_le_add hmain hrem1) hrem2
    have hpoly : u ^ 2 + u ≤ (1 + u) ^ 2 := by nlinarith
    have h3 : 0 ≤ |δ| ^ 3 := by positivity
    have hcoeff : (1 / 18 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 +
        (3 / 2000 : ℝ) * u ^ 2 * |δ| ^ 3 +
        (3 / 2000 : ℝ) * u * |δ| ^ 3 ≤
        (3 / 50 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 := by
      nlinarith
    exact htri.trans (hsum.trans hcoeff)
  calc _ ≤ (3 / 50 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 := htot
    _ = (1 / 30 : ℝ) * |δ| ^ 3 * ((9 / 5 : ℝ) * (1 + u) ^ 2) := by ring
    _ ≤ (1 / 30 : ℝ) * |δ| ^ 3 * halleyDenomLogW x y :=
      mul_le_mul_of_nonneg_left hden_lower (by positivity)

/-! ### Four-iteration $10^{-80}$ accuracy on $e^{g(x)} \le 4$ -/

private lemma abs_initialEstimate_sub_le_three_tenths_on_mid_upper {x : ℝ}
    (hu32 : 3 / 2 < Real.exp (logLambertWExp x)) (hx_le_e : x ≤ Real.exp 1) :
    |initialEstimate x - logLambertWExp x| ≤ 3 / 10 := by
  have he_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hy_ge : (4 / 10 : ℝ) ≤ logLambertWExp x := by
    have he4 : Real.exp (4 / 10 : ℝ) ≤ 3 / 2 := by
      have hb := Real.exp_bound (x := 4 / 10) (by norm_num) (by norm_num : 0 < 4)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      have := (abs_le.mp hb).2; norm_num at this; linarith
    exact Real.exp_le_exp.mp (he4.trans hu32.le)
  have hx_ge_19 : (19 / 10 : ℝ) ≤ x := by
    have he := logLambertWExp_add_exp x
    linarith
  have hx_ge_neg_e : -Real.exp 1 ≤ x := by linarith
  have hy₀_eq : initialEstimate x =
      -Real.exp 1 + ((1 + Real.exp 1) / (2 * Real.exp 1)) * (x + Real.exp 1) := by
    rcases eq_or_lt_of_le hx_le_e with rfl | hx_lt_e
    · rw [initialEstimate_exp]
      field_simp [he_pos.ne']
      ring
    · exact initialEstimate_of_mem_Ioo (by linarith) hx_lt_e
  have hy_e_lo : (70 / 100 : ℝ) ≤ logLambertWExp (Real.exp 1) := by
    have he70 : Real.exp (70 / 100 : ℝ) ≤ 2015 / 1000 := by
      have hb := Real.exp_bound (x := 70 / 100) (by norm_num) (by norm_num : 0 < 5)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      have := (abs_le.mp hb).2; norm_num at this; linarith
    have hadd : (70 / 100 : ℝ) + Real.exp (70 / 100 : ℝ) ≤ Real.exp 1 := by linarith
    rw [← logLambertWExp_add_exp_self (70 / 100 : ℝ)]
    exact strictMono_logLambertWExp.monotone hadd
  have hy_e_hi : logLambertWExp (Real.exp 1) ≤ 73 / 100 := by
    have he73 : (207 / 100 : ℝ) ≤ Real.exp (73 / 100 : ℝ) := by
      have ht := Real.sum_le_exp_of_nonneg (x := 73 / 100) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
      norm_num at ht; linarith
    have hadd : Real.exp 1 ≤ (73 / 100 : ℝ) + Real.exp (73 / 100 : ℝ) := by linarith
    rw [← logLambertWExp_add_exp_self (73 / 100 : ℝ)]
    exact strictMono_logLambertWExp.monotone hadd
  have hy_19_lo : (4 / 10 : ℝ) ≤ logLambertWExp (19 / 10 : ℝ) := by
    have he4 : Real.exp (4 / 10 : ℝ) ≤ 3 / 2 := by
      have hb := Real.exp_bound (x := 4 / 10) (by norm_num) (by norm_num : 0 < 4)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      have := (abs_le.mp hb).2; norm_num at this; linarith
    rw [← logLambertWExp_add_exp_self (4 / 10 : ℝ)]
    exact strictMono_logLambertWExp.monotone (by linarith)
  have hmid_lo : (43 / 100 : ℝ) ≤ initialEstimate x := by
    rw [hy₀_eq]
    have hslope : (683 / 1000 : ℝ) ≤ (1 + Real.exp 1) / (2 * Real.exp 1) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hprod : (683 / 1000 : ℝ) * (19 / 10 + Real.exp 1) ≤
        ((1 + Real.exp 1) / (2 * Real.exp 1)) * (x + Real.exp 1) :=
      mul_le_mul hslope (by linarith) (by positivity) (by positivity)
    linarith
  have hg_hi : logLambertWExp x ≤ 73 / 100 :=
    (strictMono_logLambertWExp.monotone hx_le_e).trans hy_e_hi
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  set t : ℝ := (x - 19 / 10) / (Real.exp 1 - 19 / 10)
  have hden_pos : 0 < Real.exp 1 - 19 / 10 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden_pos.le
  have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have ht_mul : t * (Real.exp 1 - 19 / 10) = x - 19 / 10 :=
    div_mul_cancel₀ _ hden_pos.ne'
  have hx_comb : x = (1 - t) * (19 / 10) + t * Real.exp 1 := by linarith
  have hg_conc : (1 - t) * logLambertWExp (19 / 10) + t * logLambertWExp (Real.exp 1) ≤
      logLambertWExp x := by
    rw [hx_comb]
    exact strictConcaveOn_logLambertWExp.concaveOn.2 (mem_univ _) (mem_univ _)
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hmid_comb : initialEstimate x =
      (1 - t) * (-Real.exp 1 + ((1 + Real.exp 1) / (2 * Real.exp 1)) * (19 / 10 + Real.exp 1)) +
      t * 1 := by
    rw [hy₀_eq]
    set s : ℝ := (1 + Real.exp 1) / (2 * Real.exp 1)
    have hs_e : -Real.exp 1 + s * (Real.exp 1 + Real.exp 1) = 1 := by
      dsimp [s]
      have : 2 * Real.exp 1 ≠ 0 := by positivity
      field_simp [this]
      ring
    nlinarith
  have hend0 : (-Real.exp 1 + ((1 + Real.exp 1) / (2 * Real.exp 1)) * (19 / 10 + Real.exp 1)) -
      logLambertWExp (19 / 10) ≤ 3 / 10 := by
    have hslope : (1 + Real.exp 1) / (2 * Real.exp 1) ≤ 685 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hprod : ((1 + Real.exp 1) / (2 * Real.exp 1)) * (19 / 10 + Real.exp 1) ≤
        (685 / 1000 : ℝ) * (19 / 10 + Real.exp 1) :=
      mul_le_mul hslope le_rfl (by positivity) (by positivity)
    linarith
  have hend1 : 1 - logLambertWExp (Real.exp 1) ≤ 3 / 10 := by linarith
  rw [hmid_comb]
  nlinarith

/-- Quantitative 4-iteration accuracy bound on $e^{g(x)} \le 4$: starting from `initialEstimate x`,
four Halley iterations reduce the absolute error below $10^{-80}$. -/
theorem abs_halleyIter_four_of_le_four {x : ℝ} (hu4 : Real.exp (logLambertWExp x) ≤ 4) :
    |halleyIter x 4 - logLambertWExp x| < (10 : ℝ) ^ (-80 : ℤ) := by
  have h0' : |initialEstimate x - logLambertWExp x| ≤ 8 / 25 :=
    abs_initialEstimate_sub_logLambertWExp_le x
  have h0 : |halleyIter x 0 - logLambertWExp x| ≤ 8 / 25 := by
    simpa [halleyIter_zero] using h0'
  set u : ℝ := Real.exp (logLambertWExp x)
  have hu0 : 0 < u := Real.exp_pos _
  have h1_le : |halleyIter x 1 - logLambertWExp x| ≤ 1 / 203 := by
    rw [halleyIter_succ, halleyIter_zero]
    rcases le_total x (-Real.exp 1) with hx_neg | hx_ge_neg
    · obtain ⟨hpos, hlt⟩ := initialEstimate_sub_logLambertWExp_of_le_neg_exp hx_neg
      have hexp_bound : Real.exp (-Real.exp 1) ≤ 1 / 14 := by
        have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h14 : (14 : ℝ) ≤ Real.exp (271 / 100 : ℝ) := by
          have ht := Real.sum_le_exp_of_nonneg (x := 271 / 100) (by norm_num) 6
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial] at ht
          norm_num at ht
          linarith
        have hle : Real.exp (-Real.exp 1) ≤ Real.exp (-(271 / 100 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg, Real.exp_neg] at hle
        have hinv : (Real.exp (271 / 100 : ℝ))⁻¹ ≤ 1 / 14 := by
          rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          norm_num at h14 ⊢
          exact h14
        rw [Real.exp_neg]
        linarith
      have h0_small : |initialEstimate x - logLambertWExp x| ≤ 1 / 14 := by
        rw [abs_of_pos hpos]
        exact hlt.le.trans hexp_bound
      have hstep := abs_halleyStepLogW_sub_le_two_fifths_cube h0
      rw [halleyIter_zero] at hstep
      have hcube : |initialEstimate x - logLambertWExp x| ^ 3 ≤ (1 / 14 : ℝ) ^ 3 := by gcongr
      linarith
    · rcases le_or_gt u (3 / 2) with hu32 | hu32
      · have hc₁ : |u * (u - 2)| / 6 ≤ (1 / 18 : ℝ) * (1 + u) ^ 2 := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), abs_le]
          exact ⟨by nlinarith [sq_nonneg (2 * u - 1)], by nlinarith⟩
        have hc₂ : u ^ 2 ≤ (9 / 25 : ℝ) * (1 + u) ^ 2 := by nlinarith
        have hstep := abs_halleyStepLogW_sub_of_one_plus_u_sq (d₀ := 5 / 4) (c₁ := 1 / 18)
          (c₂ := 9 / 25) (by norm_num) (halleyDenomLogW_ge_five_fourths_of_le_four hu4 h0')
          hc₁ hc₂ h0'
        have hcube : |initialEstimate x - logLambertWExp x| ^ 3 ≤ (8 / 25 : ℝ) ^ 3 := by gcongr
        linarith
      · rcases le_total (Real.exp 1) x with hx_ge_e | hx_le_e
        · obtain ⟨hnonneg, _⟩ := initialEstimate_sub_logLambertWExp_of_ge_exp hx_ge_e
          have hhi : initialEstimate x - logLambertWExp x ≤ 8 / 25 := (abs_le.mp h0').2
          have hc₁ : |u * (u - 2)| / 6 ≤ (4 / 75 : ℝ) * (1 + u) ^ 2 := by
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), abs_le]
            exact ⟨by nlinarith [sq_nonneg (2 * u - 1), mul_nonneg hu0.le (sub_nonneg.mpr hu4)],
              by nlinarith [mul_nonneg hu0.le (sub_nonneg.mpr hu4)]⟩
          have hc₂ : u ^ 2 ≤ (16 / 25 : ℝ) * (1 + u) ^ 2 := by
            nlinarith [mul_nonneg hu0.le (sub_nonneg.mpr hu4)]
          have hstep := abs_halleyStepLogW_sub_of_one_plus_u_sq (d₀ := 9 / 5) (c₁ := 4 / 75)
            (c₂ := 16 / 25) (by norm_num) (halleyDenomLogW_ge_of_nonneg_sub hnonneg hhi)
            hc₁ hc₂ h0'
          have hcube : |initialEstimate x - logLambertWExp x| ^ 3 ≤ (8 / 25 : ℝ) ^ 3 := by gcongr
          linarith
        · have hu_le : u ≤ 232 / 100 := by
            have he1 : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
            have hexp_4 : Real.exp (4 / 10 : ℝ) ≤ 3 / 2 := by
              have hb := Real.exp_bound (x := 4 / 10) (by norm_num) (by norm_num : 0 < 4)
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
                Nat.factorial] at hb
              have := (abs_le.mp hb).2; norm_num at this; linarith
            have hy4 : (4 / 10 : ℝ) ≤ logLambertWExp x :=
              Real.exp_le_exp.mp (hexp_4.trans (le_of_lt hu32))
            have he := logLambertWExp_add_exp x
            change Real.exp (logLambertWExp x) ≤ 232 / 100
            linarith
          have h0_30 := abs_initialEstimate_sub_le_three_tenths_on_mid_upper hu32 hx_le_e
          have hc₁ : |u * (u - 2)| / 6 ≤ (4 / 75 : ℝ) * (1 + u) ^ 2 := by
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), abs_le]
            exact ⟨by nlinarith [sq_nonneg (2 * u - 1)], by nlinarith⟩
          have hc₂ : u ^ 2 ≤ (49 / 100 : ℝ) * (1 + u) ^ 2 := by nlinarith
          have hstep := abs_halleyStepLogW_sub_of_one_plus_u_sq (d₀ := 5 / 4) (c₁ := 4 / 75)
            (c₂ := 49 / 100) (by norm_num) (halleyDenomLogW_ge_five_fourths_of_le_four hu4 h0')
            hc₁ hc₂ h0'
          have hcube : |initialEstimate x - logLambertWExp x| ^ 3 ≤ (3 / 10 : ℝ) ^ 3 := by gcongr
          linarith
  have h1_200 : |halleyIter x 1 - logLambertWExp x| ≤ 1 / 200 := by linarith
  have h2_le : |halleyIter x 2 - logLambertWExp x| ≤ 4 / (10 : ℝ) ^ 9 := by
    rw [halleyIter_succ]
    have hstep := abs_halleyStepLogW_sub_le_thirtieth_cube_of_le_four hu4 h1_200
    have hcube : |halleyIter x 1 - logLambertWExp x| ^ 3 ≤ (1 / 203 : ℝ) ^ 3 := by gcongr
    linarith
  have h2_200 : |halleyIter x 2 - logLambertWExp x| ≤ 1 / 200 := by linarith
  have h3_le : |halleyIter x 3 - logLambertWExp x| ≤ 3 / (10 : ℝ) ^ 27 := by
    rw [halleyIter_succ]
    have hstep := abs_halleyStepLogW_sub_le_thirtieth_cube_of_le_four hu4 h2_200
    have hcube : |halleyIter x 2 - logLambertWExp x| ^ 3 ≤ (4 / (10 : ℝ) ^ 9) ^ 3 := by gcongr
    linarith
  have h3_200 : |halleyIter x 3 - logLambertWExp x| ≤ 1 / 200 := by linarith
  have h4_le : |halleyIter x 4 - logLambertWExp x| ≤ 1 / (10 : ℝ) ^ 81 := by
    rw [halleyIter_succ]
    have hstep := abs_halleyStepLogW_sub_le_thirtieth_cube_of_le_four hu4 h3_200
    have hcube : |halleyIter x 3 - logLambertWExp x| ^ 3 ≤ (3 / (10 : ℝ) ^ 27) ^ 3 := by gcongr
    linarith
  have hpow4 : (10 : ℝ) ^ (-80 : ℤ) = 1 / (10 : ℝ) ^ 80 := by
    rw [show (-80 : ℤ) = -(80 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [hpow4]
  have hlt80 : (1 : ℝ) / (10 : ℝ) ^ 81 < 1 / (10 : ℝ) ^ 80 := by
    rw [show (10 : ℝ) ^ 81 = 10 * (10 : ℝ) ^ 80 by ring]
    have hpos : (0 : ℝ) < (10 : ℝ) ^ 80 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hpos]
    linarith
  exact h4_le.trans_lt hlt80

end Papers.arxiv_1504_01964
