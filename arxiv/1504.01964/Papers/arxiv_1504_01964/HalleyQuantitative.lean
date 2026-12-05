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

public import Papers.arxiv_1504_01964.HalleyQuantitativeLower

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative Four-Iteration Error Bound for the Halley Algorithm

Completes the four-iteration $10^{-80}$ accuracy proof across all $x \in \mathbb{R}$ (strictly
generalizing the paper's bound on $-10^6 \le x \le 10^6$; see `README.md` `## Formalization Notes`)
by establishing the bound on the upper asymptotic regime $e^{g(x)} > 4$ and combining it with
`abs_halleyIter_four_of_le_four` from `HalleyQuantitativeLower`.

## Main declarations

* `Papers.arxiv_1504_01964.abs_halleyIter_four_sub_lt_ten_pow_neg_eighty`: four iterations of
  Halley's method reduce the absolute error below $10^{-80}$ for every $x \in \mathbb{R}$.

## Source correspondence

* `robust-lamw-approx.tex` (`arXiv:1504.01964v1`):
  - Section 3 (four-iteration $10^{-80}$ accuracy on $-10^6 \le x \le 10^6$, strengthened to all
    $x \in \mathbb{R}$): `abs_halleyIter_four_sub_lt_ten_pow_neg_eighty`.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_1504_01964

/-! ### Refined single-step bound on $|y - g(x)| \le 3/10$ -/

private lemma abs_halleyStepLogW_sub_of_one_plus_u_sq_three_tenths {x y d₀ c₁ c₂ : ℝ}
    (hd₀ : 0 < d₀)
    (hden_lower : d₀ * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x y)
    (hc₁ : |Real.exp (logLambertWExp x) * (Real.exp (logLambertWExp x) - 2)| / 6 ≤
      c₁ * (1 + Real.exp (logLambertWExp x)) ^ 2)
    (hc₂ : Real.exp (logLambertWExp x) ^ 2 ≤ c₂ * (1 + Real.exp (logLambertWExp x)) ^ 2)
    (hy : |y - logLambertWExp x| ≤ 3 / 10) :
    |halleyStepLogW x y - logLambertWExp x| ≤
      ((c₁ + (27 / 125) * c₂ + 27 / 800) / d₀) * |y - logLambertWExp x| ^ 3 := by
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
  have hδ_mem : δ ∈ Icc (-(3 / 10 : ℝ)) (3 / 10) := by
    have := abs_le.mp hy
    exact ⟨by linarith, this.2⟩
  have hden_pos : 0 < halleyDenomLogW x y :=
    lt_of_lt_of_le (by positivity) hden_lower
  have hRA := halley_RA_bound (r := 3 / 10) (by norm_num) (by norm_num) hδ_mem
  have hRB := halley_RB_bound (r := 3 / 10) (by norm_num) hδ_mem
  have hexp1 : Real.exp (3 / 10 : ℝ) ≤ 135 / 100 := by
    have hb := Real.exp_bound (x := 3 / 10) (by norm_num) (by norm_num : 0 < 5)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have := (abs_le.mp hb).2; norm_num at this; linarith
  have hexp2 : Real.exp (2 * (3 / 10 : ℝ)) ≤ (135 / 100) ^ 2 := by
    rw [two_mul, Real.exp_add]
    nlinarith [Real.exp_pos (3 / 10 : ℝ)]
  have hCA : (16 * (3 / 10 : ℝ) * Real.exp (2 * (3 / 10)) +
      ((3 / 10) + 6) * Real.exp (3 / 10)) / 24 ≤ 18 / 25 := by linarith
  have hCB : ((3 / 10 : ℝ) ^ 2 + 6 * (3 / 10) + 6) * Real.exp (3 / 10) / 24 ≤ 9 / 20 := by
    linarith
  have hδ4 : δ ^ 4 ≤ (3 / 10 : ℝ) * |δ| ^ 3 := by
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
      (27 / 125 : ℝ) * c₂ * (1 + u) ^ 2 * |δ| ^ 3 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hu_pos)]
    have h1 : |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6| ≤
        (27 / 125 : ℝ) * |δ| ^ 3 :=
      hRA.trans ((mul_le_mul_of_nonneg_right hCA (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hδ4 (by norm_num)).trans (by
          have : (18 / 25 : ℝ) * ((3 / 10 : ℝ) * |δ| ^ 3) = (27 / 125 : ℝ) * |δ| ^ 3 := by ring
          linarith)))
    calc u ^ 2 * |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6|
        ≤ (c₂ * (1 + u) ^ 2) * ((27 / 125 : ℝ) * |δ| ^ 3) :=
          mul_le_mul hc₂ h1 (abs_nonneg _) (by positivity)
      _ = (27 / 125 : ℝ) * c₂ * (1 + u) ^ 2 * |δ| ^ 3 := by ring
  have hrem2 : |u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| ≤
      (27 / 800 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 := by
    rw [abs_mul, abs_of_pos hu_pos]
    have h1 : |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3| ≤
        (27 / 200 : ℝ) * |δ| ^ 3 :=
      hRB.trans ((mul_le_mul_of_nonneg_right hCB (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hδ4 (by norm_num)).trans (by
          have : (9 / 20 : ℝ) * ((3 / 10 : ℝ) * |δ| ^ 3) = (27 / 200 : ℝ) * |δ| ^ 3 := by ring
          linarith)))
    have hu_quad : u ≤ (1 / 4 : ℝ) * (1 + u) ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    calc u * |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3|
        ≤ ((1 / 4 : ℝ) * (1 + u) ^ 2) * ((27 / 200 : ℝ) * |δ| ^ 3) :=
          mul_le_mul hu_quad h1 (abs_nonneg _) (by positivity)
      _ = (27 / 800 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 := by ring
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
      (c₁ + (27 / 125) * c₂ + 27 / 800) * (1 + u) ^ 2 * |δ| ^ 3 := by
    have hsum := add_le_add (add_le_add hmain hrem1) hrem2
    have hcoeff : c₁ * (1 + u) ^ 2 * |δ| ^ 3 +
        (27 / 125 : ℝ) * c₂ * (1 + u) ^ 2 * |δ| ^ 3 +
        (27 / 800 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 ≤
        (c₁ + (27 / 125) * c₂ + 27 / 800) * (1 + u) ^ 2 * |δ| ^ 3 :=
      le_of_eq (by ring)
    exact htri.trans (hsum.trans hcoeff)
  calc _ ≤ (c₁ + (27 / 125) * c₂ + 27 / 800) * (1 + u) ^ 2 * |δ| ^ 3 := htot
    _ = ((c₁ + (27 / 125) * c₂ + 27 / 800) / d₀) * |δ| ^ 3 * (d₀ * (1 + u) ^ 2) := by
        field_simp [hd₀.ne']
    _ ≤ ((c₁ + (27 / 125) * c₂ + 27 / 800) / d₀) * |δ| ^ 3 * halleyDenomLogW x y :=
        mul_le_mul_of_nonneg_left hden_lower (by positivity)

/-! ### Four-iteration $10^{-80}$ accuracy on $e^{g(x)} > 4$ -/

private lemma halleyDenomLogW_ge_of_nonneg_sub_four_lt {x y : ℝ}
    (hu4 : 4 < Real.exp (logLambertWExp x))
    (hy0 : 0 ≤ y - logLambertWExp x) (hy : y - logLambertWExp x ≤ 3 / 10) :
    (195 / 100 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x y := by
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  set u : ℝ := Real.exp yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hexpδ_ge : 1 ≤ Real.exp δ := Real.one_le_exp hy0
  have hx_eq : x = yStar + u := (logLambertWExp_add_exp x).symm
  have hexp_y : Real.exp y = u * Real.exp δ := by
    have : y = yStar + δ := by ring
    rw [this, Real.exp_add]
  have hden_eq : halleyDenomLogW x y =
      2 + (4 - δ) * (u * Real.exp δ) + u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    rw [halleyDenomLogW_def, hx_eq, hexp_y]
    dsimp [δ]
    ring
  rw [hden_eq]
  have hprod1 : (37 / 10 : ℝ) * 1 ≤ (4 - δ) * Real.exp δ :=
    mul_le_mul (by linarith) hexpδ_ge zero_le_one (by linarith)
  have h1 : (37 / 10 : ℝ) * u ≤ (4 - δ) * (u * Real.exp δ) := by
    calc (37 / 10 : ℝ) * u ≤ ((4 - δ) * Real.exp δ) * u :=
          mul_le_mul_of_nonneg_right (by linarith) hu_pos.le
      _ = (4 - δ) * (u * Real.exp δ) := by ring
  have hsq_le : (1 : ℝ) ≤ Real.exp δ ^ 2 := by nlinarith
  have h2 : 2 * u ^ 2 ≤ u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    calc 2 * u ^ 2 ≤ (Real.exp δ ^ 2 + Real.exp δ) * u ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      _ = u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by ring
  nlinarith [sq_nonneg (u - 4)]

private lemma abs_halleyStepLogW_sub_le_eleventh_cube_of_four_lt {x y : ℝ}
    (hu4 : 4 < Real.exp (logLambertWExp x)) (hy : |y - logLambertWExp x| ≤ 1 / 295) :
    |halleyStepLogW x y - logLambertWExp x| ≤ (1 / 11 : ℝ) * |y - logLambertWExp x| ^ 3 := by
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  set u : ℝ := Real.exp yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hδ_mem : δ ∈ Icc (-(1 / 50 : ℝ)) (1 / 50) := by
    have := abs_le.mp hy
    exact ⟨by linarith, by linarith⟩
  have hexpδ_lo : (294 / 295 : ℝ) ≤ Real.exp δ := by
    have hδ_lo : -(1 / 295 : ℝ) ≤ δ := (abs_le.mp hy).1
    linarith [Real.add_one_le_exp δ]
  have hx_eq : x = yStar + u := (logLambertWExp_add_exp x).symm
  have hexp_y : Real.exp y = u * Real.exp δ := by
    have : y = yStar + δ := by ring
    rw [this, Real.exp_add]
  have hden_eq : halleyDenomLogW x y =
      2 + (4 - δ) * (u * Real.exp δ) + u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    rw [halleyDenomLogW_def, hx_eq, hexp_y]
    dsimp [δ]
    ring
  have hden_u2 : (198 / 100 : ℝ) * u ^ 2 ≤ halleyDenomLogW x y := by
    rw [hden_eq]
    have hprod1 : (199 / 50 : ℝ) * (294 / 295) ≤ (4 - δ) * Real.exp δ :=
      mul_le_mul (by linarith [hδ_mem.2]) hexpδ_lo (by norm_num) (by linarith [hδ_mem.2])
    have h1 : (199 / 50 : ℝ) * (294 / 295) * u ≤ (4 - δ) * (u * Real.exp δ) := by
      calc _ ≤ ((4 - δ) * Real.exp δ) * u := mul_le_mul_of_nonneg_right hprod1 hu_pos.le
        _ = (4 - δ) * (u * Real.exp δ) := by ring
    have hsq_le : (294 / 295 : ℝ) ^ 2 ≤ Real.exp δ ^ 2 := by nlinarith
    have h2 : ((294 / 295 : ℝ) ^ 2 + 294 / 295) * u ^ 2 ≤
        u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
      calc _ ≤ (Real.exp δ ^ 2 + Real.exp δ) * u ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
        _ = u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by ring
    nlinarith [sq_nonneg u]
  have hden_pos : 0 < halleyDenomLogW x y :=
    lt_of_lt_of_le (by positivity) hden_u2
  obtain ⟨_, hexp_hi⟩ := exp_one_hundredth_bounds
  have hA_step := halley_RA_bound (r := 1 / 50) (by norm_num) (by norm_num) hδ_mem
  have hB_step := halley_RB_bound (r := 1 / 50) (by norm_num) hδ_mem
  have hexp1 : Real.exp (1 / 50 : ℝ) ≤ (102 / 100) ^ 2 := by
    rw [show (1 / 50 : ℝ) = (1 / 100 : ℝ) + (1 / 100 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 100 : ℝ)]
  have hexp2 : Real.exp (2 * (1 / 50 : ℝ)) ≤ (102 / 100) ^ 4 := by
    rw [two_mul, Real.exp_add]
    have : ((102 / 100 : ℝ) ^ 2) ^ 2 = (102 / 100 : ℝ) ^ 4 := by ring
    nlinarith [Real.exp_pos (1 / 50 : ℝ)]
  have hCA : (16 * (1 / 50 : ℝ) * Real.exp (2 * (1 / 50)) +
      ((1 / 50) + 6) * Real.exp (1 / 50)) / 24 ≤ 3 / 10 := by linarith
  have hCB : ((1 / 50 : ℝ) ^ 2 + 6 * (1 / 50) + 6) * Real.exp (1 / 50) / 24 ≤ 3 / 10 := by
    linarith
  have hδ4 : δ ^ 4 ≤ (1 / 295 : ℝ) * |δ| ^ 3 := by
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
  have hmain : |(u * (u - 2) / 6) * δ ^ 3| ≤ (1 / 6 : ℝ) * u ^ 2 * |δ| ^ 3 := by
    rw [abs_mul, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hquad : |u * (u - 2)| ≤ u ^ 2 := by
      rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩
    have hdiv : |u * (u - 2)| / 6 ≤ (1 / 6 : ℝ) * u ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hrem1 : |u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6)| ≤
      (1 / 900 : ℝ) * u ^ 2 * |δ| ^ 3 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hu_pos)]
    have hconst : (3 / 10 : ℝ) * ((1 / 295 : ℝ) * |δ| ^ 3) ≤ (1 / 900 : ℝ) * |δ| ^ 3 := by
      have h3 : 0 ≤ |δ| ^ 3 := by positivity
      linarith
    have h1 : |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6| ≤
        (1 / 900 : ℝ) * |δ| ^ 3 :=
      hA_step.trans ((mul_le_mul_of_nonneg_right hCA (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hδ4 (by norm_num)).trans hconst))
    calc u ^ 2 * |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6|
        ≤ u ^ 2 * ((1 / 900 : ℝ) * |δ| ^ 3) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
      _ = (1 / 900 : ℝ) * u ^ 2 * |δ| ^ 3 := by ring
  have hrem2 : |u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| ≤
      (1 / 3600 : ℝ) * u ^ 2 * |δ| ^ 3 := by
    rw [abs_mul, abs_of_pos hu_pos]
    have hconst : (3 / 10 : ℝ) * ((1 / 295 : ℝ) * |δ| ^ 3) ≤ (1 / 900 : ℝ) * |δ| ^ 3 := by
      have h3 : 0 ≤ |δ| ^ 3 := by positivity
      linarith
    have h1 : |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3| ≤
        (1 / 900 : ℝ) * |δ| ^ 3 :=
      hB_step.trans ((mul_le_mul_of_nonneg_right hCB (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hδ4 (by norm_num)).trans hconst))
    have hu_quad : u ≤ (1 / 4 : ℝ) * u ^ 2 := by nlinarith
    calc u * |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3|
        ≤ ((1 / 4 : ℝ) * u ^ 2) * ((1 / 900 : ℝ) * |δ| ^ 3) :=
          mul_le_mul hu_quad h1 (abs_nonneg _) (by positivity)
      _ = (1 / 3600 : ℝ) * u ^ 2 * |δ| ^ 3 := by ring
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
      (17 / 100 : ℝ) * u ^ 2 * |δ| ^ 3 := by
    have hsum := add_le_add (add_le_add hmain hrem1) hrem2
    have hcoeff : (1 / 6 : ℝ) * u ^ 2 * |δ| ^ 3 +
        (1 / 900 : ℝ) * u ^ 2 * |δ| ^ 3 +
        (1 / 3600 : ℝ) * u ^ 2 * |δ| ^ 3 ≤
        (17 / 100 : ℝ) * u ^ 2 * |δ| ^ 3 :=
      calc _ = (1 / 6 + 1 / 900 + 1 / 3600 : ℝ) * (u ^ 2 * |δ| ^ 3) := by ring
        _ ≤ (17 / 100 : ℝ) * (u ^ 2 * |δ| ^ 3) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (17 / 100 : ℝ) * u ^ 2 * |δ| ^ 3 := by ring
    exact htri.trans (hsum.trans hcoeff)
  calc _ ≤ (17 / 100 : ℝ) * u ^ 2 * |δ| ^ 3 := htot
    _ = (17 / 198 : ℝ) * |δ| ^ 3 * ((198 / 100 : ℝ) * u ^ 2) := by ring
    _ ≤ (17 / 198 : ℝ) * |δ| ^ 3 * halleyDenomLogW x y :=
      mul_le_mul_of_nonneg_left hden_u2 (by positivity)
    _ ≤ (1 / 11 : ℝ) * |δ| ^ 3 * halleyDenomLogW x y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        hden_pos.le

private lemma abs_halleyIter_one_le_of_interval {x u_min B₁ B₂ d₀ c₁ c₂ : ℝ}
    (h1 : 1 ≤ B₁) (hB₂ : B₂ ≤ 3 / 10) (hd₀ : 0 < d₀)
    (hexp_lo : Real.exp B₁ ≤ u_min)
    (hu_lo : u_min ≤ Real.exp (logLambertWExp x))
    (hrat : B₁ / Real.exp B₁ ≤ Real.exp B₂ - 1)
    (hden : d₀ * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x (initialEstimate x))
    (hc₁ : |Real.exp (logLambertWExp x) * (Real.exp (logLambertWExp x) - 2)| / 6 ≤
      c₁ * (1 + Real.exp (logLambertWExp x)) ^ 2)
    (hc₂ : Real.exp (logLambertWExp x) ^ 2 ≤ c₂ * (1 + Real.exp (logLambertWExp x)) ^ 2)
    (hnum : ((c₁ + (27 / 125) * c₂ + 27 / 800) / d₀) * B₂ ^ 3 ≤ 1 / 295) :
    |halleyIter x 1 - logLambertWExp x| ≤ 1 / 295 := by
  have h0_small := abs_initialEstimate_sub_le_of_exp_le h1 (hexp_lo.trans hu_lo) hrat
  have h0_30 : |initialEstimate x - logLambertWExp x| ≤ 3 / 10 := h0_small.trans hB₂
  have hstep := abs_halleyStepLogW_sub_of_one_plus_u_sq_three_tenths hd₀ hden hc₁ hc₂ h0_30
  have hcube : |initialEstimate x - logLambertWExp x| ^ 3 ≤ B₂ ^ 3 := by gcongr
  rw [halleyIter_succ, halleyIter_zero]
  have hc₁_nn : 0 ≤ c₁ := by
    have h' : 0 ≤ c₁ * (1 + Real.exp (logLambertWExp x)) ^ 2 := le_trans (by positivity) hc₁
    exact nonneg_of_mul_nonneg_left h' (by positivity)
  have hc₂_nn : 0 ≤ c₂ := by
    have h' : 0 ≤ c₂ * (1 + Real.exp (logLambertWExp x)) ^ 2 := le_trans (sq_nonneg _) hc₂
    exact nonneg_of_mul_nonneg_left h' (by positivity)
  have hcoeff_nn : 0 ≤ (c₁ + (27 / 125) * c₂ + 27 / 800) / d₀ := by positivity
  calc |halleyStepLogW x (initialEstimate x) - logLambertWExp x|
      ≤ ((c₁ + (27 / 125) * c₂ + 27 / 800) / d₀) *
          |initialEstimate x - logLambertWExp x| ^ 3 := hstep
    _ ≤ ((c₁ + (27 / 125) * c₂ + 27 / 800) / d₀) * B₂ ^ 3 :=
        mul_le_mul_of_nonneg_left hcube hcoeff_nn
    _ ≤ 1 / 295 := hnum

private lemma abs_halleyIter_one_le_of_four_to_43 {x : ℝ}
    (hu4 : 4 < Real.exp (logLambertWExp x)) (hu43 : Real.exp (logLambertWExp x) ≤ 43 / 10)
    (hden : (195 / 100 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤
      halleyDenomLogW x (initialEstimate x)) :
    |halleyIter x 1 - logLambertWExp x| ≤ 1 / 295 := by
  set u : ℝ := Real.exp (logLambertWExp x)
  have hu0 : 0 < u := Real.exp_pos _
  have he1_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_lt : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have hexp_lo : Real.exp (138 / 100 : ℝ) ≤ 4 := by
    have hb := Real.exp_bound (x := 19 / 50) (by norm_num) (by norm_num : 0 < 5)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have h19 : Real.exp (19 / 50 : ℝ) ≤ 1463 / 1000 := by
      have := (abs_le.mp hb).2; norm_num at this; linarith
    rw [show (138 / 100 : ℝ) = 1 + (19 / 50 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_pos (19 / 50 : ℝ)]
  have hexp_ge : (3974 / 1000 : ℝ) ≤ Real.exp (138 / 100 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (x := 19 / 50) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    rw [show (138 / 100 : ℝ) = 1 + (19 / 50 : ℝ) by norm_num, Real.exp_add]
    calc (3974 / 1000 : ℝ) ≤ (271828 / 100000) * (73110707 / 50000000) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (19 / 50 : ℝ) :=
        mul_le_mul he1_gt.le ht (by norm_num) (Real.exp_pos 1).le
  have hrat : (138 / 100 : ℝ) / Real.exp (138 / 100 : ℝ) ≤ Real.exp (299 / 1000 : ℝ) - 1 := by
    have ht := Real.sum_le_exp_of_nonneg (x := 299 / 1000) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    have : (138 / 100 : ℝ) / Real.exp (138 / 100 : ℝ) ≤ 348 / 1000 := by
      rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith
    linarith
  exact abs_halleyIter_one_le_of_interval (c₁ := 989 / 16854) (c₂ := 1849 / 2809)
    (by norm_num) (by norm_num) (by norm_num) hexp_lo hu4.le hrat hden
    (by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), abs_le]; exact ⟨by nlinarith, by nlinarith⟩)
    (by nlinarith) (by norm_num)

private lemma abs_halleyIter_one_le_of_43_to_47 {x : ℝ}
    (hu43 : 43 / 10 < Real.exp (logLambertWExp x)) (hu47 : Real.exp (logLambertWExp x) ≤ 47 / 10)
    (hden : (195 / 100 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤
      halleyDenomLogW x (initialEstimate x)) :
    |halleyIter x 1 - logLambertWExp x| ≤ 1 / 295 := by
  set u : ℝ := Real.exp (logLambertWExp x)
  have hu0 : 0 < u := Real.exp_pos _
  have he1_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_lt : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have hexp_lo : Real.exp (145 / 100 : ℝ) ≤ 43 / 10 := by
    have hb := Real.exp_bound (x := 9 / 20) (by norm_num) (by norm_num : 0 < 5)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have h9 : Real.exp (9 / 20 : ℝ) ≤ 157 / 100 := by
      have := (abs_le.mp hb).2; norm_num at this; linarith
    rw [show (145 / 100 : ℝ) = 1 + (9 / 20 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_pos (9 / 20 : ℝ)]
  have hexp_ge : (4262 / 1000 : ℝ) ≤ Real.exp (145 / 100 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (x := 9 / 20) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    rw [show (145 / 100 : ℝ) = 1 + (9 / 20 : ℝ) by norm_num, Real.exp_add]
    calc (4262 / 1000 : ℝ) ≤ (271828 / 100000) * (2007227 / 1280000) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (9 / 20 : ℝ) :=
        mul_le_mul he1_gt.le ht (by norm_num) (Real.exp_pos 1).le
  have hrat : (145 / 100 : ℝ) / Real.exp (145 / 100 : ℝ) ≤ Real.exp (294 / 1000 : ℝ) - 1 := by
    have ht := Real.sum_le_exp_of_nonneg (x := 294 / 1000) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    have h294 : (147 / 500 : ℝ) = 294 / 1000 := by norm_num
    rw [h294] at ht
    have : (145 / 100 : ℝ) / Real.exp (145 / 100 : ℝ) ≤ 341 / 1000 := by
      rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith
    linarith
  exact abs_halleyIter_one_le_of_interval (c₁ := 1269 / 19494) (c₂ := 2209 / 3249)
    (by norm_num) (by norm_num) (by norm_num) hexp_lo hu43.le hrat hden
    (by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), abs_le]; exact ⟨by nlinarith, by nlinarith⟩)
    (by nlinarith) (by norm_num)

private lemma abs_halleyIter_one_le_of_47_to_54 {x : ℝ}
    (hu47 : 47 / 10 < Real.exp (logLambertWExp x)) (hu54 : Real.exp (logLambertWExp x) ≤ 54 / 10)
    (hden : (195 / 100 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤
      halleyDenomLogW x (initialEstimate x)) :
    |halleyIter x 1 - logLambertWExp x| ≤ 1 / 295 := by
  set u : ℝ := Real.exp (logLambertWExp x)
  have hu0 : 0 < u := Real.exp_pos _
  have he1_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_lt : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have hexp_lo : Real.exp (154 / 100 : ℝ) ≤ 47 / 10 := by
    have hb := Real.exp_bound (x := 27 / 50) (by norm_num) (by norm_num : 0 < 5)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have h27 : Real.exp (27 / 50 : ℝ) ≤ 172 / 100 := by
      have := (abs_le.mp hb).2; norm_num at this; linarith
    rw [show (154 / 100 : ℝ) = 1 + (27 / 50 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_pos (27 / 50 : ℝ)]
  have hexp_ge : (4663 / 1000 : ℝ) ≤ Real.exp (154 / 100 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (x := 27 / 50) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    rw [show (154 / 100 : ℝ) = 1 + (27 / 50 : ℝ) by norm_num, Real.exp_add]
    calc (4663 / 1000 : ℝ) ≤ (271828 / 100000) * (85779347 / 50000000) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (27 / 50 : ℝ) :=
        mul_le_mul he1_gt.le ht (by norm_num) (Real.exp_pos 1).le
  have hrat : (154 / 100 : ℝ) / Real.exp (154 / 100 : ℝ) ≤ Real.exp (287 / 1000 : ℝ) - 1 := by
    have ht := Real.sum_le_exp_of_nonneg (x := 287 / 1000) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    have : (154 / 100 : ℝ) / Real.exp (154 / 100 : ℝ) ≤ 331 / 1000 := by
      rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith
    linarith
  exact abs_halleyIter_one_le_of_interval (c₁ := 153 / 2048) (c₂ := 729 / 1024)
    (by norm_num) (by norm_num) (by norm_num) hexp_lo hu47.le hrat hden
    (by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), abs_le]; exact ⟨by nlinarith, by nlinarith⟩)
    (by nlinarith) (by norm_num)

private lemma abs_halleyIter_one_le_of_54_to_66 {x : ℝ}
    (hu54 : 54 / 10 < Real.exp (logLambertWExp x)) (hu66 : Real.exp (logLambertWExp x) ≤ 66 / 10)
    (hden : (195 / 100 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤
      halleyDenomLogW x (initialEstimate x)) :
    |halleyIter x 1 - logLambertWExp x| ≤ 1 / 295 := by
  set u : ℝ := Real.exp (logLambertWExp x)
  have hu0 : 0 < u := Real.exp_pos _
  have he1_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_lt : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have hexp_lo : Real.exp (168 / 100 : ℝ) ≤ 54 / 10 := by
    have hb := Real.exp_bound (x := 17 / 25) (by norm_num) (by norm_num : 0 < 5)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have h17 : Real.exp (17 / 25 : ℝ) ≤ 198 / 100 := by
      have := (abs_le.mp hb).2; norm_num at this; linarith
    rw [show (168 / 100 : ℝ) = 1 + (17 / 25 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_pos (17 / 25 : ℝ)]
  have hexp_ge : (5361 / 1000 : ℝ) ≤ Real.exp (168 / 100 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (x := 17 / 25) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    rw [show (168 / 100 : ℝ) = 1 + (17 / 25 : ℝ) by norm_num, Real.exp_add]
    calc (5361 / 1000 : ℝ) ≤ (271828 / 100000) * (6164107 / 3125000) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (17 / 25 : ℝ) :=
        mul_le_mul he1_gt.le ht (by norm_num) (Real.exp_pos 1).le
  have hrat : (168 / 100 : ℝ) / Real.exp (168 / 100 : ℝ) ≤ Real.exp (275 / 1000 : ℝ) - 1 := by
    have ht := Real.sum_le_exp_of_nonneg (x := 275 / 1000) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    have h275 : (11 / 40 : ℝ) = 275 / 1000 := by norm_num
    rw [h275] at ht
    have : (168 / 100 : ℝ) / Real.exp (168 / 100 : ℝ) ≤ 314 / 1000 := by
      rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith
    linarith
  exact abs_halleyIter_one_le_of_interval (c₁ := 759 / 8664) (c₂ := 1089 / 1444)
    (by norm_num) (by norm_num) (by norm_num) hexp_lo hu54.le hrat hden
    (by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), abs_le]; exact ⟨by nlinarith, by nlinarith⟩)
    (by nlinarith) (by norm_num)

private lemma abs_halleyIter_one_le_of_66_to_82 {x : ℝ}
    (hu66 : 66 / 10 < Real.exp (logLambertWExp x)) (hu82 : Real.exp (logLambertWExp x) ≤ 82 / 10)
    (hden : (195 / 100 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤
      halleyDenomLogW x (initialEstimate x)) :
    |halleyIter x 1 - logLambertWExp x| ≤ 1 / 295 := by
  set u : ℝ := Real.exp (logLambertWExp x)
  have hu0 : 0 < u := Real.exp_pos _
  have he1_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_lt : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have hexp_lo : Real.exp (188 / 100 : ℝ) ≤ 66 / 10 := by
    have hb := Real.exp_bound (x := 22 / 25) (by norm_num) (by norm_num : 0 < 5)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have h22 : Real.exp (22 / 25 : ℝ) ≤ 242 / 100 := by
      have := (abs_le.mp hb).2; norm_num at this; linarith
    rw [show (188 / 100 : ℝ) = 1 + (22 / 25 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_pos (22 / 25 : ℝ)]
  have hexp_ge : (6539 / 1000 : ℝ) ≤ Real.exp (188 / 100 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (x := 22 / 25) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    rw [show (188 / 100 : ℝ) = 1 + (22 / 25 : ℝ) by norm_num, Real.exp_add]
    calc (6539 / 1000 : ℝ) ≤ (271828 / 100000) * (2819257 / 1171875) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (22 / 25 : ℝ) :=
        mul_le_mul he1_gt.le ht (by norm_num) (Real.exp_pos 1).le
  have hrat : (188 / 100 : ℝ) / Real.exp (188 / 100 : ℝ) ≤ Real.exp (256 / 1000 : ℝ) - 1 := by
    have ht := Real.sum_le_exp_of_nonneg (x := 256 / 1000) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    have h256 : (32 / 125 : ℝ) = 256 / 1000 := by norm_num
    rw [h256] at ht
    have : (188 / 100 : ℝ) / Real.exp (188 / 100 : ℝ) ≤ 288 / 1000 := by
      rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith
    linarith
  exact abs_halleyIter_one_le_of_interval (c₁ := 1271 / 12696) (c₂ := 1681 / 2116)
    (by norm_num) (by norm_num) (by norm_num) hexp_lo hu66.le hrat hden
    (by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), abs_le]; exact ⟨by nlinarith, by nlinarith⟩)
    (by nlinarith) (by norm_num)

private lemma abs_halleyIter_one_le_of_82_lt {x : ℝ}
    (hu82 : 82 / 10 < Real.exp (logLambertWExp x))
    (hden : (49 / 25 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤
      halleyDenomLogW x (initialEstimate x)) :
    |halleyIter x 1 - logLambertWExp x| ≤ 1 / 295 := by
  set u : ℝ := Real.exp (logLambertWExp x)
  have hu0 : 0 < u := Real.exp_pos _
  have he1_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_lt : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have hexp_lo : Real.exp (210 / 100 : ℝ) ≤ 82 / 10 := by
    have hb := Real.exp_bound (x := 1 / 10) (by norm_num) (by norm_num : 0 < 5)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    have h01 : Real.exp (1 / 10 : ℝ) ≤ 1106 / 1000 := by
      have := (abs_le.mp hb).2; norm_num at this; linarith
    have he2 : Real.exp 2 ≤ (271829 / 100000 : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    rw [show (210 / 100 : ℝ) = 2 + (1 / 10 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 2, Real.exp_pos (1 / 10 : ℝ)]
  have hexp_ge : (812 / 100 : ℝ) ≤ Real.exp (210 / 100 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (x := 1 / 10) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    have he2 : (271828 / 100000 : ℝ) ^ 2 ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    rw [show (210 / 100 : ℝ) = 2 + (1 / 10 : ℝ) by norm_num, Real.exp_add]
    calc (812 / 100 : ℝ) ≤ (271828 / 100000) ^ 2 * (265241 / 240000) := by norm_num
      _ ≤ Real.exp 2 * Real.exp (1 / 10 : ℝ) :=
        mul_le_mul he2 ht (by norm_num) (by positivity)
  have hrat : (210 / 100 : ℝ) / Real.exp (210 / 100 : ℝ) ≤ Real.exp (233 / 1000 : ℝ) - 1 := by
    have ht := Real.sum_le_exp_of_nonneg (x := 233 / 1000) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
    norm_num at ht
    have : (210 / 100 : ℝ) / Real.exp (210 / 100 : ℝ) ≤ 259 / 1000 := by
      rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith
    linarith
  exact abs_halleyIter_one_le_of_interval (c₁ := 1 / 6) (c₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) hexp_lo hu82.le hrat hden
    (by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), abs_le]; exact ⟨by nlinarith, by nlinarith⟩)
    (by nlinarith) (by norm_num)

private lemma abs_halleyIter_one_le_of_four_lt {x : ℝ} (hu4 : 4 < Real.exp (logLambertWExp x)) :
    |halleyIter x 1 - logLambertWExp x| ≤ 1 / 295 := by
  have he1_lt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hx_ge_e : Real.exp 1 ≤ x := by
    have he : x = logLambertWExp x + Real.exp (logLambertWExp x) :=
      (logLambertWExp_add_exp x).symm
    have h1 : 1 ≤ logLambertWExp x := Real.exp_le_exp.mp (by linarith)
    linarith
  obtain ⟨h0_nonneg, _⟩ := initialEstimate_sub_logLambertWExp_of_ge_exp hx_ge_e
  have h0_hi : initialEstimate x - logLambertWExp x ≤ 3 / 10 := by
    have hexp_lo : Real.exp (138 / 100 : ℝ) ≤ 4 := by
      have he1_lt : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
      have hb := Real.exp_bound (x := 19 / 50) (by norm_num) (by norm_num : 0 < 5)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      have h19 : Real.exp (19 / 50 : ℝ) ≤ 1463 / 1000 := by
        have := (abs_le.mp hb).2; norm_num at this; linarith
      rw [show (138 / 100 : ℝ) = 1 + (19 / 50 : ℝ) by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1, Real.exp_pos (19 / 50 : ℝ)]
    have hexp_ge : (3974 / 1000 : ℝ) ≤ Real.exp (138 / 100 : ℝ) := by
      have he1_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have ht := Real.sum_le_exp_of_nonneg (x := 19 / 50) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
      norm_num at ht
      rw [show (138 / 100 : ℝ) = 1 + (19 / 50 : ℝ) by norm_num, Real.exp_add]
      calc (3974 / 1000 : ℝ) ≤ (271828 / 100000) * (73110707 / 50000000) := by norm_num
        _ ≤ Real.exp 1 * Real.exp (19 / 50 : ℝ) :=
          mul_le_mul he1_gt.le ht (by norm_num) (Real.exp_pos 1).le
    have hrat : (138 / 100 : ℝ) / Real.exp (138 / 100 : ℝ) ≤ Real.exp (299 / 1000 : ℝ) - 1 := by
      have ht := Real.sum_le_exp_of_nonneg (x := 299 / 1000) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
      norm_num at ht
      have : (138 / 100 : ℝ) / Real.exp (138 / 100 : ℝ) ≤ 348 / 1000 := by
        rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith
      linarith
    have hsmall := abs_initialEstimate_sub_le_of_exp_le (by norm_num) (hexp_lo.trans hu4.le) hrat
    linarith [(abs_le.mp hsmall).2]
  have hden195 := halleyDenomLogW_ge_of_nonneg_sub_four_lt hu4 h0_nonneg h0_hi
  rcases le_or_gt (Real.exp (logLambertWExp x)) (43 / 10) with hu43 | hu43
  · exact abs_halleyIter_one_le_of_four_to_43 hu4 hu43 hden195
  · rcases le_or_gt (Real.exp (logLambertWExp x)) (47 / 10) with hu47 | hu47
    · exact abs_halleyIter_one_le_of_43_to_47 hu43 hu47 hden195
    · rcases le_or_gt (Real.exp (logLambertWExp x)) (54 / 10) with hu54 | hu54
      · exact abs_halleyIter_one_le_of_47_to_54 hu47 hu54 hden195
      · rcases le_or_gt (Real.exp (logLambertWExp x)) (66 / 10) with hu66 | hu66
        · exact abs_halleyIter_one_le_of_54_to_66 hu54 hu66 hden195
        · rcases le_or_gt (Real.exp (logLambertWExp x)) (82 / 10) with hu82 | hu82
          · exact abs_halleyIter_one_le_of_66_to_82 hu66 hu82 hden195
          · have h0_825 : initialEstimate x - logLambertWExp x ≤ 8 / 25 := by linarith
            have hden49 := halleyDenomLogW_ge_forty_nine_twenty_fifths_of_eight_lt
              (by linarith) h0_nonneg h0_825
            exact abs_halleyIter_one_le_of_82_lt hu82 hden49

private lemma abs_halleyIter_four_of_four_lt {x : ℝ} (hu4 : 4 < Real.exp (logLambertWExp x)) :
    |halleyIter x 4 - logLambertWExp x| < (10 : ℝ) ^ (-80 : ℤ) := by
  have h1_le := abs_halleyIter_one_le_of_four_lt hu4
  have h2_le : |halleyIter x 2 - logLambertWExp x| ≤ 36 / (10 : ℝ) ^ 10 := by
    rw [halleyIter_succ]
    have hstep := abs_halleyStepLogW_sub_le_eleventh_cube_of_four_lt hu4 h1_le
    have hcube : |halleyIter x 1 - logLambertWExp x| ^ 3 ≤ (1 / 295 : ℝ) ^ 3 := by gcongr
    have hnum : (1 / 11 : ℝ) * (1 / 295 : ℝ) ^ 3 ≤ 36 / (10 : ℝ) ^ 10 := by norm_num
    exact hstep.trans ((mul_le_mul_of_nonneg_left hcube (by norm_num)).trans hnum)
  have h2_295 : |halleyIter x 2 - logLambertWExp x| ≤ 1 / 295 :=
    h2_le.trans (by norm_num)
  have h3_le : |halleyIter x 3 - logLambertWExp x| ≤ 43 / (10 : ℝ) ^ 28 := by
    rw [halleyIter_succ]
    have hstep := abs_halleyStepLogW_sub_le_eleventh_cube_of_four_lt hu4 h2_295
    have hcube : |halleyIter x 2 - logLambertWExp x| ^ 3 ≤ (36 / (10 : ℝ) ^ 10) ^ 3 := by gcongr
    have hnum : (1 / 11 : ℝ) * (36 / (10 : ℝ) ^ 10) ^ 3 ≤ 43 / (10 : ℝ) ^ 28 := by
      rw [show (10 : ℝ) ^ 28 = 100 * ((10 : ℝ) ^ 10) ^ 3 / 10000 by ring]
      field_simp
      norm_num
    exact hstep.trans ((mul_le_mul_of_nonneg_left hcube (by norm_num)).trans hnum)
  have h3_295 : |halleyIter x 3 - logLambertWExp x| ≤ 1 / 295 :=
    h3_le.trans (by norm_num)
  have h4_le : |halleyIter x 4 - logLambertWExp x| ≤ 8 / (10 : ℝ) ^ 81 := by
    rw [halleyIter_succ]
    have hstep := abs_halleyStepLogW_sub_le_eleventh_cube_of_four_lt hu4 h3_295
    have hcube : |halleyIter x 3 - logLambertWExp x| ^ 3 ≤ (43 / (10 : ℝ) ^ 28) ^ 3 := by gcongr
    have hnum : (1 / 11 : ℝ) * (43 / (10 : ℝ) ^ 28) ^ 3 ≤ 8 / (10 : ℝ) ^ 81 := by
      rw [show (10 : ℝ) ^ 81 = 1000 * ((10 : ℝ) ^ 28) ^ 3 / 1000000 by ring]
      field_simp
      norm_num
    exact hstep.trans ((mul_le_mul_of_nonneg_left hcube (by norm_num)).trans hnum)
  have hpow : (10 : ℝ) ^ (-80 : ℤ) = 1 / (10 : ℝ) ^ 80 := by
    rw [show (-80 : ℤ) = -(80 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [hpow]
  have hlt80 : (8 : ℝ) / (10 : ℝ) ^ 81 < 1 / (10 : ℝ) ^ 80 := by
    rw [show (10 : ℝ) ^ 81 = 10 * (10 : ℝ) ^ 80 by ring]
    have hpos : (0 : ℝ) < (10 : ℝ) ^ 80 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hpos]
    linarith
  exact h4_le.trans_lt hlt80

/-- Quantitative 4-iteration accuracy bound across all $x \in \mathbb{R}$ (and in particular on
$-10^6 \le x \le 10^6$): starting from `initialEstimate x`, four Halley iterations reduce the
absolute error below $10^{-80}$. -/
theorem abs_halleyIter_four_sub_lt_ten_pow_neg_eighty (x : ℝ) :
    |halleyIter x 4 - logLambertWExp x| < (10 : ℝ) ^ (-80 : ℤ) := by
  rcases le_or_gt (Real.exp (logLambertWExp x)) 4 with hu4 | hu4
  · exact abs_halleyIter_four_of_le_four hu4
  · exact abs_halleyIter_four_of_four_lt hu4

end Papers.arxiv_1504_01964
