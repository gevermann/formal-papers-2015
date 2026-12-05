module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Fang, Wuyang Zhou, "An Effective
   Handover Analysis for the Randomly Distributed Heterogeneous Cellular Networks",
   arXiv:1501.01450 (v1), https://arxiv.org/abs/1501.01450. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1501_01450.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bad-Region Area Derivative at `r = 0^+`

Formalizes Section 7.2 (Eqs. (18), (40)–(44)) and the instantaneous handover rate differentiation
step (Eqs. (15), (17)) of Fang and Zhou (`arXiv:1501.01450v1`).

## Main declarations

* `badRegionAntideriv`, `integral_two_mul_arccos_mul_id`: radial antiderivative `F(r, ρ, u)` and
  interval integral evaluation (Eq. (42)).
* `hasDerivWithinAt_badRegionAreaPart1_general`, `hasDerivWithinAt_badRegionAreaPart1`,
  `badRegionAreaPart2_add_Part3_eq_general`, `badRegionAreaPart2_add_Part3_eq`: asymptotics of
  `A_{mn}^{(1)}` and `A_{mn}^{(2)} + A_{mn}^{(3)}` as `r → 0^+` (Eqs. (42)–(44)).
* `tendsto_badRegionAreaGeneral_div_self`, `tendsto_survivalProb_rate_true`: unconditional
  general-`α` right-derivative limit `lim_{r → 0^+} badRegionAreaGeneral(r, R, θ) / r` (repaired
  Eq. (18)) and survival probability hazard rate (repaired Eqs. (15), (17)).
* `tendsto_badRegionArea_div_self_general`, `tendsto_badRegionArea_div_self`,
  `tendsto_survivalProb_rate_general`, `tendsto_survivalProb_rate`: right-derivative limit
  `lim_{r → 0^+} A_{mn}(r, R, θ) / r` (Eq. (18)) and survival rate (Eqs. (15), (17)).
-/

public section

open Real Set Filter MeasureTheory intervalIntegral
open scoped BigOperators Topology

namespace Papers.arxiv_1501_01450

section RadialAntiderivative

/-- Closed-form radial antiderivative `F(r, ρ, u)` of
`2 * Real.arccos ((u^2 + r^2 - ρ^2) / (2 * r * u)) * u` on `Icc (ρ - r) (ρ + r)`
(Section 7.2, Eq. (42)). -/
@[expose] noncomputable def badRegionAntideriv (r ρ u : ℝ) : ℝ :=
  u ^ 2 * Real.arccos ((u ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * u)) +
    ρ ^ 2 * Real.arcsin ((u ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ)) -
    (1 / 2) * Real.sqrt (4 * r ^ 2 * ρ ^ 2 - (u ^ 2 - r ^ 2 - ρ ^ 2) ^ 2)

lemma badRegionAntideriv_def (r ρ u : ℝ) :
    badRegionAntideriv r ρ u =
      u ^ 2 * Real.arccos ((u ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * u)) +
        ρ ^ 2 * Real.arcsin ((u ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ)) -
        (1 / 2) * Real.sqrt (4 * r ^ 2 * ρ ^ 2 - (u ^ 2 - r ^ 2 - ρ ^ 2) ^ 2) := rfl

private lemma disc_pos_of_mem_Ioo {r ρ u : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hu1 : ρ - r < u)
    (hu2 : u < ρ + r) : 0 < 4 * r ^ 2 * ρ ^ 2 - (u ^ 2 - r ^ 2 - ρ ^ 2) ^ 2 := by
  rw [show 4 * r ^ 2 * ρ ^ 2 - (u ^ 2 - r ^ 2 - ρ ^ 2) ^ 2 =
    (u + ρ + r) * (u + ρ - r) * (u + r - ρ) * (ρ + r - u) by ring]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private lemma arg_arccos_mem_Ioo {r ρ u : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hu1 : ρ - r < u)
    (hu2 : u < ρ + r) : (u ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * u) ∈ Ioo (-1 : ℝ) 1 := by
  have hu : 0 < u := by linarith
  have hden : 0 < 2 * r * u := by positivity
  exact ⟨(lt_div_iff₀ hden).mpr (by nlinarith [show 0 < (u + r - ρ) * (u + r + ρ) by nlinarith]),
    (div_lt_iff₀ hden).mpr (by nlinarith [show 0 < (ρ + r - u) * (u + ρ - r) by nlinarith])⟩

private lemma arg_arcsin_mem_Ioo {r ρ u : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hu1 : ρ - r < u)
    (hu2 : u < ρ + r) : (u ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ) ∈ Ioo (-1 : ℝ) 1 := by
  have hρ : 0 < ρ := lt_trans hr hrρ
  have hdisc := disc_pos_of_mem_Ioo hr hrρ hu1 hu2
  have hsq : ((u ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]; linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Derivative of `badRegionAntideriv r ρ` on `Ioo (ρ - r) (ρ + r)` (Eq. (42)). -/
theorem hasDerivAt_badRegionAntideriv {r ρ u : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hu1 : ρ - r < u)
    (hu2 : u < ρ + r) :
    HasDerivAt (badRegionAntideriv r ρ)
      (2 * Real.arccos ((u ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * u)) * u) u := by
  have hρ : 0 < ρ := lt_trans hr hrρ; have hu : 0 < u := by linarith
  have hdisc := disc_pos_of_mem_Ioo hr hrρ hu1 hu2
  have hA := arg_arccos_mem_Ioo hr hrρ hu1 hu2; have hB := arg_arcsin_mem_Ioo hr hrρ hu1 hu2
  set D : ℝ := 4 * r ^ 2 * ρ ^ 2 - (u ^ 2 - r ^ 2 - ρ ^ 2) ^ 2
  have hsqrtD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hdisc
  have hA_deriv : HasDerivAt (fun x ↦ (x ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * x))
      ((2 * u * (2 * r * u) - (u ^ 2 + r ^ 2 - ρ ^ 2) * (2 * r)) / (2 * r * u) ^ 2) u := by
    refine HasDerivAt.div ?_ (by simpa using (hasDerivAt_id u).const_mul (2 * r)) (by positivity)
    simpa using ((hasDerivAt_pow 2 u).add_const (r ^ 2)).sub_const (ρ ^ 2)
  have hsqrtA : Real.sqrt (1 - ((u ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * u)) ^ 2) =
      Real.sqrt D / (2 * r * u) := by
    rw [div_pow, one_sub_div (by positivity),
      show (2 * r * u) ^ 2 - (u ^ 2 + r ^ 2 - ρ ^ 2) ^ 2 = D by dsimp [D]; ring,
      Real.sqrt_div hdisc.le, Real.sqrt_sq (by positivity)]
  have harccos_deriv : HasDerivAt (fun x ↦ Real.arccos ((x ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * x)))
      (-(u * (u ^ 2 - r ^ 2 + ρ ^ 2) / (u ^ 2 * Real.sqrt D))) u := by
    refine ((Real.hasDerivAt_arccos hA.1.ne' hA.2.ne).comp u hA_deriv).congr_deriv ?_
    rw [hsqrtA]; field_simp [hr.ne', hu.ne', hsqrtD.ne']; ring
  have hterm1 := (hasDerivAt_pow 2 u).mul harccos_deriv
  have hB_deriv : HasDerivAt (fun x ↦ (x ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ))
      ((2 * u) / (2 * r * ρ)) u := by
    simpa using (((hasDerivAt_pow 2 u).sub_const (r ^ 2)).sub_const (ρ ^ 2)).div_const (2 * r * ρ)
  have hsqrtB : Real.sqrt (1 - ((u ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ)) ^ 2) =
      Real.sqrt D / (2 * r * ρ) := by
    rw [div_pow, one_sub_div (by positivity),
      show (2 * r * ρ) ^ 2 - (u ^ 2 - r ^ 2 - ρ ^ 2) ^ 2 = D by dsimp [D]; ring,
      Real.sqrt_div hdisc.le, Real.sqrt_sq (by positivity)]
  have hterm2 : HasDerivAt (fun x ↦ ρ ^ 2 * Real.arcsin ((x ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ)))
      (ρ ^ 2 * (2 * u / Real.sqrt D)) u := by
    refine (((Real.hasDerivAt_arcsin hB.1.ne' hB.2.ne).comp u hB_deriv).const_mul
      (ρ ^ 2)).congr_deriv ?_
    rw [hsqrtB]; field_simp [hr.ne', hρ.ne', hsqrtD.ne']
  have hD_deriv : HasDerivAt (fun x ↦ 4 * r ^ 2 * ρ ^ 2 - (x ^ 2 - r ^ 2 - ρ ^ 2) ^ 2)
      (-(2 * (u ^ 2 - r ^ 2 - ρ ^ 2) * (2 * u))) u := by
    have hinner : HasDerivAt (fun x ↦ x ^ 2 - r ^ 2 - ρ ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).sub_const (r ^ 2)).sub_const (ρ ^ 2)
    exact ((hinner.pow 2).congr_deriv (by simp [Nat.cast_ofNat])).const_sub (4 * r ^ 2 * ρ ^ 2)
  have hterm3 : HasDerivAt
      (fun x ↦ (1 / 2) * Real.sqrt (4 * r ^ 2 * ρ ^ 2 - (x ^ 2 - r ^ 2 - ρ ^ 2) ^ 2))
      (-(u * (u ^ 2 - r ^ 2 - ρ ^ 2) / Real.sqrt D)) u := by
    refine ((hD_deriv.sqrt hdisc.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
    change (1 / 2) * (-(2 * (u ^ 2 - r ^ 2 - ρ ^ 2) * (2 * u)) / (2 * Real.sqrt D)) = _
    field_simp [hsqrtD.ne']
  refine ((hterm1.add hterm2).sub hterm3).congr_deriv ?_
  simp [Nat.cast_ofNat]; field_simp [hu.ne', hsqrtD.ne']; ring

/-- Upper-endpoint evaluation `F(r, ρ, ρ + r) = (π / 2) * ρ^2`. -/
theorem badRegionAntideriv_add {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    badRegionAntideriv r ρ (ρ + r) = (Real.pi / 2) * ρ ^ 2 := by
  rw [badRegionAntideriv_def,
    show ((ρ + r) ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * (ρ + r)) = 1 by
      field_simp [show 2 * r * (ρ + r) ≠ 0 by positivity]; ring,
    show ((ρ + r) ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ) = 1 by
      field_simp [show 2 * r * ρ ≠ 0 by positivity]; ring,
    show 4 * r ^ 2 * ρ ^ 2 - ((ρ + r) ^ 2 - r ^ 2 - ρ ^ 2) ^ 2 = 0 by ring,
    Real.arccos_one, Real.arcsin_one, Real.sqrt_zero]; ring

/-- Lower-endpoint evaluation `F(r, ρ, ρ - r) = π * (ρ - r)^2 - (π / 2) * ρ^2`. -/
theorem badRegionAntideriv_sub {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    badRegionAntideriv r ρ (ρ - r) = Real.pi * (ρ - r) ^ 2 - (Real.pi / 2) * ρ ^ 2 := by
  have hρ : 0 < ρ := lt_trans hr hrρ
  rw [badRegionAntideriv_def,
    show ((ρ - r) ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * (ρ - r)) = -1 by
      field_simp [show 2 * r * (ρ - r) ≠ 0 by positivity]; ring,
    show ((ρ - r) ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ) = -1 by
      field_simp [show 2 * r * ρ ≠ 0 by positivity]; ring,
    show 4 * r ^ 2 * ρ ^ 2 - ((ρ - r) ^ 2 - r ^ 2 - ρ ^ 2) ^ 2 = 0 by ring,
    Real.arccos_neg_one, Real.arcsin_neg_one, Real.sqrt_zero]; ring

/-- Exact interval integral of `2 * Real.arccos ((u^2 + r^2 - ρ^2) / (2 * r * u)) * u` on
`a..b ⊆ [ρ - r, ρ + r]` (Eq. (42)). -/
theorem integral_two_mul_arccos_mul_id {r ρ a b : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (ha : ρ - r ≤ a) (hab : a ≤ b) (hb : b ≤ ρ + r) :
    ∫ u in a..b, 2 * Real.arccos ((u ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * u)) * u =
      badRegionAntideriv r ρ b - badRegionAntideriv r ρ a := by
  have hu_pos : ∀ u ∈ Icc a b, 0 < u := fun u hu ↦ by linarith [hu.1]
  have hcontF : ContinuousOn (badRegionAntideriv r ρ) (Icc a b) := fun u hu ↦ by
    have := hu_pos u hu; unfold badRegionAntideriv; fun_prop (disch := positivity)
  have hcont_f :
      ContinuousOn (fun u ↦ 2 * Real.arccos ((u ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * u)) * u)
        (Icc a b) := fun u hu ↦ by have := hu_pos u hu; fun_prop (disch := positivity)
  exact integral_eq_sub_of_hasDerivAt_of_le hab hcontF (fun u hu ↦
    hasDerivAt_badRegionAntideriv hr hrρ (lt_of_le_of_lt ha hu.1) (lt_of_lt_of_le hu.2 hb))
    (hcont_f.intervalIntegrable_of_Icc hab)
end RadialAntiderivative

section RadiusAsymptotics

variable {N : ℕ} (M : HCNModel N)

private lemma quad_pos_of_abs_lt {r R : ℝ} (hr : |r| < R) (θ : ℝ) :
    0 < R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2 := by
  have habs : |r * Real.cos θ| < R := by
    rw [abs_mul]; exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)) (by simpa using hr)
  have hpos1 : 0 < R - r * Real.cos θ := sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) habs)
  rw [show R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2 =
    (R - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 by nlinarith [Real.sin_sq_add_cos_sq θ]]
  positivity

private lemma badRegionRadius_sq (m n : Fin N) {r R : ℝ} (hr : |r| < R) (θ : ℝ) :
    (badRegionRadius M m n r R θ) ^ 2 = r ^ 2 - badRegionParam M m n r R θ := by
  rw [badRegionRadius_def, badRegionParam_def]
  set C : ℝ := (M.bias n * M.power n) / (M.bias m * M.power m)
  set Q : ℝ := R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2
  have hC : 0 < C := by
    dsimp [C]; rw [mul_comm (M.bias n), mul_comm (M.bias m)]
    exact div_pos (M.power_bias_pos n) (M.power_bias_pos m)
  have hQ : 0 < Q := quad_pos_of_abs_lt hr θ
  rw [mul_pow, ← Real.rpow_two (C ^ (1 / M.alpha n)), ← Real.rpow_mul hC.le,
    ← Real.rpow_two (Q ^ (M.alpha m / (2 * M.alpha n))), ← Real.rpow_mul hQ.le,
    show (1 / M.alpha n) * (2 : ℝ) = 2 / M.alpha n by ring,
    show (M.alpha m / (2 * M.alpha n)) * (2 : ℝ) = M.alpha m / M.alpha n by ring]; ring

private lemma badRegionRadius_zero (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    badRegionRadius M m n 0 R θ = distLowerBound M m n R := by
  rw [badRegionRadius_def, distLowerBound_def,
    show R ^ 2 - 2 * 0 * R * Real.cos θ + 0 ^ 2 = R ^ 2 by ring,
    ← Real.rpow_two R, ← Real.rpow_mul hR.le, mul_comm (M.bias n), mul_comm (M.bias m),
    show (2 : ℝ) * (M.alpha m / (2 * M.alpha n)) = M.alpha m / M.alpha n by ring]

private lemma hasDerivAt_badRegionRadius_rpow (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ)
    (k : ℝ) :
    HasDerivAt
      (fun r ↦ ((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (k / M.alpha n) *
        (R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2) ^ (k * M.alpha m / (2 * M.alpha n)))
      (-k * (M.alpha m / M.alpha n) *
        (((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (k / M.alpha n) *
          R ^ (k * M.alpha m / M.alpha n)) / R * Real.cos θ) 0 := by
  have hQ0 : R ^ 2 - 2 * (0 : ℝ) * R * Real.cos θ + 0 ^ 2 = R ^ 2 := by ring
  have hQ_deriv :
      HasDerivAt (fun r ↦ R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2) (-2 * R * Real.cos θ) 0 := by
    have h1 : HasDerivAt (fun r ↦ R ^ 2 - 2 * r * R * Real.cos θ) (-(2 * R * Real.cos θ)) 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * R * Real.cos θ * r) (2 * R * Real.cos θ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * R * Real.cos θ)
      convert hlin.const_sub (R ^ 2) using 1; ext r; ring
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    convert h1.add h2 using 1; ring
  set p : ℝ := k * M.alpha m / (2 * M.alpha n)
  have hpow : HasDerivAt (fun r ↦ (R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2) ^ p)
      (-2 * R * Real.cos θ * p * (R ^ 2) ^ (p - 1)) 0 := by
    simpa [hQ0] using hQ_deriv.rpow_const (Or.inl (by rw [hQ0]; positivity))
  refine (hpow.const_mul
    (((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (k / M.alpha n))).congr_deriv ?_
  rw [← Real.rpow_two R, ← Real.rpow_mul hR.le,
    show (2 : ℝ) * (p - 1) = k * M.alpha m / M.alpha n - 2 by dsimp [p]; ring,
    Real.rpow_sub hR, Real.rpow_two]
  dsimp [p]; field_simp [hR.ne', M.alpha_ne_zero n]

/-- Derivative of `r ↦ (badRegionRadius M m n r R θ)^2` at `r = 0`. -/
theorem hasDerivAt_badRegionRadius_sq_zero (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    HasDerivAt (fun r ↦ (badRegionRadius M m n r R θ) ^ 2)
      (-2 * (M.alpha m / M.alpha n) * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ) 0 := by
  have h0 := hasDerivAt_badRegionRadius_rpow M m n hR θ 2
  have hfun : (fun r ↦ (badRegionRadius M m n r R θ) ^ 2) =ᶠ[𝓝 0]
      (fun r ↦ ((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (2 / M.alpha n) *
        (R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2) ^ (2 * M.alpha m / (2 * M.alpha n))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with r hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
    rw [badRegionRadius_sq M m n hr θ, badRegionParam_def,
      show 2 * M.alpha m / (2 * M.alpha n) = M.alpha m / M.alpha n by ring]; ring
  refine (h0.congr_of_eventuallyEq hfun).congr_deriv ?_
  rw [distLowerBound_def, mul_pow, ← Real.rpow_two (_ ^ (1 / M.alpha n)),
    ← Real.rpow_mul (div_pos (M.power_bias_pos n) (M.power_bias_pos m)).le,
    ← Real.rpow_two (R ^ (M.alpha m / M.alpha n)), ← Real.rpow_mul hR.le,
    show (1 / M.alpha n) * (2 : ℝ) = 2 / M.alpha n by ring,
    show (M.alpha m / M.alpha n) * (2 : ℝ) = 2 * M.alpha m / M.alpha n by ring,
    mul_comm (M.bias n), mul_comm (M.bias m)]; ring

private lemma hasDerivAt_badRegionRadius_zero (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    HasDerivAt (fun r ↦ badRegionRadius M m n r R θ)
      (-(M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ) 0 := by
  have h0 := hasDerivAt_badRegionRadius_rpow M m n hR θ 1
  rw [show (fun r ↦ badRegionRadius M m n r R θ) =
      (fun r ↦ ((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (1 / M.alpha n) *
        (R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2) ^ (1 * M.alpha m / (2 * M.alpha n))) by
    ext r; rw [badRegionRadius_def, one_mul]]
  refine h0.congr_deriv ?_
  rw [distLowerBound_def, one_mul, mul_comm (M.bias n), mul_comm (M.bias m)]; ring

private lemma tendsto_badRegionRadius_slope_right (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto (fun r ↦ (badRegionRadius M m n r R θ - distLowerBound M m n R) / r) (𝓝[>] 0)
      (𝓝 (-(M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ)) := by
  have hd := (hasDerivAt_badRegionRadius_zero M m n hR θ).tendsto_slope_zero_right
  rw [badRegionRadius_zero M m n hR θ] at hd
  simpa only [zero_add, smul_eq_mul, inv_mul_eq_div] using hd

private lemma eventually_ordering_case1 (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hκ_gt : -1 < (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ)
    (hκ_lt : (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ r < R ∧ r < badRegionRadius M m n r R θ ∧
        badRegionRadius M m n r R θ - r < distLowerBound M m n R ∧
        distLowerBound M m n R < badRegionRadius M m n r R θ + r := by
  have hρ₀ := distLowerBound_pos M m n hR
  have hd := tendsto_badRegionRadius_slope_right M m n hR θ
  filter_upwards [hd.eventually (gt_mem_nhds (a := (1 : ℝ)) (by linarith)),
    hd.eventually (lt_mem_nhds (a := (-1 : ℝ)) (by linarith)), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hR),
    nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hρ₀))] with r hr1 hr2 hr0 hrR hrρ₀
  rw [mem_Ioi] at hr0; rw [mem_Iio] at hrR hrρ₀
  have hsub := (div_lt_one hr0).mp hr1; have hsup := (lt_div_iff₀ hr0).mp hr2
  exact ⟨hr0, hrR, by linarith, by linarith, by linarith⟩

private lemma eventually_ordering_case2 (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hκ_lt : (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ < -1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ r < R ∧ r < badRegionRadius M m n r R θ ∧
        distLowerBound M m n R < badRegionRadius M m n r R θ - r := by
  have hρ₀ := distLowerBound_pos M m n hR
  have hd := tendsto_badRegionRadius_slope_right M m n hR θ
  filter_upwards [hd.eventually (lt_mem_nhds (a := (1 : ℝ)) (by linarith)),
    self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r hr1 hr0 hrR
  rw [mem_Ioi] at hr0; rw [mem_Iio] at hrR
  have hgt := (one_lt_div hr0).mp hr1
  exact ⟨hr0, hrR, by linarith, by linarith⟩
end RadiusAsymptotics

section BadRegionDerivatives

variable {N : ℕ} (M : HCNModel N)

/-- General-`α` limiting right-derivative `lim_{r → 0^+} dA_{mn}(r, R, θ) / dr`, incorporating
the path-loss exponent ratio `α_m / α_n` from differentiating
`(R^2 - 2 r R cos θ + r^2)^{α_m/(2α_n)}` on the paper's threshold `R / R_n^{lb}` (Eq. (18)). -/
@[expose] noncomputable def badRegionDerivLimitGeneral (m n : Fin N) (R θ : ℝ) : ℝ :=
  let c := M.alpha m / M.alpha n
  let ρ₀ := distLowerBound M m n R
  if Real.cos θ < -(R / ρ₀) then
    -2 * Real.pi * c * (ρ₀ ^ 2 / R) * Real.cos θ
  else if -(R / ρ₀) < Real.cos θ ∧ Real.cos θ < R / ρ₀ then
    -2 * c * (ρ₀ ^ 2 / R) * Real.cos θ * Real.arccos (c * (ρ₀ / R) * Real.cos θ) +
      2 * Real.sqrt (ρ₀ ^ 2 - (c * (ρ₀ ^ 2 / R) * Real.cos θ) ^ 2)
  else 0

lemma badRegionDerivLimitGeneral_def (m n : Fin N) (R θ : ℝ) :
    badRegionDerivLimitGeneral M m n R θ =
      let c := M.alpha m / M.alpha n
      let ρ₀ := distLowerBound M m n R
      if Real.cos θ < -(R / ρ₀) then
        -2 * Real.pi * c * (ρ₀ ^ 2 / R) * Real.cos θ
      else if -(R / ρ₀) < Real.cos θ ∧ Real.cos θ < R / ρ₀ then
        -2 * c * (ρ₀ ^ 2 / R) * Real.cos θ * Real.arccos (c * (ρ₀ / R) * Real.cos θ) +
          2 * Real.sqrt (ρ₀ ^ 2 - (c * (ρ₀ ^ 2 / R) * Real.cos θ) ^ 2)
      else 0 := rfl

/-- When `M.alpha m = M.alpha n`, `badRegionDerivLimitGeneral` coincides with
`badRegionDerivLimit`. -/
theorem badRegionDerivLimitGeneral_eq_badRegionDerivLimit (m n : Fin N) (R θ : ℝ)
    (hα : M.alpha m = M.alpha n) :
    badRegionDerivLimitGeneral M m n R θ = badRegionDerivLimit M m n R θ := by
  rw [badRegionDerivLimitGeneral_def, badRegionDerivLimit_def]
  have hc : M.alpha m / M.alpha n = 1 := by rw [hα]; exact div_self (M.alpha_ne_zero n)
  dsimp only; rw [hc]; simp only [mul_one, one_mul]

private lemma tendsto_arccos_diff_div {A₀ B₀ : ℝ → ℝ} {κ ρ₀ : ℝ}
    (hκ1 : -1 < κ) (hκ2 : κ < 1) (hρ₀ : 0 < ρ₀)
    (hA : Tendsto A₀ (𝓝[>] (0 : ℝ)) (𝓝 κ)) (hB : Tendsto B₀ (𝓝[>] (0 : ℝ)) (𝓝 κ))
    (hBA : Tendsto (fun r ↦ (B₀ r - A₀ r) / r) (𝓝[>] (0 : ℝ)) (𝓝 ((κ ^ 2 - 1) / ρ₀))) :
    Tendsto (fun r ↦ ρ₀ ^ 2 * ((Real.arccos (B₀ r) - Real.arccos (A₀ r)) / r))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (ρ₀ ^ 2 - (ρ₀ * κ) ^ 2))) := by
  have h1κ : 0 < 1 - κ ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - κ ^ 2) := Real.sqrt_pos.mpr h1κ
  let q : ℝ → ℝ := fun r ↦ if B₀ r = A₀ r then -(1 / Real.sqrt (1 - κ ^ 2))
    else (Real.arccos (B₀ r) - Real.arccos (A₀ r)) / (B₀ r - A₀ r)
  have hq_lim : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / Real.sqrt (1 - κ ^ 2)))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hcont : ContinuousAt (fun x : ℝ ↦ -(1 / Real.sqrt (1 - x ^ 2))) κ := by
      fun_prop (disch := linarith)
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhds_nhds.mp hcont.tendsto ε hε
    let δ' := min δ (min (κ + 1) (1 - κ))
    have hδ' : 0 < δ' := lt_min hδ (lt_min (by linarith) (by linarith))
    have hIoo : ∀ {x}, |x - κ| < δ' → x ∈ Ioo (-1 : ℝ) 1 := fun hx ↦ by
      have hlt := lt_min_iff.mp (lt_of_lt_of_le hx (min_le_right _ _))
      rw [abs_lt, abs_lt] at hlt; exact ⟨by linarith, by linarith⟩
    filter_upwards [Metric.tendsto_nhds.mp hA δ' hδ',
      Metric.tendsto_nhds.mp hB δ' hδ'] with r hrA hrB
    rw [Real.dist_eq] at hrA hrB; dsimp [q]
    split_ifs with heq
    · simpa [Real.dist_eq] using hε
    · have hA_Ioo := hIoo hrA; have hB_Ioo := hIoo hrB
      have hIcc : Icc (min (A₀ r) (B₀ r)) (max (A₀ r) (B₀ r)) ⊆ Ioo (-1 : ℝ) 1 := fun x hx ↦
        ⟨lt_of_lt_of_le (lt_min hA_Ioo.1 hB_Ioo.1) hx.1,
          lt_of_le_of_lt hx.2 (max_lt hA_Ioo.2 hB_Ioo.2)⟩
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.arccos
        (fun x ↦ -(1 / Real.sqrt (1 - x ^ 2))) (min_lt_max.mpr (Ne.symm heq))
        (fun x hx ↦
          (Real.hasDerivAt_arccos (hIcc hx).1.ne' (hIcc hx).2.ne).continuousAt.continuousWithinAt)
        (fun x hx ↦ Real.hasDerivAt_arccos (hIcc (Ioo_subset_Icc_self hx)).1.ne'
          (hIcc (Ioo_subset_Icc_self hx)).2.ne)
      rw [abs_lt] at hrA hrB
      have hδ'le : δ' ≤ δ := min_le_left _ _
      have hξ_dist : dist ξ κ < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : κ - δ < ξ :=
          lt_of_lt_of_le (by simp; constructor <;> linarith) hξ_mem.1.le
        have h2 : ξ < κ + δ :=
          lt_of_le_of_lt hξ_mem.2.le (by simp [max_lt_iff]; constructor <;> linarith)
        exact ⟨by linarith, by linarith⟩
      rcases le_total (A₀ r) (B₀ r) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hξ_eq; rw [← hξ_eq]; exact hδ_bound hξ_dist
      · rw [min_eq_right hle, max_eq_left hle] at hξ_eq
        rw [← neg_div_neg_eq, neg_sub, neg_sub, ← hξ_eq]; exact hδ_bound hξ_dist
  have hprod := (hq_lim.mul hBA).const_mul (ρ₀ ^ 2)
  rw [show (fun r ↦ ρ₀ ^ 2 * (q r * ((B₀ r - A₀ r) / r))) =
      (fun r ↦ ρ₀ ^ 2 * ((Real.arccos (B₀ r) - Real.arccos (A₀ r)) / r)) by
    ext r; dsimp [q]; split_ifs with heq
    · simp [heq]
    · field_simp [sub_ne_zero.mpr heq]] at hprod
  convert hprod using 2
  rw [show ρ₀ ^ 2 - (ρ₀ * κ) ^ 2 = ρ₀ ^ 2 * (1 - κ ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hρ₀.le]
  have hsq2 : Real.sqrt (1 - κ ^ 2) ^ 2 = 1 - κ ^ 2 := Real.sq_sqrt h1κ.le
  field_simp [hρ₀.ne', hsqrt.ne']; nlinarith

private lemma tendsto_badRegionRadius_sq_slope_right (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto (fun r ↦ ((badRegionRadius M m n r R θ) ^ 2 - (distLowerBound M m n R) ^ 2) / r)
      (𝓝[>] 0)
      (𝓝 (-2 * (M.alpha m / M.alpha n) * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ)) := by
  have hd := (hasDerivAt_badRegionRadius_sq_zero M m n hR θ).tendsto_slope_zero_right
  rw [badRegionRadius_zero M m n hR θ] at hd
  simpa only [zero_add, smul_eq_mul, inv_mul_eq_div] using hd

private lemma integral_badRegion_eq_antideriv (m n : Fin N) {r R θ a b : ℝ}
    (hr0 : 0 < r) (hrR : r < R) (hrρ : r < badRegionRadius M m n r R θ)
    (ha : badRegionRadius M m n r R θ - r ≤ a) (hab : a ≤ b)
    (hb : b ≤ badRegionRadius M m n r R θ + r) :
    (∫ u in a..b,
        2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u) =
      badRegionAntideriv r (badRegionRadius M m n r R θ) b -
        badRegionAntideriv r (badRegionRadius M m n r R θ) a := by
  have hsq := badRegionRadius_sq M m n (abs_lt.mpr ⟨by linarith, hrR⟩) θ
  rw [intervalIntegral.integral_congr fun u _ ↦ by
    rw [show u ^ 2 + badRegionParam M m n r R θ =
      u ^ 2 + r ^ 2 - (badRegionRadius M m n r R θ) ^ 2 by linarith]]
  exact integral_two_mul_arccos_mul_id hr0 hrρ ha hab hb

private lemma antideriv_sub_div_decomp {r ρ₀ ρ : ℝ} (hr0 : 0 < r) (hrρ : r < ρ) :
    ((ρ ^ 2 - ρ₀ ^ 2) / r) * Real.arccos ((ρ₀ ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ)) +
      ρ₀ ^ 2 * ((Real.arccos ((ρ₀ ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ)) -
        Real.arccos ((ρ₀ ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * ρ₀))) / r) +
      Real.sqrt (4 * r ^ 2 * ρ ^ 2 - (ρ₀ ^ 2 - r ^ 2 - ρ ^ 2) ^ 2) / (2 * r) =
    (badRegionAntideriv r ρ (ρ + r) - badRegionAntideriv r ρ ρ₀) / r := by
  rw [badRegionAntideriv_add hr0 (lt_trans hr0 hrρ), badRegionAntideriv_def,
    show (Real.pi / 2) * ρ ^ 2 -
        (ρ₀ ^ 2 * Real.arccos ((ρ₀ ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * ρ₀)) +
          ρ ^ 2 * Real.arcsin ((ρ₀ ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ)) -
          (1 / 2) * Real.sqrt (4 * r ^ 2 * ρ ^ 2 - (ρ₀ ^ 2 - r ^ 2 - ρ ^ 2) ^ 2)) =
      (ρ ^ 2 - ρ₀ ^ 2) * Real.arccos ((ρ₀ ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ)) +
        ρ₀ ^ 2 * (Real.arccos ((ρ₀ ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ)) -
          Real.arccos ((ρ₀ ^ 2 + r ^ 2 - ρ ^ 2) / (2 * r * ρ₀))) +
        (1 / 2) * Real.sqrt (4 * r ^ 2 * ρ ^ 2 - (ρ₀ ^ 2 - r ^ 2 - ρ ^ 2) ^ 2) by
      have harc := Real.arccos_eq_pi_div_two_sub_arcsin ((ρ₀ ^ 2 - r ^ 2 - ρ ^ 2) / (2 * r * ρ))
      nlinarith [sq_nonneg ρ]]
  field_simp [hr0.ne']

private lemma tendsto_part1_integral_div_self (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hκ1 : -1 < (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ)
    (hκ2 : (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ < 1) :
    Tendsto
      (fun r ↦
        (∫ u in distLowerBound M m n R..badRegionUpperRadius M m n r R θ,
          2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u) / r)
      (𝓝[>] 0)
      (𝓝 (-2 * (M.alpha m / M.alpha n) * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ *
          Real.arccos ((M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ) +
        2 * Real.sqrt ((distLowerBound M m n R) ^ 2 -
          ((M.alpha m / M.alpha n) * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ) ^ 2))) := by
  set c := M.alpha m / M.alpha n; set ρ₀ := distLowerBound M m n R
  set κ := c * (ρ₀ / R) * Real.cos θ
  have hρ₀ : 0 < ρ₀ := distLowerBound_pos M m n hR
  let ρ : ℝ → ℝ := fun r ↦ badRegionRadius M m n r R θ
  let A₀ : ℝ → ℝ := fun r ↦ (ρ₀ ^ 2 + r ^ 2 - (ρ r) ^ 2) / (2 * r * ρ₀)
  let B₀ : ℝ → ℝ := fun r ↦ (ρ₀ ^ 2 - r ^ 2 - (ρ r) ^ 2) / (2 * r * ρ r)
  let D₀ : ℝ → ℝ := fun r ↦ 4 * r ^ 2 * (ρ r) ^ 2 - (ρ₀ ^ 2 - r ^ 2 - (ρ r) ^ 2) ^ 2
  have hρ_lim : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀) := by
    have hc := (hasDerivAt_badRegionRadius_zero M m n hR θ).continuousAt.tendsto
    rw [badRegionRadius_zero M m n hR θ] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have hρ_slope : Tendsto (fun r ↦ (ρ r - ρ₀) / r) (𝓝[>] 0) (𝓝 (-κ)) := by
    rw [show -κ = -(M.alpha m / M.alpha n) * (ρ₀ / R) * Real.cos θ by dsimp [κ, c]; ring]
    exact tendsto_badRegionRadius_slope_right M m n hR θ
  have hρsq_slope : Tendsto (fun r ↦ ((ρ r) ^ 2 - ρ₀ ^ 2) / r) (𝓝[>] 0) (𝓝 (-2 * ρ₀ * κ)) := by
    rw [show -2 * ρ₀ * κ = -2 * (M.alpha m / M.alpha n) * (ρ₀ ^ 2 / R) * Real.cos θ by
      dsimp [κ, c]; field_simp [hR.ne']]
    exact tendsto_badRegionRadius_sq_slope_right M m n hR θ
  have hA_lim : Tendsto A₀ (𝓝[>] 0) (𝓝 κ) := by
    rw [show A₀ = fun r ↦ (-(((ρ r) ^ 2 - ρ₀ ^ 2) / r) + r) / (2 * ρ₀) by
      ext r; dsimp [A₀]; by_cases hr : r = 0 <;> simp_all; field_simp [hr, hρ₀.ne']; ring,
      show κ = (-(-2 * ρ₀ * κ) + 0) / (2 * ρ₀) by field_simp [hρ₀.ne']; ring]
    exact (hρsq_slope.neg.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).div_const (2 * ρ₀)
  have hB_lim : Tendsto B₀ (𝓝[>] 0) (𝓝 κ) := by
    rw [show B₀ = fun r ↦ (-(((ρ r) ^ 2 - ρ₀ ^ 2) / r) - r) / (2 * ρ r) by
      ext r; dsimp [B₀]; by_cases hr : r = 0
      · simp [hr]
      · by_cases hρr : ρ r = 0 <;> simp_all; field_simp [hr, hρr]; ring,
      show κ = (-(-2 * ρ₀ * κ) - 0) / (2 * ρ₀) by field_simp [hρ₀.ne']; ring]
    exact (hρsq_slope.neg.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).div
      (hρ_lim.const_mul 2) (by positivity)
  have hBA_lim : Tendsto (fun r ↦ (B₀ r - A₀ r) / r) (𝓝[>] 0) (𝓝 ((κ ^ 2 - 1) / ρ₀)) := by
    refine Tendsto.congr' (f₁ := fun r ↦ ((ρ₀ + ρ r) / (2 * ρ r * ρ₀)) * (((ρ r - ρ₀) / r) ^ 2 - 1))
      ?_ ?_
    · filter_upwards [eventually_ordering_case1 M m n hR hκ1 hκ2] with r ⟨hr0, _, hρr, _, _⟩
      have hρpos : 0 < ρ r := lt_trans hr0 hρr
      dsimp [A₀, B₀]; field_simp [hr0.ne', hρ₀.ne', hρpos.ne']; ring
    · rw [show (κ ^ 2 - 1) / ρ₀ = (ρ₀ + ρ₀) / (2 * ρ₀ * ρ₀) * ((-κ) ^ 2 - 1) by
        field_simp [hρ₀.ne']; ring]
      exact ((hρ_lim.const_add ρ₀).div ((hρ_lim.const_mul 2).mul_const ρ₀) (by positivity)).mul
        ((hρ_slope.pow 2).sub_const 1)
  have hterm3 :
      Tendsto (fun r ↦ Real.sqrt (D₀ r) / (2 * r)) (𝓝[>] 0)
        (𝓝 (Real.sqrt (ρ₀ ^ 2 - (ρ₀ * κ) ^ 2))) := by
    refine Tendsto.congr'
      (f₁ := fun r ↦ (1 / 2) * Real.sqrt (4 * (ρ r) ^ 2 - (-(((ρ r) ^ 2 - ρ₀ ^ 2) / r) - r) ^ 2))
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
      rw [show Real.sqrt (D₀ r) / (2 * r) = (1 / 2) * (Real.sqrt (D₀ r) / r) by ring,
        show D₀ r = r ^ 2 * (4 * (ρ r) ^ 2 - (-(((ρ r) ^ 2 - ρ₀ ^ 2) / r) - r) ^ 2) by
          dsimp [D₀]; field_simp [hr0.ne']; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le, mul_div_cancel_left₀ _ hr0.ne']
    · have hinside := ((hρ_lim.pow 2).const_mul 4).sub
        ((hρsq_slope.neg.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).pow 2)
      rw [show Real.sqrt (ρ₀ ^ 2 - (ρ₀ * κ) ^ 2) =
          (1 / 2 : ℝ) * Real.sqrt (4 * ρ₀ ^ 2 - (-(-2 * ρ₀ * κ) - 0) ^ 2) by
        rw [show 4 * ρ₀ ^ 2 - (-(-2 * ρ₀ * κ) - 0) ^ 2 = 2 ^ 2 * (ρ₀ ^ 2 - (ρ₀ * κ) ^ 2) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring]
      exact (Real.continuous_sqrt.continuousAt.tendsto.comp hinside).const_mul (1 / 2)
  have hev :
      (fun r ↦ (((ρ r) ^ 2 - ρ₀ ^ 2) / r) * Real.arccos (B₀ r) +
          ρ₀ ^ 2 * ((Real.arccos (B₀ r) - Real.arccos (A₀ r)) / r) +
          Real.sqrt (D₀ r) / (2 * r)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun r ↦
          (∫ u in ρ₀..badRegionUpperRadius M m n r R θ,
            2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u) / r) := by
    filter_upwards [eventually_ordering_case1 M m n hR hκ1 hκ2] with r ⟨hr0, hrR, hρr, hlow, hup⟩
    rw [badRegionUpperRadius_def]
    have hsq := badRegionRadius_sq M m n (abs_lt.mpr ⟨by linarith, hrR⟩) θ
    rw [show Real.sqrt (r ^ 2 - badRegionParam M m n r R θ) = ρ r by
        rw [← hsq, Real.sqrt_sq (by linarith)], add_comm r (ρ r),
      integral_badRegion_eq_antideriv M m n hr0 hrR hρr (by linarith) (by linarith) le_rfl]
    exact antideriv_sub_div_decomp hr0 hρr
  rw [show -2 * c * (ρ₀ ^ 2 / R) * Real.cos θ * Real.arccos (c * (ρ₀ / R) * Real.cos θ) +
        2 * Real.sqrt (ρ₀ ^ 2 - (c * (ρ₀ ^ 2 / R) * Real.cos θ) ^ 2) =
      (-2 * ρ₀ * κ * Real.arccos κ + Real.sqrt (ρ₀ ^ 2 - (ρ₀ * κ) ^ 2)) +
        Real.sqrt (ρ₀ ^ 2 - (ρ₀ * κ) ^ 2) by
    rw [show -2 * ρ₀ * κ * Real.arccos κ =
        -2 * c * (ρ₀ ^ 2 / R) * Real.cos θ * Real.arccos (c * (ρ₀ / R) * Real.cos θ) by
        dsimp [κ]; field_simp [hR.ne'],
      show ρ₀ * κ = c * (ρ₀ ^ 2 / R) * Real.cos θ by dsimp [κ]; field_simp [hR.ne']]; ring]
  exact (((hρsq_slope.mul (Real.continuous_arccos.continuousAt.tendsto.comp hB_lim)).add
    (tendsto_arccos_diff_div hκ1 hκ2 hρ₀ hA_lim hB_lim hBA_lim)).add hterm3).congr' hev

/-- General-`α` right-derivative limit at `r = 0^+` of `badRegionAreaPart1` (Eq. (42)). -/
theorem hasDerivWithinAt_badRegionAreaPart1_general (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hθ1 : -(R / distLowerBound M m n R) < Real.cos θ)
    (hθ2 : Real.cos θ < R / distLowerBound M m n R)
    (hκ1 : -1 < (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ)
    (hκ2 : (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ < 1) :
    Tendsto (fun r ↦ badRegionAreaPart1 M m n r R θ / r) (𝓝[>] 0)
      (𝓝 (-2 * (M.alpha m / M.alpha n) * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ *
          Real.arccos ((M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ) +
        2 * Real.sqrt ((distLowerBound M m n R) ^ 2 -
          ((M.alpha m / M.alpha n) * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ) ^ 2))) := by
  have hcond : -(R / distLowerBound M m n R) ≤ Real.cos θ ∧
      Real.cos θ ≤ R / distLowerBound M m n R := ⟨hθ1.le, hθ2.le⟩
  refine (tendsto_part1_integral_div_self M m n hR hκ1 hκ2).congr fun r ↦ ?_
  rw [badRegionAreaPart1_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]

private lemma kappa_lt_iff_of_alpha_eq (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hα : M.alpha m = M.alpha n) :
    (-(R / distLowerBound M m n R) < Real.cos θ ↔
      -1 < (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ) ∧
    (Real.cos θ < R / distLowerBound M m n R ↔
      (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ < 1) ∧
    (Real.cos θ < -(R / distLowerBound M m n R) ↔
      (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ < -1) := by
  have hc : M.alpha m / M.alpha n = 1 := by rw [hα]; exact div_self (M.alpha_ne_zero n)
  have hρ₀ : 0 < distLowerBound M m n R := distLowerBound_pos M m n hR
  set ρ₀ := distLowerBound M m n R
  rw [hc, one_mul]
  have h1 : (ρ₀ / R) * -(R / ρ₀) = -1 := by field_simp [hR.ne', hρ₀.ne']
  have h2 : (ρ₀ / R) * (R / ρ₀) = 1 := by field_simp [hR.ne', hρ₀.ne']
  have hiff : ∀ a b : ℝ, a < b ↔ (ρ₀ / R) * a < (ρ₀ / R) * b := fun a b ↦
    ⟨fun h ↦ mul_lt_mul_of_pos_left h (div_pos hρ₀ hR),
      fun h ↦ lt_of_mul_lt_mul_of_nonneg_left h (div_pos hρ₀ hR).le⟩
  exact ⟨by rw [hiff, h1], by rw [hiff, h2], by rw [hiff, h1]⟩

/-- Right-derivative limit at `r = 0^+` of `badRegionAreaPart1` when `M.alpha m = M.alpha n`
(Eq. (42)). -/
theorem hasDerivWithinAt_badRegionAreaPart1 (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hα : M.alpha m = M.alpha n)
    (hθ1 : -(R / distLowerBound M m n R) < Real.cos θ)
    (hθ2 : Real.cos θ < R / distLowerBound M m n R) :
    Tendsto (fun r ↦ badRegionAreaPart1 M m n r R θ / r) (𝓝[>] 0)
      (𝓝 (-2 * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ *
          Real.arccos ((distLowerBound M m n R / R) * Real.cos θ) +
        2 * Real.sqrt ((distLowerBound M m n R) ^ 2 -
          (((distLowerBound M m n R) ^ 2 / R) * Real.cos θ) ^ 2))) := by
  have hc : M.alpha m / M.alpha n = 1 := by rw [hα]; exact div_self (M.alpha_ne_zero n)
  obtain ⟨h1, h2, _⟩ := kappa_lt_iff_of_alpha_eq M m n hR hα
  simpa [hc] using
    hasDerivWithinAt_badRegionAreaPart1_general M m n hR hθ1 hθ2 (h1.mp hθ1) (h2.mp hθ2)

private lemma part2_add_part3_integral_eq (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hκ : (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ < -1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∫ u in badRegionLowerRadius M m n r R θ..badRegionUpperRadius M m n r R θ,
        2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u) +
      (∫ u in distLowerBound M m n R..badRegionLowerRadius M m n r R θ, 2 * Real.pi * u) =
        Real.pi * ((badRegionRadius M m n r R θ) ^ 2 - (distLowerBound M m n R) ^ 2) := by
  filter_upwards [eventually_ordering_case2 M m n hR hκ] with r ⟨hr0, hrR, hρr, _⟩
  set ρ := badRegionRadius M m n r R θ
  rw [badRegionUpperRadius_def, badRegionLowerRadius_def]
  have hsq := badRegionRadius_sq M m n (abs_lt.mpr ⟨by linarith, hrR⟩) θ
  rw [show Real.sqrt (r ^ 2 - badRegionParam M m n r R θ) = ρ by
    rw [← hsq, Real.sqrt_sq (by linarith)],
    show -r + ρ = ρ - r by ring, show r + ρ = ρ + r by ring,
    integral_badRegion_eq_antideriv M m n hr0 hrR hρr le_rfl (by linarith) le_rfl,
    integral_eq_sub_of_hasDerivAt (f := fun x ↦ Real.pi * x ^ 2) (f' := fun u ↦ 2 * Real.pi * u)
      (fun u _ ↦ ((hasDerivAt_pow 2 u).const_mul Real.pi).congr_deriv (by ring))
      ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    badRegionAntideriv_add hr0 (lt_trans hr0 hρr), badRegionAntideriv_sub hr0 hρr]; ring

/-- Exact closed-form evaluation of `badRegionAreaPart2 + badRegionAreaPart3` for small `r > 0`
(Eqs. (43)–(44)). -/
theorem badRegionAreaPart2_add_Part3_eq_general (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hθ : Real.cos θ < -(R / distLowerBound M m n R))
    (hκ : (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ < -1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      badRegionAreaPart2 M m n r R θ + badRegionAreaPart3 M m n r R θ =
        Real.pi * ((badRegionRadius M m n r R θ) ^ 2 - (distLowerBound M m n R) ^ 2) := by
  filter_upwards [part2_add_part3_integral_eq M m n hR hκ] with r hr
  rw [badRegionAreaPart2_def, badRegionAreaPart3_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hθ h), ite_eq_left_iff.mpr (fun h ↦ absurd hθ h)]
  exact hr

/-- Exact closed-form evaluation of `badRegionAreaPart2 + badRegionAreaPart3` when
`M.alpha m = M.alpha n` (Eqs. (43)–(44)). -/
theorem badRegionAreaPart2_add_Part3_eq (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hα : M.alpha m = M.alpha n)
    (hθ : Real.cos θ < -(R / distLowerBound M m n R)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      badRegionAreaPart2 M m n r R θ + badRegionAreaPart3 M m n r R θ =
        Real.pi * ((badRegionRadius M m n r R θ) ^ 2 - (distLowerBound M m n R) ^ 2) := by
  obtain ⟨_, _, h3⟩ := kappa_lt_iff_of_alpha_eq M m n hR hα
  exact badRegionAreaPart2_add_Part3_eq_general M m n hR hθ (h3.mp hθ)

private lemma badRegionAreaPart23_zero (m n : Fin N) (r R θ : ℝ)
    (h : ¬Real.cos θ < -(R / distLowerBound M m n R)) :
    badRegionAreaPart2 M m n r R θ = 0 ∧ badRegionAreaPart3 M m n r R θ = 0 :=
  ⟨by rw [badRegionAreaPart2_def]; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
   by rw [badRegionAreaPart3_def]; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h⟩

/-- Unconditional general-`α` right-derivative limit
`lim_{r → 0^+} badRegionAreaGeneral(r, R, θ) / r = badRegionDerivLimitTrue M m n R θ`, valid for
all path-loss exponents `α_m, α_n > 2` (repaired Eq. (18)). -/
theorem tendsto_badRegionAreaGeneral_div_self (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hθ_ne1 : Real.cos θ ≠ (M.alpha n / M.alpha m) * (R / distLowerBound M m n R))
    (hθ_ne2 : Real.cos θ ≠ -((M.alpha n / M.alpha m) * (R / distLowerBound M m n R))) :
    Tendsto (fun r ↦ badRegionAreaGeneral M m n r R θ / r) (𝓝[>] 0)
      (𝓝 (badRegionDerivLimitTrue M m n R θ)) := by
  set c := M.alpha m / M.alpha n
  set ρ₀ := distLowerBound M m n R
  set a := (M.alpha n / M.alpha m) * (R / ρ₀)
  have hρ₀ : 0 < ρ₀ := distLowerBound_pos M m n hR
  have hpos : 0 < c * (ρ₀ / R) := mul_pos (div_pos (M.alpha_pos m) (M.alpha_pos n)) (div_pos hρ₀ hR)
  have hcancel : c * (ρ₀ / R) * a = 1 := by
    dsimp [c, a]; field_simp [M.alpha_ne_zero m, M.alpha_ne_zero n, hR.ne', hρ₀.ne']
  have hcancel_neg : c * (ρ₀ / R) * (-a) = -1 := by linarith
  rw [badRegionDerivLimitTrue_def]; dsimp only
  by_cases hcase2 : Real.cos θ < -a
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcase2 h)]
    have hκ_lt : c * (ρ₀ / R) * Real.cos θ < -1 := by
      have h1 := mul_lt_mul_of_pos_left hcase2 hpos
      linarith
    have hlim : Tendsto (fun r ↦ Real.pi * (((badRegionRadius M m n r R θ) ^ 2 - ρ₀ ^ 2) / r))
        (𝓝[>] 0) (𝓝 (-2 * Real.pi * c * (ρ₀ ^ 2 / R) * Real.cos θ)) := by
      rw [show -2 * Real.pi * c * (ρ₀ ^ 2 / R) * Real.cos θ =
          Real.pi * (-2 * (M.alpha m / M.alpha n) * (ρ₀ ^ 2 / R) * Real.cos θ) by dsimp [c]; ring]
      exact (tendsto_badRegionRadius_sq_slope_right M m n hR θ).const_mul Real.pi
    refine hlim.congr' ?_
    filter_upwards [part2_add_part3_integral_eq M m n hR hκ_lt] with r hr
    rw [badRegionAreaGeneral_def, badRegionAreaGeneralPart1_def, badRegionAreaGeneralPart2_def,
      badRegionAreaGeneralPart3_def]
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hcase2)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hcase2 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hcase2 h), zero_add, hr]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcase2)]
    have hgt_neg : -a < Real.cos θ := lt_of_le_of_ne (not_lt.mp hcase2) (Ne.symm hθ_ne2)
    by_cases hcase1 : Real.cos θ < a
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hgt_neg, hcase1⟩ h)]
      have hκ1 : -1 < c * (ρ₀ / R) * Real.cos θ := by
        have h1 := mul_lt_mul_of_pos_left hgt_neg hpos; linarith
      have hκ2 : c * (ρ₀ / R) * Real.cos θ < 1 := by
        have h1 := mul_lt_mul_of_pos_left hcase1 hpos; linarith
      refine (tendsto_part1_integral_div_self M m n hR hκ1 hκ2).congr' ?_
      filter_upwards with r
      rw [badRegionAreaGeneral_def, badRegionAreaGeneralPart1_def, badRegionAreaGeneralPart2_def,
        badRegionAreaGeneralPart3_def]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hgt_neg.le, hcase1.le⟩ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcase2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcase2), add_zero, add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hcase1)]
      have hgt_pos : a < Real.cos θ := lt_of_le_of_ne (not_lt.mp hcase1) (Ne.symm hθ_ne1)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with r
      rw [badRegionAreaGeneral_def, badRegionAreaGeneralPart1_def, badRegionAreaGeneralPart2_def,
        badRegionAreaGeneralPart3_def]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_le.mpr hgt_pos)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcase2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcase2)]
      ring

/-- General-`α` right-derivative limit `lim_{r → 0^+} A_{mn}(r, R, θ) / r` (Eq. (18)). -/
theorem tendsto_badRegionArea_div_self_general (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hθ_ne1 : Real.cos θ ≠ R / distLowerBound M m n R)
    (hθ_ne2 : Real.cos θ ≠ -(R / distLowerBound M m n R))
    (hκ_ne2 : (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ ≠ -1)
    (h_agree :
      (-(R / distLowerBound M m n R) < Real.cos θ ∧ Real.cos θ < R / distLowerBound M m n R) ↔
        (-1 < (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ ∧
          (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ < 1)) :
    Tendsto (fun r ↦ badRegionArea M m n r R θ / r) (𝓝[>] 0)
      (𝓝 (badRegionDerivLimitGeneral M m n R θ)) := by
  set c := M.alpha m / M.alpha n; set ρ₀ := distLowerBound M m n R
  set κ := c * (ρ₀ / R) * Real.cos θ
  rw [badRegionDerivLimitGeneral_def]; dsimp only
  by_cases hcase2 : Real.cos θ < -(R / ρ₀)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcase2 h)]
    have hκ_lt : κ < -1 := by
      by_contra hge; push Not at hge
      have hpos : 0 < c * (ρ₀ / R) := mul_pos
        (div_pos (M.alpha_pos m) (M.alpha_pos n)) (div_pos (distLowerBound_pos M m n hR) hR)
      have hκ_neg : κ < 0 := mul_neg_of_pos_of_neg hpos
        (lt_trans hcase2 (neg_lt_zero.mpr (div_pos hR (distLowerBound_pos M m n hR))))
      linarith [(h_agree.mpr ⟨lt_of_le_of_ne hge (Ne.symm hκ_ne2), by linarith⟩).1]
    have hlim : Tendsto (fun r ↦ Real.pi * (((badRegionRadius M m n r R θ) ^ 2 - ρ₀ ^ 2) / r))
        (𝓝[>] 0) (𝓝 (-2 * Real.pi * c * (ρ₀ ^ 2 / R) * Real.cos θ)) := by
      rw [show -2 * Real.pi * c * (ρ₀ ^ 2 / R) * Real.cos θ =
          Real.pi * (-2 * (M.alpha m / M.alpha n) * (ρ₀ ^ 2 / R) * Real.cos θ) by dsimp [c]; ring]
      exact (tendsto_badRegionRadius_sq_slope_right M m n hR θ).const_mul Real.pi
    refine hlim.congr' ?_
    filter_upwards [badRegionAreaPart2_add_Part3_eq_general M m n hR hcase2 hκ_lt] with r hr
    rw [badRegionArea_def, badRegionAreaPart1_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hcase2), zero_add, hr]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcase2)]
    have hgt_neg : -(R / ρ₀) < Real.cos θ := lt_of_le_of_ne (not_lt.mp hcase2) (Ne.symm hθ_ne2)
    by_cases hcase1 : Real.cos θ < R / ρ₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hgt_neg, hcase1⟩ h)]
      have ⟨hκ1, hκ2⟩ := h_agree.mp ⟨hgt_neg, hcase1⟩
      refine (hasDerivWithinAt_badRegionAreaPart1_general M m n hR hgt_neg hcase1 hκ1 hκ2).congr' ?_
      filter_upwards with r
      obtain ⟨h2, h3⟩ := badRegionAreaPart23_zero M m n r R θ hcase2
      rw [badRegionArea_def, h2, h3]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hcase1)]
      have hgt_pos : R / ρ₀ < Real.cos θ := lt_of_le_of_ne (not_lt.mp hcase1) (Ne.symm hθ_ne1)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with r
      obtain ⟨h2, h3⟩ := badRegionAreaPart23_zero M m n r R θ hcase2
      rw [badRegionArea_def, badRegionAreaPart1_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_le.mpr hgt_pos)), h2, h3]; ring

/-- Right-derivative limit `lim_{r → 0^+} A_{mn}(r, R, θ) / r = badRegionDerivLimit M m n R θ`
when `M.alpha m = M.alpha n` (Eq. (18)). -/
theorem tendsto_badRegionArea_div_self (m n : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hα : M.alpha m = M.alpha n)
    (hθ_ne1 : Real.cos θ ≠ R / distLowerBound M m n R)
    (hθ_ne2 : Real.cos θ ≠ -(R / distLowerBound M m n R)) :
    Tendsto (fun r ↦ badRegionArea M m n r R θ / r) (𝓝[>] 0)
      (𝓝 (badRegionDerivLimit M m n R θ)) := by
  obtain ⟨h1, h2, h3⟩ := kappa_lt_iff_of_alpha_eq M m n hR hα
  rw [← badRegionDerivLimitGeneral_eq_badRegionDerivLimit M m n R θ hα]
  refine tendsto_badRegionArea_div_self_general M m n hR hθ_ne1 hθ_ne2 ?_
    ⟨fun ⟨a, b⟩ ↦ ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ ↦ ⟨h1.mpr a, h2.mpr b⟩⟩
  intro h; apply hθ_ne2; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [h3.mp hlt]
  · linarith [h1.mp hgt]

private lemma continuousAt_one_sub_exp_neg_div :
    ContinuousAt (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else (1 - Real.exp (-x)) / x) 0 := by
  have hg : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
  simp only [continuousAt_iff_punctured_nhds, ↓reduceIte]
  refine (hasDerivAt_iff_tendsto_slope.mp hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), slope_def_field]; simp

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_survivalProb_rate_aux (A : Fin N → ℝ → ℝ) (D : Fin N → ℝ)
    (h_lim : ∀ n : Fin N, Tendsto (fun r ↦ A n r / r) (𝓝[>] 0) (𝓝 (D n))) :
    Tendsto
      (fun r ↦ (1 - ∏ n : Fin N, Real.exp (-M.lambda n * A n r)) / r)
      (𝓝[>] 0)
      (𝓝 (∑ n : Fin N, M.lambda n * D n)) := by
  let S : ℝ → ℝ := fun r ↦ ∑ n : Fin N, M.lambda n * A n r
  let L : ℝ := ∑ n : Fin N, M.lambda n * D n
  have hS_div : Tendsto (fun r ↦ S r / r) (𝓝[>] 0) (𝓝 L) := by
    refine (tendsto_finset_sum_nhds Finset.univ _ _ fun n _ ↦
      (h_lim n).const_mul (M.lambda n)).congr fun r ↦ ?_
    dsimp [S]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hS_lim : Tendsto S (𝓝[>] 0) (𝓝 0) := by
    have hmul := hS_div.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [mul_zero] at hmul; refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); exact div_mul_cancel₀ (S r) hr.ne'
  let q : ℝ → ℝ := fun x ↦ if x = 0 then 1 else (1 - Real.exp (-x)) / x
  have hq_lim : Tendsto (fun r ↦ q (S r)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, q] using continuousAt_one_sub_exp_neg_div.tendsto.comp hS_lim
  change Tendsto _ (𝓝[>] 0) (𝓝 L); rw [← one_mul L]
  refine (hq_lim.mul hS_div).congr fun r ↦ ?_
  have hprod : (∏ n : Fin N, Real.exp (-M.lambda n * A n r)) = Real.exp (-S r) := by
    rw [← Real.exp_sum]; congr 1; dsimp [S]; rw [← Finset.sum_neg_distrib]; simp [neg_mul]
  rw [hprod]; dsimp [q]; split_ifs with hSr
  · simp [hSr]
  · field_simp [hSr]

/-- Unconditional general-`α` differentiation of the conditional survival probability
`P_surv(r) = ∏ n : Fin N, Real.exp (-M.lambda n * badRegionAreaGeneral M m n r R θ)` at `r = 0^+`
(repaired Eqs. (15), (17)), valid for all path-loss exponents `α_m, α_n > 2`. -/
theorem tendsto_survivalProb_rate_true (m : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hθ_ne1 : ∀ n : Fin N, Real.cos θ ≠ (M.alpha n / M.alpha m) * (R / distLowerBound M m n R))
    (hθ_ne2 : ∀ n : Fin N, Real.cos θ ≠ -((M.alpha n / M.alpha m) * (R / distLowerBound M m n R))) :
    Tendsto
      (fun r ↦ (1 - ∏ n : Fin N, Real.exp (-M.lambda n * badRegionAreaGeneral M m n r R θ)) / r)
      (𝓝[>] 0)
      (𝓝 (∑ n : Fin N, M.lambda n * badRegionDerivLimitTrue M m n R θ)) :=
  tendsto_survivalProb_rate_aux M (fun n r ↦ badRegionAreaGeneral M m n r R θ)
    (fun n ↦ badRegionDerivLimitTrue M m n R θ)
    (fun n ↦ tendsto_badRegionAreaGeneral_div_self M m n hR (hθ_ne1 n) (hθ_ne2 n))

/-- General-`α` differentiation of the conditional survival probability at `r = 0^+`
(Eqs. (15), (17)). -/
theorem tendsto_survivalProb_rate_general (m : Fin N) (R θ : ℝ)
    (h_lim : ∀ n : Fin N, Tendsto (fun r ↦ badRegionArea M m n r R θ / r) (𝓝[>] 0)
      (𝓝 (badRegionDerivLimitGeneral M m n R θ))) :
    Tendsto
      (fun r ↦ (1 - ∏ n : Fin N, Real.exp (-M.lambda n * badRegionArea M m n r R θ)) / r)
      (𝓝[>] 0)
      (𝓝 (∑ n : Fin N, M.lambda n * badRegionDerivLimitGeneral M m n R θ)) :=
  tendsto_survivalProb_rate_aux M (fun n r ↦ badRegionArea M m n r R θ)
    (fun n ↦ badRegionDerivLimitGeneral M m n R θ) h_lim

/-- Differentiation of the conditional survival probability
`P_surv(r) = ∏ n : Fin N, Real.exp (-M.lambda n * badRegionArea M m n r R θ)` at `r = 0^+`
when `M.alpha m = M.alpha n` (Eqs. (15), (17)). -/
theorem tendsto_survivalProb_rate (m : Fin N) {R θ : ℝ} (hR : 0 < R)
    (hα : ∀ n : Fin N, M.alpha m = M.alpha n)
    (hθ_ne1 : ∀ n : Fin N, Real.cos θ ≠ R / distLowerBound M m n R)
    (hθ_ne2 : ∀ n : Fin N, Real.cos θ ≠ -(R / distLowerBound M m n R)) :
    Tendsto
      (fun r ↦ (1 - ∏ n : Fin N, Real.exp (-M.lambda n * badRegionArea M m n r R θ)) / r)
      (𝓝[>] 0)
      (𝓝 (∑ n : Fin N, M.lambda n * badRegionDerivLimit M m n R θ)) := by
  simpa only [badRegionDerivLimitGeneral_eq_badRegionDerivLimit M m _ R θ (hα _)] using
    tendsto_survivalProb_rate_general M m R θ fun n ↦ by
      rw [badRegionDerivLimitGeneral_eq_badRegionDerivLimit M m n R θ (hα n)]
      exact tendsto_badRegionArea_div_self M m n hR (hα n) (hθ_ne1 n) (hθ_ne2 n)

end BadRegionDerivatives

end Papers.arxiv_1501_01450
