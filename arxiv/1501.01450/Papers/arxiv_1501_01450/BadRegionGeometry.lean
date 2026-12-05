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

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_1501_01450.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Bad-Region Geometry and Boundary Conditions

Formalizes Sections 4.1–4.2 and Section 7.1 (Eqs. (5)–(14), (32)–(39)) of Fang and Zhou
(`arXiv:1501.01450v1`), establishing:
* Biased received power (BRP) comparison equivalences (`brp_gt_iff_general`,
  `brp_gt_iff_distLowerBound_lt`) and PPP void probabilities (`ppp_void_prob_disk`).
* Post-displacement squared distance (`distSq_polarPoint_horizontal`) and BRP handover threshold
  equivalence (`brp_new_ge_iff_cos_le`).
* Effective exclusion radius identities and derivatives at `r = 0` (`badRegionRadius_sq`,
  `badRegionRadius_zero`, `hasDerivAt_badRegionRadius_zero_general`,
  `hasDerivAt_badRegionRadius_zero`, `hasDerivAt_badRegionUpperRadius_zero_general`,
  `hasDerivAt_badRegionUpperRadius_zero`, `hasDerivAt_badRegionLowerRadius_zero_general`,
  `hasDerivAt_badRegionLowerRadius_zero`).
* Infinitesimal bad-region polar boundary characterization (`badRegion_boundary_cases_general`,
  `badRegion_boundary_cases`) and equivalence of the polar area integral with
  `badRegionAreaGeneral` (`volume_badRegionPolarSet_eq_badRegionAreaGeneral`) and `badRegionArea`
  (`volume_badRegionPolarSet_eq_badRegionArea`).

## Source correspondence

Corresponds to Sections 4.1–4.2 and Section 7.1 (Eqs. (5)–(14), (32)–(39)) of
`bmc_article.tex`. Note that when path-loss exponents differ
(`α_m ≠ α_n`), differentiating `(R^2 - 2 r R cos θ + r^2)^{α_m / (2 α_n)}` at `r = 0` yields the
exact chain-rule factor `α_m / α_n` (`hasDerivAt_badRegionRadius_zero_general`), which reduces to
`1` when `α_m = α_n` (see `Papers/arxiv-1501.01450/README.md`, `## Formalization Notes`).
-/

public section

open Real Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_1501_01450

section AssociationAndVoidProbability

variable {N : ℕ} (M : HCNModel N)

/-- General-`r_0` biased received power (BRP) comparison equivalence (Eq. (5)). -/
theorem brp_gt_iff_general (m n : Fin N) {R_mk R_nj : ℝ} (hR_mk : 0 < R_mk) (hR_nj : 0 < R_nj) :
    brp M m R_mk > brp M n R_nj ↔
      M.refDist ^ (1 - M.alpha m / M.alpha n) * distLowerBound M m n R_mk < R_nj := by
  rw [brp_def, brp_def, distLowerBound_def]
  have hr₀ := M.refDist_pos; have hL₀ := M.refLoss_pos
  have hpm := M.power_bias_pos m; have hpn := M.power_bias_pos n
  have hαm := M.alpha_pos m; have hαn := M.alpha_pos n
  have hq_mk : 0 < (R_mk / M.refDist) ^ M.alpha m := by positivity
  have hq_nj : 0 < (R_nj / M.refDist) ^ M.alpha n := by positivity
  have h_step1 :
      M.power m * M.refLoss * (R_mk / M.refDist) ^ (-M.alpha m) * M.bias m >
        M.power n * M.refLoss * (R_nj / M.refDist) ^ (-M.alpha n) * M.bias n ↔
      (M.power n * M.bias n) / (M.power m * M.bias m) * (R_mk / M.refDist) ^ M.alpha m <
        (R_nj / M.refDist) ^ M.alpha n := by
    rw [Real.rpow_neg (div_nonneg hR_mk.le hr₀.le), Real.rpow_neg (div_nonneg hR_nj.le hr₀.le)]
    constructor
    · intro h
      have h1 : M.refLoss * ((M.power n * M.bias n) * ((R_nj / M.refDist) ^ M.alpha n)⁻¹) <
          M.refLoss * ((M.power m * M.bias m) * ((R_mk / M.refDist) ^ M.alpha m)⁻¹) := by linarith
      have h3 := mul_lt_mul_of_pos_right (lt_of_mul_lt_mul_left h1 hL₀.le)
        (show 0 < (R_mk / M.refDist) ^ M.alpha m * (R_nj / M.refDist) ^ M.alpha n /
          (M.power m * M.bias m) by positivity)
      convert h3 using 1 <;> field_simp [hq_mk.ne', hq_nj.ne', hpm.ne']; simp [hpm.ne']
    · intro h
      have h1 := mul_lt_mul_of_pos_right h (show 0 < (M.power m * M.bias m) *
        ((R_mk / M.refDist) ^ M.alpha m)⁻¹ * ((R_nj / M.refDist) ^ M.alpha n)⁻¹ by positivity)
      have h2 : (M.power n * M.bias n) * ((R_nj / M.refDist) ^ M.alpha n)⁻¹ <
          (M.power m * M.bias m) * ((R_mk / M.refDist) ^ M.alpha m)⁻¹ := by
        convert h1 using 1
        · field_simp [hq_mk.ne', hq_nj.ne', hpm.ne']
          rw [mul_assoc (M.power n * M.bias n)]; exact (mul_div_cancel_right₀ _ hpm.ne').symm
        · field_simp [hq_mk.ne', hq_nj.ne', hpm.ne']
      linarith [mul_lt_mul_of_pos_left h2 hL₀]
  rw [h_step1, ← Real.rpow_lt_rpow_iff (by positivity) hq_nj.le (one_div_pos.mpr hαn),
    ← Real.rpow_mul (div_nonneg hR_nj.le hr₀.le), mul_one_div_cancel (M.alpha_ne_zero n),
    Real.rpow_one, Real.mul_rpow (by positivity) hq_mk.le,
    ← Real.rpow_mul (div_nonneg hR_mk.le hr₀.le), mul_one_div,
    Real.div_rpow hR_mk.le hr₀.le, lt_div_iff₀ hr₀]
  have hrpow_id :
      M.refDist ^ (1 - M.alpha m / M.alpha n) *
        (((M.power n * M.bias n) / (M.power m * M.bias m)) ^ (1 / M.alpha n) *
          R_mk ^ (M.alpha m / M.alpha n)) =
      ((M.power n * M.bias n) / (M.power m * M.bias m)) ^ (1 / M.alpha n) *
        (R_mk ^ (M.alpha m / M.alpha n) / M.refDist ^ (M.alpha m / M.alpha n)) * M.refDist := by
    rw [sub_eq_add_neg, Real.rpow_add hr₀, Real.rpow_one, Real.rpow_neg hr₀.le, div_eq_mul_inv]
    ring
  rw [hrpow_id]

/-- Unassociated tier-`n` BS distance lower bound equivalence for unit reference distance
`r_0 = 1` (Eq. (5)). -/
theorem brp_gt_iff_distLowerBound_lt (m n : Fin N)
    {R_mk R_nj : ℝ} (hR_mk : 0 < R_mk) (hR_nj : 0 < R_nj) (hRef : M.refDist = 1) :
    brp M m R_mk > brp M n R_nj ↔ distLowerBound M m n R_mk < R_nj := by
  rw [brp_gt_iff_general M m n hR_mk hR_nj, hRef, Real.one_rpow, one_mul]

/-- Void probability of a tier-`n` Poisson point process in the exclusion disk of radius
`R_n^{lb}`, expressed via `ProbabilityTheory.poissonMeasure` (Eq. (6)). -/
theorem ppp_void_prob_disk (m n : Fin N) (R : ℝ)
    (r : ℝ≥0) (hr : (r : ℝ) = Real.pi * M.lambda n * (distLowerBound M m n R) ^ 2) :
    (poissonMeasure r).real {0} =
      Real.exp (-Real.pi * M.lambda n * (distLowerBound M m n R) ^ 2) := by
  rw [poissonMeasure_real_singleton, hr]
  simp [neg_mul]

end AssociationAndVoidProbability

section DisplacementAndThreshold

variable {N : ℕ} (M : HCNModel N)

/-- Squared Euclidean distance from `(R cos θ, R sin θ)` to `(r, 0)` (Eqs. (8), (10)). -/
theorem distSq_polarPoint_horizontal (R θ r : ℝ) :
    ‖polarPoint R θ - polarPoint r 0‖ ^ 2 = R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, polarPoint_zero_coord, polarPoint_one_coord, Real.cos_zero,
    Real.sin_zero, mul_one, mul_zero, sub_zero, Real.norm_eq_abs, sq_abs]
  have htrig : R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) = R ^ 2 := by
    rw [Real.cos_sq_add_sin_sq, mul_one]
  linarith [show (R * Real.cos θ - r) ^ 2 + (R * Real.sin θ) ^ 2 =
    R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 2 * r * R * Real.cos θ + r ^ 2 by ring]

/-- Association retention inequality after the typical UE moves from `(0, 0)` to `(r, 0)` under
unit reference distance `r_0 = 1` (Eq. (9)). -/
theorem brp_new_ge_iff_cos_le (m n : Fin N) {r R_mk θ_mk R_nj θ_nj : ℝ}
    (hr : 0 < r) (hR_nj : 0 < R_nj)
    (h_mk_pos : 0 < R_mk ^ 2 - 2 * r * R_mk * Real.cos θ_mk + r ^ 2)
    (h_nj_pos : 0 < ‖polarPoint R_nj θ_nj - polarPoint r 0‖)
    (hRef : M.refDist = 1) :
    brp M m ‖polarPoint R_mk θ_mk - polarPoint r 0‖ ≥
        brp M n ‖polarPoint R_nj θ_nj - polarPoint r 0‖ ↔
      Real.cos θ_nj ≤ (R_nj ^ 2 + badRegionParam M m n r R_mk θ_mk) / (2 * r * R_nj) := by
  set d_mk := ‖polarPoint R_mk θ_mk - polarPoint r 0‖
  set d_nj := ‖polarPoint R_nj θ_nj - polarPoint r 0‖
  have hd_mk_sq := distSq_polarPoint_horizontal R_mk θ_mk r
  have hd_nj_sq := distSq_polarPoint_horizontal R_nj θ_nj r
  have hd_mk_pos : 0 < d_mk := by nlinarith [norm_nonneg (polarPoint R_mk θ_mk - polarPoint r 0)]
  have hpm := M.power_bias_pos m; have hpn := M.power_bias_pos n
  have hαm := M.alpha_pos m; have hαn := M.alpha_pos n
  have h_brp : brp M m d_mk ≥ brp M n d_nj ↔ d_mk ≤ distLowerBound M n m d_nj := by
    rw [ge_iff_le, ← not_lt]
    exact (brp_gt_iff_distLowerBound_lt M n m h_nj_pos hd_mk_pos hRef).not.trans not_lt
  rw [h_brp, distLowerBound_def]
  have h_sq :
      d_mk ≤ ((M.power m * M.bias m) / (M.power n * M.bias n)) ^ (1 / M.alpha m) *
        d_nj ^ (M.alpha n / M.alpha m) ↔
      d_mk ^ 2 ≤ ((M.power m * M.bias m) / (M.power n * M.bias n)) ^ (2 / M.alpha m) *
        (d_nj ^ 2) ^ (M.alpha n / M.alpha m) := by
    rw [← sq_le_sq₀ hd_mk_pos.le (by positivity), mul_pow,
      ← Real.rpow_natCast (((M.power m * M.bias m) / (M.power n * M.bias n)) ^ (1 / M.alpha m)),
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat, one_div_mul_eq_div,
      ← Real.rpow_natCast (d_nj ^ (M.alpha n / M.alpha m)), ← Real.rpow_mul h_nj_pos.le,
      ← Real.rpow_natCast d_nj, ← Real.rpow_mul h_nj_pos.le, Nat.cast_ofNat, mul_comm (2 : ℝ)]
  rw [h_sq, ← Real.rpow_le_rpow_iff (sq_nonneg d_mk) (by positivity) (div_pos hαm hαn),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    div_mul_div_cancel₀ (M.alpha_ne_zero m), ← Real.rpow_mul (sq_nonneg d_nj),
    div_mul_div_cancel₀ (M.alpha_ne_zero m), div_self (M.alpha_ne_zero n), Real.rpow_one]
  have hbn := M.bias_pos n; have hbm := M.bias_pos m
  have hPn := M.power_pos n; have hPm := M.power_pos m
  set C := ((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (2 / M.alpha n)
  have hC_pos : 0 < C := by positivity
  have hC_inv : ((M.power m * M.bias m) / (M.power n * M.bias n)) ^ (2 / M.alpha n) = C⁻¹ := by
    have h_ratio : (M.power m * M.bias m) / (M.power n * M.bias n) =
        ((M.bias n * M.power n) / (M.bias m * M.power m))⁻¹ := by rw [inv_div]; ring
    rw [h_ratio, Real.inv_rpow (by positivity)]
  rw [hC_inv]
  have h_mul_C : (d_mk ^ 2) ^ (M.alpha m / M.alpha n) ≤ C⁻¹ * d_nj ^ 2 ↔
      C * (d_mk ^ 2) ^ (M.alpha m / M.alpha n) ≤ d_nj ^ 2 := by
    constructor
    · intro h; have h1 := mul_le_mul_of_nonneg_left h hC_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at h1
    · intro h; have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul] at h1
  rw [h_mul_C, badRegionParam_def, hd_mk_sq, hd_nj_sq, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end DisplacementAndThreshold

section BadRegionRadiusAndDerivatives

variable {N : ℕ} (M : HCNModel N)

private lemma quad_polar_nonneg (r R θ : ℝ) : 0 ≤ R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2 := by
  rw [← distSq_polarPoint_horizontal]; exact sq_nonneg _

/-- Nonnegativity of `badRegionRadius`. -/
lemma badRegionRadius_nonneg (m n : Fin N) (r R θ : ℝ) :
    0 ≤ badRegionRadius M m n r R θ := by
  rw [badRegionRadius_def]
  have hbm := M.bias_pos m; have hbn := M.bias_pos n
  have hPm := M.power_pos m; have hPn := M.power_pos n
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (quad_polar_nonneg r R θ) _)

/-- Exact identity `(badRegionRadius M m n r R θ) ^ 2 = r ^ 2 - badRegionParam M m n r R θ`
(Eqs. (33), (37)). -/
theorem badRegionRadius_sq (m n : Fin N) (r R θ : ℝ) :
    (badRegionRadius M m n r R θ) ^ 2 = r ^ 2 - badRegionParam M m n r R θ := by
  rw [badRegionRadius_def, badRegionParam_def, mul_pow]
  have hbm := M.bias_pos m; have hbn := M.bias_pos n
  have hPm := M.power_pos m; have hPn := M.power_pos n
  rw [← Real.rpow_natCast (((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (1 / M.alpha n)),
    ← Real.rpow_mul (by positivity), Nat.cast_ofNat, one_div_mul_eq_div,
    ← Real.rpow_natCast ((R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2) ^ (M.alpha m / (2 * M.alpha n))),
    ← Real.rpow_mul (quad_polar_nonneg r R θ), Nat.cast_ofNat,
    show M.alpha m / (2 * M.alpha n) * 2 = M.alpha m / M.alpha n by field_simp [M.alpha_ne_zero n]]
  ring

/-- Simplification `√(r ^ 2 - badRegionParam M m n r R θ) = badRegionRadius M m n r R θ`. -/
lemma sqrt_r_sq_sub_badRegionParam (m n : Fin N) (r R θ : ℝ) :
    Real.sqrt (r ^ 2 - badRegionParam M m n r R θ) = badRegionRadius M m n r R θ := by
  rw [← badRegionRadius_sq, Real.sqrt_sq (badRegionRadius_nonneg M m n r R θ)]

/-- Upper radius formula `φ^u(r) = r + badRegionRadius M m n r R θ`. -/
lemma badRegionUpperRadius_eq (m n : Fin N) (r R θ : ℝ) :
    badRegionUpperRadius M m n r R θ = r + badRegionRadius M m n r R θ := by
  rw [badRegionUpperRadius_def, sqrt_r_sq_sub_badRegionParam]

/-- Lower radius formula `φ^d(r) = -r + badRegionRadius M m n r R θ`. -/
lemma badRegionLowerRadius_eq (m n : Fin N) (r R θ : ℝ) :
    badRegionLowerRadius M m n r R θ = -r + badRegionRadius M m n r R θ := by
  rw [badRegionLowerRadius_def, sqrt_r_sq_sub_badRegionParam]

/-- Value at `r = 0`: `badRegionRadius M m n 0 R θ = distLowerBound M m n R` for `0 ≤ R`
(Section 7.1). -/
theorem badRegionRadius_zero (m n : Fin N) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    badRegionRadius M m n 0 R θ = distLowerBound M m n R := by
  rw [badRegionRadius_def, distLowerBound_def]
  have hq0 : R ^ 2 - 2 * 0 * R * Real.cos θ + 0 ^ 2 = R ^ 2 := by ring
  have hexp : 2 * (M.alpha m / (2 * M.alpha n)) = M.alpha m / M.alpha n := by
    field_simp [M.alpha_ne_zero n]
  rw [hq0, ← Real.rpow_natCast R, ← Real.rpow_mul hR, Nat.cast_ofNat, hexp]
  congr 2; ring

/-- General derivative of `badRegionRadius` at `r = 0` for `0 < R` (Section 7.1, Eq. (37)). -/
theorem hasDerivAt_badRegionRadius_zero_general (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    HasDerivAt (fun r ↦ badRegionRadius M m n r R θ)
      (-(M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ) 0 := by
  set C := ((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (1 / M.alpha n)
  set p := M.alpha m / (2 * M.alpha n)
  let q : ℝ → ℝ := fun r ↦ R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2
  have hq_deriv : HasDerivAt q (-2 * R * Real.cos θ) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (R ^ 2)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * R * Real.cos θ))).add
      (hasDerivAt_pow 2 (0 : ℝ)) using 1
    · ext r; dsimp [q]; ring
    · simp only [Nat.cast_ofNat, mul_one]; ring
  have hq0_eq : q 0 = R ^ 2 := by dsimp [q]; ring
  have hq0 : q 0 ≠ 0 := by rw [hq0_eq]; positivity
  have hrpow_deriv :
      HasDerivAt (fun r ↦ q r ^ p) ((-2 * R * Real.cos θ) * p * q 0 ^ (p - 1)) 0 :=
    hq_deriv.rpow_const (Or.inl hq0)
  rw [show (fun r ↦ badRegionRadius M m n r R θ) = fun r ↦ C * q r ^ p from
    funext fun r ↦ badRegionRadius_def M m n r R θ]
  convert hrpow_deriv.const_mul C using 1
  have hexp : 2 * p = M.alpha m / M.alpha n := by dsimp [p]; field_simp [M.alpha_ne_zero n]
  have hC : C = ((M.power n * M.bias n) / (M.power m * M.bias m)) ^ (1 / M.alpha n) := by
    dsimp [C]; congr 2 <;> ring
  rw [hq0_eq, Real.rpow_sub (sq_pos_of_pos hR), Real.rpow_one, ← Real.rpow_natCast R,
    ← Real.rpow_mul hR.le, Nat.cast_ofNat, hexp, distLowerBound_def, hC]
  dsimp [p]; field_simp [hR.ne', M.alpha_ne_zero n]; rw [← hC]; norm_cast; ac_rfl

/-- Derivative of `badRegionRadius` at `r = 0` when `M.alpha m = M.alpha n` (Eq. (37)). -/
theorem hasDerivAt_badRegionRadius_zero (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ)
    (hα : M.alpha m = M.alpha n) :
    HasDerivAt (fun r ↦ badRegionRadius M m n r R θ)
      (-(distLowerBound M m n R / R) * Real.cos θ) 0 := by
  convert hasDerivAt_badRegionRadius_zero_general M m n hR θ using 1
  rw [hα, div_self (M.alpha_ne_zero n)]; ring

/-- General derivative of `badRegionUpperRadius` at `r = 0` (Section 7.1, Eq. (37)). -/
theorem hasDerivAt_badRegionUpperRadius_zero_general (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    HasDerivAt (fun r ↦ badRegionUpperRadius M m n r R θ)
      (1 - (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ) 0 := by
  rw [show (fun r ↦ badRegionUpperRadius M m n r R θ) = fun r ↦ r + badRegionRadius M m n r R θ
    from funext fun r ↦ badRegionUpperRadius_eq M m n r R θ]
  convert (hasDerivAt_id (0 : ℝ)).add (hasDerivAt_badRegionRadius_zero_general M m n hR θ) using 1
  · rfl
  · ring

/-- Derivative of `badRegionUpperRadius` at `r = 0` when `M.alpha m = M.alpha n` (Eq. (37)). -/
theorem hasDerivAt_badRegionUpperRadius_zero (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ)
    (hα : M.alpha m = M.alpha n) :
    HasDerivAt (fun r ↦ badRegionUpperRadius M m n r R θ)
      (1 - (distLowerBound M m n R / R) * Real.cos θ) 0 := by
  convert hasDerivAt_badRegionUpperRadius_zero_general M m n hR θ using 1
  rw [hα, div_self (M.alpha_ne_zero n)]; ring

/-- General derivative of `badRegionLowerRadius` at `r = 0` (Section 7.1, Eq. (37)). -/
theorem hasDerivAt_badRegionLowerRadius_zero_general (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    HasDerivAt (fun r ↦ badRegionLowerRadius M m n r R θ)
      (-1 - (M.alpha m / M.alpha n) * (distLowerBound M m n R / R) * Real.cos θ) 0 := by
  rw [show (fun r ↦ badRegionLowerRadius M m n r R θ) = fun r ↦ -r + badRegionRadius M m n r R θ
    from funext fun r ↦ badRegionLowerRadius_eq M m n r R θ]
  convert (hasDerivAt_id (0 : ℝ)).neg.add (hasDerivAt_badRegionRadius_zero_general M m n hR θ)
    using 1
  · rfl
  · ring

/-- Derivative of `badRegionLowerRadius` at `r = 0` when `M.alpha m = M.alpha n` (Eq. (37)). -/
theorem hasDerivAt_badRegionLowerRadius_zero (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ)
    (hα : M.alpha m = M.alpha n) :
    HasDerivAt (fun r ↦ badRegionLowerRadius M m n r R θ)
      (-1 - (distLowerBound M m n R / R) * Real.cos θ) 0 := by
  convert hasDerivAt_badRegionLowerRadius_zero_general M m n hR θ using 1
  rw [hα, div_self (M.alpha_ne_zero n)]; ring

end BadRegionRadiusAndDerivatives

section BadRegionBoundaryAndArea

variable {N : ℕ} (M : HCNModel N)

private lemma exists_Ioo_of_eventually_nhdsGT {P : ℝ → Prop}
    (h : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), P r) : ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, P r :=
  mem_nhdsGT_iff_exists_Ioo_subset.mp h

private lemma eventually_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) (hf' : 0 < f') : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), f 0 < f r := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf
  simp only [zero_add] at hslope
  have hgt := hslope.mono_left (nhdsWithin_mono 0 (fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx))
  filter_upwards [hgt (Ioi_mem_nhds hf'), self_mem_nhdsWithin] with r hr_slope hr_pos
  simp only [mem_preimage, mem_Ioi, smul_eq_mul, inv_mul_eq_div] at hr_slope hr_pos
  rw [div_pos_iff_of_pos_right hr_pos] at hr_slope; linarith

private lemma eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) (hf' : f' < 0) : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), f r < f 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf
  simp only [zero_add] at hslope
  have hlt := hslope.mono_left (nhdsWithin_mono 0 (fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx))
  filter_upwards [hlt (Iio_mem_nhds hf'), self_mem_nhdsWithin] with r hr_slope hr_pos
  simp only [mem_preimage, mem_Iio, mem_Ioi, smul_eq_mul, inv_mul_eq_div] at hr_slope hr_pos
  rw [div_lt_iff₀ hr_pos] at hr_slope; linarith

private lemma eventually_badRegionLowerRadius_pos (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), 0 < badRegionLowerRadius M m n r R θ := by
  have h0 : 0 < badRegionLowerRadius M m n 0 R θ := by
    rw [badRegionLowerRadius_eq, badRegionRadius_zero M m n hR.le θ, neg_zero, zero_add]
    exact distLowerBound_pos M m n hR
  exact ((hasDerivAt_badRegionLowerRadius_zero_general M m n hR θ).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) (Ioi_mem_nhds h0)

private lemma threshold_ge_one_of_ge_upper (m n : Fin N) {r R θ u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (h_rad_pos : 0 < badRegionLowerRadius M m n r R θ)
    (h_ge : badRegionUpperRadius M m n r R θ ≤ u) :
    1 ≤ (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) := by
  rw [le_div_iff₀ (by positivity), one_mul]
  have hx : badRegionParam M m n r R θ = r ^ 2 - (badRegionRadius M m n r R θ) ^ 2 := by
    linarith [badRegionRadius_sq M m n r R θ]
  rw [badRegionUpperRadius_eq] at h_ge; rw [badRegionLowerRadius_eq] at h_rad_pos; rw [hx]
  nlinarith

private lemma threshold_lt_one_and_gt_neg_one_of_Ioo (m n : Fin N) {r R θ u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (h_rad_pos : 0 < badRegionLowerRadius M m n r R θ)
    (h_gt : badRegionLowerRadius M m n r R θ < u)
    (h_lt : u < badRegionUpperRadius M m n r R θ) :
    -1 < (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) ∧
      (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < 1 := by
  have hx : badRegionParam M m n r R θ = r ^ 2 - (badRegionRadius M m n r R θ) ^ 2 := by
    linarith [badRegionRadius_sq M m n r R θ]
  rw [badRegionUpperRadius_eq] at h_lt; rw [badRegionLowerRadius_eq] at h_rad_pos h_gt
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity), hx]
  constructor <;> nlinarith

private lemma threshold_lt_neg_one_of_lt_lower (m n : Fin N) {r R θ u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (h_lt : u < badRegionLowerRadius M m n r R θ) :
    (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < -1 := by
  rw [div_lt_iff₀ (by positivity)]
  have hx : badRegionParam M m n r R θ = r ^ 2 - (badRegionRadius M m n r R θ) ^ 2 := by
    linarith [badRegionRadius_sq M m n r R θ]
  rw [badRegionLowerRadius_eq] at h_lt
  have hρ := badRegionRadius_nonneg M m n r R θ
  rw [hx]; nlinarith

private lemma angularSlice_eq_empty_of_ge_upper (m n : Fin N) {r R θ u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (h_rad_pos : 0 < badRegionLowerRadius M m n r R θ)
    (h_ge : badRegionUpperRadius M m n r R θ ≤ u) :
    {φ ∈ Ioo (-Real.pi) Real.pi |
      (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ} = ∅ := by
  ext φ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun _ ↦ (Real.cos_le_one φ).trans (threshold_ge_one_of_ge_upper M m n hr hu h_rad_pos h_ge)

private lemma angularSlice_eq_Ioo_arccos (m n : Fin N) {r R θ u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (h_rad_pos : 0 < badRegionLowerRadius M m n r R θ)
    (h_gt : badRegionLowerRadius M m n r R θ < u)
    (h_lt : u < badRegionUpperRadius M m n r R θ) :
    {φ ∈ Ioo (-Real.pi) Real.pi |
      (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ} =
    Ioo (-Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)))
      (Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u))) := by
  set c := (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)
  obtain ⟨hc_gt, hc_lt⟩ := threshold_lt_one_and_gt_neg_one_of_Ioo M m n hr hu h_rad_pos h_gt h_lt
  set α := Real.arccos c
  have hα_pos : 0 < α := Real.arccos_pos.mpr hc_lt
  have hα_lt_pi : α < Real.pi := Real.arccos_lt_pi.mpr hc_gt
  have hcos_α : Real.cos α = c := Real.cos_arccos hc_gt.le hc_lt.le
  ext φ; simp only [mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨⟨_, hpi_u⟩, hcos_gt⟩; rw [← hcos_α] at hcos_gt
    refine ⟨?_, ?_⟩
    · by_contra h_le; push Not at h_le
      have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi hα_pos.le (by linarith : -φ ≤ Real.pi)
        (by linarith : α ≤ -φ)
      rw [Real.cos_neg] at hcos_le; linarith
    · by_contra h_le; push Not at h_le
      linarith [Real.cos_le_cos_of_nonneg_of_le_pi hα_pos.le hpi_u.le h_le]
  · rintro ⟨h_l, h_u⟩; refine ⟨⟨by linarith, by linarith⟩, ?_⟩; rw [← hcos_α]
    rcases le_total 0 φ with hφ_nonneg | hφ_nonpos
    · exact Real.strictAntiOn_cos ⟨hφ_nonneg, by linarith⟩ ⟨hα_pos.le, hα_lt_pi.le⟩ h_u
    · have hcos_lt := Real.strictAntiOn_cos ⟨neg_nonneg.mpr hφ_nonpos, by linarith⟩
        ⟨hα_pos.le, hα_lt_pi.le⟩ (by linarith : -φ < α)
      rwa [Real.cos_neg] at hcos_lt

private lemma volume_angularSlice_eq_two_arccos (m n : Fin N) {r R θ u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (h_rad_pos : 0 < badRegionLowerRadius M m n r R θ)
    (h_gt : badRegionLowerRadius M m n r R θ < u)
    (h_lt : u < badRegionUpperRadius M m n r R θ) :
    (volume {φ ∈ Ioo (-Real.pi) Real.pi |
      (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ}).toReal =
    2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) := by
  have harc : 0 ≤ Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) :=
    Real.arccos_nonneg _
  rw [angularSlice_eq_Ioo_arccos M m n hr hu h_rad_pos h_gt h_lt, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma angularSlice_eq_Ioo_pi_of_lt_lower (m n : Fin N) {r R θ u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (h_lt : u < badRegionLowerRadius M m n r R θ) :
    {φ ∈ Ioo (-Real.pi) Real.pi |
      (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ} =
    Ioo (-Real.pi) Real.pi := by
  ext φ; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
  exact fun _ ↦ lt_of_lt_of_le (threshold_lt_neg_one_of_lt_lower M m n hr hu h_lt)
    (Real.neg_one_le_cos φ)

private lemma volume_angularSlice_eq_two_pi_of_lt_lower (m n : Fin N) {r R θ u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (h_lt : u < badRegionLowerRadius M m n r R θ) :
    (volume {φ ∈ Ioo (-Real.pi) Real.pi |
      (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ}).toReal =
    2 * Real.pi := by
  rw [angularSlice_eq_Ioo_pi_of_lt_lower M m n hr hu h_lt, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

/-- General bad-region boundary characterization for sufficiently small `r > 0` (Eqs. (13), (38),
(39)). -/
theorem badRegion_boundary_cases_general (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    let R_lb := distLowerBound M m n R
    let κ := (M.alpha n / M.alpha m) * (R / R_lb)
    (κ < Real.cos θ →
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
        badRegionUpperRadius M m n r R θ < R_lb ∧
        badRegionPolarSet M m n r R θ = ∅) ∧
    (-κ < Real.cos θ ∧ Real.cos θ < κ →
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
        badRegionLowerRadius M m n r R θ < R_lb ∧
        R_lb < badRegionUpperRadius M m n r R θ ∧
        ∀ u > R_lb,
          let c := (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)
          (u < badRegionUpperRadius M m n r R θ →
            {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ} =
              Ioo (-Real.arccos c) (Real.arccos c) ∧
            (volume {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ}).toReal =
              2 * Real.arccos c) ∧
          (badRegionUpperRadius M m n r R θ ≤ u →
            {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ} = ∅)) ∧
    (Real.cos θ < -κ →
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
        R_lb < badRegionLowerRadius M m n r R θ ∧
        badRegionLowerRadius M m n r R θ < badRegionUpperRadius M m n r R θ ∧
        ∀ u > R_lb,
          let c := (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)
          (u < badRegionLowerRadius M m n r R θ →
            {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ} = Ioo (-Real.pi) Real.pi ∧
            (volume {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ}).toReal = 2 * Real.pi) ∧
          (badRegionLowerRadius M m n r R θ < u ∧ u < badRegionUpperRadius M m n r R θ →
            {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ} =
              Ioo (-Real.arccos c) (Real.arccos c) ∧
            (volume {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ}).toReal =
              2 * Real.arccos c)) := by
  intro R_lb κ
  have hR_lb : 0 < R_lb := distLowerBound_pos M m n hR
  have hαm := M.alpha_pos m; have hαn := M.alpha_pos n
  have h_pos_fac : 0 < (M.alpha m / M.alpha n) * (R_lb / R) := by positivity
  have h_cancel :
      (M.alpha m / M.alpha n) * (R_lb / R) * ((M.alpha n / M.alpha m) * (R / R_lb)) = 1 := by
    field_simp [M.alpha_ne_zero m, M.alpha_ne_zero n, hR.ne', hR_lb.ne']
  have hu0 : badRegionUpperRadius M m n 0 R θ = R_lb := by
    rw [badRegionUpperRadius_eq, badRegionRadius_zero M m n hR.le θ, zero_add]
  have hd0 : badRegionLowerRadius M m n 0 R θ = R_lb := by
    rw [badRegionLowerRadius_eq, badRegionRadius_zero M m n hR.le θ, neg_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · intro hcos
    have hdu : 1 - (M.alpha m / M.alpha n) * (R_lb / R) * Real.cos θ < 0 := by
      linarith [mul_lt_mul_of_pos_left hcos h_pos_fac]
    rcases exists_Ioo_of_eventually_nhdsGT ((eventually_lt_of_hasDerivAt_neg
      (hasDerivAt_badRegionUpperRadius_zero_general M m n hR θ) hdu).and
      (eventually_badRegionLowerRadius_pos M m n hR θ)) with ⟨r₀, hr₀, hP⟩
    refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
    obtain ⟨h_upper_lt, h_rad_pos⟩ := hP r hr
    rw [hu0] at h_upper_lt
    refine ⟨h_upper_lt, ?_⟩
    ext ⟨u, φ⟩; simp only [mem_badRegionPolarSet, mem_empty_iff_false, iff_false]
    rintro ⟨hu_gt, hφ_mem, hcos_gt⟩
    have hempty := angularSlice_eq_empty_of_ge_upper M m n hr.1 (lt_trans hR_lb hu_gt)
      h_rad_pos (le_of_lt (lt_trans h_upper_lt hu_gt))
    have hmem : φ ∈ {φ ∈ Ioo (-Real.pi) Real.pi |
        (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ} := ⟨hφ_mem, hcos_gt⟩
    rwa [hempty] at hmem
  · rintro ⟨hcos_l, hcos_u⟩
    have hdu : 0 < 1 - (M.alpha m / M.alpha n) * (R_lb / R) * Real.cos θ := by
      linarith [mul_lt_mul_of_pos_left hcos_u h_pos_fac]
    have hdd : -1 - (M.alpha m / M.alpha n) * (R_lb / R) * Real.cos θ < 0 := by
      have h2 := mul_lt_mul_of_pos_left hcos_l h_pos_fac
      linarith [show (M.alpha m / M.alpha n) * (R_lb / R) * (-κ) = -1 by dsimp [κ]; linarith]
    rcases exists_Ioo_of_eventually_nhdsGT (((eventually_lt_of_hasDerivAt_neg
      (hasDerivAt_badRegionLowerRadius_zero_general M m n hR θ) hdd).and
      (eventually_gt_of_hasDerivAt_pos
        (hasDerivAt_badRegionUpperRadius_zero_general M m n hR θ) hdu)).and
      (eventually_badRegionLowerRadius_pos M m n hR θ)) with ⟨r₀, hr₀, hP⟩
    refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
    obtain ⟨⟨h_lower_lt, h_upper_gt⟩, h_rad_pos⟩ := hP r hr
    rw [hd0] at h_lower_lt; rw [hu0] at h_upper_gt
    refine ⟨h_lower_lt, h_upper_gt, fun u hu_gt ↦ ⟨fun hu_lt ↦ ?_, ?_⟩⟩
    · exact ⟨angularSlice_eq_Ioo_arccos M m n hr.1 (lt_trans hR_lb hu_gt) h_rad_pos
          (lt_trans h_lower_lt hu_gt) hu_lt,
        volume_angularSlice_eq_two_arccos M m n hr.1 (lt_trans hR_lb hu_gt) h_rad_pos
          (lt_trans h_lower_lt hu_gt) hu_lt⟩
    · exact angularSlice_eq_empty_of_ge_upper M m n hr.1 (lt_trans hR_lb hu_gt) h_rad_pos
  · intro hcos
    have hdd : 0 < -1 - (M.alpha m / M.alpha n) * (R_lb / R) * Real.cos θ := by
      have h2 := mul_lt_mul_of_pos_left hcos h_pos_fac
      linarith [show (M.alpha m / M.alpha n) * (R_lb / R) * (-κ) = -1 by dsimp [κ]; linarith]
    rcases exists_Ioo_of_eventually_nhdsGT ((eventually_gt_of_hasDerivAt_pos
      (hasDerivAt_badRegionLowerRadius_zero_general M m n hR θ) hdd).and
      (eventually_badRegionLowerRadius_pos M m n hR θ)) with ⟨r₀, hr₀, hP⟩
    refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
    obtain ⟨h_lower_gt, h_rad_pos⟩ := hP r hr
    rw [hd0] at h_lower_gt
    have h_lower_lt_upper :
        badRegionLowerRadius M m n r R θ < badRegionUpperRadius M m n r R θ := by
      rw [badRegionLowerRadius_eq, badRegionUpperRadius_eq]; linarith [hr.1]
    refine ⟨h_lower_gt, h_lower_lt_upper, fun u hu_gt ↦ ⟨fun hu_lt ↦ ?_, ?_⟩⟩
    · exact ⟨angularSlice_eq_Ioo_pi_of_lt_lower M m n hr.1 (lt_trans hR_lb hu_gt) hu_lt,
        volume_angularSlice_eq_two_pi_of_lt_lower M m n hr.1 (lt_trans hR_lb hu_gt) hu_lt⟩
    · rintro ⟨hu_gt', hu_lt'⟩
      exact ⟨angularSlice_eq_Ioo_arccos M m n hr.1 (lt_trans hR_lb hu_gt) h_rad_pos hu_gt' hu_lt',
        volume_angularSlice_eq_two_arccos M m n hr.1 (lt_trans hR_lb hu_gt) h_rad_pos hu_gt' hu_lt'⟩

/-- Bad-region boundary characterization for equal path-loss exponents `M.alpha m = M.alpha n`
(Eqs. (13), (38), (39)). -/
theorem badRegion_boundary_cases (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ)
    (hα : M.alpha m = M.alpha n) :
    let R_lb := distLowerBound M m n R
    (R / R_lb < Real.cos θ →
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
        badRegionUpperRadius M m n r R θ < R_lb ∧
        badRegionPolarSet M m n r R θ = ∅) ∧
    (-(R / R_lb) < Real.cos θ ∧ Real.cos θ < R / R_lb →
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
        badRegionLowerRadius M m n r R θ < R_lb ∧
        R_lb < badRegionUpperRadius M m n r R θ ∧
        ∀ u > R_lb,
          let c := (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)
          (u < badRegionUpperRadius M m n r R θ →
            {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ} =
              Ioo (-Real.arccos c) (Real.arccos c) ∧
            (volume {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ}).toReal =
              2 * Real.arccos c) ∧
          (badRegionUpperRadius M m n r R θ ≤ u →
            {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ} = ∅)) ∧
    (Real.cos θ < -(R / R_lb) →
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
        R_lb < badRegionLowerRadius M m n r R θ ∧
        badRegionLowerRadius M m n r R θ < badRegionUpperRadius M m n r R θ ∧
        ∀ u > R_lb,
          let c := (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)
          (u < badRegionLowerRadius M m n r R θ →
            {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ} = Ioo (-Real.pi) Real.pi ∧
            (volume {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ}).toReal = 2 * Real.pi) ∧
          (badRegionLowerRadius M m n r R θ < u ∧ u < badRegionUpperRadius M m n r R θ →
            {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ} =
              Ioo (-Real.arccos c) (Real.arccos c) ∧
            (volume {φ ∈ Ioo (-Real.pi) Real.pi | c < Real.cos φ}).toReal =
              2 * Real.arccos c)) := by
  have h := badRegion_boundary_cases_general M m n hR θ
  dsimp only at h ⊢; rwa [hα, div_self (M.alpha_ne_zero n), one_mul] at h

private lemma integrable_indicator_Ioo_restrict {R_lb a b : ℝ} {g : ℝ → ℝ}
    (ha : R_lb ≤ a) (hg : ContinuousOn g (Icc a b)) :
    Integrable ((Ioo a b).indicator g) (volume.restrict (Ioi R_lb)) := by
  rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (fun _ (hu : _ ∈ Ioo a b) ↦ lt_of_le_of_lt ha hu.1)]
  exact hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma badRegionAreaGeneral_of_lt_neg (m n : Fin N) (r R θ : ℝ)
    (h : Real.cos θ < -((M.alpha n / M.alpha m) * (R / distLowerBound M m n R))) :
    badRegionAreaGeneral M m n r R θ =
      (∫ u in distLowerBound M m n R..badRegionLowerRadius M m n r R θ, 2 * Real.pi * u) +
        ∫ u in badRegionLowerRadius M m n r R θ..badRegionUpperRadius M m n r R θ,
          2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u := by
  rw [badRegionAreaGeneral_def, badRegionAreaGeneralPart1_def, badRegionAreaGeneralPart2_def,
    badRegionAreaGeneralPart3_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (by linarith)),
    ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h)),
    ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h)), zero_add, add_comm]

private lemma badRegionAreaGeneral_of_Icc (m n : Fin N) (r R θ : ℝ)
    (h1 : -((M.alpha n / M.alpha m) * (R / distLowerBound M m n R)) < Real.cos θ)
    (h2 : Real.cos θ < (M.alpha n / M.alpha m) * (R / distLowerBound M m n R)) :
    badRegionAreaGeneral M m n r R θ =
      ∫ u in distLowerBound M m n R..badRegionUpperRadius M m n r R θ,
        2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u := by
  rw [badRegionAreaGeneral_def, badRegionAreaGeneralPart1_def, badRegionAreaGeneralPart2_def,
    badRegionAreaGeneralPart3_def]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' ⟨h1.le, h2.le⟩)),
    ite_eq_right_iff.mpr (fun h' ↦ False.elim (by linarith)),
    ite_eq_right_iff.mpr (fun h' ↦ False.elim (by linarith)), add_zero, add_zero]

private lemma badRegionAreaGeneral_of_gt_pos (m n : Fin N) (r R θ : ℝ) {hR : 0 < R}
    (h : (M.alpha n / M.alpha m) * (R / distLowerBound M m n R) < Real.cos θ) :
    badRegionAreaGeneral M m n r R θ = 0 := by
  have hpos : 0 < (M.alpha n / M.alpha m) * (R / distLowerBound M m n R) :=
    mul_pos (div_pos (M.alpha_pos n) (M.alpha_pos m)) (div_pos hR (distLowerBound_pos M m n hR))
  rw [badRegionAreaGeneral_def, badRegionAreaGeneralPart1_def, badRegionAreaGeneralPart2_def,
    badRegionAreaGeneralPart3_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (by linarith)),
    ite_eq_right_iff.mpr (fun h' ↦ False.elim (by linarith)),
    ite_eq_right_iff.mpr (fun h' ↦ False.elim (by linarith)), add_zero, add_zero]

/-- General unequal-`α` polar area integral formula for the bad region for sufficiently small
`r > 0` (repaired Eq. (14)), valid for all path-loss exponents `α_m, α_n > 2`. -/
theorem volume_badRegionPolarSet_eq_badRegionAreaGeneral (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ)
    (h_ne_pos : Real.cos θ ≠ (M.alpha n / M.alpha m) * (R / distLowerBound M m n R))
    (h_ne_neg : Real.cos θ ≠ -((M.alpha n / M.alpha m) * (R / distLowerBound M m n R))) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      (∫ u in Ioi (distLowerBound M m n R),
        u * (volume {φ ∈ Ioo (-Real.pi) Real.pi |
          (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ}).toReal) =
      badRegionAreaGeneral M m n r R θ := by
  set R_lb := distLowerBound M m n R
  set κ := (M.alpha n / M.alpha m) * (R / R_lb)
  have hR_lb : 0 < R_lb := distLowerBound_pos M m n hR
  obtain ⟨h_empty, h_partial, h_full⟩ := badRegion_boundary_cases_general M m n hR θ
  dsimp only at h_empty h_partial h_full
  rcases lt_or_gt_of_ne h_ne_neg with h_lt_neg | h_gt_neg
  · rcases h_full h_lt_neg with ⟨r₀, hr₀, hP⟩
    refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
    obtain ⟨h_lower_gt, h_lower_lt_upper, h_slices⟩ := hP r hr
    let g1 : ℝ → ℝ := fun u ↦ 2 * Real.pi * u
    let g2 : ℝ → ℝ := fun u ↦
      2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u
    have h_ae :
        (fun u ↦ u * (volume {φ ∈ Ioo (-Real.pi) Real.pi |
          (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ}).toReal) =ᵐ[
            volume.restrict (Ioi R_lb)]
        (fun u ↦ (Ioo R_lb (badRegionLowerRadius M m n r R θ)).indicator g1 u +
          (Ioo (badRegionLowerRadius M m n r R θ) (badRegionUpperRadius M m n r R θ)).indicator
            g2 u) := by
      change ∀ᵐ u ∂(volume.restrict (Ioi R_lb)), _ = _
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [compl_mem_ae_iff.mpr
        (measure_singleton (badRegionLowerRadius M m n r R θ))] with u hu_ne hu_gt
      rcases lt_or_gt_of_ne hu_ne with hu_lt_d | hu_gt_d
      · rw [(h_slices u hu_gt).1 hu_lt_d |>.2, indicator_of_mem (mem_Ioo.mpr ⟨hu_gt, hu_lt_d⟩),
          indicator_of_notMem (fun (h : _ ∈ Ioo _ _) ↦ not_lt_of_gt hu_lt_d h.1), add_zero]
        dsimp [g1]; ring
      · rcases lt_or_ge u (badRegionUpperRadius M m n r R θ) with hu_lt_u | hu_ge_u
        · rw [(h_slices u hu_gt).2 ⟨hu_gt_d, hu_lt_u⟩ |>.2,
            indicator_of_notMem (fun (h : _ ∈ Ioo _ _) ↦ not_lt_of_gt hu_gt_d h.2),
            indicator_of_mem (mem_Ioo.mpr ⟨hu_gt_d, hu_lt_u⟩), zero_add]
          dsimp [g2]; ring
        · rw [angularSlice_eq_empty_of_ge_upper M m n hr.1 (lt_trans hR_lb hu_gt)
            (lt_trans hR_lb h_lower_gt) hu_ge_u, measure_empty, ENNReal.toReal_zero, mul_zero,
            indicator_of_notMem (fun (h : _ ∈ Ioo _ _) ↦ not_lt_of_gt hu_gt_d h.2),
            indicator_of_notMem (fun (h : _ ∈ Ioo _ _) ↦ not_lt_of_ge hu_ge_u h.2), add_zero]
    have hg2_cont : ContinuousOn g2
        (Icc (badRegionLowerRadius M m n r R θ) (badRegionUpperRadius M m n r R θ)) := by
      refine (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn ?_)).mul
        continuousOn_id
      exact ((continuous_pow 2).add continuous_const).continuousOn.div
        (continuous_const.mul continuous_id).continuousOn fun u hu ↦
          mul_ne_zero (mul_ne_zero two_ne_zero hr.1.ne')
            (lt_of_lt_of_le (lt_trans hR_lb h_lower_gt) hu.1).ne'
    rw [integral_congr_ae h_ae,
      integral_add (integrable_indicator_Ioo_restrict le_rfl (by fun_prop))
        (integrable_indicator_Ioo_restrict h_lower_gt.le hg2_cont),
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self,
      inter_eq_left.mpr (fun _ (hu : _ ∈ Ioo _ _) ↦ lt_trans h_lower_gt hu.1),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h_lower_gt.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h_lower_lt_upper.le]
    exact (badRegionAreaGeneral_of_lt_neg M m n r R θ h_lt_neg).symm
  · rcases lt_or_gt_of_ne h_ne_pos with h_lt_pos | h_gt_pos
    · rcases h_partial ⟨h_gt_neg, h_lt_pos⟩ with ⟨r₀, hr₀, hP⟩
      refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
      obtain ⟨h_lower_lt, h_upper_gt, h_slices⟩ := hP r hr
      let g : ℝ → ℝ := fun u ↦
        2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u
      have h_eq :
          EqOn (fun u ↦ u * (volume {φ ∈ Ioo (-Real.pi) Real.pi |
            (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ}).toReal)
            ((Ioo R_lb (badRegionUpperRadius M m n r R θ)).indicator g) (Ioi R_lb) := by
        intro u hu_gt; dsimp only
        rcases lt_or_ge u (badRegionUpperRadius M m n r R θ) with hu_lt_u | hu_ge_u
        · rw [(h_slices u hu_gt).1 hu_lt_u |>.2, indicator_of_mem (mem_Ioo.mpr ⟨hu_gt, hu_lt_u⟩)]
          dsimp [g]; ring
        · rw [(h_slices u hu_gt).2 hu_ge_u, measure_empty, ENNReal.toReal_zero, mul_zero,
            indicator_of_notMem (fun (h : _ ∈ Ioo _ _) ↦ not_lt_of_ge hu_ge_u h.2)]
      rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h_upper_gt.le]
      exact (badRegionAreaGeneral_of_Icc M m n r R θ h_gt_neg h_lt_pos).symm
    · rcases h_empty h_gt_pos with ⟨r₀, hr₀, hP⟩
      refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
      obtain ⟨_, hempty⟩ := hP r hr
      have h_zero :
          EqOn (fun u ↦ u * (volume {φ ∈ Ioo (-Real.pi) Real.pi |
            (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ}).toReal)
            (fun _ ↦ (0 : ℝ)) (Ioi R_lb) := by
        intro u hu_gt; dsimp only
        have hslice : {φ ∈ Ioo (-Real.pi) Real.pi |
            (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ} = ∅ := by
          ext φ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro ⟨hφ, hcos⟩
          have hmem : (u, φ) ∈ badRegionPolarSet M m n r R θ := ⟨hu_gt, hφ, hcos⟩
          rwa [hempty] at hmem
        rw [hslice, measure_empty, ENNReal.toReal_zero, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi h_zero, integral_zero]
      exact (badRegionAreaGeneral_of_gt_pos M m n r R θ (hR := hR) h_gt_pos).symm

/-- Polar area integral formula for the bad region for sufficiently small `r > 0` when
`M.alpha m = M.alpha n` (Eq. (14)). -/
theorem volume_badRegionPolarSet_eq_badRegionArea (m n : Fin N) {R : ℝ} (hR : 0 < R) (θ : ℝ)
    (hα : M.alpha m = M.alpha n)
    (h_ne_pos : Real.cos θ ≠ R / distLowerBound M m n R)
    (h_ne_neg : Real.cos θ ≠ -(R / distLowerBound M m n R)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      (∫ u in Ioi (distLowerBound M m n R),
        u * (volume {φ ∈ Ioo (-Real.pi) Real.pi |
          (u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u) < Real.cos φ}).toReal) =
      badRegionArea M m n r R θ := by
  have hc : M.alpha n / M.alpha m = 1 := by rw [hα, div_self (M.alpha_ne_zero n)]
  have hgen := volume_badRegionPolarSet_eq_badRegionAreaGeneral M m n hR θ
    (by rwa [hc, one_mul]) (by rwa [hc, one_mul])
  simpa only [badRegionAreaGeneral_eq_badRegionArea M m n _ R θ hα] using hgen

end BadRegionBoundaryAndArea

end Papers.arxiv_1501_01450
