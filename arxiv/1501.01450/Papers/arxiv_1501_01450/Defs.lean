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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential

/-!
# Definitions for Multi-Tier Heterogeneous Cellular Network Handover Analysis

Defines the multi-tier Poisson-point-process heterogeneous cellular network (HCN) model,
long-term biased received power (BRP), unassociated base-station distance lower bounds,
infinitesimal bad-region geometry and area functionals, instantaneous and average handover rates,
and exponential residence-time densities from Fang and Zhou (`arXiv:1501.01450v1`).

## Main declarations

* `HCNModel`: multi-tier HCN system parameters (densities, transmit powers, path-loss exponents,
  bias factors, reference path loss, and reference distance).
* `brp`: long-term averaged biased received power (Eq. (1)).
* `distLowerBound`: unassociated BS distance lower bound `R_n^{lb}` (Eq. (5)).
* `assocDistPDF` and `tierAssocProb`: associated BS radial PDF (Eq. (6)) and tier association
  probability `γ_m` (Eq. (27)).
* `badRegionParam`, `badRegionPolarSet`, `badRegionArea`, and `badRegionAreaGeneral`:
  infinitesimal bad-region threshold parameter (Eq. (10)), polar region (Eq. (12)), paper's
  piecewise area (Eqs. (14), (40)), and general unequal-`α` piecewise area with exact threshold
  `(α_n / α_m) * (R / R_n^{lb})`.
* `badRegionDerivLimit` and `badRegionDerivLimitTrue`: paper's limiting right-derivative of
  bad-region area at `r = 0^+` (Eq. (18)) and the general unequal-`α` limit carrying the
  chain-rule factor `α_m / α_n` and exact threshold `(α_n / α_m) * (R / R_n^{lb})`.
* `handoverInnerKernel` and `handoverInnerIntegral`: elliptic-type angular kernel (Eq. (19)).
* `instantaneousHandoverRate`, `totalInstantaneousHandoverRate`, and
  `instantaneousHandoverRateGeneral`: `H_k^{m-n}` (Eq. (19)), `H_k^m` (Eq. (16)), and the
  general unequal-`α` geometric handover rate carrying `α_m / α_n`.
* `avgHandoverRateTier`, `totalAvgHandoverRate`, and `avgHandoverRateTierGeneral`: `λ_h^{m-n}`
  (Eq. (21)), `λ_h` (Eq. (20)), and the general unequal-`α` average handover rate.
* `residenceTimePDF`: exponential residence-time density (Eq. (26)).
* `heteroDensityHandoverRateTier` and `heteroVelocityHandoverRateTier`: generalized handover
  rates for tier-dependent UE densities (Eq. (30)) and walking models (Eq. (31)).

## Source correspondence

Formalizes Sections 2–4 (Eqs. (1)–(31)) and Sections 7.1–7.3 (Eqs. (32)–(50)) of
`bmc_article.tex` (`arXiv:1501.01450v1`). See
`Papers/arxiv-1501.01450/README.md` (`## Formalization Notes`) for the chain-rule factor
`α_m / α_n` in Sections 7.1–7.2, the Jacobian factor `α_n / α_m` in Section 7.4 (Eq. (51)),
and the unit reference-distance convention `r_0 = 1`.
-/

@[expose] public section

open Real Set MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_1501_01450

/-- Parameter specification for an `N`-tier downlink heterogeneous cellular network (HCN)
with independent homogeneous Poisson point processes (`bmc_article.tex`, Section 2). -/
@[ext]
structure HCNModel (N : ℕ) where
  /-- Spatial PPP intensity `λ_n > 0` of tier-`n` base stations. -/
  lambda : Fin N → ℝ
  /-- Transmit power `P_n > 0` of tier-`n` base stations. -/
  power : Fin N → ℝ
  /-- Path-loss exponent `α_n > 2` of tier-`n` base stations. -/
  alpha : Fin N → ℝ
  /-- Admission bias factor `B_n > 0` of tier-`n` base stations. -/
  bias : Fin N → ℝ
  /-- Reference path loss `L_0 > 0` at distance `r_0`. -/
  refLoss : ℝ
  /-- Reference distance `r_0 > 0`. -/
  refDist : ℝ
  /-- Positivity of tier spatial intensities. -/
  lambda_pos : ∀ i, 0 < lambda i
  /-- Positivity of tier transmit powers. -/
  power_pos : ∀ i, 0 < power i
  /-- Standing assumption `α_n > 2` on tier path-loss exponents. -/
  alpha_gt_two : ∀ i, 2 < alpha i
  /-- Positivity of tier bias factors. -/
  bias_pos : ∀ i, 0 < bias i
  /-- Positivity of reference path loss. -/
  refLoss_pos : 0 < refLoss
  /-- Positivity of reference distance. -/
  refDist_pos : 0 < refDist

namespace HCNModel

variable {N : ℕ} (M : HCNModel N)

/-- Positivity of tier path-loss exponents (`α_n > 0`). -/
lemma alpha_pos (i : Fin N) : 0 < M.alpha i :=
  lt_trans zero_lt_two (M.alpha_gt_two i)

/-- Non-vanishing of tier path-loss exponents (`α_n ≠ 0`). -/
lemma alpha_ne_zero (i : Fin N) : M.alpha i ≠ 0 :=
  (M.alpha_pos i).ne'

/-- Positivity of the effective transmit-power-bias product `P_n * B_n`. -/
lemma power_bias_pos (i : Fin N) : 0 < M.power i * M.bias i :=
  mul_pos (M.power_pos i) (M.bias_pos i)

end HCNModel

/-- Canonical two-tier HCN parameter instance matching the baseline simulation setup in
Section 5 (`P₁ = 1`, `P₂ = 0.2`, `B₁ = B₂ = 1`, `α₁ = α₂ = 3.5`, `λ₁ = 1`, `λ₂ = 2`,
`L₀ = 1`, `r₀ = 1`). -/
noncomputable def canonicalTwoTierModel : HCNModel 2 where
  lambda := ![1, 2]
  power := ![1, 1 / 5]
  alpha := ![7 / 2, 7 / 2]
  bias := ![1, 1]
  refLoss := 1
  refDist := 1
  lambda_pos i := by fin_cases i <;> norm_num
  power_pos i := by fin_cases i <;> norm_num
  alpha_gt_two i := by fin_cases i <;> norm_num
  bias_pos i := by fin_cases i <;> norm_num
  refLoss_pos := by norm_num
  refDist_pos := by norm_num

section CoreDefinitions

variable {N : ℕ} (M : HCNModel N)

/-- Planar point `(R cos θ, R sin θ)` in `EuclideanSpace ℝ (Fin 2)` from polar coordinates
`(R, θ)`. -/
noncomputable def polarPoint (R θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R * Real.cos θ, R * Real.sin θ]

lemma polarPoint_def (R θ : ℝ) :
    polarPoint R θ = !₂[R * Real.cos θ, R * Real.sin θ] := rfl

@[simp]
lemma polarPoint_zero_coord (R θ : ℝ) : polarPoint R θ 0 = R * Real.cos θ := rfl

@[simp]
lemma polarPoint_one_coord (R θ : ℝ) : polarPoint R θ 1 = R * Real.sin θ := rfl

/-- Long-term averaged biased received power (BRP) `P_{r,nj} = P_n L_0 (R / r_0)^{-α_n} B_n`
at distance `R` from a tier-`n` base station (Eq. (1)). -/
noncomputable def brp (n : Fin N) (R : ℝ) : ℝ :=
  M.power n * M.refLoss * (R / M.refDist) ^ (-M.alpha n) * M.bias n

lemma brp_def (n : Fin N) (R : ℝ) :
    brp M n R = M.power n * M.refLoss * (R / M.refDist) ^ (-M.alpha n) * M.bias n := rfl

/-- Distance lower bound `R_n^{lb} = ((P_n B_n) / (P_m B_m))^{1/α_n} R^{α_m / α_n}` for
unassociated tier-`n` base stations when the serving tier-`m` base station is at distance `R`
(Eq. (5)). -/
noncomputable def distLowerBound (m n : Fin N) (R : ℝ) : ℝ :=
  ((M.power n * M.bias n) / (M.power m * M.bias m)) ^ (1 / M.alpha n) *
    R ^ (M.alpha m / M.alpha n)

lemma distLowerBound_def (m n : Fin N) (R : ℝ) :
    distLowerBound M m n R =
      ((M.power n * M.bias n) / (M.power m * M.bias m)) ^ (1 / M.alpha n) *
        R ^ (M.alpha m / M.alpha n) := rfl

@[simp]
lemma distLowerBound_self (m : Fin N) (R : ℝ) :
    distLowerBound M m m R = R := by
  rw [distLowerBound_def, div_self (M.power_bias_pos m).ne', Real.one_rpow, one_mul,
    div_self (M.alpha_ne_zero m), Real.rpow_one]

lemma distLowerBound_pos (m n : Fin N) {R : ℝ} (hR : 0 < R) :
    0 < distLowerBound M m n R := by
  rw [distLowerBound_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (M.power_bias_pos n) (M.power_bias_pos m)) _)
    (Real.rpow_pos_of_pos hR _)

/-- Radial probability density function `f(R_{mk})` of the distance from the typical UE at
the origin to its associated tier-`m` base station (Eq. (6)). -/
noncomputable def assocDistPDF (m : Fin N) (R : ℝ) : ℝ :=
  2 * Real.pi * M.lambda m * R *
    Real.exp (-Real.pi * ∑ n : Fin N, M.lambda n * (distLowerBound M m n R) ^ 2)

lemma assocDistPDF_def (m : Fin N) (R : ℝ) :
    assocDistPDF M m R =
      2 * Real.pi * M.lambda m * R *
        Real.exp (-Real.pi * ∑ n : Fin N, M.lambda n * (distLowerBound M m n R) ^ 2) := rfl

/-- Probability `γ_m = ∫_0^∞ f(R_{mk}) dR_{mk}` that the typical UE is associated with a
tier-`m` base station (Eq. (27)). -/
noncomputable def tierAssocProb (m : Fin N) : ℝ :=
  ∫ R in Ioi (0 : ℝ), assocDistPDF M m R

lemma tierAssocProb_def (m : Fin N) :
    tierAssocProb M m = ∫ R in Ioi (0 : ℝ), assocDistPDF M m R := rfl

/-- Auxiliary radial threshold parameter `x_{nj}(r, R_{mk}, θ_{mk})` after the typical UE
moves by distance `r` along the positive horizontal axis (Eq. (10)). -/
noncomputable def badRegionParam (m n : Fin N) (r R θ : ℝ) : ℝ :=
  r ^ 2 -
    ((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (2 / M.alpha n) *
      (R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2) ^ (M.alpha m / M.alpha n)

lemma badRegionParam_def (m n : Fin N) (r R θ : ℝ) :
    badRegionParam M m n r R θ =
      r ^ 2 -
        ((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (2 / M.alpha n) *
          (R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2) ^ (M.alpha m / M.alpha n) := rfl

/-- Effective exclusion radius `ρ(r) = √(r^2 - x_{nj})` of the shifted tier-`n` disk centered
at `(r, 0)` when the serving tier-`m` BS is at `(R, θ)`. -/
noncomputable def badRegionRadius (m n : Fin N) (r R θ : ℝ) : ℝ :=
  ((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (1 / M.alpha n) *
    (R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2) ^ (M.alpha m / (2 * M.alpha n))

lemma badRegionRadius_def (m n : Fin N) (r R θ : ℝ) :
    badRegionRadius M m n r R θ =
      ((M.bias n * M.power n) / (M.bias m * M.power m)) ^ (1 / M.alpha n) *
        (R ^ 2 - 2 * r * R * Real.cos θ + r ^ 2) ^ (M.alpha m / (2 * M.alpha n)) := rfl

/-- Upper radial envelope `φ^u(r) = r + √(r^2 - x_{nj})` of the tier-`n` bad region
(Eq. (13), Section 7.2). -/
noncomputable def badRegionUpperRadius (m n : Fin N) (r R θ : ℝ) : ℝ :=
  r + Real.sqrt (r ^ 2 - badRegionParam M m n r R θ)

lemma badRegionUpperRadius_def (m n : Fin N) (r R θ : ℝ) :
    badRegionUpperRadius M m n r R θ =
      r + Real.sqrt (r ^ 2 - badRegionParam M m n r R θ) := rfl

/-- Lower radial envelope `φ^d(r) = -r + √(r^2 - x_{nj})` of the tier-`n` bad region
(Eq. (13), Section 7.2). -/
noncomputable def badRegionLowerRadius (m n : Fin N) (r R θ : ℝ) : ℝ :=
  -r + Real.sqrt (r ^ 2 - badRegionParam M m n r R θ)

lemma badRegionLowerRadius_def (m n : Fin N) (r R θ : ℝ) :
    badRegionLowerRadius M m n r R θ =
      -r + Real.sqrt (r ^ 2 - badRegionParam M m n r R θ) := rfl

/-- Polar-coordinate set `(R_{nj}, θ_{nj})` of the tier-`n` bad region when the typical UE
moves from `(0, 0)` to `(r, 0)` (Eqs. (5), (12)). -/
def badRegionPolarSet (m n : Fin N) (r R θ : ℝ) : Set (ℝ × ℝ) :=
  {p | distLowerBound M m n R < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi ∧
    (p.1 ^ 2 + badRegionParam M m n r R θ) / (2 * r * p.1) < Real.cos p.2}

lemma mem_badRegionPolarSet {m n : Fin N} {r R θ : ℝ} {p : ℝ × ℝ} :
    p ∈ badRegionPolarSet M m n r R θ ↔
      distLowerBound M m n R < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi ∧
        (p.1 ^ 2 + badRegionParam M m n r R θ) / (2 * r * p.1) < Real.cos p.2 := Iff.rfl

/-- First piecewise integral term `A_{mn}^{(1)}` of the tier-`n` bad-region area (Eq. (40)). -/
noncomputable def badRegionAreaPart1 (m n : Fin N) (r R θ : ℝ) : ℝ :=
  if -(R / distLowerBound M m n R) ≤ Real.cos θ ∧ Real.cos θ ≤ R / distLowerBound M m n R then
    ∫ u in distLowerBound M m n R..badRegionUpperRadius M m n r R θ,
      2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u
  else 0

lemma badRegionAreaPart1_def (m n : Fin N) (r R θ : ℝ) :
    badRegionAreaPart1 M m n r R θ =
      if -(R / distLowerBound M m n R) ≤ Real.cos θ ∧ Real.cos θ ≤ R / distLowerBound M m n R then
        ∫ u in distLowerBound M m n R..badRegionUpperRadius M m n r R θ,
          2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u
      else 0 := rfl

/-- Second piecewise integral term `A_{mn}^{(2)}` of the tier-`n` bad-region area (Eq. (40)). -/
noncomputable def badRegionAreaPart2 (m n : Fin N) (r R θ : ℝ) : ℝ :=
  if Real.cos θ < -(R / distLowerBound M m n R) then
    ∫ u in badRegionLowerRadius M m n r R θ..badRegionUpperRadius M m n r R θ,
      2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u
  else 0

lemma badRegionAreaPart2_def (m n : Fin N) (r R θ : ℝ) :
    badRegionAreaPart2 M m n r R θ =
      if Real.cos θ < -(R / distLowerBound M m n R) then
        ∫ u in badRegionLowerRadius M m n r R θ..badRegionUpperRadius M m n r R θ,
          2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u
      else 0 := rfl

/-- Third piecewise integral term `A_{mn}^{(3)}` of the tier-`n` bad-region area (Eq. (40)). -/
noncomputable def badRegionAreaPart3 (m n : Fin N) (r R θ : ℝ) : ℝ :=
  if Real.cos θ < -(R / distLowerBound M m n R) then
    ∫ u in distLowerBound M m n R..badRegionLowerRadius M m n r R θ, 2 * Real.pi * u
  else 0

lemma badRegionAreaPart3_def (m n : Fin N) (r R θ : ℝ) :
    badRegionAreaPart3 M m n r R θ =
      if Real.cos θ < -(R / distLowerBound M m n R) then
        ∫ u in distLowerBound M m n R..badRegionLowerRadius M m n r R θ, 2 * Real.pi * u
      else 0 := rfl

/-- Area `A_{mn}(r, R_{mk}, θ_{mk})` of the tier-`n` bad region (Eqs. (14), (41)). -/
noncomputable def badRegionArea (m n : Fin N) (r R θ : ℝ) : ℝ :=
  badRegionAreaPart1 M m n r R θ + badRegionAreaPart2 M m n r R θ + badRegionAreaPart3 M m n r R θ

lemma badRegionArea_def (m n : Fin N) (r R θ : ℝ) :
    badRegionArea M m n r R θ =
      badRegionAreaPart1 M m n r R θ + badRegionAreaPart2 M m n r R θ +
        badRegionAreaPart3 M m n r R θ := rfl

/-- General unequal-`α` first piecewise integral term of the tier-`n` bad-region area, using the
exact chain-rule angular threshold `κ = (α_n / α_m) * (R / R_n^{lb})` (Section 7.1, Eq. (14)). -/
noncomputable def badRegionAreaGeneralPart1 (m n : Fin N) (r R θ : ℝ) : ℝ :=
  let κ := (M.alpha n / M.alpha m) * (R / distLowerBound M m n R)
  if -κ ≤ Real.cos θ ∧ Real.cos θ ≤ κ then
    ∫ u in distLowerBound M m n R..badRegionUpperRadius M m n r R θ,
      2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u
  else 0

lemma badRegionAreaGeneralPart1_def (m n : Fin N) (r R θ : ℝ) :
    badRegionAreaGeneralPart1 M m n r R θ =
      let κ := (M.alpha n / M.alpha m) * (R / distLowerBound M m n R)
      if -κ ≤ Real.cos θ ∧ Real.cos θ ≤ κ then
        ∫ u in distLowerBound M m n R..badRegionUpperRadius M m n r R θ,
          2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u
      else 0 := rfl

/-- General unequal-`α` second piecewise integral term of the tier-`n` bad-region area, using the
exact angular threshold `κ = (α_n / α_m) * (R / R_n^{lb})`. -/
noncomputable def badRegionAreaGeneralPart2 (m n : Fin N) (r R θ : ℝ) : ℝ :=
  let κ := (M.alpha n / M.alpha m) * (R / distLowerBound M m n R)
  if Real.cos θ < -κ then
    ∫ u in badRegionLowerRadius M m n r R θ..badRegionUpperRadius M m n r R θ,
      2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u
  else 0

lemma badRegionAreaGeneralPart2_def (m n : Fin N) (r R θ : ℝ) :
    badRegionAreaGeneralPart2 M m n r R θ =
      let κ := (M.alpha n / M.alpha m) * (R / distLowerBound M m n R)
      if Real.cos θ < -κ then
        ∫ u in badRegionLowerRadius M m n r R θ..badRegionUpperRadius M m n r R θ,
          2 * Real.arccos ((u ^ 2 + badRegionParam M m n r R θ) / (2 * r * u)) * u
      else 0 := rfl

/-- General unequal-`α` third piecewise integral term of the tier-`n` bad-region area, using the
exact angular threshold `κ = (α_n / α_m) * (R / R_n^{lb})`. -/
noncomputable def badRegionAreaGeneralPart3 (m n : Fin N) (r R θ : ℝ) : ℝ :=
  let κ := (M.alpha n / M.alpha m) * (R / distLowerBound M m n R)
  if Real.cos θ < -κ then
    ∫ u in distLowerBound M m n R..badRegionLowerRadius M m n r R θ, 2 * Real.pi * u
  else 0

lemma badRegionAreaGeneralPart3_def (m n : Fin N) (r R θ : ℝ) :
    badRegionAreaGeneralPart3 M m n r R θ =
      let κ := (M.alpha n / M.alpha m) * (R / distLowerBound M m n R)
      if Real.cos θ < -κ then
        ∫ u in distLowerBound M m n R..badRegionLowerRadius M m n r R θ, 2 * Real.pi * u
      else 0 := rfl

/-- Exact general unequal-`α` tier-`n` bad-region area matching `badRegionPolarSet` for all
path-loss exponents `α_m, α_n > 2` (repaired Eq. (14)). -/
noncomputable def badRegionAreaGeneral (m n : Fin N) (r R θ : ℝ) : ℝ :=
  badRegionAreaGeneralPart1 M m n r R θ + badRegionAreaGeneralPart2 M m n r R θ +
    badRegionAreaGeneralPart3 M m n r R θ

lemma badRegionAreaGeneral_def (m n : Fin N) (r R θ : ℝ) :
    badRegionAreaGeneral M m n r R θ =
      badRegionAreaGeneralPart1 M m n r R θ + badRegionAreaGeneralPart2 M m n r R θ +
        badRegionAreaGeneralPart3 M m n r R θ := rfl

/-- When `M.alpha m = M.alpha n`, `badRegionAreaGeneral` coincides with `badRegionArea`. -/
lemma badRegionAreaGeneral_eq_badRegionArea (m n : Fin N) (r R θ : ℝ)
    (hα : M.alpha m = M.alpha n) :
    badRegionAreaGeneral M m n r R θ = badRegionArea M m n r R θ := by
  have hc : M.alpha n / M.alpha m = 1 := by rw [hα, div_self (M.alpha_ne_zero n)]
  simp only [badRegionAreaGeneral_def, badRegionArea_def, badRegionAreaGeneralPart1_def,
    badRegionAreaGeneralPart2_def, badRegionAreaGeneralPart3_def, badRegionAreaPart1_def,
    badRegionAreaPart2_def, badRegionAreaPart3_def, hc, one_mul]

/-- Limiting right-derivative `lim_{r → 0^+} dA_{mn}(r, R_{mk}, θ_{mk}) / dr` (Eq. (18)). -/
noncomputable def badRegionDerivLimit (m n : Fin N) (R θ : ℝ) : ℝ :=
  if Real.cos θ < -(R / distLowerBound M m n R) then
    -2 * Real.pi * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ
  else if -(R / distLowerBound M m n R) < Real.cos θ ∧ Real.cos θ < R / distLowerBound M m n R then
    -2 * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ *
        Real.arccos ((distLowerBound M m n R / R) * Real.cos θ) +
      2 * Real.sqrt ((distLowerBound M m n R) ^ 2 -
        (((distLowerBound M m n R) ^ 2 / R) * Real.cos θ) ^ 2)
  else 0

lemma badRegionDerivLimit_def (m n : Fin N) (R θ : ℝ) :
    badRegionDerivLimit M m n R θ =
      if Real.cos θ < -(R / distLowerBound M m n R) then
        -2 * Real.pi * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ
      else if -(R / distLowerBound M m n R) < Real.cos θ ∧
          Real.cos θ < R / distLowerBound M m n R then
        -2 * ((distLowerBound M m n R) ^ 2 / R) * Real.cos θ *
            Real.arccos ((distLowerBound M m n R / R) * Real.cos θ) +
          2 * Real.sqrt ((distLowerBound M m n R) ^ 2 -
            (((distLowerBound M m n R) ^ 2 / R) * Real.cos θ) ^ 2)
      else 0 := rfl

/-- Exact general unequal-`α` right-derivative limit `lim_{r → 0^+} badRegionAreaGeneral / r`,
carrying both the chain-rule factor `c = α_m / α_n` and the exact angular threshold
`κ = (α_n / α_m) * (R / R_n^{lb})` (repaired Eq. (18)). -/
noncomputable def badRegionDerivLimitTrue (m n : Fin N) (R θ : ℝ) : ℝ :=
  let c := M.alpha m / M.alpha n
  let ρ₀ := distLowerBound M m n R
  let κ := (M.alpha n / M.alpha m) * (R / ρ₀)
  if Real.cos θ < -κ then
    -2 * Real.pi * c * (ρ₀ ^ 2 / R) * Real.cos θ
  else if -κ < Real.cos θ ∧ Real.cos θ < κ then
    -2 * c * (ρ₀ ^ 2 / R) * Real.cos θ * Real.arccos (c * (ρ₀ / R) * Real.cos θ) +
      2 * Real.sqrt (ρ₀ ^ 2 - (c * (ρ₀ ^ 2 / R) * Real.cos θ) ^ 2)
  else 0

lemma badRegionDerivLimitTrue_def (m n : Fin N) (R θ : ℝ) :
    badRegionDerivLimitTrue M m n R θ =
      let c := M.alpha m / M.alpha n
      let ρ₀ := distLowerBound M m n R
      let κ := (M.alpha n / M.alpha m) * (R / ρ₀)
      if Real.cos θ < -κ then
        -2 * Real.pi * c * (ρ₀ ^ 2 / R) * Real.cos θ
      else if -κ < Real.cos θ ∧ Real.cos θ < κ then
        -2 * c * (ρ₀ ^ 2 / R) * Real.cos θ * Real.arccos (c * (ρ₀ / R) * Real.cos θ) +
          2 * Real.sqrt (ρ₀ ^ 2 - (c * (ρ₀ ^ 2 / R) * Real.cos θ) ^ 2)
      else 0 := rfl

/-- When `M.alpha m = M.alpha n`, `badRegionDerivLimitTrue` coincides with
`badRegionDerivLimit`. -/
lemma badRegionDerivLimitTrue_eq_badRegionDerivLimit (m n : Fin N) (R θ : ℝ)
    (hα : M.alpha m = M.alpha n) :
    badRegionDerivLimitTrue M m n R θ = badRegionDerivLimit M m n R θ := by
  have hc1 : M.alpha m / M.alpha n = 1 := by rw [hα, div_self (M.alpha_ne_zero n)]
  have hc2 : M.alpha n / M.alpha m = 1 := by rw [hα, div_self (M.alpha_ne_zero n)]
  simp only [badRegionDerivLimitTrue_def, badRegionDerivLimit_def, hc1, hc2, one_mul, mul_one]

end CoreDefinitions

/-- Angular integrand `√((1 - z^2)/(a^2 - z^2)) + √((a^2 - z^2)/(1 - z^2))` appearing in the
instantaneous handover rate formula (Eq. (19)). -/
noncomputable def handoverInnerKernel (a z : ℝ) : ℝ :=
  Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2)) + Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2))

lemma handoverInnerKernel_def (a z : ℝ) :
    handoverInnerKernel a z =
      Real.sqrt ((1 - z ^ 2) / (a ^ 2 - z ^ 2)) + Real.sqrt ((a ^ 2 - z ^ 2) / (1 - z ^ 2)) := rfl

/-- Inner angular integral
`∫_0^{min(1, a)} (√((1 - z^2)/(a^2 - z^2)) + √((a^2 - z^2)/(1 - z^2))) dz` (Eq. (19)). -/
noncomputable def handoverInnerIntegral (a : ℝ) : ℝ :=
  ∫ z in Ioo (0 : ℝ) (min 1 a), handoverInnerKernel a z

lemma handoverInnerIntegral_def (a : ℝ) :
    handoverInnerIntegral a = ∫ z in Ioo (0 : ℝ) (min 1 a), handoverInnerKernel a z := rfl

section HandoverRates

variable {N : ℕ} (M : HCNModel N)

/-- Instantaneous handover rate `H_k^{m-n}` from tier-`m` BSs to tier-`n` BSs for a typical UE
with instantaneous speed `v` (Eq. (19)). -/
noncomputable def instantaneousHandoverRate (m n : Fin N) (v : ℝ) : ℝ :=
  8 * M.lambda n * M.lambda m * v *
    ∫ R in Ioi (0 : ℝ),
      handoverInnerIntegral (R / distLowerBound M m n R) * (distLowerBound M m n R) ^ 2 *
        Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2)

lemma instantaneousHandoverRate_def (m n : Fin N) (v : ℝ) :
    instantaneousHandoverRate M m n v =
      8 * M.lambda n * M.lambda m * v *
        ∫ R in Ioi (0 : ℝ),
          handoverInnerIntegral (R / distLowerBound M m n R) * (distLowerBound M m n R) ^ 2 *
            Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2) := rfl

/-- Repaired general unequal-`α` instantaneous handover rate from tier-`m` BSs to tier-`n` BSs,
restoring the chain-rule factor `α_m / α_n` from Sections 7.1–7.2 (repaired Eq. (19)). -/
noncomputable def instantaneousHandoverRateGeneral (m n : Fin N) (v : ℝ) : ℝ :=
  8 * M.lambda n * M.lambda m * (M.alpha m / M.alpha n) * v *
    ∫ R in Ioi (0 : ℝ),
      handoverInnerIntegral ((M.alpha n / M.alpha m) * (R / distLowerBound M m n R)) *
        (distLowerBound M m n R) ^ 2 *
        Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2)

lemma instantaneousHandoverRateGeneral_def (m n : Fin N) (v : ℝ) :
    instantaneousHandoverRateGeneral M m n v =
      8 * M.lambda n * M.lambda m * (M.alpha m / M.alpha n) * v *
        ∫ R in Ioi (0 : ℝ),
          handoverInnerIntegral ((M.alpha n / M.alpha m) * (R / distLowerBound M m n R)) *
            (distLowerBound M m n R) ^ 2 *
            Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2) := rfl

/-- When `M.alpha m = M.alpha n`, `instantaneousHandoverRateGeneral` coincides with
`instantaneousHandoverRate`. -/
lemma instantaneousHandoverRateGeneral_eq_of_alpha_eq (m n : Fin N) (v : ℝ)
    (hα : M.alpha m = M.alpha n) :
    instantaneousHandoverRateGeneral M m n v = instantaneousHandoverRate M m n v := by
  have hc1 : M.alpha m / M.alpha n = 1 := by rw [hα, div_self (M.alpha_ne_zero n)]
  have hc2 : M.alpha n / M.alpha m = 1 := by rw [hα, div_self (M.alpha_ne_zero n)]
  simp only [instantaneousHandoverRateGeneral_def, instantaneousHandoverRate_def, hc1, hc2,
    mul_one, one_mul]

/-- Total instantaneous handover rate `H_k^m = ∑_{n=1}^N H_k^{m-n}` out of tier `m` (Eq. (16)). -/
noncomputable def totalInstantaneousHandoverRate (m : Fin N) (v : ℝ) : ℝ :=
  ∑ n : Fin N, instantaneousHandoverRate M m n v

lemma totalInstantaneousHandoverRate_def (m : Fin N) (v : ℝ) :
    totalInstantaneousHandoverRate M m v = ∑ n : Fin N, instantaneousHandoverRate M m n v := rfl

/-- Average handover arrival rate `λ_h^{m-n}` from tier-`m` BSs to tier-`n` BSs in a region
of area `S` with UE density `f_u` and speed PDF `f_v` (Eq. (21)). -/
noncomputable def avgHandoverRateTier (m n : Fin N) (f_u S : ℝ) (f_v : ℝ → ℝ) : ℝ :=
  f_u * S * (∫ v in Ioi (0 : ℝ), v * f_v v) *
    (8 * M.lambda n * M.lambda m *
      ∫ R in Ioi (0 : ℝ),
        handoverInnerIntegral (R / distLowerBound M m n R) * (distLowerBound M m n R) ^ 2 *
          Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2))

lemma avgHandoverRateTier_def (m n : Fin N) (f_u S : ℝ) (f_v : ℝ → ℝ) :
    avgHandoverRateTier M m n f_u S f_v =
      f_u * S * (∫ v in Ioi (0 : ℝ), v * f_v v) *
        (8 * M.lambda n * M.lambda m *
          ∫ R in Ioi (0 : ℝ),
            handoverInnerIntegral (R / distLowerBound M m n R) * (distLowerBound M m n R) ^ 2 *
              Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2)) := rfl

/-- Repaired general unequal-`α` average handover arrival rate from tier-`m` BSs to tier-`n` BSs,
restoring the chain-rule factor `α_m / α_n` from Sections 7.1–7.2 (repaired Eq. (21)). -/
noncomputable def avgHandoverRateTierGeneral (m n : Fin N) (f_u S : ℝ) (f_v : ℝ → ℝ) : ℝ :=
  f_u * S * (∫ v in Ioi (0 : ℝ), v * f_v v) *
    (8 * M.lambda n * M.lambda m * (M.alpha m / M.alpha n) *
      ∫ R in Ioi (0 : ℝ),
        handoverInnerIntegral ((M.alpha n / M.alpha m) * (R / distLowerBound M m n R)) *
          (distLowerBound M m n R) ^ 2 *
          Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2))

lemma avgHandoverRateTierGeneral_def (m n : Fin N) (f_u S : ℝ) (f_v : ℝ → ℝ) :
    avgHandoverRateTierGeneral M m n f_u S f_v =
      f_u * S * (∫ v in Ioi (0 : ℝ), v * f_v v) *
        (8 * M.lambda n * M.lambda m * (M.alpha m / M.alpha n) *
          ∫ R in Ioi (0 : ℝ),
            handoverInnerIntegral ((M.alpha n / M.alpha m) * (R / distLowerBound M m n R)) *
              (distLowerBound M m n R) ^ 2 *
              Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2)) := rfl

/-- When `M.alpha m = M.alpha n`, `avgHandoverRateTierGeneral` coincides with
`avgHandoverRateTier`. -/
lemma avgHandoverRateTierGeneral_eq_of_alpha_eq (m n : Fin N) (f_u S : ℝ) (f_v : ℝ → ℝ)
    (hα : M.alpha m = M.alpha n) :
    avgHandoverRateTierGeneral M m n f_u S f_v = avgHandoverRateTier M m n f_u S f_v := by
  have hc1 : M.alpha m / M.alpha n = 1 := by rw [hα, div_self (M.alpha_ne_zero n)]
  have hc2 : M.alpha n / M.alpha m = 1 := by rw [hα, div_self (M.alpha_ne_zero n)]
  simp only [avgHandoverRateTierGeneral_def, avgHandoverRateTier_def, hc1, hc2, mul_one, one_mul]

/-- Total average handover arrival rate `λ_h = ∑_{m=1}^N ∑_{n=1}^N λ_h^{m-n}` (Eq. (20)). -/
noncomputable def totalAvgHandoverRate (f_u S : ℝ) (f_v : ℝ → ℝ) : ℝ :=
  ∑ m : Fin N, ∑ n : Fin N, avgHandoverRateTier M m n f_u S f_v

lemma totalAvgHandoverRate_def (f_u S : ℝ) (f_v : ℝ → ℝ) :
    totalAvgHandoverRate M f_u S f_v =
      ∑ m : Fin N, ∑ n : Fin N, avgHandoverRateTier M m n f_u S f_v := rfl

/-- Probability density function `f(T_r^m)` of the residence time `T_r^m` in a tier-`m` BS
for a UE moving at constant speed `v`, expressed via `ProbabilityTheory.exponentialPDFReal`
(Eq. (26)). -/
noncomputable def residenceTimePDF (m : Fin N) (v t : ℝ) : ℝ :=
  exponentialPDFReal (totalInstantaneousHandoverRate M m v / tierAssocProb M m) t

lemma residenceTimePDF_def (m : Fin N) (v t : ℝ) :
    residenceTimePDF M m v t =
      exponentialPDFReal (totalInstantaneousHandoverRate M m v / tierAssocProb M m) t := rfl

/-- Average handover arrival rate `λ_h^{m-n}({f_{m,u}})` when UEs have tier-dependent spatial
densities `f_tier_u : Fin N → ℝ` (Eq. (30)). -/
noncomputable def heteroDensityHandoverRateTier
    (m n : Fin N) (f_tier_u : Fin N → ℝ) (S : ℝ) (f_v : ℝ → ℝ) : ℝ :=
  avgHandoverRateTier M m n (f_tier_u m) S f_v

lemma heteroDensityHandoverRateTier_def
    (m n : Fin N) (f_tier_u : Fin N → ℝ) (S : ℝ) (f_v : ℝ → ℝ) :
    heteroDensityHandoverRateTier M m n f_tier_u S f_v =
      avgHandoverRateTier M m n (f_tier_u m) S f_v := rfl

/-- Total average handover arrival rate `λ_h({f_{m,u}})` for tier-dependent UE densities
(Eq. (30)). -/
noncomputable def heteroDensityTotalHandoverRate
    (f_tier_u : Fin N → ℝ) (S : ℝ) (f_v : ℝ → ℝ) : ℝ :=
  ∑ m : Fin N, ∑ n : Fin N, heteroDensityHandoverRateTier M m n f_tier_u S f_v

lemma heteroDensityTotalHandoverRate_def
    (f_tier_u : Fin N → ℝ) (S : ℝ) (f_v : ℝ → ℝ) :
    heteroDensityTotalHandoverRate M f_tier_u S f_v =
      ∑ m : Fin N, ∑ n : Fin N, heteroDensityHandoverRateTier M m n f_tier_u S f_v := rfl

/-- Average handover arrival rate `λ_h^{m-n}({f_{m,v}})` when UEs have tier-dependent speed
distributions `f_tier_v : Fin N → ℝ → ℝ` (Eq. (31)). -/
noncomputable def heteroVelocityHandoverRateTier
    (m n : Fin N) (f_u S : ℝ) (f_tier_v : Fin N → ℝ → ℝ) : ℝ :=
  avgHandoverRateTier M m n f_u S (f_tier_v m)

lemma heteroVelocityHandoverRateTier_def
    (m n : Fin N) (f_u S : ℝ) (f_tier_v : Fin N → ℝ → ℝ) :
    heteroVelocityHandoverRateTier M m n f_u S f_tier_v =
      avgHandoverRateTier M m n f_u S (f_tier_v m) := rfl

/-- Total average handover arrival rate `λ_h({f_{m,v}})` for tier-dependent walking models
(Eq. (31)). -/
noncomputable def heteroVelocityTotalHandoverRate
    (f_u S : ℝ) (f_tier_v : Fin N → ℝ → ℝ) : ℝ :=
  ∑ m : Fin N, ∑ n : Fin N, heteroVelocityHandoverRateTier M m n f_u S f_tier_v

lemma heteroVelocityTotalHandoverRate_def
    (f_u S : ℝ) (f_tier_v : Fin N → ℝ → ℝ) :
    heteroVelocityTotalHandoverRate M f_u S f_tier_v =
      ∑ m : Fin N, ∑ n : Fin N, heteroVelocityHandoverRateTier M m n f_u S f_tier_v := rfl

end HandoverRates

end Papers.arxiv_1501_01450
