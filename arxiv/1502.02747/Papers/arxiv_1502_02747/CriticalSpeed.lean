module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, David W. Casbeer, Meir
   Pachter, "Active Target Defense Differential Game with a Fast Defender", arXiv:1502.02747 (v1),
   https://arxiv.org/abs/1502.02747. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Euclidean.ApolloniusSphere
public import Papers.arxiv_1502_02747.Kinematics

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Active Target Defense Differential Game: Critical Speed Ratio for Target Survival

This module formalizes the geometric survival analysis and critical Target-to-Attacker speed ratio
for the three-agent Target–Attacker–Defender pursuit-evasion differential game with a fast Defender
(`γ = V_A / V_D < 1`) under standard Lean axioms on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanGeometry.Sphere`:

* **Symmetric `AD` Cartesian frame and `DA` Apollonius circle**: Attacker-to-Defender speed ratio
  `speedRatioGamma` (`γ = 1 / β = V_A / V_D`), planar agent positions `attackerPos`,
  `defenderPos`, and `targetPos`, `DA` Apollonius circle abscissa `daApolloniusAbscissa`, center
  `daApolloniusCenter`, radius `daApolloniusRadius`, and sphere `daApolloniusCircle`, together with
  exact bridges to `EuclideanGeometry.apolloniusSphere`, interior/boundary/exterior
  distance-ratio and travel-time characterizations, and strict separation of the Attacker and
  Defender anchors.
* **`AT` Apollonius circle and collinear center geometry**: initial separations `atInitialDist` and
  `dtInitialDist`, the `AT` Apollonius sphere `atApolloniusCircle` with center `atApolloniusCenter`
  and radius `atApolloniusRadius`, explicit coordinate formulas, collinearity of `A`, `T`, and `O`,
  Cartesian line equation when `x_A ≠ x_T`, and displacement distance from `T` to `O`.
* **Critical speed ratio, quartic-to-quadratic reduction, and Target escape**: the critical speed
  ratio `criticalSpeedRatio`, Euclidean distance reformulation, sign and range trichotomy relative
  to the `DA` Apollonius circle (`0 < ᾱ < 1` for every interior Target `T ≠ A`), exact
  factorization of `criticalSpeedQuartic` into `criticalSpeedQuadratic` and `α ^ 2 - 1`,
  internal-tangency equivalences (`r_O = r_A - q` and `r_O < r_A` at `α = ᾱ`), and sharp
  circle-disk, circle-circle, and strict Target-escape characterizations via
  `EuclideanGeometry.exists_dist_eq_and_dist_le_iff` and
  `EuclideanGeometry.exists_dist_eq_and_dist_lt_iff`.
* **Collinear specialization, horizontal diameter endpoints, and benchmark witnesses**: the
  collinear formula `collinearCriticalSpeedFormula` on the segment `-x_A ≤ x_T ≤ x_A`, the
  `x_A ≤ x_T` branch `criticalSpeedRatio_of_le`, horizontal diameter threshold formulas at
  `a - r_A` and `a + r_A`, a rational counterexample on `x_T > x_A` inside `daApolloniusCircle`,
  and an off-axis two-dimensional Heron-triangle benchmark witness.

## Main declarations

* `Papers.«arxiv-1502.02747».speedRatioGamma`, `Papers.«arxiv-1502.02747».attackerPos`,
  `Papers.«arxiv-1502.02747».defenderPos`, `Papers.«arxiv-1502.02747».targetPos`,
  `Papers.«arxiv-1502.02747».daApolloniusAbscissa`, `Papers.«arxiv-1502.02747».daApolloniusCenter`,
  `Papers.«arxiv-1502.02747».daApolloniusRadius`, `Papers.«arxiv-1502.02747».daApolloniusCircle`.
* `Papers.«arxiv-1502.02747».atInitialDist`, `Papers.«arxiv-1502.02747».dtInitialDist`,
  `Papers.«arxiv-1502.02747».atApolloniusCircle`, `Papers.«arxiv-1502.02747».atApolloniusCenter`,
  `Papers.«arxiv-1502.02747».atApolloniusRadius`,
  `Papers.«arxiv-1502.02747».collinear_attackerPos_targetPos_atApolloniusCenter`.
* `Papers.«arxiv-1502.02747».criticalSpeedRatio`, `Papers.«arxiv-1502.02747».criticalSpeedQuartic`,
  `Papers.«arxiv-1502.02747».criticalSpeedQuadratic`,
  `Papers.«arxiv-1502.02747».criticalSpeedQuartic_eq_mul_quadratic`,
  `Papers.«arxiv-1502.02747».internal_tangency_sq_iff_quadratic_eq_zero`,
  `Papers.«arxiv-1502.02747».internal_tangency_iff_eq_criticalSpeedRatio`,
  `Papers.«arxiv-1502.02747».exists_interception_dist_le_iff_criticalSpeedRatio_le`,
  `Papers.«arxiv-1502.02747».exists_interception_dist_lt_iff_criticalSpeedRatio_lt`.
* `Papers.«arxiv-1502.02747».collinearCriticalSpeedFormula`,
  `Papers.«arxiv-1502.02747».criticalSpeedRatio_of_mem_Icc`,
  `Papers.«arxiv-1502.02747».criticalSpeedRatio_zero_eq_collinearFormula_iff`,
  `Papers.«arxiv-1502.02747».criticalSpeedRatio_of_le`,
  `Papers.«arxiv-1502.02747».collinearCriticalSpeedFormula_counterexample`.

## Source correspondence

* `arXiv:1502.02747v1`, Section IV (`\label{sec:Minspeed}`, lines 265–289), `\label{eq:a}` and
  `\label{eq:rA}`: `speedRatioGamma`, `attackerPos`, `defenderPos`, `targetPos`,
  `daApolloniusAbscissa`, `daApolloniusCenter`, `daApolloniusRadius`, `daApolloniusCircle`,
  `daApolloniusCircle_center`, `daApolloniusCircle_radius`, `mem_daApolloniusCircle_iff`,
  `mem_daApolloniusCircle_iff_coords`, `dist_lt_daApolloniusRadius_iff`,
  `daApolloniusRadius_lt_dist_iff`, `attackerPos_mem_ball_daApollonius`,
  `defenderPos_outside_daApollonius`.
* `arXiv:1502.02747v1`, Section IV, Proposition 2 proof geometry (lines 290–327, `d` display and
  `\label{eq:circCenter}`): `atInitialDist`, `dtInitialDist`, `atApolloniusCircle`,
  `atApolloniusCenter`, `atApolloniusRadius`, `atApolloniusCenter_eq_toLp`,
  `atApolloniusRadius_eq`, `collinear_attackerPos_targetPos_atApolloniusCenter`,
  `atApolloniusCenter_line_eq`, `dist_targetPos_atApolloniusCenter`.
* `arXiv:1502.02747v1`, Section IV, Proposition 2 (`\label{eq:alphasol}`, `\label{eq:rOrA}`,
  `\label{eq:alpb1}`, and quartic/quadratic displays on lines 328–358): `criticalSpeedRatio`,
  `criticalSpeedRatio_eq_dist`, `criticalSpeedRatio_pos_iff`, `criticalSpeedRatio_eq_zero_iff`,
  `criticalSpeedRatio_neg_iff`, `criticalSpeedRatio_lt_one_iff`, `criticalSpeedQuartic`,
  `criticalSpeedQuadratic`, `criticalSpeedQuartic_eq_mul_quadratic`,
  `internal_tangency_sq_iff_quadratic_eq_zero`, `existsUnique_pos_root_criticalSpeedQuadratic`,
  `atApolloniusRadius_lt_daApolloniusRadius_at_criticalSpeedRatio`,
  `internal_tangency_iff_eq_criticalSpeedRatio`,
  `exists_interception_dist_le_iff_criticalSpeedRatio_le`,
  `exists_interception_mem_atApolloniusCircle_iff_criticalSpeedRatio_le`,
  `exists_interception_dist_lt_iff_criticalSpeedRatio_lt`.
* `arXiv:1502.02747v1`, Section IV, collinear specialization (`\label{eq:alpb2}` and lines
  360–373): `collinearCriticalSpeedFormula`, `criticalSpeedRatio_of_mem_Icc`,
  `criticalSpeedRatio_zero_eq_collinearFormula_iff`, `criticalSpeedRatio_of_le`,
  `daApolloniusAbscissa_sub_radius`, `collinearCriticalSpeedFormula_eq_zero_iff`,
  `criticalSpeedRatio_zero_eq_zero_iff`, `collinearCriticalSpeedFormula_counterexample`.

## Formalization Notes

* In `arXiv:1502.02747v1`, Section IV, Equation (37) (line 362), specializing Equation (31) to
  `y_T = 0` writes `(x_A (γ - 1) + x_T (γ + 1)) / (2 γ x_A)` without restricting `x_T` to
  `[-x_A, x_A]`. Because `√((x_A - x_T)^2) = |x_A - x_T|`, this expression agrees with
  Equation (31) if and only if `-x_A ≤ x_T ≤ x_A` (`criticalSpeedRatio_of_mem_Icc`,
  `criticalSpeedRatio_zero_eq_collinearFormula_iff`). When a collinear Target lies inside the `DA`
  Apollonius circle to the right of the Attacker (`x_A < x_T < a + r_A`), `|x_A - x_T| = x_T - x_A`
  and Equation (31) simplifies instead to `(x_A (γ + 1) + x_T (γ - 1)) / (2 γ x_A)`
  (`criticalSpeedRatio_of_le`); for example, at `x_A = 4`, `γ = 4 / 5`, `x_T = 6`, `y_T = 0`, the
  Target lies strictly inside `daApolloniusCircle` with critical speed ratio `15 / 16 < 1`, whereas
  Equation (37) evaluates to `25 / 16 > 1` (`collinearCriticalSpeedFormula_counterexample`).
-/

public section

open scoped Affine EuclideanSpace

namespace Papers.arxiv_1502_02747

/-! ### Section 1: Symmetric `AD` Cartesian Frame and `DA` Apollonius Circle -/

/-- Attacker-to-Defender speed ratio `γ = V_A / V_D`. -/
noncomputable def speedRatioGamma (V_A V_D : ℝ) : ℝ := V_A / V_D

@[simp, grind =]
theorem speedRatioGamma_def (V_A V_D : ℝ) : speedRatioGamma V_A V_D = V_A / V_D := by rfl

/-- Reciprocal relation `γ = β⁻¹` between `speedRatioGamma` and `speedRatioBeta`. -/
theorem speedRatioGamma_eq_inv_speedRatioBeta (V_A V_D : ℝ) :
    speedRatioGamma V_A V_D = (speedRatioBeta V_D V_A)⁻¹ := by
  rw [speedRatioGamma_def, speedRatioBeta_def, inv_div]

/-- Quotient reciprocal relation `γ = 1 / β` between `speedRatioGamma` and `speedRatioBeta`. -/
theorem speedRatioGamma_eq_one_div_speedRatioBeta (V_A V_D : ℝ) :
    speedRatioGamma V_A V_D = 1 / speedRatioBeta V_D V_A := by
  rw [speedRatioGamma_def, speedRatioBeta_def, one_div_div]

/-- Product identity `γ * β = 1` for nonzero Attacker and Defender speeds. -/
theorem speedRatioGamma_mul_speedRatioBeta {V_A V_D : ℝ} (hVA : V_A ≠ 0) (hVD : V_D ≠ 0) :
    speedRatioGamma V_A V_D * speedRatioBeta V_D V_A = 1 := by
  rw [speedRatioGamma_def, speedRatioBeta_def]
  field_simp [hVA, hVD]

/-- Clearing the Defender speed in `speedRatioGamma`. -/
theorem speedRatioGamma_mul_cancel {V_A V_D : ℝ} (hVD : V_D ≠ 0) :
    speedRatioGamma V_A V_D * V_D = V_A :=
  div_mul_cancel₀ V_A hVD

/-- Strict positivity of `speedRatioGamma` for positive speeds. -/
theorem speedRatioGamma_pos {V_A V_D : ℝ} (hVA : 0 < V_A) (hVD : 0 < V_D) :
    0 < speedRatioGamma V_A V_D :=
  div_pos hVA hVD

/-- Fast-Defender characterization `γ < 1 ↔ V_A < V_D` when `0 < V_D`. -/
theorem speedRatioGamma_lt_one_iff {V_A V_D : ℝ} (hVD : 0 < V_D) :
    speedRatioGamma V_A V_D < 1 ↔ V_A < V_D :=
  div_lt_one hVD

/-- Equivalence `γ < 1 ↔ 1 < β` between fast-Defender speed ratio conditions. -/
theorem speedRatioGamma_lt_one_iff_one_lt_speedRatioBeta {V_A V_D : ℝ}
    (hVA : 0 < V_A) (hVD : 0 < V_D) :
    speedRatioGamma V_A V_D < 1 ↔ 1 < speedRatioBeta V_D V_A := by
  rw [speedRatioGamma_lt_one_iff hVD, one_lt_speedRatioBeta_iff hVA]

/-- Product `α * γ = V_T / V_D` when `V_A ≠ 0`. -/
theorem speedRatioAlpha_mul_speedRatioGamma {V_T V_A V_D : ℝ} (hVA : V_A ≠ 0) :
    speedRatioAlpha V_T V_A * speedRatioGamma V_A V_D = V_T / V_D := by
  rw [speedRatioAlpha_def, speedRatioGamma_def]
  field_simp [hVA]

/-- Planar position `A = (x_A, 0)` of the Attacker in the symmetric `AD` Cartesian frame. -/
noncomputable def attackerPos (x_A : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x_A, 0]

theorem attackerPos_def (x_A : ℝ) : attackerPos x_A = WithLp.toLp 2 ![x_A, 0] := by rfl

@[simp, grind =] theorem attackerPos_zero (x_A : ℝ) : attackerPos x_A 0 = x_A := by rfl
@[simp, grind =] theorem attackerPos_one (x_A : ℝ) : attackerPos x_A 1 = 0 := by rfl

/-- Planar position `D = (-x_A, 0)` of the Defender in the symmetric `AD` Cartesian frame. -/
noncomputable def defenderPos (x_A : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x_A, 0]

theorem defenderPos_def (x_A : ℝ) : defenderPos x_A = WithLp.toLp 2 ![-x_A, 0] := by rfl

@[simp, grind =] theorem defenderPos_zero (x_A : ℝ) : defenderPos x_A 0 = -x_A := by rfl
@[simp, grind =] theorem defenderPos_one (x_A : ℝ) : defenderPos x_A 1 = 0 := by rfl

/-- Planar position `T = (x_T, y_T)` of the Target in the symmetric `AD` Cartesian frame. -/
noncomputable def targetPos (x_T y_T : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x_T, y_T]

theorem targetPos_def (x_T y_T : ℝ) : targetPos x_T y_T = WithLp.toLp 2 ![x_T, y_T] := by rfl

@[simp, grind =] theorem targetPos_zero (x_T y_T : ℝ) : targetPos x_T y_T 0 = x_T := by rfl
@[simp, grind =] theorem targetPos_one (x_T y_T : ℝ) : targetPos x_T y_T 1 = y_T := by rfl

/-- The origin of the symmetric `AD` frame is the midpoint of `attackerPos x_A` and
`defenderPos x_A`. -/
@[simp]
theorem midpoint_attackerPos_defenderPos (x_A : ℝ) :
    midpoint ℝ (attackerPos x_A) (defenderPos x_A) = 0 := by
  ext i
  rw [midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply]
  fin_cases i <;> simp

/-- Euclidean distance `2 * |x_A|` between `attackerPos x_A` and `defenderPos x_A`. -/
theorem dist_attackerPos_defenderPos (x_A : ℝ) :
    dist (attackerPos x_A) (defenderPos x_A) = 2 * |x_A| := by
  rw [attackerPos_def, defenderPos_def]
  exact EuclideanGeometry.dist_symm_xAxis x_A

/-- Euclidean distance `2 * x_A` between `attackerPos x_A` and `defenderPos x_A` for `0 ≤ x_A`. -/
theorem dist_attackerPos_defenderPos_of_nonneg {x_A : ℝ} (hxA : 0 ≤ x_A) :
    dist (attackerPos x_A) (defenderPos x_A) = 2 * x_A := by
  rw [dist_attackerPos_defenderPos, abs_of_nonneg hxA]

/-- For `x_A ≠ 0`, the Attacker and Defender positions are distinct. -/
theorem attackerPos_ne_defenderPos {x_A : ℝ} (hxA : x_A ≠ 0) :
    attackerPos x_A ≠ defenderPos x_A := by
  intro h
  have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  simp only [attackerPos_zero, defenderPos_zero] at h0
  exact hxA (by linarith)

/-- Coordinate characterization of `targetPos x_T y_T = attackerPos x_A`. -/
theorem targetPos_eq_attackerPos_iff (x_A x_T y_T : ℝ) :
    targetPos x_T y_T = attackerPos x_A ↔ x_T = x_A ∧ y_T = 0 := by
  refine ⟨fun h ↦ ⟨by simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h,
    by simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [targetPos_def, attackerPos_def]

/-- Horizontal center coordinate `a = ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A` of the `DA` Apollonius
circle. -/
noncomputable def daApolloniusAbscissa (x_A γ : ℝ) : ℝ :=
  ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A

theorem daApolloniusAbscissa_def (x_A γ : ℝ) :
    daApolloniusAbscissa x_A γ = ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A := by rfl

/-- Planar center `(a, 0)` of the `DA` Apollonius circle. -/
noncomputable def daApolloniusCenter (x_A γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![daApolloniusAbscissa x_A γ, 0]

theorem daApolloniusCenter_def (x_A γ : ℝ) :
    daApolloniusCenter x_A γ = WithLp.toLp 2 ![daApolloniusAbscissa x_A γ, 0] := by rfl

@[simp, grind =]
theorem daApolloniusCenter_zero (x_A γ : ℝ) :
    daApolloniusCenter x_A γ 0 = daApolloniusAbscissa x_A γ := by rfl

@[simp, grind =]
theorem daApolloniusCenter_one (x_A γ : ℝ) : daApolloniusCenter x_A γ 1 = 0 := by rfl

/-- Radius `r_A = (2 * γ / (1 - γ ^ 2)) * x_A` of the `DA` Apollonius circle. -/
noncomputable def daApolloniusRadius (x_A γ : ℝ) : ℝ :=
  (2 * γ / (1 - γ ^ 2)) * x_A

theorem daApolloniusRadius_def (x_A γ : ℝ) :
    daApolloniusRadius x_A γ = (2 * γ / (1 - γ ^ 2)) * x_A := by rfl

/-- The `DA` Apollonius circle in `EuclideanSpace ℝ (Fin 2)` anchored at `attackerPos x_A` and
`defenderPos x_A` with speed ratio `γ`. -/
noncomputable def daApolloniusCircle (x_A γ : ℝ) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.apolloniusSphere (attackerPos x_A) (defenderPos x_A) γ

theorem daApolloniusCircle_def (x_A γ : ℝ) :
    daApolloniusCircle x_A γ =
      EuclideanGeometry.apolloniusSphere (attackerPos x_A) (defenderPos x_A) γ := by rfl

/-- Nonnegativity of `daApolloniusRadius` when `0 ≤ x_A`, `0 ≤ γ`, and `γ < 1`. -/
theorem daApolloniusRadius_nonneg {x_A γ : ℝ} (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    0 ≤ daApolloniusRadius x_A γ := by
  have h1 : 0 < 1 - γ ^ 2 := by nlinarith
  rw [daApolloniusRadius_def]
  positivity

/-- Strict positivity of `daApolloniusRadius` when `0 < x_A`, `0 < γ`, and `γ < 1`. -/
theorem daApolloniusRadius_pos {x_A γ : ℝ} (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < daApolloniusRadius x_A γ := by
  have h1 : 0 < 1 - γ ^ 2 := by nlinarith
  rw [daApolloniusRadius_def]
  positivity

/-- Strict positivity of `daApolloniusAbscissa` when `0 < x_A`, `0 ≤ γ`, and `γ < 1`. -/
theorem daApolloniusAbscissa_pos {x_A γ : ℝ} (hxA : 0 < x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    0 < daApolloniusAbscissa x_A γ := by
  have h1 : 0 < 1 - γ ^ 2 := by nlinarith
  rw [daApolloniusAbscissa_def]
  positivity

/-- Power-of-origin identity `a ^ 2 - r_A ^ 2 = x_A ^ 2` for `γ ^ 2 ≠ 1`. -/
theorem daApolloniusAbscissa_sq_sub_radius_sq (x_A : ℝ) {γ : ℝ} (hγ : γ ^ 2 ≠ 1) :
    daApolloniusAbscissa x_A γ ^ 2 - daApolloniusRadius x_A γ ^ 2 = x_A ^ 2 := by
  have h1 : 1 - γ ^ 2 ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [daApolloniusAbscissa_def, daApolloniusRadius_def]
  field_simp [h1]
  ring

/-- Bridge from `(daApolloniusCircle x_A γ).center` to `daApolloniusCenter x_A γ` when
`γ ^ 2 ≠ 1`. -/
theorem daApolloniusCircle_center_of_sq_ne_one (x_A : ℝ) {γ : ℝ} (hγ : γ ^ 2 ≠ 1) :
    (daApolloniusCircle x_A γ).center = daApolloniusCenter x_A γ := by
  rw [daApolloniusCircle_def, EuclideanGeometry.apolloniusSphere_center, attackerPos_def,
    defenderPos_def, EuclideanGeometry.apolloniusCenter_symm_xAxis x_A hγ,
    daApolloniusCenter_def, daApolloniusAbscissa_def]

/-- Bridge from `(daApolloniusCircle x_A γ).center` to `daApolloniusCenter x_A γ` when `0 ≤ γ` and
`γ < 1`. -/
theorem daApolloniusCircle_center (x_A : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (daApolloniusCircle x_A γ).center = daApolloniusCenter x_A γ :=
  daApolloniusCircle_center_of_sq_ne_one x_A (by nlinarith)

/-- Bridge from `(daApolloniusCircle x_A γ).radius` to `daApolloniusRadius x_A γ` when `0 ≤ x_A`,
`0 ≤ γ`, and `γ < 1`. -/
theorem daApolloniusCircle_radius {x_A γ : ℝ} (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (daApolloniusCircle x_A γ).radius = daApolloniusRadius x_A γ := by
  rw [daApolloniusCircle_def, EuclideanGeometry.apolloniusSphere_radius, attackerPos_def,
    defenderPos_def, EuclideanGeometry.apolloniusRadius_symm_xAxis hxA hγ0 hγ1,
    daApolloniusRadius_def]

/-- Distance-ratio characterization of membership in `daApolloniusCircle x_A γ` for `0 ≤ γ` and
`γ < 1`. -/
theorem mem_daApolloniusCircle_iff {p : EuclideanSpace ℝ (Fin 2)} {x_A γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    p ∈ daApolloniusCircle x_A γ ↔ dist p (attackerPos x_A) = γ * dist p (defenderPos x_A) := by
  rw [daApolloniusCircle_def]
  exact EuclideanGeometry.mem_apolloniusSphere_iff
    (V := EuclideanSpace ℝ (Fin 2)) hγ0 hγ1.ne

private lemma dist_sq_fin_two (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Cartesian equation `(a - p 0) ^ 2 + p 1 ^ 2 = r_A ^ 2` for membership in
`daApolloniusCircle x_A γ` when `0 ≤ x_A`, `0 ≤ γ`, and `γ < 1`. -/
theorem mem_daApolloniusCircle_iff_coords {p : EuclideanSpace ℝ (Fin 2)} {x_A γ : ℝ}
    (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    p ∈ daApolloniusCircle x_A γ ↔
      (daApolloniusAbscissa x_A γ - p 0) ^ 2 + p 1 ^ 2 = daApolloniusRadius x_A γ ^ 2 := by
  have hr : 0 ≤ daApolloniusRadius x_A γ := daApolloniusRadius_nonneg hxA hγ0 hγ1
  change dist p (daApolloniusCircle x_A γ).center = (daApolloniusCircle x_A γ).radius ↔ _
  rw [daApolloniusCircle_center x_A hγ0 hγ1, daApolloniusCircle_radius hxA hγ0 hγ1,
    ← sq_eq_sq₀ dist_nonneg hr, dist_sq_fin_two]
  simp only [daApolloniusCenter_zero, daApolloniusCenter_one, sub_zero]
  have hsub : (p 0 - daApolloniusAbscissa x_A γ) ^ 2 = (daApolloniusAbscissa x_A γ - p 0) ^ 2 := by
    ring
  rw [hsub]

/-- Open-disk characterization for `daApolloniusCircle`: `p` lies strictly inside the `DA`
Apollonius circle if and only if `dist p A < γ * dist p D`. -/
theorem dist_lt_daApolloniusRadius_iff {p : EuclideanSpace ℝ (Fin 2)} {x_A γ : ℝ}
    (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    dist p (daApolloniusCenter x_A γ) < daApolloniusRadius x_A γ ↔
      dist p (attackerPos x_A) < γ * dist p (defenderPos x_A) := by
  rw [← daApolloniusCircle_center x_A hγ0 hγ1, ← daApolloniusCircle_radius hxA hγ0 hγ1,
    daApolloniusCircle_def, EuclideanGeometry.apolloniusSphere_center,
    EuclideanGeometry.apolloniusSphere_radius]
  exact EuclideanGeometry.dist_lt_apolloniusRadius_iff
    (V := EuclideanSpace ℝ (Fin 2)) hγ0 hγ1

/-- Set-membership form of `dist_lt_daApolloniusRadius_iff` on `Metric.ball`. -/
theorem mem_ball_daApollonius_iff {p : EuclideanSpace ℝ (Fin 2)} {x_A γ : ℝ}
    (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    p ∈ Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ) ↔
      dist p (attackerPos x_A) < γ * dist p (defenderPos x_A) := by
  rw [Metric.mem_ball, dist_lt_daApolloniusRadius_iff hxA hγ0 hγ1]

/-- Closed-disk characterization for `daApolloniusCircle`: `dist p c_DA ≤ r_A` holds if and only if
`dist p A ≤ γ * dist p D`. -/
theorem dist_le_daApolloniusRadius_iff {p : EuclideanSpace ℝ (Fin 2)} {x_A γ : ℝ}
    (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    dist p (daApolloniusCenter x_A γ) ≤ daApolloniusRadius x_A γ ↔
      dist p (attackerPos x_A) ≤ γ * dist p (defenderPos x_A) := by
  rw [← daApolloniusCircle_center x_A hγ0 hγ1, ← daApolloniusCircle_radius hxA hγ0 hγ1,
    daApolloniusCircle_def, EuclideanGeometry.apolloniusSphere_center,
    EuclideanGeometry.apolloniusSphere_radius]
  exact EuclideanGeometry.dist_le_apolloniusRadius_iff
    (V := EuclideanSpace ℝ (Fin 2)) hγ0 hγ1

/-- Exterior characterization for `daApolloniusCircle`: `p` lies strictly outside the closed `DA`
Apollonius disk if and only if `γ * dist p D < dist p A`. -/
theorem daApolloniusRadius_lt_dist_iff {p : EuclideanSpace ℝ (Fin 2)} {x_A γ : ℝ}
    (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    daApolloniusRadius x_A γ < dist p (daApolloniusCenter x_A γ) ↔
      γ * dist p (defenderPos x_A) < dist p (attackerPos x_A) := by
  rw [← daApolloniusCircle_center x_A hγ0 hγ1, ← daApolloniusCircle_radius hxA hγ0 hγ1,
    daApolloniusCircle_def, EuclideanGeometry.apolloniusSphere_center,
    EuclideanGeometry.apolloniusSphere_radius]
  exact EuclideanGeometry.apolloniusRadius_lt_dist_iff
    (V := EuclideanSpace ℝ (Fin 2)) hγ0 hγ1

/-- Travel-time characterization of the open `DA` Apollonius disk: for `0 < V_A < V_D` and
`0 ≤ x_A`, the Attacker's minimum travel time `dist p A / V_A` to `p` is strictly less than the
Defender's minimum travel time `dist p D / V_D` if and only if `p` lies strictly inside `C_DA`. -/
theorem mem_ball_daApollonius_iff_travelTime_lt {p : EuclideanSpace ℝ (Fin 2)}
    {x_A V_A V_D : ℝ} (hxA : 0 ≤ x_A) (hVA : 0 < V_A) (hVD : 0 < V_D) (hfast : V_A < V_D) :
    p ∈ Metric.ball (daApolloniusCenter x_A (speedRatioGamma V_A V_D))
        (daApolloniusRadius x_A (speedRatioGamma V_A V_D)) ↔
      dist p (attackerPos x_A) / V_A < dist p (defenderPos x_A) / V_D := by
  have hγ0 : 0 ≤ speedRatioGamma V_A V_D := (speedRatioGamma_pos hVA hVD).le
  have hγ1 : speedRatioGamma V_A V_D < 1 := (speedRatioGamma_lt_one_iff hVD).mpr hfast
  rw [mem_ball_daApollonius_iff hxA hγ0 hγ1, speedRatioGamma_def, div_lt_div_iff₀ hVA hVD,
    div_mul_eq_mul_div, lt_div_iff₀ hVD, mul_comm V_A]

/-- Travel-time characterization of the `DA` Apollonius exterior: for `0 < V_A < V_D` and
`0 ≤ x_A`, the Defender's minimum travel time `dist p D / V_D` to `p` is strictly less than the
Attacker's minimum travel time `dist p A / V_A` if and only if `p` lies strictly outside `C_DA`. -/
theorem outside_daApollonius_iff_travelTime_lt {p : EuclideanSpace ℝ (Fin 2)}
    {x_A V_A V_D : ℝ} (hxA : 0 ≤ x_A) (hVA : 0 < V_A) (hVD : 0 < V_D) (hfast : V_A < V_D) :
    daApolloniusRadius x_A (speedRatioGamma V_A V_D) <
        dist p (daApolloniusCenter x_A (speedRatioGamma V_A V_D)) ↔
      dist p (defenderPos x_A) / V_D < dist p (attackerPos x_A) / V_A := by
  have hγ0 : 0 ≤ speedRatioGamma V_A V_D := (speedRatioGamma_pos hVA hVD).le
  have hγ1 : speedRatioGamma V_A V_D < 1 := (speedRatioGamma_lt_one_iff hVD).mpr hfast
  rw [daApolloniusRadius_lt_dist_iff hxA hγ0 hγ1, speedRatioGamma_def, div_lt_div_iff₀ hVD hVA,
    div_mul_eq_mul_div, div_lt_iff₀ hVD, mul_comm V_A]

/-- For `0 < x_A` and `0 < γ < 1`, `attackerPos x_A` lies strictly inside the open `DA` Apollonius
disk. -/
theorem attackerPos_mem_ball_daApollonius {x_A γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    attackerPos x_A ∈ Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ) := by
  rw [mem_ball_daApollonius_iff hxA.le hγ0.le hγ1, dist_self]
  exact mul_pos hγ0 (dist_pos.mpr (attackerPos_ne_defenderPos hxA.ne'))

/-- For `0 < x_A` and `0 < γ < 1`, `defenderPos x_A` lies strictly outside the closed `DA`
Apollonius disk. -/
theorem defenderPos_outside_daApollonius {x_A γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    daApolloniusRadius x_A γ < dist (defenderPos x_A) (daApolloniusCenter x_A γ) := by
  rw [daApolloniusRadius_lt_dist_iff hxA.le hγ0.le hγ1, dist_self, mul_zero, dist_comm]
  exact dist_pos.mpr (attackerPos_ne_defenderPos hxA.ne')

/-! ### Section 2: `AT` Apollonius Circle and Collinear Center Geometry -/

/-- Initial Euclidean separation `d = √((x_A - x_T)^2 + y_T^2)` between the Attacker and Target. -/
noncomputable def atInitialDist (x_A x_T y_T : ℝ) : ℝ :=
  Real.sqrt ((x_A - x_T) ^ 2 + y_T ^ 2)

theorem atInitialDist_def (x_A x_T y_T : ℝ) :
    atInitialDist x_A x_T y_T = Real.sqrt ((x_A - x_T) ^ 2 + y_T ^ 2) := by rfl

/-- Initial Euclidean separation `√((x_A + x_T)^2 + y_T^2)` between the Defender and Target. -/
noncomputable def dtInitialDist (x_A x_T y_T : ℝ) : ℝ :=
  Real.sqrt ((x_A + x_T) ^ 2 + y_T ^ 2)

theorem dtInitialDist_def (x_A x_T y_T : ℝ) :
    dtInitialDist x_A x_T y_T = Real.sqrt ((x_A + x_T) ^ 2 + y_T ^ 2) := by rfl

/-- Nonnegativity of `atInitialDist`. -/
theorem atInitialDist_nonneg (x_A x_T y_T : ℝ) : 0 ≤ atInitialDist x_A x_T y_T := by
  rw [atInitialDist_def]
  exact Real.sqrt_nonneg _

/-- Nonnegativity of `dtInitialDist`. -/
theorem dtInitialDist_nonneg (x_A x_T y_T : ℝ) : 0 ≤ dtInitialDist x_A x_T y_T := by
  rw [dtInitialDist_def]
  exact Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_atInitialDist (x_A x_T y_T : ℝ) :
    atInitialDist x_A x_T y_T ^ 2 = (x_A - x_T) ^ 2 + y_T ^ 2 := by
  rw [atInitialDist_def]
  exact Real.sq_sqrt (by positivity)

@[simp, grind =]
theorem sq_dtInitialDist (x_A x_T y_T : ℝ) :
    dtInitialDist x_A x_T y_T ^ 2 = (x_A + x_T) ^ 2 + y_T ^ 2 := by
  rw [dtInitialDist_def]
  exact Real.sq_sqrt (by positivity)

/-- Exact identity `atInitialDist x_A x_T y_T = dist (targetPos x_T y_T) (attackerPos x_A)`. -/
theorem atInitialDist_eq_dist (x_A x_T y_T : ℝ) :
    atInitialDist x_A x_T y_T = dist (targetPos x_T y_T) (attackerPos x_A) := by
  refine (sq_eq_sq₀ (atInitialDist_nonneg x_A x_T y_T) dist_nonneg).mp ?_
  rw [sq_atInitialDist, dist_sq_fin_two]
  simp only [targetPos_zero, attackerPos_zero, targetPos_one, attackerPos_one, sub_zero]
  ring

/-- Exact identity `dtInitialDist x_A x_T y_T = dist (targetPos x_T y_T) (defenderPos x_A)`. -/
theorem dtInitialDist_eq_dist (x_A x_T y_T : ℝ) :
    dtInitialDist x_A x_T y_T = dist (targetPos x_T y_T) (defenderPos x_A) := by
  refine (sq_eq_sq₀ (dtInitialDist_nonneg x_A x_T y_T) dist_nonneg).mp ?_
  rw [sq_dtInitialDist, dist_sq_fin_two]
  simp only [targetPos_zero, defenderPos_zero, targetPos_one, defenderPos_one, sub_zero]
  ring

/-- Polarization identity `dtInitialDist ^ 2 - atInitialDist ^ 2 = 4 * x_A * x_T`. -/
theorem sq_dtInitialDist_sub_sq_atInitialDist (x_A x_T y_T : ℝ) :
    dtInitialDist x_A x_T y_T ^ 2 - atInitialDist x_A x_T y_T ^ 2 = 4 * x_A * x_T := by
  rw [sq_dtInitialDist, sq_atInitialDist]
  ring

/-- The `AT` Apollonius circle in `EuclideanSpace ℝ (Fin 2)` anchored at `targetPos x_T y_T` and
`attackerPos x_A` with Target-to-Attacker speed ratio `α`. -/
noncomputable def atApolloniusCircle (x_A x_T y_T α : ℝ) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.apolloniusSphere (targetPos x_T y_T) (attackerPos x_A) α

theorem atApolloniusCircle_def (x_A x_T y_T α : ℝ) :
    atApolloniusCircle x_A x_T y_T α =
      EuclideanGeometry.apolloniusSphere (targetPos x_T y_T) (attackerPos x_A) α := by rfl

/-- Center `O` of the `AT` Apollonius circle. -/
noncomputable def atApolloniusCenter (x_A x_T y_T α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.apolloniusCenter (targetPos x_T y_T) (attackerPos x_A) α

theorem atApolloniusCenter_def (x_A x_T y_T α : ℝ) :
    atApolloniusCenter x_A x_T y_T α =
      EuclideanGeometry.apolloniusCenter (targetPos x_T y_T) (attackerPos x_A) α := by rfl

/-- Radius `r_O` of the `AT` Apollonius circle. -/
noncomputable def atApolloniusRadius (x_A x_T y_T α : ℝ) : ℝ :=
  EuclideanGeometry.apolloniusRadius (targetPos x_T y_T) (attackerPos x_A) α

theorem atApolloniusRadius_def (x_A x_T y_T α : ℝ) :
    atApolloniusRadius x_A x_T y_T α =
      EuclideanGeometry.apolloniusRadius (targetPos x_T y_T) (attackerPos x_A) α := by rfl

@[simp, grind =]
theorem atApolloniusCircle_center (x_A x_T y_T α : ℝ) :
    (atApolloniusCircle x_A x_T y_T α).center = atApolloniusCenter x_A x_T y_T α := by
  rw [atApolloniusCircle_def, EuclideanGeometry.apolloniusSphere_center,
    atApolloniusCenter_def]

@[simp, grind =]
theorem atApolloniusCircle_radius (x_A x_T y_T α : ℝ) :
    (atApolloniusCircle x_A x_T y_T α).radius = atApolloniusRadius x_A x_T y_T α := by
  rw [atApolloniusCircle_def, EuclideanGeometry.apolloniusSphere_radius,
    atApolloniusRadius_def]

/-- First coordinate `x_O = (1 / (1 - α ^ 2)) * x_T - (α ^ 2 / (1 - α ^ 2)) * x_A` of
`atApolloniusCenter` when `α ^ 2 ≠ 1`. -/
theorem atApolloniusCenter_zero (x_A x_T y_T : ℝ) {α : ℝ} (hα : α ^ 2 ≠ 1) :
    atApolloniusCenter x_A x_T y_T α 0 =
      (1 / (1 - α ^ 2)) * x_T - (α ^ 2 / (1 - α ^ 2)) * x_A := by
  have h1 : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [atApolloniusCenter_def, EuclideanGeometry.apolloniusCenter_fin_two_zero _ _ hα,
    targetPos_zero, attackerPos_zero]
  field_simp [h1]

/-- Second coordinate `y_O = (1 / (1 - α ^ 2)) * y_T` of `atApolloniusCenter` when `α ^ 2 ≠ 1`. -/
theorem atApolloniusCenter_one (x_A x_T y_T : ℝ) {α : ℝ} (hα : α ^ 2 ≠ 1) :
    atApolloniusCenter x_A x_T y_T α 1 = (1 / (1 - α ^ 2)) * y_T := by
  have h1 : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [atApolloniusCenter_def, EuclideanGeometry.apolloniusCenter_fin_two_one _ _ hα,
    targetPos_one, attackerPos_one]
  field_simp [h1]
  ring

/-- Explicit planar vector formula for `atApolloniusCenter` when `α ^ 2 ≠ 1`. -/
theorem atApolloniusCenter_eq_toLp (x_A x_T y_T : ℝ) {α : ℝ} (hα : α ^ 2 ≠ 1) :
    atApolloniusCenter x_A x_T y_T α =
      WithLp.toLp 2 ![(1 / (1 - α ^ 2)) * x_T - (α ^ 2 / (1 - α ^ 2)) * x_A,
        (1 / (1 - α ^ 2)) * y_T] := by
  ext i
  fin_cases i
  · simpa using atApolloniusCenter_zero x_A x_T y_T hα
  · simpa using atApolloniusCenter_one x_A x_T y_T hα

/-- Radius formula `r_O = (α / (1 - α ^ 2)) * atInitialDist x_A x_T y_T` when `0 ≤ α` and
`α < 1`. -/
theorem atApolloniusRadius_eq (x_A x_T y_T : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    atApolloniusRadius x_A x_T y_T α = (α / (1 - α ^ 2)) * atInitialDist x_A x_T y_T := by
  rw [atApolloniusRadius_def,
    EuclideanGeometry.apolloniusRadius_of_nonneg_of_lt_one _ _ hα0 hα1,
    ← atInitialDist_eq_dist]

/-- Distance `(α ^ 2 / (1 - α ^ 2)) * d` from the initial Target position `T` to the center `O` of
the `AT` Apollonius circle when `α ^ 2 < 1`. -/
theorem dist_targetPos_atApolloniusCenter (x_A x_T y_T : ℝ) {α : ℝ} (hα : α ^ 2 < 1) :
    dist (targetPos x_T y_T) (atApolloniusCenter x_A x_T y_T α) =
      (α ^ 2 / (1 - α ^ 2)) * atInitialDist x_A x_T y_T := by
  rw [dist_comm, atApolloniusCenter_def,
    EuclideanGeometry.dist_apolloniusCenter_left_of_lt_one
      (V := EuclideanSpace ℝ (Fin 2)) _ _ hα,
    ← atInitialDist_eq_dist]

/-- The Attacker position `A`, the Target position `T`, and the center `O` of `atApolloniusCircle`
are collinear. -/
theorem collinear_attackerPos_targetPos_atApolloniusCenter (x_A x_T y_T α : ℝ) :
    Collinear ℝ ({attackerPos x_A, targetPos x_T y_T,
      (atApolloniusCircle x_A x_T y_T α).center} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [atApolloniusCircle_center, atApolloniusCenter_def]
  have hcol := EuclideanGeometry.collinear_pair_apolloniusCenter
    (targetPos x_T y_T) (attackerPos x_A) α
  refine hcol.subset ?_
  intro p hp
  rcases hp with rfl | rfl | rfl <;> simp

/-- Cartesian line equation satisfied by the center `O` of `atApolloniusCircle` when `x_A ≠ x_T` and
`α ^ 2 ≠ 1`: `y_O = -(y_T / (x_A - x_T)) * x_O + (x_A * y_T) / (x_A - x_T)`. -/
theorem atApolloniusCenter_line_eq {x_A x_T : ℝ} (y_T : ℝ) {α : ℝ}
    (hx : x_A ≠ x_T) (hα : α ^ 2 ≠ 1) :
    atApolloniusCenter x_A x_T y_T α 1 =
      -(y_T / (x_A - x_T)) * atApolloniusCenter x_A x_T y_T α 0 +
        (x_A * y_T) / (x_A - x_T) := by
  have hsub : x_A - x_T ≠ 0 := sub_ne_zero.mpr hx
  have h1 : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [atApolloniusCenter_zero x_A x_T y_T hα, atApolloniusCenter_one x_A x_T y_T hα]
  field_simp [hsub, h1]
  ring

/-- Distance-ratio characterization of membership in `atApolloniusCircle` for `0 ≤ α` and
`α < 1`. -/
theorem mem_atApolloniusCircle_iff {p : EuclideanSpace ℝ (Fin 2)} {x_A x_T y_T α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    p ∈ atApolloniusCircle x_A x_T y_T α ↔
      dist p (targetPos x_T y_T) = α * dist p (attackerPos x_A) := by
  rw [atApolloniusCircle_def]
  exact EuclideanGeometry.mem_apolloniusSphere_iff
    (V := EuclideanSpace ℝ (Fin 2)) hα0 hα1.ne

/-! ### Section 3: Critical Speed Ratio, Quartic-Quadratic Reduction, and Target Escape -/

/-- Critical Target-to-Attacker speed ratio
`ᾱ = (γ * √((x_A + x_T)^2 + y_T^2) - √((x_A - x_T)^2 + y_T^2)) / (2 * γ * x_A)`. -/
noncomputable def criticalSpeedRatio (x_A x_T y_T γ : ℝ) : ℝ :=
  (γ * Real.sqrt ((x_A + x_T) ^ 2 + y_T ^ 2) - Real.sqrt ((x_A - x_T) ^ 2 + y_T ^ 2)) /
    (2 * γ * x_A)

theorem criticalSpeedRatio_def (x_A x_T y_T γ : ℝ) :
    criticalSpeedRatio x_A x_T y_T γ =
      (γ * Real.sqrt ((x_A + x_T) ^ 2 + y_T ^ 2) - Real.sqrt ((x_A - x_T) ^ 2 + y_T ^ 2)) /
        (2 * γ * x_A) := by rfl

/-- Expression of `criticalSpeedRatio` in terms of `dtInitialDist` and `atInitialDist`. -/
theorem criticalSpeedRatio_eq_initialDist (x_A x_T y_T γ : ℝ) :
    criticalSpeedRatio x_A x_T y_T γ =
      (γ * dtInitialDist x_A x_T y_T - atInitialDist x_A x_T y_T) / (2 * γ * x_A) := by
  rw [criticalSpeedRatio_def, dtInitialDist_def, atInitialDist_def]

/-- Euclidean distance expression for `criticalSpeedRatio` in terms of `targetPos`, `defenderPos`,
and `attackerPos`. -/
theorem criticalSpeedRatio_eq_dist (x_A x_T y_T γ : ℝ) :
    criticalSpeedRatio x_A x_T y_T γ =
      (γ * dist (targetPos x_T y_T) (defenderPos x_A) -
        dist (targetPos x_T y_T) (attackerPos x_A)) / (2 * γ * x_A) := by
  rw [criticalSpeedRatio_eq_initialDist, dtInitialDist_eq_dist, atInitialDist_eq_dist]

/-- Sign characterization (`0 < ᾱ`): for `0 < x_A` and `0 < γ < 1`, `criticalSpeedRatio` is
strictly positive if and only if the Target starts strictly inside the open `DA` Apollonius disk. -/
theorem criticalSpeedRatio_pos_iff {x_A x_T y_T γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < criticalSpeedRatio x_A x_T y_T γ ↔
      targetPos x_T y_T ∈ Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ) := by
  have hden : 0 < 2 * γ * x_A := by positivity
  rw [criticalSpeedRatio_eq_dist, div_pos_iff_of_pos_right hden, sub_pos,
    mem_ball_daApollonius_iff hxA.le hγ0.le hγ1]

/-- Boundary characterization (`ᾱ = 0`): for `0 < x_A` and `0 < γ < 1`, `criticalSpeedRatio`
vanishes if and only if the Target starts on `daApolloniusCircle x_A γ`. -/
theorem criticalSpeedRatio_eq_zero_iff {x_A x_T y_T γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    criticalSpeedRatio x_A x_T y_T γ = 0 ↔ targetPos x_T y_T ∈ daApolloniusCircle x_A γ := by
  have hden : 2 * γ * x_A ≠ 0 := by positivity
  rw [criticalSpeedRatio_eq_dist, div_eq_zero_iff, or_iff_left hden, sub_eq_zero, eq_comm,
    mem_daApolloniusCircle_iff hγ0.le hγ1]

/-- Exterior characterization (`ᾱ < 0`): for `0 < x_A` and `0 < γ < 1`, `criticalSpeedRatio` is
strictly negative if and only if the Target starts strictly outside the closed `DA` Apollonius
disk. -/
theorem criticalSpeedRatio_neg_iff {x_A x_T y_T γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    criticalSpeedRatio x_A x_T y_T γ < 0 ↔
      daApolloniusRadius x_A γ < dist (targetPos x_T y_T) (daApolloniusCenter x_A γ) := by
  have hden : 0 < 2 * γ * x_A := by positivity
  rw [criticalSpeedRatio_eq_dist, div_neg_iff, daApolloniusRadius_lt_dist_iff hxA.le hγ0.le hγ1]
  refine ⟨fun h ↦ ?_, fun hlt ↦ Or.inr ⟨by linarith, hden⟩⟩
  rcases h with ⟨hfalse, _⟩ | ⟨hneg, _⟩ <;> linarith

/-- Universal upper bound `criticalSpeedRatio ≤ 1` for `0 < x_A` and `0 < γ ≤ 1`. -/
theorem criticalSpeedRatio_le_one {x_A x_T y_T γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    criticalSpeedRatio x_A x_T y_T γ ≤ 1 := by
  have hden : 0 < 2 * γ * x_A := by positivity
  rw [criticalSpeedRatio_eq_dist, div_le_one hden]
  have htri : dist (targetPos x_T y_T) (defenderPos x_A) ≤
      dist (targetPos x_T y_T) (attackerPos x_A) + 2 * x_A := by
    rw [← dist_attackerPos_defenderPos_of_nonneg hxA.le]
    exact dist_triangle _ _ _
  have hd_nonneg : 0 ≤ dist (targetPos x_T y_T) (attackerPos x_A) := dist_nonneg
  nlinarith

/-- Strict upper bound characterization: for `0 < x_A` and `0 < γ < 1`,
`criticalSpeedRatio x_A x_T y_T γ < 1` holds if and only if
`targetPos x_T y_T ≠ attackerPos x_A`. -/
theorem criticalSpeedRatio_lt_one_iff {x_A x_T y_T γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    criticalSpeedRatio x_A x_T y_T γ < 1 ↔ targetPos x_T y_T ≠ attackerPos x_A := by
  have hden : 0 < 2 * γ * x_A := by positivity
  rw [criticalSpeedRatio_eq_dist, div_lt_one hden]
  constructor
  · intro hlt hEq
    rw [hEq, dist_self, sub_zero, dist_attackerPos_defenderPos_of_nonneg hxA.le] at hlt
    linarith
  · intro hne
    have hd_pos : 0 < dist (targetPos x_T y_T) (attackerPos x_A) := dist_pos.mpr hne
    have htri : dist (targetPos x_T y_T) (defenderPos x_A) ≤
        dist (targetPos x_T y_T) (attackerPos x_A) + 2 * x_A := by
      rw [← dist_attackerPos_defenderPos_of_nonneg hxA.le]
      exact dist_triangle _ _ _
    nlinarith

/-- For every non-captured Target (`T ≠ A`) strictly inside the `DA` Apollonius circle with
`0 < x_A` and `0 < γ < 1`, the critical speed ratio satisfies `0 < ᾱ < 1`. -/
theorem criticalSpeedRatio_mem_Ioo {x_A x_T y_T γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hT : targetPos x_T y_T ∈ Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ))
    (hTA : targetPos x_T y_T ≠ attackerPos x_A) :
    0 < criticalSpeedRatio x_A x_T y_T γ ∧ criticalSpeedRatio x_A x_T y_T γ < 1 :=
  ⟨(criticalSpeedRatio_pos_iff hxA hγ0 hγ1).mpr hT,
    (criticalSpeedRatio_lt_one_iff hxA hγ0 hγ1).mpr hTA⟩

/-- Quartic polynomial in `α` obtained from clearing `(1 - α ^ 2) ^ 2` in the internal-tangency
condition between `daApolloniusCircle` and `atApolloniusCircle`. -/
noncomputable def criticalSpeedQuartic (x_A x_T y_T γ α : ℝ) : ℝ :=
  let d := atInitialDist x_A x_T y_T
  (4 * γ ^ 2 / (1 - γ ^ 2)) * x_A ^ 2 * α ^ 4 +
    (4 * γ * d / (1 - γ ^ 2)) * x_A * α ^ 3 -
    ((4 * γ ^ 2 / (1 - γ ^ 2)) * x_A ^ 2 +
      (4 * γ ^ 2 / (1 - γ ^ 2)) * x_A * x_T - d ^ 2) * α ^ 2 -
    (4 * γ * d / (1 - γ ^ 2)) * x_A * α +
    (4 * γ ^ 2 / (1 - γ ^ 2)) * x_A * x_T - d ^ 2

theorem criticalSpeedQuartic_def (x_A x_T y_T γ α : ℝ) :
    criticalSpeedQuartic x_A x_T y_T γ α =
      (4 * γ ^ 2 / (1 - γ ^ 2)) * x_A ^ 2 * α ^ 4 +
        (4 * γ * atInitialDist x_A x_T y_T / (1 - γ ^ 2)) * x_A * α ^ 3 -
        ((4 * γ ^ 2 / (1 - γ ^ 2)) * x_A ^ 2 +
          (4 * γ ^ 2 / (1 - γ ^ 2)) * x_A * x_T - atInitialDist x_A x_T y_T ^ 2) * α ^ 2 -
        (4 * γ * atInitialDist x_A x_T y_T / (1 - γ ^ 2)) * x_A * α +
        (4 * γ ^ 2 / (1 - γ ^ 2)) * x_A * x_T - atInitialDist x_A x_T y_T ^ 2 := by rfl

/-- Quadratic polynomial `4 γ^2 x_A^2 α^2 + 4 γ x_A d α + (1 - γ^2) d^2 - 4 γ^2 x_A x_T`
determining the critical speed ratio after factoring out `α ^ 2 - 1`. -/
noncomputable def criticalSpeedQuadratic (x_A x_T y_T γ α : ℝ) : ℝ :=
  let d := atInitialDist x_A x_T y_T
  4 * γ ^ 2 * x_A ^ 2 * α ^ 2 + 4 * γ * x_A * d * α +
    (1 - γ ^ 2) * d ^ 2 - 4 * γ ^ 2 * x_A * x_T

theorem criticalSpeedQuadratic_def (x_A x_T y_T γ α : ℝ) :
    criticalSpeedQuadratic x_A x_T y_T γ α =
      4 * γ ^ 2 * x_A ^ 2 * α ^ 2 + 4 * γ * x_A * atInitialDist x_A x_T y_T * α +
        (1 - γ ^ 2) * atInitialDist x_A x_T y_T ^ 2 - 4 * γ ^ 2 * x_A * x_T := by rfl

/-- Exact factorization of `criticalSpeedQuartic` into `criticalSpeedQuadratic` and `α ^ 2 - 1`
when `γ ^ 2 ≠ 1`. -/
theorem criticalSpeedQuartic_eq_mul_quadratic (x_A x_T y_T : ℝ) {γ : ℝ} (α : ℝ)
    (hγ : γ ^ 2 ≠ 1) :
    criticalSpeedQuartic x_A x_T y_T γ α =
      (1 / (1 - γ ^ 2)) * criticalSpeedQuadratic x_A x_T y_T γ α * (α ^ 2 - 1) := by
  have h1 : 1 - γ ^ 2 ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [criticalSpeedQuartic_def, criticalSpeedQuadratic_def]
  field_simp [h1]
  ring

/-- Vanishing equivalence for `criticalSpeedQuartic`: when `γ ^ 2 ≠ 1` and `α ^ 2 ≠ 1`,
`criticalSpeedQuartic = 0` holds if and only if `criticalSpeedQuadratic = 0`. -/
theorem criticalSpeedQuartic_eq_zero_iff (x_A x_T y_T : ℝ) {γ α : ℝ}
    (hγ : γ ^ 2 ≠ 1) (hα : α ^ 2 ≠ 1) :
    criticalSpeedQuartic x_A x_T y_T γ α = 0 ↔ criticalSpeedQuadratic x_A x_T y_T γ α = 0 := by
  have h1γ : 1 / (1 - γ ^ 2) ≠ 0 := div_ne_zero one_ne_zero (sub_ne_zero.mpr hγ.symm)
  have h1α : α ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hα
  rw [criticalSpeedQuartic_eq_mul_quadratic x_A x_T y_T α hγ, mul_eq_zero, or_iff_left h1α,
    mul_eq_zero, or_iff_right h1γ]

/-- Discriminant identity for `criticalSpeedQuadratic`:
`(4 γ x_A d)^2 - 4 (4 γ^2 x_A^2) ((1 - γ^2) d^2 - 4 γ^2 x_A x_T) =
  16 γ^4 x_A^2 ((x_A + x_T)^2 + y_T^2)`. -/
theorem criticalSpeedQuadratic_discrim (x_A x_T y_T γ : ℝ) :
    (4 * γ * x_A * atInitialDist x_A x_T y_T) ^ 2 -
        4 * (4 * γ ^ 2 * x_A ^ 2) *
          ((1 - γ ^ 2) * atInitialDist x_A x_T y_T ^ 2 - 4 * γ ^ 2 * x_A * x_T) =
      16 * γ ^ 4 * x_A ^ 2 * ((x_A + x_T) ^ 2 + y_T ^ 2) := by
  have hd := sq_atInitialDist x_A x_T y_T
  linear_combination (16 * γ ^ 4 * x_A ^ 2) * hd

/-- Difference-of-squares linear factorization of `criticalSpeedQuadratic` over `ℝ`. -/
theorem criticalSpeedQuadratic_factor (x_A x_T y_T γ α : ℝ) :
    criticalSpeedQuadratic x_A x_T y_T γ α =
      (2 * γ * x_A * α + atInitialDist x_A x_T y_T - γ * dtInitialDist x_A x_T y_T) *
        (2 * γ * x_A * α + atInitialDist x_A x_T y_T + γ * dtInitialDist x_A x_T y_T) := by
  rw [criticalSpeedQuadratic_def]
  have hpol := sq_dtInitialDist_sub_sq_atInitialDist x_A x_T y_T
  linear_combination γ ^ 2 * hpol

private lemma pos_aux_factor {x_A γ α : ℝ} (x_T y_T : ℝ)
    (hxA : 0 < x_A) (hγ : 0 < γ) (hα : 0 ≤ α) :
    0 < 2 * γ * x_A * α + atInitialDist x_A x_T y_T + γ * dtInitialDist x_A x_T y_T := by
  have hd_nonneg : 0 ≤ atInitialDist x_A x_T y_T := atInitialDist_nonneg x_A x_T y_T
  have hdD_nonneg : 0 ≤ dtInitialDist x_A x_T y_T := dtInitialDist_nonneg x_A x_T y_T
  have hsum : 2 * x_A ≤ atInitialDist x_A x_T y_T + dtInitialDist x_A x_T y_T := by
    rw [atInitialDist_eq_dist, dtInitialDist_eq_dist,
      ← dist_attackerPos_defenderPos_of_nonneg hxA.le]
    simpa [dist_comm, add_comm] using
      dist_triangle (attackerPos x_A) (targetPos x_T y_T) (defenderPos x_A)
  have hprod : 0 ≤ 2 * γ * x_A * α := by positivity
  by_cases hd0 : atInitialDist x_A x_T y_T = 0
  · have hdD_pos : 0 < dtInitialDist x_A x_T y_T := by linarith
    have : 0 < γ * dtInitialDist x_A x_T y_T := mul_pos hγ hdD_pos
    linarith
  · have hd_pos : 0 < atInitialDist x_A x_T y_T := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    have : 0 ≤ γ * dtInitialDist x_A x_T y_T := mul_nonneg hγ.le hdD_nonneg
    linarith

/-- Complete root characterization of `criticalSpeedQuadratic` for `x_A ≠ 0` and `γ ≠ 0`. -/
theorem criticalSpeedQuadratic_eq_zero_iff {x_A x_T y_T γ α : ℝ}
    (hxA : x_A ≠ 0) (hγ : γ ≠ 0) :
    criticalSpeedQuadratic x_A x_T y_T γ α = 0 ↔
      α = criticalSpeedRatio x_A x_T y_T γ ∨
        α = -(γ * dtInitialDist x_A x_T y_T + atInitialDist x_A x_T y_T) / (2 * γ * x_A) := by
  have hden : 2 * γ * x_A ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hγ) hxA
  rw [criticalSpeedQuadratic_factor, mul_eq_zero, criticalSpeedRatio_eq_initialDist]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl ((eq_div_iff hden).mpr (by linarith))
    · exact Or.inr ((eq_div_iff hden).mpr (by linarith))
  · rintro (h1 | h2)
    · have h1' := (eq_div_iff hden).mp h1
      exact Or.inl (by linarith)
    · have h2' := (eq_div_iff hden).mp h2
      exact Or.inr (by linarith)

/-- Among nonnegative speed ratios `0 ≤ α` (with `0 < x_A` and `0 < γ`), `criticalSpeedQuadratic`
vanishes if and only if `α = criticalSpeedRatio x_A x_T y_T γ`. -/
theorem criticalSpeedQuadratic_eq_zero_iff_of_nonneg {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ : 0 < γ) (hα : 0 ≤ α) :
    criticalSpeedQuadratic x_A x_T y_T γ α = 0 ↔ α = criticalSpeedRatio x_A x_T y_T γ := by
  have hden : 2 * γ * x_A ≠ 0 := by positivity
  have hpos := pos_aux_factor x_T y_T hxA hγ hα
  rw [criticalSpeedQuadratic_factor, mul_eq_zero, or_iff_left hpos.ne',
    criticalSpeedRatio_eq_initialDist, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Sign characterization `0 ≤ criticalSpeedQuadratic ↔ ᾱ ≤ α` for `0 < x_A`, `0 < γ`, and
`0 ≤ α`. -/
theorem criticalSpeedQuadratic_nonneg_iff_of_nonneg {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ : 0 < γ) (hα : 0 ≤ α) :
    0 ≤ criticalSpeedQuadratic x_A x_T y_T γ α ↔ criticalSpeedRatio x_A x_T y_T γ ≤ α := by
  have hden : 0 < 2 * γ * x_A := by positivity
  have hpos := pos_aux_factor x_T y_T hxA hγ hα
  rw [criticalSpeedQuadratic_factor, mul_nonneg_iff, criticalSpeedRatio_eq_initialDist,
    div_le_iff₀ hden]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨by linarith, hpos.le⟩⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Strict sign characterization `0 < criticalSpeedQuadratic ↔ ᾱ < α` for `0 < x_A`, `0 < γ`, and
`0 ≤ α`. -/
theorem criticalSpeedQuadratic_pos_iff_of_nonneg {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ : 0 < γ) (hα : 0 ≤ α) :
    0 < criticalSpeedQuadratic x_A x_T y_T γ α ↔ criticalSpeedRatio x_A x_T y_T γ < α := by
  have hden : 0 < 2 * γ * x_A := by positivity
  have hpos := pos_aux_factor x_T y_T hxA hγ hα
  rw [criticalSpeedQuadratic_factor, mul_pos_iff, criticalSpeedRatio_eq_initialDist,
    div_lt_iff₀ hden]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨by linarith, hpos⟩⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- When the Target starts strictly inside `daApolloniusCircle`, `criticalSpeedRatio` is the unique
positive root of `criticalSpeedQuadratic`. -/
theorem existsUnique_pos_root_criticalSpeedQuadratic {x_A x_T y_T γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hT : targetPos x_T y_T ∈ Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ)) :
    ∃! α : ℝ, 0 < α ∧ criticalSpeedQuadratic x_A x_T y_T γ α = 0 := by
  have hα_pos : 0 < criticalSpeedRatio x_A x_T y_T γ :=
    (criticalSpeedRatio_pos_iff hxA hγ0 hγ1).mpr hT
  refine ⟨criticalSpeedRatio x_A x_T y_T γ,
    ⟨hα_pos, (criticalSpeedQuadratic_eq_zero_iff_of_nonneg hxA hγ0 hα_pos.le).mpr rfl⟩, ?_⟩
  rintro α ⟨hα, hzero⟩
  exact (criticalSpeedQuadratic_eq_zero_iff_of_nonneg hxA hγ0 hα.le).mp hzero

/-- Exact rational identity relating `(a - x_O) ^ 2 + y_O ^ 2 - (r_A - r_O) ^ 2` to
`criticalSpeedQuadratic` when `γ ^ 2 ≠ 1` and `0 ≤ α < 1`. -/
theorem tangency_sq_sub_eq_quadratic (x_A x_T y_T : ℝ) {γ α : ℝ}
    (hγ : γ ^ 2 ≠ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (daApolloniusAbscissa x_A γ - atApolloniusCenter x_A x_T y_T α 0) ^ 2 +
        atApolloniusCenter x_A x_T y_T α 1 ^ 2 -
        (daApolloniusRadius x_A γ - atApolloniusRadius x_A x_T y_T α) ^ 2 =
      criticalSpeedQuadratic x_A x_T y_T γ α / ((1 - γ ^ 2) * (1 - α ^ 2)) := by
  have hα_sq : α ^ 2 ≠ 1 := by nlinarith
  have h1γ : 1 - γ ^ 2 ≠ 0 := sub_ne_zero.mpr hγ.symm
  have h1α : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα_sq.symm
  rw [daApolloniusAbscissa_def, daApolloniusRadius_def,
    atApolloniusCenter_zero x_A x_T y_T hα_sq, atApolloniusCenter_one x_A x_T y_T hα_sq,
    atApolloniusRadius_eq x_A x_T y_T hα0 hα1, criticalSpeedQuadratic_def]
  have hd := sq_atInitialDist x_A x_T y_T
  field_simp [h1γ, h1α]
  linear_combination -(1 - γ ^ 2) ^ 2 * hd

/-- Squared internal-tangency equivalence: for `γ ^ 2 ≠ 1` and `0 ≤ α < 1`,
`(a - x_O) ^ 2 + y_O ^ 2 = (r_A - r_O) ^ 2` holds if and only if `criticalSpeedQuadratic = 0`. -/
theorem internal_tangency_sq_iff_quadratic_eq_zero (x_A x_T y_T : ℝ) {γ α : ℝ}
    (hγ : γ ^ 2 ≠ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (daApolloniusAbscissa x_A γ - atApolloniusCenter x_A x_T y_T α 0) ^ 2 +
        atApolloniusCenter x_A x_T y_T α 1 ^ 2 =
      (daApolloniusRadius x_A γ - atApolloniusRadius x_A x_T y_T α) ^ 2 ↔
      criticalSpeedQuadratic x_A x_T y_T γ α = 0 := by
  have hden : (1 - γ ^ 2) * (1 - α ^ 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hγ.symm) (by nlinarith)
  rw [← sub_eq_zero, tangency_sq_sub_eq_quadratic x_A x_T y_T hγ hα0 hα1, div_eq_zero_iff,
    or_iff_left hden]

/-- Squared internal-tangency equivalence in terms of `criticalSpeedRatio`: for `0 < x_A`,
`0 < γ < 1`, and `0 ≤ α < 1`, `(a - x_O) ^ 2 + y_O ^ 2 = (r_A - r_O) ^ 2` holds if and only if
`α = criticalSpeedRatio x_A x_T y_T γ`. -/
theorem internal_tangency_sq_iff_eq_criticalSpeedRatio {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (daApolloniusAbscissa x_A γ - atApolloniusCenter x_A x_T y_T α 0) ^ 2 +
        atApolloniusCenter x_A x_T y_T α 1 ^ 2 =
      (daApolloniusRadius x_A γ - atApolloniusRadius x_A x_T y_T α) ^ 2 ↔
      α = criticalSpeedRatio x_A x_T y_T γ := by
  rw [internal_tangency_sq_iff_quadratic_eq_zero x_A x_T y_T (by nlinarith) hα0 hα1,
    criticalSpeedQuadratic_eq_zero_iff_of_nonneg hxA hγ0 hα0]

/-- Anchor-separation inequality `r_O < r_A + dist c_DA c_AT`: because `A` lies strictly inside
`daApolloniusCircle` and strictly outside `atApolloniusCircle`, the `AT` Apollonius circle can never
strictly enclose the `DA` Apollonius circle when `0 < x_A`, `0 < γ < 1`, `0 < α < 1`, and
`T ≠ A`. -/
theorem atApolloniusRadius_lt_daApolloniusRadius_add_dist {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hTA : targetPos x_T y_T ≠ attackerPos x_A) :
    atApolloniusRadius x_A x_T y_T α <
      daApolloniusRadius x_A γ +
        dist (daApolloniusCenter x_A γ) (atApolloniusCenter x_A x_T y_T α) := by
  have hA_in : dist (attackerPos x_A) (daApolloniusCenter x_A γ) < daApolloniusRadius x_A γ :=
    Metric.mem_ball.mp (attackerPos_mem_ball_daApollonius hxA hγ0 hγ1)
  have hA_out :
      atApolloniusRadius x_A x_T y_T α <
        dist (attackerPos x_A) (atApolloniusCenter x_A x_T y_T α) := by
    rw [atApolloniusRadius_def, atApolloniusCenter_def]
    exact EuclideanGeometry.right_outside_apollonius
      (V := EuclideanSpace ℝ (Fin 2)) hTA hα0 hα1
  have htri := dist_triangle (attackerPos x_A) (daApolloniusCenter x_A γ)
    (atApolloniusCenter x_A x_T y_T α)
  linarith

private lemma dist_sq_centers_sub_sq_radii {x_A x_T y_T γ α : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    dist (daApolloniusCenter x_A γ) (atApolloniusCenter x_A x_T y_T α) ^ 2 -
        (daApolloniusRadius x_A γ - atApolloniusRadius x_A x_T y_T α) ^ 2 =
      criticalSpeedQuadratic x_A x_T y_T γ α / ((1 - γ ^ 2) * (1 - α ^ 2)) := by
  rw [dist_sq_fin_two, daApolloniusCenter_zero, daApolloniusCenter_one, zero_sub, neg_sq,
    tangency_sq_sub_eq_quadratic x_A x_T y_T (by nlinarith) hα0 hα1]

private lemma quadratic_eq_mul_radii_diff {x_A x_T y_T γ α : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    criticalSpeedQuadratic x_A x_T y_T γ α =
      (dist (daApolloniusCenter x_A γ) (atApolloniusCenter x_A x_T y_T α) -
        (daApolloniusRadius x_A γ - atApolloniusRadius x_A x_T y_T α)) *
      ((1 - γ ^ 2) * (1 - α ^ 2) *
        (dist (daApolloniusCenter x_A γ) (atApolloniusCenter x_A x_T y_T α) +
          (daApolloniusRadius x_A γ - atApolloniusRadius x_A x_T y_T α))) := by
  have hden : (1 - γ ^ 2) * (1 - α ^ 2) ≠ 0 := mul_ne_zero (by nlinarith) (by nlinarith)
  have hsq := dist_sq_centers_sub_sq_radii (x_A := x_A) (x_T := x_T) (y_T := y_T) hγ0 hγ1 hα0 hα1
  have hmul := (eq_div_iff hden).mp hsq
  linear_combination -hmul

private lemma pos_radii_sum_factor {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hTA : targetPos x_T y_T ≠ attackerPos x_A) :
    0 < (1 - γ ^ 2) * (1 - α ^ 2) *
      (dist (daApolloniusCenter x_A γ) (atApolloniusCenter x_A x_T y_T α) +
        (daApolloniusRadius x_A γ - atApolloniusRadius x_A x_T y_T α)) := by
  have hlt := atApolloniusRadius_lt_daApolloniusRadius_add_dist hxA hγ0 hγ1 hα0 hα1 hTA
  exact mul_pos (mul_pos (by nlinarith) (by nlinarith)) (by linarith)

/-- Exact internal-tangency characterization `r_O = r_A - q` without squaring: for `0 < x_A`,
`0 < γ < 1`, `0 < α < 1`, and `T ≠ A`,
`atApolloniusRadius = daApolloniusRadius - dist daApolloniusCenter atApolloniusCenter` holds if and
only if `α = criticalSpeedRatio x_A x_T y_T γ`. -/
theorem internal_tangency_iff_eq_criticalSpeedRatio {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hTA : targetPos x_T y_T ≠ attackerPos x_A) :
    atApolloniusRadius x_A x_T y_T α =
        daApolloniusRadius x_A γ -
          dist (daApolloniusCenter x_A γ) (atApolloniusCenter x_A x_T y_T α) ↔
      α = criticalSpeedRatio x_A x_T y_T γ := by
  have hpos := pos_radii_sum_factor hxA hγ0 hγ1 hα0 hα1 hTA
  rw [← criticalSpeedQuadratic_eq_zero_iff_of_nonneg hxA hγ0 hα0.le,
    quadratic_eq_mul_radii_diff hγ0.le hγ1 hα0.le hα1, mul_eq_zero, or_iff_left hpos.ne']
  constructor <;> intro h <;> linarith

/-- At the critical speed ratio `α = criticalSpeedRatio x_A x_T y_T γ`, for every interior Target
`T ≠ A` inside `daApolloniusCircle`, the `AT` Apollonius radius is strictly smaller than the `DA`
Apollonius radius (`r_O < r_A`). -/
theorem atApolloniusRadius_lt_daApolloniusRadius_at_criticalSpeedRatio {x_A x_T y_T γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hT : targetPos x_T y_T ∈ Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ))
    (hTA : targetPos x_T y_T ≠ attackerPos x_A) :
    let αbar := criticalSpeedRatio x_A x_T y_T γ
    atApolloniusRadius x_A x_T y_T αbar < daApolloniusRadius x_A γ := by
  intro αbar
  obtain ⟨hα0, hα1⟩ := criticalSpeedRatio_mem_Ioo hxA hγ0 hγ1 hT hTA
  have htan := (internal_tangency_iff_eq_criticalSpeedRatio hxA hγ0 hγ1 hα0 hα1 hTA).mpr rfl
  have hq_nonneg : 0 ≤ dist (daApolloniusCenter x_A γ) (atApolloniusCenter x_A x_T y_T αbar) :=
    dist_nonneg
  by_cases hq_zero : dist (daApolloniusCenter x_A γ) (atApolloniusCenter x_A x_T y_T αbar) = 0
  · exfalso
    have hcenters : daApolloniusCenter x_A γ = atApolloniusCenter x_A x_T y_T αbar :=
      dist_eq_zero.mp hq_zero
    have hr_eq : atApolloniusRadius x_A x_T y_T αbar = daApolloniusRadius x_A γ := by linarith
    have hA_in : dist (attackerPos x_A) (daApolloniusCenter x_A γ) < daApolloniusRadius x_A γ :=
      Metric.mem_ball.mp (attackerPos_mem_ball_daApollonius hxA hγ0 hγ1)
    have hA_out :
        atApolloniusRadius x_A x_T y_T αbar <
          dist (attackerPos x_A) (atApolloniusCenter x_A x_T y_T αbar) := by
      rw [atApolloniusRadius_def, atApolloniusCenter_def]
      exact EuclideanGeometry.right_outside_apollonius
        (V := EuclideanSpace ℝ (Fin 2)) hTA hα0 hα1
    rw [← hcenters, hr_eq] at hA_out
    exact lt_irrefl _ (hA_in.trans hA_out)
  · have hq_pos := lt_of_le_of_ne hq_nonneg (Ne.symm hq_zero)
    linarith

private lemma radius_le_dist_centers_add_iff {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hTA : targetPos x_T y_T ≠ attackerPos x_A) :
    daApolloniusRadius x_A γ ≤
        dist (atApolloniusCenter x_A x_T y_T α) (daApolloniusCenter x_A γ) +
          atApolloniusRadius x_A x_T y_T α ↔
      criticalSpeedRatio x_A x_T y_T γ ≤ α := by
  have hpos := pos_radii_sum_factor hxA hγ0 hγ1 hα0 hα1 hTA
  rw [dist_comm, ← criticalSpeedQuadratic_nonneg_iff_of_nonneg hxA hγ0 hα0.le,
    quadratic_eq_mul_radii_diff hγ0.le hγ1 hα0.le hα1, mul_nonneg_iff]
  refine ⟨fun h ↦ Or.inl ⟨by linarith, hpos.le⟩, fun h ↦ ?_⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma radius_lt_dist_centers_add_iff {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hTA : targetPos x_T y_T ≠ attackerPos x_A) :
    daApolloniusRadius x_A γ <
        dist (atApolloniusCenter x_A x_T y_T α) (daApolloniusCenter x_A γ) +
          atApolloniusRadius x_A x_T y_T α ↔
      criticalSpeedRatio x_A x_T y_T γ < α := by
  have hpos := pos_radii_sum_factor hxA hγ0 hγ1 hα0 hα1 hTA
  rw [dist_comm, ← criticalSpeedQuadratic_pos_iff_of_nonneg hxA hγ0 hα0.le,
    quadratic_eq_mul_radii_diff hγ0.le hγ1 hα0.le hα1, mul_pos_iff]
  refine ⟨fun h ↦ Or.inl ⟨by linarith, hpos⟩, fun h ↦ ?_⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Sharp weak Target-reachability equivalence on `daApolloniusCircle`: for an interior Target
`T ≠ A` with `0 < x_A`, `0 < γ < 1`, and `0 < α < 1`, there exists an interception point
`I ∈ daApolloniusCircle x_A γ` satisfying `dist I T ≤ α * dist I A` if and only if
`criticalSpeedRatio x_A x_T y_T γ ≤ α`. -/
theorem exists_interception_dist_le_iff_criticalSpeedRatio_le {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hT : targetPos x_T y_T ∈ Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ))
    (hTA : targetPos x_T y_T ≠ attackerPos x_A) (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ I ∈ daApolloniusCircle x_A γ,
        dist I (targetPos x_T y_T) ≤ α * dist I (attackerPos x_A)) ↔
      criticalSpeedRatio x_A x_T y_T γ ≤ α := by
  have hT_c₁ : dist (targetPos x_T y_T) (atApolloniusCenter x_A x_T y_T α) <
      atApolloniusRadius x_A x_T y_T α := by
    rw [atApolloniusCenter_def, atApolloniusRadius_def]
    exact EuclideanGeometry.left_mem_ball_apollonius
      (V := EuclideanSpace ℝ (Fin 2)) hTA hα0 hα1
  have hoverlap :
      ∃ p, dist p (atApolloniusCenter x_A x_T y_T α) ≤ atApolloniusRadius x_A x_T y_T α ∧
        dist p (daApolloniusCenter x_A γ) ≤ daApolloniusRadius x_A γ :=
    ⟨targetPos x_T y_T, hT_c₁.le, (Metric.mem_ball.mp hT).le⟩
  have hiff :
      (∃ I ∈ daApolloniusCircle x_A γ,
          dist I (targetPos x_T y_T) ≤ α * dist I (attackerPos x_A)) ↔
        (∃ I, dist I (daApolloniusCenter x_A γ) = daApolloniusRadius x_A γ ∧
          dist I (atApolloniusCenter x_A x_T y_T α) ≤ atApolloniusRadius x_A x_T y_T α) := by
    refine exists_congr fun I ↦ and_congr ?_ ?_
    · change dist I (daApolloniusCircle x_A γ).center = (daApolloniusCircle x_A γ).radius ↔ _
      rw [daApolloniusCircle_center x_A hγ0.le hγ1, daApolloniusCircle_radius hxA.le hγ0.le hγ1]
    · rw [atApolloniusCenter_def, atApolloniusRadius_def]
      exact (EuclideanGeometry.dist_le_apolloniusRadius_iff
        (V := EuclideanSpace ℝ (Fin 2)) hα0.le hα1).symm
  rw [hiff, EuclideanGeometry.exists_dist_eq_and_dist_le_iff
    (V := EuclideanSpace ℝ (Fin 2)) hoverlap,
    radius_le_dist_centers_add_iff hxA hγ0 hγ1 hα0 hα1 hTA]

/-- Circle-circle intersection equivalence: for an interior Target `T ≠ A` with `0 < x_A`,
`0 < γ < 1`, and `0 < α < 1`, the `AT` Apollonius circle intersects the `DA` Apollonius circle if
and only if `criticalSpeedRatio x_A x_T y_T γ ≤ α`. -/
theorem exists_interception_mem_atApolloniusCircle_iff_criticalSpeedRatio_le {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hT : targetPos x_T y_T ∈ Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ))
    (hTA : targetPos x_T y_T ≠ attackerPos x_A) (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ I ∈ daApolloniusCircle x_A γ, I ∈ atApolloniusCircle x_A x_T y_T α) ↔
      criticalSpeedRatio x_A x_T y_T γ ≤ α := by
  rw [← exists_interception_dist_le_iff_criticalSpeedRatio_le hxA hγ0 hγ1 hT hTA hα0 hα1]
  constructor
  · rintro ⟨I, hI_da, hI_at⟩
    exact ⟨I, hI_da, ((mem_atApolloniusCircle_iff hα0.le hα1).mp hI_at).le⟩
  · rintro ⟨p, hp_da, hp_le⟩
    let c₁ := atApolloniusCenter x_A x_T y_T α
    let r₁ := atApolloniusRadius x_A x_T y_T α
    let c₂ := daApolloniusCenter x_A γ
    let r₂ := daApolloniusRadius x_A γ
    have hr₂_nonneg : 0 ≤ r₂ := daApolloniusRadius_nonneg hxA.le hγ0.le hγ1
    have hp_sph : p ∈ Metric.sphere c₂ r₂ := by
      change dist p c₂ = r₂
      have hp' : dist p (daApolloniusCircle x_A γ).center = (daApolloniusCircle x_A γ).radius :=
        hp_da
      rwa [daApolloniusCircle_center x_A hγ0.le hγ1,
        daApolloniusCircle_radius hxA.le hγ0.le hγ1] at hp'
    have hp_c₁ : dist p c₁ ≤ r₁ := by
      dsimp [c₁, r₁]
      rw [atApolloniusCenter_def, atApolloniusRadius_def]
      exact (EuclideanGeometry.dist_le_apolloniusRadius_iff
        (V := EuclideanSpace ℝ (Fin 2)) hα0.le hα1).mpr hp_le
    obtain ⟨q, hq_sph, hq_dist⟩ :=
      EuclideanGeometry.exists_mem_sphere_dist_eq_add (V := EuclideanSpace ℝ (Fin 2))
        c₂ c₁ hr₂_nonneg
    have hr₁_lt : r₁ < dist c₂ c₁ + r₂ := by
      have hlt := atApolloniusRadius_lt_daApolloniusRadius_add_dist hxA hγ0 hγ1 hα0 hα1 hTA
      dsimp [c₁, r₁, c₂, r₂]
      linarith
    have hq_c₁ : r₁ ≤ dist q c₁ := by linarith
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, ← Nat.cast_one]
      exact Nat.cast_lt.mpr (by decide)
    have hpre : IsPreconnected (Metric.sphere c₂ r₂) := isPreconnected_sphere hrank c₂ r₂
    have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ dist z c₁)
        (Metric.sphere c₂ r₂) :=
      (continuous_id.dist continuous_const).continuousOn
    obtain ⟨I, hI_sph, hI_eq⟩ := hpre.intermediate_value hp_sph hq_sph hcont ⟨hp_c₁, hq_c₁⟩
    refine ⟨I, ?_, ?_⟩
    · change dist I (daApolloniusCircle x_A γ).center = (daApolloniusCircle x_A γ).radius
      rw [daApolloniusCircle_center x_A hγ0.le hγ1, daApolloniusCircle_radius hxA.le hγ0.le hγ1]
      exact Metric.mem_sphere.mp hI_sph
    · change dist I (atApolloniusCircle x_A x_T y_T α).center =
        (atApolloniusCircle x_A x_T y_T α).radius
      rw [atApolloniusCircle_center, atApolloniusCircle_radius]
      exact hI_eq

/-- Sharp strict Target-escape equivalence: for an interior Target `T ≠ A` with `0 < x_A`,
`0 < γ < 1`, and `0 < α < 1`, there exists an interception point `I ∈ daApolloniusCircle x_A γ`
that the Target can reach strictly before the Attacker (`dist I T < α * dist I A`) if and only if
`criticalSpeedRatio x_A x_T y_T γ < α`. -/
theorem exists_interception_dist_lt_iff_criticalSpeedRatio_lt {x_A x_T y_T γ α : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hT : targetPos x_T y_T ∈ Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ))
    (hTA : targetPos x_T y_T ≠ attackerPos x_A) (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ I ∈ daApolloniusCircle x_A γ,
        dist I (targetPos x_T y_T) < α * dist I (attackerPos x_A)) ↔
      criticalSpeedRatio x_A x_T y_T γ < α := by
  have hT_c₁ : dist (targetPos x_T y_T) (atApolloniusCenter x_A x_T y_T α) <
      atApolloniusRadius x_A x_T y_T α := by
    rw [atApolloniusCenter_def, atApolloniusRadius_def]
    exact EuclideanGeometry.left_mem_ball_apollonius
      (V := EuclideanSpace ℝ (Fin 2)) hTA hα0 hα1
  have hoverlap :
      ∃ p, dist p (atApolloniusCenter x_A x_T y_T α) < atApolloniusRadius x_A x_T y_T α ∧
        dist p (daApolloniusCenter x_A γ) < daApolloniusRadius x_A γ :=
    ⟨targetPos x_T y_T, hT_c₁, Metric.mem_ball.mp hT⟩
  have hiff :
      (∃ I ∈ daApolloniusCircle x_A γ,
          dist I (targetPos x_T y_T) < α * dist I (attackerPos x_A)) ↔
        (∃ I, dist I (daApolloniusCenter x_A γ) = daApolloniusRadius x_A γ ∧
          dist I (atApolloniusCenter x_A x_T y_T α) < atApolloniusRadius x_A x_T y_T α) := by
    refine exists_congr fun I ↦ and_congr ?_ ?_
    · change dist I (daApolloniusCircle x_A γ).center = (daApolloniusCircle x_A γ).radius ↔ _
      rw [daApolloniusCircle_center x_A hγ0.le hγ1, daApolloniusCircle_radius hxA.le hγ0.le hγ1]
    · rw [atApolloniusCenter_def, atApolloniusRadius_def]
      exact (EuclideanGeometry.dist_lt_apolloniusRadius_iff
        (V := EuclideanSpace ℝ (Fin 2)) hα0.le hα1).symm
  rw [hiff, EuclideanGeometry.exists_dist_eq_and_dist_lt_iff
    (V := EuclideanSpace ℝ (Fin 2)) hoverlap,
    radius_lt_dist_centers_add_iff hxA hγ0 hγ1 hα0 hα1 hTA]

/-! ### Section 4: Collinear `y_T = 0` Case, Diameter Thresholds, and Counterexample -/

/-- Collinear `y_T = 0` algebraic formula `(x_A * (γ - 1) + x_T * (γ + 1)) / (2 * γ * x_A)`. -/
noncomputable def collinearCriticalSpeedFormula (x_A x_T γ : ℝ) : ℝ :=
  (x_A * (γ - 1) + x_T * (γ + 1)) / (2 * γ * x_A)

theorem collinearCriticalSpeedFormula_def (x_A x_T γ : ℝ) :
    collinearCriticalSpeedFormula x_A x_T γ =
      (x_A * (γ - 1) + x_T * (γ + 1)) / (2 * γ * x_A) := by rfl

private lemma criticalSpeedRatio_zero_eq_abs (x_A x_T γ : ℝ) :
    criticalSpeedRatio x_A x_T 0 γ = (γ * |x_A + x_T| - |x_A - x_T|) / (2 * γ * x_A) := by
  simp [criticalSpeedRatio_def, Real.sqrt_sq_eq_abs]

/-- Repaired collinear formula on the segment `-x_A ≤ x_T ≤ x_A`: when `0 < x_A`, `0 < γ`, and
`-x_A ≤ x_T ≤ x_A`, `criticalSpeedRatio x_A x_T 0 γ` agrees with
`collinearCriticalSpeedFormula x_A x_T γ`. -/
theorem criticalSpeedRatio_of_mem_Icc {x_A x_T γ : ℝ}
    (hxA : 0 < x_A) (hγ : 0 < γ) (hx1 : -x_A ≤ x_T) (hx2 : x_T ≤ x_A) :
    criticalSpeedRatio x_A x_T 0 γ = collinearCriticalSpeedFormula x_A x_T γ := by
  have hden : 2 * γ * x_A ≠ 0 := by positivity
  rw [criticalSpeedRatio_zero_eq_abs, collinearCriticalSpeedFormula_def,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), div_eq_div_iff hden hden]
  ring

/-- Sharp domain equivalence for `collinearCriticalSpeedFormula`: for `0 < x_A` and `0 < γ`,
`criticalSpeedRatio x_A x_T 0 γ = collinearCriticalSpeedFormula x_A x_T γ` holds if and only if
`-x_A ≤ x_T ∧ x_T ≤ x_A`. -/
theorem criticalSpeedRatio_zero_eq_collinearFormula_iff {x_A x_T γ : ℝ}
    (hxA : 0 < x_A) (hγ : 0 < γ) :
    criticalSpeedRatio x_A x_T 0 γ = collinearCriticalSpeedFormula x_A x_T γ ↔
      -x_A ≤ x_T ∧ x_T ≤ x_A := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hx1, hx2⟩ ↦ criticalSpeedRatio_of_mem_Icc hxA hγ hx1 hx2⟩
  have hden : 2 * γ * x_A ≠ 0 := by positivity
  rw [criticalSpeedRatio_zero_eq_abs, collinearCriticalSpeedFormula_def,
    div_eq_div_iff hden hden] at hEq
  have hnum : γ * |x_A + x_T| - |x_A - x_T| = x_A * (γ - 1) + x_T * (γ + 1) :=
    mul_right_cancel₀ hden hEq
  constructor
  · by_contra hlt
    push Not at hlt
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)] at hnum
    nlinarith
  · by_contra hgt
    push Not at hgt
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)] at hnum
    nlinarith

/-- Exact collinear critical speed ratio formula when `x_A ≤ x_T`: for `0 < x_A` and `0 < γ`,
`criticalSpeedRatio x_A x_T 0 γ = (x_A * (γ + 1) + x_T * (γ - 1)) / (2 * γ * x_A)`. -/
theorem criticalSpeedRatio_of_le {x_A x_T γ : ℝ}
    (hle : x_A ≤ x_T) (hxA : 0 < x_A) (hγ : 0 < γ) :
    criticalSpeedRatio x_A x_T 0 γ = (x_A * (γ + 1) + x_T * (γ - 1)) / (2 * γ * x_A) := by
  have hden : 2 * γ * x_A ≠ 0 := by positivity
  rw [criticalSpeedRatio_zero_eq_abs, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    div_eq_div_iff hden hden]
  ring

/-- Left horizontal diameter endpoint identity `a - r_A = (1 - γ) * x_A / (1 + γ)` for `0 ≤ γ` and
`γ < 1`. -/
theorem daApolloniusAbscissa_sub_radius (x_A : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    daApolloniusAbscissa x_A γ - daApolloniusRadius x_A γ = (1 - γ) * x_A / (1 + γ) := by
  have h1 : 1 - γ ^ 2 ≠ 0 := by nlinarith
  have h2 : 1 + γ ≠ 0 := by linarith
  rw [daApolloniusAbscissa_def, daApolloniusRadius_def]
  field_simp [h1, h2]
  ring

/-- Right horizontal diameter endpoint identity `a + r_A = (1 + γ) * x_A / (1 - γ)` for `0 ≤ γ` and
`γ < 1`. -/
theorem daApolloniusAbscissa_add_radius (x_A : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    daApolloniusAbscissa x_A γ + daApolloniusRadius x_A γ = (1 + γ) * x_A / (1 - γ) := by
  have h1 : 1 - γ ^ 2 ≠ 0 := by nlinarith
  have h2 : 1 - γ ≠ 0 := by linarith
  rw [daApolloniusAbscissa_def, daApolloniusRadius_def]
  field_simp [h1, h2]
  ring

/-- Zero threshold of `collinearCriticalSpeedFormula`: for `0 < x_A` and `0 < γ`,
`collinearCriticalSpeedFormula x_A x_T γ = 0` holds if and only if
`x_T = (1 - γ) * x_A / (1 + γ)`. -/
theorem collinearCriticalSpeedFormula_eq_zero_iff {x_A x_T γ : ℝ}
    (hxA : 0 < x_A) (hγ : 0 < γ) :
    collinearCriticalSpeedFormula x_A x_T γ = 0 ↔ x_T = (1 - γ) * x_A / (1 + γ) := by
  have hden : 2 * γ * x_A ≠ 0 := by positivity
  have h1γ : 1 + γ ≠ 0 := by linarith
  rw [collinearCriticalSpeedFormula_def, div_eq_zero_iff, or_iff_left hden, eq_div_iff h1γ]
  constructor <;> intro h <;> linarith

/-- Complete collinear zero-threshold characterization: for `0 < x_A` and `0 < γ < 1`,
`criticalSpeedRatio x_A x_T 0 γ = 0` holds if and only if `x_T` equals one of the two horizontal
diameter endpoints `(1 - γ) * x_A / (1 + γ)` or `(1 + γ) * x_A / (1 - γ)`. -/
theorem criticalSpeedRatio_zero_eq_zero_iff {x_A x_T γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    criticalSpeedRatio x_A x_T 0 γ = 0 ↔
      x_T = (1 - γ) * x_A / (1 + γ) ∨ x_T = (1 + γ) * x_A / (1 - γ) := by
  rw [criticalSpeedRatio_eq_zero_iff hxA hγ0 hγ1,
    mem_daApolloniusCircle_iff_coords hxA.le hγ0.le hγ1]
  simp only [targetPos_zero, targetPos_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, sq_eq_sq_iff_eq_or_eq_neg]
  rw [← daApolloniusAbscissa_sub_radius x_A hγ0.le hγ1,
    ← daApolloniusAbscissa_add_radius x_A hγ0.le hγ1]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- Concrete counterexample to `collinearCriticalSpeedFormula` when `x_T > x_A` inside
`daApolloniusCircle`: for `x_A = 4`, `γ = 4 / 5`, `x_T = 6`, and `y_T = 0`, the Target lies
strictly inside `daApolloniusCircle 4 (4 / 5)` with `T ≠ A`, the true critical speed ratio is
`15 / 16 ∈ (0, 1)` (with genuine Target escape at `I = (36, 0)` for `α = 31 / 32 < 1`), whereas
`collinearCriticalSpeedFormula 4 6 (4 / 5) = 25 / 16 > 1`. -/
theorem collinearCriticalSpeedFormula_counterexample :
    targetPos 6 0 ∈ Metric.ball (daApolloniusCenter 4 (4 / 5)) (daApolloniusRadius 4 (4 / 5)) ∧
      targetPos 6 0 ≠ attackerPos 4 ∧
      criticalSpeedRatio 4 6 0 (4 / 5) = 15 / 16 ∧
      collinearCriticalSpeedFormula 4 6 (4 / 5) = 25 / 16 ∧
      collinearCriticalSpeedFormula 4 6 (4 / 5) ≠ criticalSpeedRatio 4 6 0 (4 / 5) ∧
      (WithLp.toLp 2 ![36, 0] ∈ daApolloniusCircle 4 (4 / 5) ∧
        dist (WithLp.toLp 2 ![36, 0]) (targetPos 6 0) <
          (31 / 32) * dist (WithLp.toLp 2 ![36, 0]) (attackerPos 4)) := by
  have hcrit : criticalSpeedRatio 4 6 0 (4 / 5) = 15 / 16 := by
    rw [criticalSpeedRatio_of_le (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hcol : collinearCriticalSpeedFormula 4 6 (4 / 5) = 25 / 16 := by
    rw [collinearCriticalSpeedFormula_def]
    norm_num
  have hT_in : targetPos 6 0 ∈
      Metric.ball (daApolloniusCenter 4 (4 / 5)) (daApolloniusRadius 4 (4 / 5)) := by
    rw [← criticalSpeedRatio_pos_iff (by norm_num) (by norm_num) (by norm_num), hcrit]
    norm_num
  have hTA : targetPos 6 0 ≠ attackerPos 4 := by
    rw [ne_eq, targetPos_eq_attackerPos_iff]
    norm_num
  let I : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![36, 0]
  have hI_mem : I ∈ daApolloniusCircle 4 (4 / 5) := by
    rw [mem_daApolloniusCircle_iff_coords (by norm_num) (by norm_num) (by norm_num),
      daApolloniusAbscissa_def, daApolloniusRadius_def]
    simp only [I, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hd_IT : dist I (targetPos 6 0) = 30 := by
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
    rw [dist_sq_fin_two]
    simp only [I, Matrix.cons_val_zero, Matrix.cons_val_one, targetPos_zero, targetPos_one]
    norm_num
  have hd_IA : dist I (attackerPos 4) = 32 := by
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
    rw [dist_sq_fin_two]
    simp only [I, Matrix.cons_val_zero, Matrix.cons_val_one, attackerPos_zero, attackerPos_one]
    norm_num
  refine ⟨hT_in, hTA, hcrit, hcol, by rw [hcol, hcrit]; norm_num, hI_mem, ?_⟩
  change dist I (targetPos 6 0) < (31 / 32) * dist I (attackerPos 4)
  rw [hd_IT, hd_IA]
  norm_num

/-- Off-axis two-dimensional benchmark witness (`y_T ≠ 0`): for `x_A = 7`, `x_T = 2`, `y_T = 12`,
and `γ = 14 / 15`, the initial distances form a `(13, 14, 15)` Heron configuration with
`atInitialDist = 13`, `dtInitialDist = 15`, `T` strictly inside `daApolloniusCircle`, and exact
critical speed ratio `15 / 196 ∈ (0, 1)`. -/
theorem criticalSpeedRatio_offAxis_witness :
    atInitialDist 7 2 12 = 13 ∧
      dtInitialDist 7 2 12 = 15 ∧
      targetPos 2 12 ∈
        Metric.ball (daApolloniusCenter 7 (14 / 15)) (daApolloniusRadius 7 (14 / 15)) ∧
      targetPos 2 12 ≠ attackerPos 7 ∧
      criticalSpeedRatio 7 2 12 (14 / 15) = 15 / 196 := by
  have h13 : ((7 : ℝ) - 2) ^ 2 + 12 ^ 2 = 13 ^ 2 := by norm_num
  have h15 : ((7 : ℝ) + 2) ^ 2 + 12 ^ 2 = 15 ^ 2 := by norm_num
  have hdA : atInitialDist 7 2 12 = 13 := by
    rw [atInitialDist_def, h13, Real.sqrt_sq (by norm_num)]
  have hdD : dtInitialDist 7 2 12 = 15 := by
    rw [dtInitialDist_def, h15, Real.sqrt_sq (by norm_num)]
  have hcrit : criticalSpeedRatio 7 2 12 (14 / 15) = 15 / 196 := by
    rw [criticalSpeedRatio_eq_initialDist, hdA, hdD]
    norm_num
  have hT_in : targetPos 2 12 ∈
      Metric.ball (daApolloniusCenter 7 (14 / 15)) (daApolloniusRadius 7 (14 / 15)) := by
    rw [← criticalSpeedRatio_pos_iff (by norm_num) (by norm_num) (by norm_num), hcrit]
    norm_num
  have hTA : targetPos 2 12 ≠ attackerPos 7 := by
    rw [ne_eq, targetPos_eq_attackerPos_iff]
    norm_num
  exact ⟨hdA, hdD, hT_in, hTA, hcrit⟩

end Papers.arxiv_1502_02747
