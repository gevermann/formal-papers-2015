module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, David W. Casbeer, Meir
   Pachter, "Active Target Defense Differential Game with a Fast Defender", arXiv:1502.02747 (v1),
   https://arxiv.org/abs/1502.02747. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Active Target Defense Differential Game: Kinematics and Pontryagin Headings

This module formalizes the realistic planar game kinematics, reduced state-space differential
dynamics, integral payoff identity, Pontryagin Hamiltonian, costate adjoint equations, terminal
transversality conditions, and optimal saddle-point heading characterizations in Lean with
standard axioms for the three-agent Target–Attacker–Defender pursuit-evasion differential game.

## Main declarations

* `Papers.«arxiv-1502.02747».targetInertialHeading`,
  `Papers.«arxiv-1502.02747».attackerInertialHeading`,
  `Papers.«arxiv-1502.02747».defenderInertialHeading`, `Papers.«arxiv-1502.02747».speedRatioAlpha`,
  `Papers.«arxiv-1502.02747».speedRatioBeta`, `Papers.«arxiv-1502.02747».HasTargetMotion`,
  `Papers.«arxiv-1502.02747».HasAttackerMotion`, `Papers.«arxiv-1502.02747».HasDefenderMotion`:
  planar Isaacs simple-motion ODE predicates on `EuclideanSpace ℝ (Fin 2)` and speed ratios.
* `Papers.«arxiv-1502.02747».rangeTDot`, `Papers.«arxiv-1502.02747».rangeDDot`,
  `Papers.«arxiv-1502.02747».losAngleDot`, `Papers.«arxiv-1502.02747».angleDot`,
  `Papers.«arxiv-1502.02747».kinematic_reduction_coords`,
  `Papers.«arxiv-1502.02747».kinematic_reduction_euclidean`,
  `Papers.«arxiv-1502.02747».kinematic_reduction_normalized`,
  `Papers.«arxiv-1502.02747».integral_rangeTDot_eq_sub`: exact polar coordinate reduction to
  reduced state-space rates and fundamental theorem of calculus payoff identity.
* `Papers.«arxiv-1502.02747».hamiltonianDG`, `Papers.«arxiv-1502.02747».costateRDot`,
  `Papers.«arxiv-1502.02747».costaterDot`, `Papers.«arxiv-1502.02747».costateThetaDot`,
  `Papers.«arxiv-1502.02747».hasDerivAt_hamiltonianDG_R`,
  `Papers.«arxiv-1502.02747».hasDerivAt_hamiltonianDG_r`,
  `Papers.«arxiv-1502.02747».hasDerivAt_hamiltonianDG_theta`: Pontryagin Hamiltonian and adjoint
  costate derivative verification `λ̇ = -∂H/∂x`.
* `Papers.«arxiv-1502.02747».optSinPsi`, `Papers.«arxiv-1502.02747».optCosPsi`,
  `Papers.«arxiv-1502.02747».optSinPhi`, `Papers.«arxiv-1502.02747».optCosPhi`,
  `Papers.«arxiv-1502.02747».optSinChi`, `Papers.«arxiv-1502.02747».optCosChi`,
  `Papers.«arxiv-1502.02747».hamiltonianDG_saddle_point`,
  `Papers.«arxiv-1502.02747».optimalHamiltonian_terminal_eq_zero_iff`,
  `Papers.«arxiv-1502.02747».existsUnique_pos_terminalCostateQuadratic`: optimal control headings,
  first- and second-order stationarity equivalences, global saddle-point inequalities, and unique
  positive terminal range costate in the fast-Defender regime `0 ≤ α < 1 < β`.

## Source correspondence

* Section II, Equations (1)–(3) (`eq:fixedT`, `eq:fixedADG`, `eq:fixedD`) and speed ratios `α, β`:
  `targetInertialHeading`, `attackerInertialHeading`, `defenderInertialHeading`,
  `speedRatioAlpha`, `speedRatioBeta`, `HasTargetMotion`, `HasAttackerMotion`,
  `HasDefenderMotion`.
* Section III, Equations (4)–(6) (`eq:dynR_DG`–`eq:dynD_DG`): `rangeTDot`, `rangeDDot`,
  `losAngleDot`, `angleDot`, `kinematic_reduction_coords`, `kinematic_reduction_euclidean`,
  `kinematic_reduction_normalized`.
* Section III, Equation (7) (`eq:costDG`): `integral_deriv_eq_sub`, `integral_rangeTDot_eq_sub`.
* Section III, Equations (8)–(11) (`eq:HamiltonianDG`, `eq:costateRDG`–`eq:costateDG`):
  `hamiltonianDG`, `costateRDot`, `costaterDot`, `costateThetaDot`,
  `hasDerivAt_hamiltonianDG_R`, `hasDerivAt_hamiltonianDG_r`, `hasDerivAt_hamiltonianDG_theta`.
* Section III, Equation (12) (`eq:DGtc`): `terminalCostateQuadratic`, `TerminalConditionsDG`,
  `optimalHamiltonian_terminal_eq_zero_iff`, `existsUnique_pos_terminalCostateQuadratic`.
* Section III, Proposition 1 (`th:DG`), Equations (13)–(28) (`eq:DGspsi`–`eq:DGp2Hchi`):
  `attackerChiSinComp`, `attackerChiCosComp`, `optSinPsi`, `optCosPsi`, `optSinPhi`, `optCosPhi`,
  `optSinChi`, `optCosChi`, `eq_optPsi_iff_stationary_strictMin`,
  `eq_optPhi_iff_stationary_strictMin`, `eq_optChi_iff_stationary_strictMax`,
  `hamiltonianDG_saddle_point`, `hamiltonianDG_optimalAngles_saddle_point`.
-/

@[expose] public section

namespace Papers.arxiv_1502_02747

/-! ### Realistic Planar Game Kinematics and Speed Ratios -/

/-- Inertial heading angle `φ̂ = φ + λ` of the Target relative to the fixed `x`-axis. -/
def targetInertialHeading (φ lam : ℝ) : ℝ := φ + lam

@[simp, grind =] theorem targetInertialHeading_def (φ lam : ℝ) :
    targetInertialHeading φ lam = φ + lam := rfl

/-- Inertial heading angle `χ̂ = λ + θ - χ` of the Attacker relative to the fixed `x`-axis. -/
def attackerInertialHeading (lam θ χ : ℝ) : ℝ := lam + θ - χ

@[simp, grind =] theorem attackerInertialHeading_def (lam θ χ : ℝ) :
    attackerInertialHeading lam θ χ = lam + θ - χ := rfl

/-- Inertial heading angle `ψ̂ = ψ + θ + λ - π` of the Defender relative to the fixed `x`-axis. -/
noncomputable def defenderInertialHeading (ψ θ lam : ℝ) : ℝ := ψ + θ + lam - Real.pi

/-- Definitional equality for `defenderInertialHeading`. -/
theorem defenderInertialHeading_def (ψ θ lam : ℝ) :
    defenderInertialHeading ψ θ lam = ψ + θ + lam - Real.pi := rfl

@[simp, grind =] theorem cos_defenderInertialHeading (ψ θ lam : ℝ) :
    Real.cos (defenderInertialHeading ψ θ lam) = -Real.cos (ψ + θ + lam) :=
  Real.cos_sub_pi (ψ + θ + lam)

@[simp, grind =] theorem sin_defenderInertialHeading (ψ θ lam : ℝ) :
    Real.sin (defenderInertialHeading ψ θ lam) = -Real.sin (ψ + θ + lam) :=
  Real.sin_sub_pi (ψ + θ + lam)

/-- Target-to-Attacker speed ratio `α = V_T / V_A`. -/
noncomputable def speedRatioAlpha (V_T V_A : ℝ) : ℝ := V_T / V_A

@[simp, grind =] theorem speedRatioAlpha_def (V_T V_A : ℝ) :
    speedRatioAlpha V_T V_A = V_T / V_A := rfl

/-- Defender-to-Attacker speed ratio `β = V_D / V_A`. -/
noncomputable def speedRatioBeta (V_D V_A : ℝ) : ℝ := V_D / V_A

@[simp, grind =] theorem speedRatioBeta_def (V_D V_A : ℝ) :
    speedRatioBeta V_D V_A = V_D / V_A := rfl

/-- Clearing the Attacker speed denominator in `speedRatioAlpha`. -/
theorem speedRatioAlpha_mul_cancel {V_T V_A : ℝ} (hVA : V_A ≠ 0) :
    speedRatioAlpha V_T V_A * V_A = V_T := div_mul_cancel₀ V_T hVA

/-- Clearing the Attacker speed denominator in `speedRatioBeta`. -/
theorem speedRatioBeta_mul_cancel {V_D V_A : ℝ} (hVA : V_A ≠ 0) :
    speedRatioBeta V_D V_A * V_A = V_D := div_mul_cancel₀ V_D hVA

/-- Subunit Target speed characterization `α < 1 ↔ V_T < V_A` when `0 < V_A`. -/
theorem speedRatioAlpha_lt_one_iff {V_T V_A : ℝ} (hVA : 0 < V_A) :
    speedRatioAlpha V_T V_A < 1 ↔ V_T < V_A := div_lt_one hVA

/-- Fast-Defender characterization `1 < β ↔ V_A < V_D` when `0 < V_A`. -/
theorem one_lt_speedRatioBeta_iff {V_D V_A : ℝ} (hVA : 0 < V_A) :
    1 < speedRatioBeta V_D V_A ↔ V_A < V_D := one_lt_div hVA

/-- Polar displacement vector `(ρ cos γ, ρ sin γ)` in the Euclidean plane `ℝ²`. -/
noncomputable def planarDisplacement (ρ γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[ρ * Real.cos γ, ρ * Real.sin γ]

@[simp, grind =] theorem planarDisplacement_zero (ρ γ : ℝ) :
    planarDisplacement ρ γ 0 = ρ * Real.cos γ := rfl

@[simp, grind =] theorem planarDisplacement_one (ρ γ : ℝ) :
    planarDisplacement ρ γ 1 = ρ * Real.sin γ := rfl

/-- Planar simple-motion velocity vector `(V cos γ, V sin γ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarVelocity (V γ : ℝ) : EuclideanSpace ℝ (Fin 2) := planarDisplacement V γ

@[simp, grind =] theorem planarVelocity_zero (V γ : ℝ) :
    planarVelocity V γ 0 = V * Real.cos γ := rfl

@[simp, grind =] theorem planarVelocity_one (V γ : ℝ) :
    planarVelocity V γ 1 = V * Real.sin γ := rfl

@[simp, grind =] theorem norm_planarDisplacement (ρ γ : ℝ) : ‖planarDisplacement ρ γ‖ = |ρ| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [planarDisplacement_zero, planarDisplacement_one, Real.norm_eq_abs, sq_abs]
  have h : (ρ * Real.cos γ) ^ 2 + (ρ * Real.sin γ) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq γ
  rw [h, Real.sqrt_sq_eq_abs]

/-- Euclidean norm of `planarVelocity V γ` equals `V` whenever `0 ≤ V`. -/
theorem norm_planarVelocity_of_nonneg {V : ℝ} (hV : 0 ≤ V) (γ : ℝ) :
    ‖planarVelocity V γ‖ = V := by
  rw [planarVelocity, norm_planarDisplacement, abs_of_nonneg hV]

/-- Euclidean distance between two planar points separated by `planarDisplacement ρ γ` equals `ρ`
whenever `0 ≤ ρ`. -/
theorem dist_eq_of_sub_eq_planarDisplacement {p q : EuclideanSpace ℝ (Fin 2)} {ρ γ : ℝ}
    (hpq : p - q = planarDisplacement ρ γ) (hρ : 0 ≤ ρ) : dist p q = ρ := by
  rw [dist_eq_norm, hpq, norm_planarDisplacement, abs_of_nonneg hρ]

/-- Planar Isaacs simple-motion ODE condition at time `t` for trajectory `p` with speed `V` and
inertial heading `γ`: `ẋ(t) = V cos γ` and `ẏ(t) = V sin γ`. -/
def HasPlanarSimpleMotion (p : ℝ → EuclideanSpace ℝ (Fin 2)) (V γ t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ p s 0) (V * Real.cos γ) t ∧ HasDerivAt (fun s ↦ p s 1) (V * Real.sin γ) t

theorem hasPlanarSimpleMotion_def (p : ℝ → EuclideanSpace ℝ (Fin 2)) (V γ t : ℝ) :
    HasPlanarSimpleMotion p V γ t ↔
      HasDerivAt (fun s ↦ p s 0) (V * Real.cos γ) t ∧
        HasDerivAt (fun s ↦ p s 1) (V * Real.sin γ) t := Iff.rfl

/-- Equivalence between coordinate-wise `HasPlanarSimpleMotion` and vector `HasDerivAt` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem hasPlanarSimpleMotion_iff_hasDerivAt (p : ℝ → EuclideanSpace ℝ (Fin 2)) (V γ t : ℝ) :
    HasPlanarSimpleMotion p V γ t ↔ HasDerivAt p (planarVelocity V γ) t := by
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have hpi : HasDerivAt (fun s ↦ WithLp.ofLp (p s)) (WithLp.ofLp (planarVelocity V γ)) t :=
      hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    exact (PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ)
      (WithLp.ofLp (p t))).comp_hasDerivAt t hpi
  · exact ⟨(PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (p t) 0).comp_hasDerivAt t hp,
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (p t) 1).comp_hasDerivAt t hp⟩

/-- Realistic planar kinematics of the Target at time `t`. -/
def HasTargetMotion (p_T : ℝ → EuclideanSpace ℝ (Fin 2)) (V_T φ lam t : ℝ) : Prop :=
  HasPlanarSimpleMotion p_T V_T (targetInertialHeading φ lam) t

/-- Realistic planar kinematics of the Attacker at time `t`. -/
def HasAttackerMotion (p_A : ℝ → EuclideanSpace ℝ (Fin 2)) (V_A lam θ χ t : ℝ) : Prop :=
  HasPlanarSimpleMotion p_A V_A (attackerInertialHeading lam θ χ) t

/-- Realistic planar kinematics of the Defender at time `t`. -/
def HasDefenderMotion (p_D : ℝ → EuclideanSpace ℝ (Fin 2)) (V_D ψ θ lam t : ℝ) : Prop :=
  HasPlanarSimpleMotion p_D V_D (defenderInertialHeading ψ θ lam) t

/-! ### Reduced State-Space Dynamics, Kinematic Reduction, and Integral Payoff -/

/-- Normalized Target-Attacker range rate `Ṙ = α cos φ - cos(θ - χ)`. -/
noncomputable def rangeTDot (α φ θ χ : ℝ) : ℝ := α * Real.cos φ - Real.cos (θ - χ)

@[simp, grind =] theorem rangeTDot_def (α φ θ χ : ℝ) :
    rangeTDot α φ θ χ = α * Real.cos φ - Real.cos (θ - χ) := rfl

/-- Normalized Defender-Attacker range rate `ṙ = -cos χ - β cos ψ`. -/
noncomputable def rangeDDot (β χ ψ : ℝ) : ℝ := -Real.cos χ - β * Real.cos ψ

@[simp, grind =] theorem rangeDDot_def (β χ ψ : ℝ) :
    rangeDDot β χ ψ = -Real.cos χ - β * Real.cos ψ := rfl

/-- Normalized Attacker-to-Target line-of-sight angular rate
`λ̇ = (α / R) sin φ - (1 / R) sin(θ - χ)`. -/
noncomputable def losAngleDot (α R φ θ χ : ℝ) : ℝ :=
  (α / R) * Real.sin φ - (1 / R) * Real.sin (θ - χ)

@[simp, grind =] theorem losAngleDot_def (α R φ θ χ : ℝ) :
    losAngleDot α R φ θ χ = (α / R) * Real.sin φ - (1 / R) * Real.sin (θ - χ) := rfl

/-- Normalized relative separation angle rate
`θ̇ = -(α / R) sin φ + (1 / R) sin(θ - χ) - (β / r) sin ψ + (1 / r) sin χ`. -/
noncomputable def angleDot (α β R r φ ψ θ χ : ℝ) : ℝ :=
  -(α / R) * Real.sin φ + (1 / R) * Real.sin (θ - χ) -
    (β / r) * Real.sin ψ + (1 / r) * Real.sin χ

@[simp, grind =] theorem angleDot_def (α β R r φ ψ θ χ : ℝ) :
    angleDot α β R r φ ψ θ χ =
      -(α / R) * Real.sin φ + (1 / R) * Real.sin (θ - χ) -
        (β / r) * Real.sin ψ + (1 / r) * Real.sin χ := rfl

/-- Decomposition of `angleDot` as Defender-Attacker angular rate minus `losAngleDot`. -/
theorem angleDot_eq_sub_losAngleDot (α β R r φ ψ θ χ : ℝ) :
    angleDot α β R r φ ψ θ χ =
      (-(β / r) * Real.sin ψ + (1 / r) * Real.sin χ) - losAngleDot α R φ θ χ := by
  simp only [angleDot_def, losAngleDot_def]; ring

private theorem polar_deriv_decomp {x y ρ μ : ℝ → ℝ} {dx dy dρ dμ t : ℝ}
    (hx_eq : ∀ s, x s = ρ s * Real.cos (μ s)) (hy_eq : ∀ s, y s = ρ s * Real.sin (μ s))
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t)
    (hρ : HasDerivAt ρ dρ t) (hμ : HasDerivAt μ dμ t) (hρ_ne : ρ t ≠ 0) :
    dρ = dx * Real.cos (μ t) + dy * Real.sin (μ t) ∧
      dμ = (-dx * Real.sin (μ t) + dy * Real.cos (μ t)) / ρ t := by
  have hx_p : HasDerivAt x (dρ * Real.cos (μ t) + ρ t * (-Real.sin (μ t) * dμ)) t := by
    rw [funext hx_eq]; exact hρ.mul ((Real.hasDerivAt_cos (μ t)).comp t hμ)
  have hy_p : HasDerivAt y (dρ * Real.sin (μ t) + ρ t * (Real.cos (μ t) * dμ)) t := by
    rw [funext hy_eq]; exact hρ.mul ((Real.hasDerivAt_sin (μ t)).comp t hμ)
  have hdx := hx.unique hx_p; have hdy := hy.unique hy_p
  have hcs := Real.cos_sq_add_sin_sq (μ t)
  refine ⟨by rw [hdx, hdy]; linear_combination -dρ * hcs, ?_⟩
  rw [eq_div_iff hρ_ne, hdx, hdy]; linear_combination -dμ * ρ t * hcs

/-- Exact coordinate kinematic reduction from realistic planar simple-motion equations to the
reduced state-space rates for `(R, r, λ, θ)` at any non-zero `V_A`, `R(t)`, and `r(t)`. -/
theorem kinematic_reduction_coords
    {x_T y_T x_A y_A x_D y_D R r lam θ : ℝ → ℝ}
    {V_T V_A V_D φ ψ χ R' r' lam' θ' t : ℝ}
    (hTA_x : ∀ s, x_T s - x_A s = R s * Real.cos (lam s))
    (hTA_y : ∀ s, y_T s - y_A s = R s * Real.sin (lam s))
    (hDA_x : ∀ s, x_D s - x_A s = r s * Real.cos (lam s + θ s))
    (hDA_y : ∀ s, y_D s - y_A s = r s * Real.sin (lam s + θ s))
    (hR_ne : R t ≠ 0) (hr_ne : r t ≠ 0) (hVA : V_A ≠ 0)
    (hx_T : HasDerivAt x_T (V_T * Real.cos (targetInertialHeading φ (lam t))) t)
    (hy_T : HasDerivAt y_T (V_T * Real.sin (targetInertialHeading φ (lam t))) t)
    (hx_A : HasDerivAt x_A (V_A * Real.cos (attackerInertialHeading (lam t) (θ t) χ)) t)
    (hy_A : HasDerivAt y_A (V_A * Real.sin (attackerInertialHeading (lam t) (θ t) χ)) t)
    (hx_D : HasDerivAt x_D (V_D * Real.cos (defenderInertialHeading ψ (θ t) (lam t))) t)
    (hy_D : HasDerivAt y_D (V_D * Real.sin (defenderInertialHeading ψ (θ t) (lam t))) t)
    (hR : HasDerivAt R R' t) (hr : HasDerivAt r r' t)
    (hlam : HasDerivAt lam lam' t) (hθ : HasDerivAt θ θ' t) :
    R' = V_A * rangeTDot (speedRatioAlpha V_T V_A) φ (θ t) χ ∧
      r' = V_A * rangeDDot (speedRatioBeta V_D V_A) χ ψ ∧
      lam' = V_A * losAngleDot (speedRatioAlpha V_T V_A) (R t) φ (θ t) χ ∧
      θ' = V_A * angleDot (speedRatioAlpha V_T V_A) (speedRatioBeta V_D V_A)
        (R t) (r t) φ ψ (θ t) χ := by
  obtain ⟨hR_raw, hlam_raw⟩ := polar_deriv_decomp hTA_x hTA_y
    (hx_T.sub hx_A) (hy_T.sub hy_A) hR hlam hR_ne
  obtain ⟨hr_raw, hμ_raw⟩ := polar_deriv_decomp hDA_x hDA_y
    (hx_D.sub hx_A) (hy_D.sub hy_A) hr (hlam.add hθ) hr_ne
  have hcos_T : Real.cos (targetInertialHeading φ (lam t)) * Real.cos (lam t) +
      Real.sin (targetInertialHeading φ (lam t)) * Real.sin (lam t) = Real.cos φ := by
    rw [← Real.cos_sub]; exact congrArg Real.cos (by simp [targetInertialHeading_def])
  have hcos_A1 : Real.cos (attackerInertialHeading (lam t) (θ t) χ) * Real.cos (lam t) +
      Real.sin (attackerInertialHeading (lam t) (θ t) χ) * Real.sin (lam t) =
      Real.cos (θ t - χ) := by
    rw [← Real.cos_sub]; exact congrArg Real.cos (by simp [attackerInertialHeading_def]; ring)
  have hsin_T : Real.sin (targetInertialHeading φ (lam t)) * Real.cos (lam t) -
      Real.cos (targetInertialHeading φ (lam t)) * Real.sin (lam t) = Real.sin φ := by
    rw [← Real.sin_sub]; exact congrArg Real.sin (by simp [targetInertialHeading_def])
  have hsin_A1 : Real.sin (attackerInertialHeading (lam t) (θ t) χ) * Real.cos (lam t) -
      Real.cos (attackerInertialHeading (lam t) (θ t) χ) * Real.sin (lam t) =
      Real.sin (θ t - χ) := by
    rw [← Real.sin_sub]; exact congrArg Real.sin (by simp [attackerInertialHeading_def]; ring)
  have hcos_D : Real.cos (defenderInertialHeading ψ (θ t) (lam t)) * Real.cos (lam t + θ t) +
      Real.sin (defenderInertialHeading ψ (θ t) (lam t)) * Real.sin (lam t + θ t) =
      -Real.cos ψ := by
    rw [cos_defenderInertialHeading, sin_defenderInertialHeading]
    have hsub := Real.cos_sub (ψ + θ t + lam t) (lam t + θ t)
    rw [show ψ + θ t + lam t - (lam t + θ t) = ψ by ring] at hsub; linarith
  have hcos_A2 : Real.cos (attackerInertialHeading (lam t) (θ t) χ) * Real.cos (lam t + θ t) +
      Real.sin (attackerInertialHeading (lam t) (θ t) χ) * Real.sin (lam t + θ t) =
      Real.cos χ := by
    rw [← Real.cos_sub, show attackerInertialHeading (lam t) (θ t) χ - (lam t + θ t) = -χ by
      simp [attackerInertialHeading_def], Real.cos_neg]
  have hsin_D : Real.sin (defenderInertialHeading ψ (θ t) (lam t)) * Real.cos (lam t + θ t) -
      Real.cos (defenderInertialHeading ψ (θ t) (lam t)) * Real.sin (lam t + θ t) =
      -Real.sin ψ := by
    rw [cos_defenderInertialHeading, sin_defenderInertialHeading]
    have hsub := Real.sin_sub (ψ + θ t + lam t) (lam t + θ t)
    rw [show ψ + θ t + lam t - (lam t + θ t) = ψ by ring] at hsub; linarith
  have hsin_A2 : Real.sin (attackerInertialHeading (lam t) (θ t) χ) * Real.cos (lam t + θ t) -
      Real.cos (attackerInertialHeading (lam t) (θ t) χ) * Real.sin (lam t + θ t) =
      -Real.sin χ := by
    rw [← Real.sin_sub, show attackerInertialHeading (lam t) (θ t) χ - (lam t + θ t) = -χ by
      simp [attackerInertialHeading_def], Real.sin_neg]
  have hlam_eq : lam' = V_A * losAngleDot (speedRatioAlpha V_T V_A) (R t) φ (θ t) χ := by
    rw [hlam_raw, losAngleDot_def, speedRatioAlpha_def]; field_simp [hR_ne, hVA]
    linear_combination V_T * hsin_T - V_A * hsin_A1
  have hμ_eq : lam' + θ' =
      V_A * (-(speedRatioBeta V_D V_A / r t) * Real.sin ψ + (1 / r t) * Real.sin χ) := by
    rw [hμ_raw, speedRatioBeta_def]; field_simp [hr_ne, hVA]
    linear_combination V_D * hsin_D - V_A * hsin_A2
  refine ⟨?_, ?_, hlam_eq, by rw [angleDot_eq_sub_losAngleDot]; linarith⟩
  · rw [hR_raw, rangeTDot_def, speedRatioAlpha_def]; field_simp [hVA]
    linear_combination V_T * hcos_T - V_A * hcos_A1
  · rw [hr_raw, rangeDDot_def, speedRatioBeta_def]; field_simp [hVA]
    linear_combination V_D * hcos_D - V_A * hcos_A2

/-- Vector-valued kinematic reduction on `EuclideanSpace ℝ (Fin 2)` from `HasTargetMotion`,
`HasAttackerMotion`, and `HasDefenderMotion` to the reduced state-space dynamics. -/
theorem kinematic_reduction_euclidean
    {p_T p_A p_D : ℝ → EuclideanSpace ℝ (Fin 2)} {R r lam θ : ℝ → ℝ}
    {V_T V_A V_D φ ψ χ R' r' lam' θ' t : ℝ}
    (hTA : ∀ s, p_T s - p_A s = planarDisplacement (R s) (lam s))
    (hDA : ∀ s, p_D s - p_A s = planarDisplacement (r s) (lam s + θ s))
    (hR_ne : R t ≠ 0) (hr_ne : r t ≠ 0) (hVA : V_A ≠ 0)
    (hT : HasTargetMotion p_T V_T φ (lam t) t)
    (hA : HasAttackerMotion p_A V_A (lam t) (θ t) χ t)
    (hD : HasDefenderMotion p_D V_D ψ (θ t) (lam t) t)
    (hR : HasDerivAt R R' t) (hr : HasDerivAt r r' t)
    (hlam : HasDerivAt lam lam' t) (hθ : HasDerivAt θ θ' t) :
    R' = V_A * rangeTDot (speedRatioAlpha V_T V_A) φ (θ t) χ ∧
      r' = V_A * rangeDDot (speedRatioBeta V_D V_A) χ ψ ∧
      lam' = V_A * losAngleDot (speedRatioAlpha V_T V_A) (R t) φ (θ t) χ ∧
      θ' = V_A * angleDot (speedRatioAlpha V_T V_A) (speedRatioBeta V_D V_A)
        (R t) (r t) φ ψ (θ t) χ :=
  kinematic_reduction_coords
    (fun s ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hTA s))
    (fun s ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hTA s))
    (fun s ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hDA s))
    (fun s ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hDA s))
    hR_ne hr_ne hVA hT.1 hT.2 hA.1 hA.2 hD.1 hD.2 hR hr hlam hθ

/-- Unit-speed (`V_A = 1`, `V_T = α`, `V_D = β`) specialization of `kinematic_reduction_euclidean`,
yielding the normalized reduced state-space differential equations verbatim. -/
theorem kinematic_reduction_normalized
    {p_T p_A p_D : ℝ → EuclideanSpace ℝ (Fin 2)} {R r lam θ : ℝ → ℝ}
    {α β φ ψ χ R' r' lam' θ' t : ℝ}
    (hTA : ∀ s, p_T s - p_A s = planarDisplacement (R s) (lam s))
    (hDA : ∀ s, p_D s - p_A s = planarDisplacement (r s) (lam s + θ s))
    (hR_ne : R t ≠ 0) (hr_ne : r t ≠ 0)
    (hT : HasTargetMotion p_T α φ (lam t) t)
    (hA : HasAttackerMotion p_A 1 (lam t) (θ t) χ t)
    (hD : HasDefenderMotion p_D β ψ (θ t) (lam t) t)
    (hR : HasDerivAt R R' t) (hr : HasDerivAt r r' t)
    (hlam : HasDerivAt lam lam' t) (hθ : HasDerivAt θ θ' t) :
    R' = rangeTDot α φ (θ t) χ ∧ r' = rangeDDot β χ ψ ∧
      lam' = losAngleDot α (R t) φ (θ t) χ ∧ θ' = angleDot α β (R t) (r t) φ ψ (θ t) χ := by
  simpa [speedRatioAlpha, speedRatioBeta] using
    kinematic_reduction_euclidean hTA hDA hR_ne hr_ne one_ne_zero hT hA hD hR hr hlam hθ

/-- Fundamental theorem of calculus identity for any trajectory `R` with derivative `dR` on
`Set.uIcc t₀ tf`: `∫ t in t₀..tf, dR t = R tf - R t₀`. -/
theorem integral_deriv_eq_sub {R dR : ℝ → ℝ} {t₀ tf : ℝ}
    (hderiv : ∀ t ∈ Set.uIcc t₀ tf, HasDerivAt R (dR t) t)
    (hint : IntervalIntegrable dR MeasureTheory.volume t₀ tf) :
    (∫ t in t₀..tf, dR t) = R tf - R t₀ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Running-cost payoff equivalence: along any reduced-state trajectory satisfying
`Ṙ(t) = rangeTDot α (φ t) (θ t) (χ t)` on `Set.uIcc t₀ tf`, `J = R tf - R t₀`. -/
theorem integral_rangeTDot_eq_sub {R φ θ χ : ℝ → ℝ} {α t₀ tf : ℝ}
    (hderiv : ∀ t ∈ Set.uIcc t₀ tf, HasDerivAt R (rangeTDot α (φ t) (θ t) (χ t)) t)
    (hint : IntervalIntegrable (fun t ↦ rangeTDot α (φ t) (θ t) (χ t))
      MeasureTheory.volume t₀ tf) :
    (∫ t in t₀..tf, rangeTDot α (φ t) (θ t) (χ t)) = R tf - R t₀ ∧
      -(∫ t in t₀..tf, rangeTDot α (φ t) (θ t) (χ t)) = R t₀ - R tf := by
  have hJ := integral_deriv_eq_sub hderiv hint
  exact ⟨hJ, by linarith⟩

/-! ### Pontryagin Hamiltonian and Costate Adjoint Dynamics -/

/-- Pontryagin Hamiltonian `H` of the active target defense differential game, formulated with
running cost `-Ṙ` so the Target–Defender team minimizes `H` over `(φ, ψ)` and the Attacker
maximizes `H` over `χ`. -/
noncomputable def hamiltonianDG (α β R r θ lamR lamr lamθ φ ψ χ : ℝ) : ℝ :=
  Real.cos (θ - χ) - α * Real.cos φ +
    (α * Real.cos φ - Real.cos (θ - χ)) * lamR -
    (Real.cos χ + β * Real.cos ψ) * lamr +
    (-(α / R) * Real.sin φ + (1 / R) * Real.sin (θ - χ) -
      (β / r) * Real.sin ψ + (1 / r) * Real.sin χ) * lamθ

@[simp, grind =] theorem hamiltonianDG_def (α β R r θ lamR lamr lamθ φ ψ χ : ℝ) :
    hamiltonianDG α β R r θ lamR lamr lamθ φ ψ χ =
      Real.cos (θ - χ) - α * Real.cos φ +
        (α * Real.cos φ - Real.cos (θ - χ)) * lamR -
        (Real.cos χ + β * Real.cos ψ) * lamr +
        (-(α / R) * Real.sin φ + (1 / R) * Real.sin (θ - χ) -
          (β / r) * Real.sin ψ + (1 / r) * Real.sin χ) * lamθ := rfl

/-- Decomposition of `hamiltonianDG` as running cost `-rangeTDot` plus costate inner product. -/
theorem hamiltonianDG_eq_pontryagin (α β R r θ lamR lamr lamθ φ ψ χ : ℝ) :
    hamiltonianDG α β R r θ lamR lamr lamθ φ ψ χ =
      -rangeTDot α φ θ χ + rangeTDot α φ θ χ * lamR +
        rangeDDot β χ ψ * lamr + angleDot α β R r φ ψ θ χ * lamθ := by
  simp only [hamiltonianDG_def, rangeTDot_def, rangeDDot_def, angleDot_def]; ring

/-- Factored form of `hamiltonianDG` grouping `(1 - lamR)`. -/
theorem hamiltonianDG_eq_factored (α β R r θ lamR lamr lamθ φ ψ χ : ℝ) :
    hamiltonianDG α β R r θ lamR lamr lamθ φ ψ χ =
      (1 - lamR) * (Real.cos (θ - χ) - α * Real.cos φ) -
        (Real.cos χ + β * Real.cos ψ) * lamr +
        (-(α / R) * Real.sin φ + (1 / R) * Real.sin (θ - χ) -
          (β / r) * Real.sin ψ + (1 / r) * Real.sin χ) * lamθ := by
  simp only [hamiltonianDG_def]; ring

/-- Adjoint costate rate `λ̇_R = (λ_θ / R²) (sin(θ - χ) - α sin φ)`. -/
noncomputable def costateRDot (α R θ lamθ φ χ : ℝ) : ℝ :=
  (lamθ / R ^ 2) * (Real.sin (θ - χ) - α * Real.sin φ)

@[simp, grind =] theorem costateRDot_def (α R θ lamθ φ χ : ℝ) :
    costateRDot α R θ lamθ φ χ = (lamθ / R ^ 2) * (Real.sin (θ - χ) - α * Real.sin φ) := rfl

/-- Adjoint costate rate `λ̇_r = (λ_θ / r²) (sin χ - β sin ψ)`. -/
noncomputable def costaterDot (β r lamθ ψ χ : ℝ) : ℝ :=
  (lamθ / r ^ 2) * (Real.sin χ - β * Real.sin ψ)

@[simp, grind =] theorem costaterDot_def (β r lamθ ψ χ : ℝ) :
    costaterDot β r lamθ ψ χ = (lamθ / r ^ 2) * (Real.sin χ - β * Real.sin ψ) := rfl

/-- Adjoint costate rate `λ̇_θ = (1 - λ_R) sin(θ - χ) - (λ_θ / R) cos(θ - χ)`. -/
noncomputable def costateThetaDot (R θ lamR lamθ χ : ℝ) : ℝ :=
  (1 - lamR) * Real.sin (θ - χ) - (lamθ / R) * Real.cos (θ - χ)

@[simp, grind =] theorem costateThetaDot_def (R θ lamR lamθ χ : ℝ) :
    costateThetaDot R θ lamR lamθ χ =
      (1 - lamR) * Real.sin (θ - χ) - (lamθ / R) * Real.cos (θ - χ) := rfl

/-- Adjoint verification for `R`: `∂H/∂R = -costateRDot` whenever `R ≠ 0`. -/
theorem hasDerivAt_hamiltonianDG_R {R : ℝ} (hR : R ≠ 0)
    (α β r θ lamR lamr lamθ φ ψ χ : ℝ) :
    HasDerivAt (fun R' ↦ hamiltonianDG α β R' r θ lamR lamr lamθ φ ψ χ)
      (-costateRDot α R θ lamθ φ χ) R := by
  have h_eq : (fun R' ↦ hamiltonianDG α β R' r θ lamR lamr lamθ φ ψ χ) =
      fun R' : ℝ ↦ (Real.cos (θ - χ) - α * Real.cos φ +
        (α * Real.cos φ - Real.cos (θ - χ)) * lamR - (Real.cos χ + β * Real.cos ψ) * lamr +
        (-(β / r) * Real.sin ψ + (1 / r) * Real.sin χ) * lamθ) +
        R'⁻¹ * ((-α * Real.sin φ + Real.sin (θ - χ)) * lamθ) := by
    ext R'; simp only [hamiltonianDG_def, div_eq_mul_inv]; ring
  rw [h_eq]
  convert (hasDerivAt_const R _).add ((hasDerivAt_inv hR).mul_const _) using 1
  simp only [costateRDot_def, div_eq_mul_inv]; ring

/-- Adjoint verification for `r`: `∂H/∂r = -costaterDot` whenever `r ≠ 0`. -/
theorem hasDerivAt_hamiltonianDG_r {r : ℝ} (hr : r ≠ 0)
    (α β R θ lamR lamr lamθ φ ψ χ : ℝ) :
    HasDerivAt (fun r' ↦ hamiltonianDG α β R r' θ lamR lamr lamθ φ ψ χ)
      (-costaterDot β r lamθ ψ χ) r := by
  have h_eq : (fun r' ↦ hamiltonianDG α β R r' θ lamR lamr lamθ φ ψ χ) =
      fun r' : ℝ ↦ (Real.cos (θ - χ) - α * Real.cos φ +
        (α * Real.cos φ - Real.cos (θ - χ)) * lamR - (Real.cos χ + β * Real.cos ψ) * lamr +
        (-(α / R) * Real.sin φ + (1 / R) * Real.sin (θ - χ)) * lamθ) +
        r'⁻¹ * ((-β * Real.sin ψ + Real.sin χ) * lamθ) := by
    ext r'; simp only [hamiltonianDG_def, div_eq_mul_inv]; ring
  rw [h_eq]
  convert (hasDerivAt_const r _).add ((hasDerivAt_inv hr).mul_const _) using 1
  simp only [costaterDot_def, div_eq_mul_inv]; ring

/-- Adjoint verification for `θ`: `∂H/∂θ = -costateThetaDot`. -/
theorem hasDerivAt_hamiltonianDG_theta (α β R r θ lamR lamr lamθ φ ψ χ : ℝ) :
    HasDerivAt (fun θ' ↦ hamiltonianDG α β R r θ' lamR lamr lamθ φ ψ χ)
      (-costateThetaDot R θ lamR lamθ χ) θ := by
  have hsub : HasDerivAt (fun θ' : ℝ ↦ θ' - χ) 1 θ := (hasDerivAt_id θ).sub_const χ
  have h_eq : (fun θ' ↦ hamiltonianDG α β R r θ' lamR lamr lamθ φ ψ χ) =
      fun θ' : ℝ ↦ Real.cos (θ' - χ) * (1 - lamR) + Real.sin (θ' - χ) * (lamθ / R) +
        (-α * Real.cos φ * (1 - lamR) - (Real.cos χ + β * Real.cos ψ) * lamr +
          (-(α / R) * Real.sin φ - (β / r) * Real.sin ψ + (1 / r) * Real.sin χ) * lamθ) := by
    ext θ'; simp only [hamiltonianDG_def, div_eq_mul_inv]; ring
  rw [h_eq]
  convert ((hsub.cos.mul_const _).add (hsub.sin.mul_const _)).add (hasDerivAt_const θ _) using 1
  simp only [costateThetaDot_def]; ring

/-! ### Optimal Control Headings and Global Saddle Point of the Hamiltonian -/

/-- Auxiliary sine numerator `χ_s = (1 - λ_R) sin θ - (λ_θ / R) cos θ + λ_θ / r` for the Attacker
optimal heading. -/
noncomputable def attackerChiSinComp (R r θ lamR lamθ : ℝ) : ℝ :=
  (1 - lamR) * Real.sin θ - (lamθ / R) * Real.cos θ + lamθ / r

@[simp, grind =] theorem attackerChiSinComp_def (R r θ lamR lamθ : ℝ) :
    attackerChiSinComp R r θ lamR lamθ =
      (1 - lamR) * Real.sin θ - (lamθ / R) * Real.cos θ + lamθ / r := rfl

/-- Auxiliary cosine numerator `χ_c = (1 - λ_R) cos θ + (λ_θ / R) sin θ - λ_r` for the Attacker
optimal heading. -/
noncomputable def attackerChiCosComp (R θ lamR lamr lamθ : ℝ) : ℝ :=
  (1 - lamR) * Real.cos θ + (lamθ / R) * Real.sin θ - lamr

@[simp, grind =] theorem attackerChiCosComp_def (R θ lamR lamr lamθ : ℝ) :
    attackerChiCosComp R θ lamR lamr lamθ =
      (1 - lamR) * Real.cos θ + (lamθ / R) * Real.sin θ - lamr := rfl

/-- Additive separation of `hamiltonianDG` into Attacker (`χ`), Target (`φ`), and Defender (`ψ`)
inner products. -/
theorem hamiltonianDG_eq_separated (α β R r θ lamR lamr lamθ φ ψ χ : ℝ) :
    hamiltonianDG α β R r θ lamR lamr lamθ φ ψ χ =
      (attackerChiSinComp R r θ lamR lamθ * Real.sin χ +
        attackerChiCosComp R θ lamR lamr lamθ * Real.cos χ) -
      α * ((1 - lamR) * Real.cos φ + (lamθ / R) * Real.sin φ) -
      β * (lamr * Real.cos ψ + (lamθ / r) * Real.sin ψ) := by
  simp only [hamiltonianDG_def, attackerChiSinComp_def, attackerChiCosComp_def,
    Real.cos_sub, Real.sin_sub, div_eq_mul_inv]; ring

/-- Optimal Defender heading sine `sin ψ* = λ_θ / (r √(λ_r² + (λ_θ / r)²))`. -/
noncomputable def optSinPsi (r lamr lamθ : ℝ) : ℝ :=
  lamθ / (r * Real.sqrt (lamr ^ 2 + (lamθ / r) ^ 2))

@[simp, grind =] theorem optSinPsi_def (r lamr lamθ : ℝ) :
    optSinPsi r lamr lamθ = lamθ / (r * Real.sqrt (lamr ^ 2 + (lamθ / r) ^ 2)) := rfl

/-- Optimal Defender heading cosine `cos ψ* = λ_r / √(λ_r² + (λ_θ / r)²)`. -/
noncomputable def optCosPsi (r lamr lamθ : ℝ) : ℝ :=
  lamr / Real.sqrt (lamr ^ 2 + (lamθ / r) ^ 2)

@[simp, grind =] theorem optCosPsi_def (r lamr lamθ : ℝ) :
    optCosPsi r lamr lamθ = lamr / Real.sqrt (lamr ^ 2 + (lamθ / r) ^ 2) := rfl

/-- Optimal Target heading sine `sin φ* = λ_θ / (R √((1 - λ_R)² + (λ_θ / R)²))`. -/
noncomputable def optSinPhi (R lamR lamθ : ℝ) : ℝ :=
  lamθ / (R * Real.sqrt ((1 - lamR) ^ 2 + (lamθ / R) ^ 2))

@[simp, grind =] theorem optSinPhi_def (R lamR lamθ : ℝ) :
    optSinPhi R lamR lamθ = lamθ / (R * Real.sqrt ((1 - lamR) ^ 2 + (lamθ / R) ^ 2)) := rfl

/-- Optimal Target heading cosine `cos φ* = (1 - λ_R) / √((1 - λ_R)² + (λ_θ / R)²)`. -/
noncomputable def optCosPhi (R lamR lamθ : ℝ) : ℝ :=
  (1 - lamR) / Real.sqrt ((1 - lamR) ^ 2 + (lamθ / R) ^ 2)

@[simp, grind =] theorem optCosPhi_def (R lamR lamθ : ℝ) :
    optCosPhi R lamR lamθ = (1 - lamR) / Real.sqrt ((1 - lamR) ^ 2 + (lamθ / R) ^ 2) := rfl

/-- Optimal Attacker heading sine `sin χ* = χ_s / √(χ_s² + χ_c²)`. -/
noncomputable def optSinChi (R r θ lamR lamr lamθ : ℝ) : ℝ :=
  let χs := attackerChiSinComp R r θ lamR lamθ
  let χc := attackerChiCosComp R θ lamR lamr lamθ
  χs / Real.sqrt (χs ^ 2 + χc ^ 2)

@[simp, grind =] theorem optSinChi_def (R r θ lamR lamr lamθ : ℝ) :
    optSinChi R r θ lamR lamr lamθ =
      attackerChiSinComp R r θ lamR lamθ /
        Real.sqrt (attackerChiSinComp R r θ lamR lamθ ^ 2 +
          attackerChiCosComp R θ lamR lamr lamθ ^ 2) := rfl

/-- Optimal Attacker heading cosine `cos χ* = χ_c / √(χ_s² + χ_c²)`. -/
noncomputable def optCosChi (R r θ lamR lamr lamθ : ℝ) : ℝ :=
  let χs := attackerChiSinComp R r θ lamR lamθ
  let χc := attackerChiCosComp R θ lamR lamr lamθ
  χc / Real.sqrt (χs ^ 2 + χc ^ 2)

@[simp, grind =] theorem optCosChi_def (R r θ lamR lamr lamθ : ℝ) :
    optCosChi R r θ lamR lamr lamθ =
      attackerChiCosComp R θ lamR lamr lamθ /
        Real.sqrt (attackerChiSinComp R r θ lamR lamθ ^ 2 +
          attackerChiCosComp R θ lamR lamr lamθ ^ 2) := rfl

/-- Canonical Defender optimal heading angle `ψ* ∈ (-π, π]` constructed via `Complex.arg`. -/
noncomputable def optimalPsiAngle (r lamr lamθ : ℝ) : ℝ := Complex.arg ⟨lamr, lamθ / r⟩

/-- Canonical Target optimal heading angle `φ* ∈ (-π, π]` constructed via `Complex.arg`. -/
noncomputable def optimalPhiAngle (R lamR lamθ : ℝ) : ℝ := Complex.arg ⟨1 - lamR, lamθ / R⟩

/-- Canonical Attacker optimal heading angle `χ* ∈ (-π, π]` constructed via `Complex.arg`. -/
noncomputable def optimalChiAngle (R r θ lamR lamr lamθ : ℝ) : ℝ :=
  Complex.arg ⟨attackerChiCosComp R θ lamR lamr lamθ, attackerChiSinComp R r θ lamR lamθ⟩

private theorem cos_sin_linear_le_sqrt (a b γ : ℝ) :
    a * Real.cos γ + b * Real.sin γ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : (a * Real.cos γ + b * Real.sin γ) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have hid : (a * Real.cos γ + b * Real.sin γ) ^ 2 +
        (a * Real.sin γ - b * Real.cos γ) ^ 2 = a ^ 2 + b ^ 2 := by
      linear_combination (a ^ 2 + b ^ 2) * Real.cos_sq_add_sin_sq γ
    linarith [sq_nonneg (a * Real.sin γ - b * Real.cos γ)]
  exact le_trans (le_abs_self _) (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq)

private theorem norm_pair_sq_add_sq {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (b / Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 + (a / Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = 1 := by
  have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, add_comm (b ^ 2), div_self hab]

private theorem arg_sin_cos_of_ne_zero {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    Real.sin (Complex.arg ⟨a, b⟩) = b / Real.sqrt (a ^ 2 + b ^ 2) ∧
      Real.cos (Complex.arg ⟨a, b⟩) = a / Real.sqrt (a ^ 2 + b ^ 2) := by
  let z : ℂ := ⟨a, b⟩
  have hz : z ≠ 0 := fun h0 ↦ hab (by
    have ha : a = 0 := congrArg Complex.re h0
    have hb : b = 0 := congrArg Complex.im h0
    simp [ha, hb])
  have hnorm : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := Complex.norm_eq_sqrt_sq_add_sq z
  exact ⟨by rw [Complex.sin_arg, ← hnorm], by rw [Complex.cos_arg hz, ← hnorm]⟩

private theorem cos_sin_arg_eq_sqrt (a b : ℝ) :
    a * Real.cos (Complex.arg ⟨a, b⟩) + b * Real.sin (Complex.arg ⟨a, b⟩) =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb]
  · obtain ⟨hs, hc⟩ := arg_sin_cos_of_ne_zero hab
    set S := Real.sqrt (a ^ 2 + b ^ 2)
    have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hS_sq : S ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    rw [hs, hc, show a * (a / S) + b * (b / S) = (a ^ 2 + b ^ 2) / S by ring, ← hS_sq, sq,
      mul_div_cancel_left₀ _ hS_ne]

private theorem eq_normalized_iff_stationary_pos {a b γ : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (Real.sin γ = b / Real.sqrt (a ^ 2 + b ^ 2) ∧
        Real.cos γ = a / Real.sqrt (a ^ 2 + b ^ 2)) ↔
      (a * Real.sin γ - b * Real.cos γ = 0 ∧ 0 < a * Real.cos γ + b * Real.sin γ) := by
  set S := Real.sqrt (a ^ 2 + b ^ 2)
  have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hpos
  have hS_sq : S ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  constructor
  · rintro ⟨hsin, hcos⟩
    rw [hsin, hcos]; refine ⟨by ring, ?_⟩
    have h_eq : a * (a / S) + b * (b / S) = S := by
      rw [show a * (a / S) + b * (b / S) = (a ^ 2 + b ^ 2) / S by ring, ← hS_sq, sq,
        mul_div_cancel_left₀ _ hS_pos.ne']
    linarith
  · rintro ⟨hstat, hsec⟩
    set u := a * Real.cos γ + b * Real.sin γ
    have hu_sq : u ^ 2 = S ^ 2 := by
      have hid : u ^ 2 + (a * Real.sin γ - b * Real.cos γ) ^ 2 = a ^ 2 + b ^ 2 := by
        dsimp only [u]; linear_combination (a ^ 2 + b ^ 2) * Real.cos_sq_add_sin_sq γ
      rw [hstat] at hid; linarith
    have hu_eq : u = S := (sq_eq_sq₀ hsec.le hS_pos.le).mp hu_sq
    have hsin_mul : S ^ 2 * Real.sin γ = b * S := by
      calc S ^ 2 * Real.sin γ = b * u + a * (a * Real.sin γ - b * Real.cos γ) := by
            rw [hS_sq]; dsimp only [u]; ring
        _ = b * S := by rw [hu_eq, hstat]; ring
    have hcos_mul : S ^ 2 * Real.cos γ = a * S := by
      calc S ^ 2 * Real.cos γ = a * u - b * (a * Real.sin γ - b * Real.cos γ) := by
            rw [hS_sq]; dsimp only [u]; ring
        _ = a * S := by rw [hu_eq, hstat]; ring
    exact ⟨(eq_div_iff hS_pos.ne').mpr (mul_right_cancel₀ hS_pos.ne' (by linarith)),
      (eq_div_iff hS_pos.ne').mpr (mul_right_cancel₀ hS_pos.ne' (by linarith))⟩

/-- Unit-circle identity `sin² ψ* + cos² ψ* = 1` for the Defender optimal heading. -/
theorem optSinPsi_sq_add_optCosPsi_sq {r lamr lamθ : ℝ} (h : lamr ^ 2 + (lamθ / r) ^ 2 ≠ 0) :
    optSinPsi r lamr lamθ ^ 2 + optCosPsi r lamr lamθ ^ 2 = 1 := by
  simpa only [optSinPsi_def, optCosPsi_def, div_div] using norm_pair_sq_add_sq h

/-- Unit-circle identity `sin² φ* + cos² φ* = 1` for the Target optimal heading. -/
theorem optSinPhi_sq_add_optCosPhi_sq {R lamR lamθ : ℝ}
    (h : (1 - lamR) ^ 2 + (lamθ / R) ^ 2 ≠ 0) :
    optSinPhi R lamR lamθ ^ 2 + optCosPhi R lamR lamθ ^ 2 = 1 := by
  simpa only [optSinPhi_def, optCosPhi_def, div_div] using norm_pair_sq_add_sq h

/-- Unit-circle identity `sin² χ* + cos² χ* = 1` for the Attacker optimal heading. -/
theorem optSinChi_sq_add_optCosChi_sq {R r θ lamR lamr lamθ : ℝ}
    (h : attackerChiSinComp R r θ lamR lamθ ^ 2 +
      attackerChiCosComp R θ lamR lamr lamθ ^ 2 ≠ 0) :
    optSinChi R r θ lamR lamr lamθ ^ 2 + optCosChi R r θ lamR lamr lamθ ^ 2 = 1 := by
  simpa only [optSinChi_def, optCosChi_def, add_comm] using
    norm_pair_sq_add_sq (a := attackerChiCosComp R θ lamR lamr lamθ)
      (b := attackerChiSinComp R r θ lamR lamθ) (by rwa [add_comm])

/-- Realization of `(optSinPsi, optCosPsi)` by `optimalPsiAngle`. -/
theorem sin_cos_optimalPsiAngle {r lamr lamθ : ℝ} (h : lamr ^ 2 + (lamθ / r) ^ 2 ≠ 0) :
    Real.sin (optimalPsiAngle r lamr lamθ) = optSinPsi r lamr lamθ ∧
      Real.cos (optimalPsiAngle r lamr lamθ) = optCosPsi r lamr lamθ := by
  simpa only [optimalPsiAngle, optSinPsi_def, optCosPsi_def, div_div] using
    arg_sin_cos_of_ne_zero h

/-- Existence of a Defender heading angle realizing `(optSinPsi, optCosPsi)`. -/
theorem exists_angle_optPsi {r lamr lamθ : ℝ} (h : lamr ^ 2 + (lamθ / r) ^ 2 ≠ 0) :
    ∃ ψ : ℝ, Real.sin ψ = optSinPsi r lamr lamθ ∧ Real.cos ψ = optCosPsi r lamr lamθ :=
  ⟨optimalPsiAngle r lamr lamθ, sin_cos_optimalPsiAngle h⟩

/-- Realization of `(optSinPhi, optCosPhi)` by `optimalPhiAngle`. -/
theorem sin_cos_optimalPhiAngle {R lamR lamθ : ℝ} (h : (1 - lamR) ^ 2 + (lamθ / R) ^ 2 ≠ 0) :
    Real.sin (optimalPhiAngle R lamR lamθ) = optSinPhi R lamR lamθ ∧
      Real.cos (optimalPhiAngle R lamR lamθ) = optCosPhi R lamR lamθ := by
  simpa only [optimalPhiAngle, optSinPhi_def, optCosPhi_def, div_div] using
    arg_sin_cos_of_ne_zero h

/-- Existence of a Target heading angle realizing `(optSinPhi, optCosPhi)`. -/
theorem exists_angle_optPhi {R lamR lamθ : ℝ} (h : (1 - lamR) ^ 2 + (lamθ / R) ^ 2 ≠ 0) :
    ∃ φ : ℝ, Real.sin φ = optSinPhi R lamR lamθ ∧ Real.cos φ = optCosPhi R lamR lamθ :=
  ⟨optimalPhiAngle R lamR lamθ, sin_cos_optimalPhiAngle h⟩

/-- Realization of `(optSinChi, optCosChi)` by `optimalChiAngle`. -/
theorem sin_cos_optimalChiAngle {R r θ lamR lamr lamθ : ℝ}
    (h : attackerChiSinComp R r θ lamR lamθ ^ 2 +
      attackerChiCosComp R θ lamR lamr lamθ ^ 2 ≠ 0) :
    Real.sin (optimalChiAngle R r θ lamR lamr lamθ) = optSinChi R r θ lamR lamr lamθ ∧
      Real.cos (optimalChiAngle R r θ lamR lamr lamθ) = optCosChi R r θ lamR lamr lamθ := by
  simpa only [optimalChiAngle, optSinChi_def, optCosChi_def, add_comm] using
    arg_sin_cos_of_ne_zero (a := attackerChiCosComp R θ lamR lamr lamθ)
      (b := attackerChiSinComp R r θ lamR lamθ) (by rwa [add_comm])

/-- Existence of an Attacker heading angle realizing `(optSinChi, optCosChi)`. -/
theorem exists_angle_optChi {R r θ lamR lamr lamθ : ℝ}
    (h : attackerChiSinComp R r θ lamR lamθ ^ 2 +
      attackerChiCosComp R θ lamR lamr lamθ ^ 2 ≠ 0) :
    ∃ χ : ℝ, Real.sin χ = optSinChi R r θ lamR lamr lamθ ∧
      Real.cos χ = optCosChi R r θ lamR lamr lamθ :=
  ⟨optimalChiAngle R r θ lamR lamr lamθ, sin_cos_optimalChiAngle h⟩

/-- First partial derivative of `hamiltonianDG` with respect to the Defender heading `ψ`:
`∂H/∂ψ = β λ_r sin ψ - (β / r) λ_θ cos ψ`. -/
theorem hasDerivAt_hamiltonianDG_psi (α β R r θ lamR lamr lamθ φ ψ χ : ℝ) :
    HasDerivAt (fun ψ' ↦ hamiltonianDG α β R r θ lamR lamr lamθ φ ψ' χ)
      (β * lamr * Real.sin ψ - (β / r) * lamθ * Real.cos ψ) ψ := by
  have h_eq : (fun ψ' ↦ hamiltonianDG α β R r θ lamR lamr lamθ φ ψ' χ) =
      fun ψ' : ℝ ↦ ((attackerChiSinComp R r θ lamR lamθ * Real.sin χ +
          attackerChiCosComp R θ lamR lamr lamθ * Real.cos χ) -
        α * ((1 - lamR) * Real.cos φ + (lamθ / R) * Real.sin φ)) -
        (β * lamr * Real.cos ψ' + (β / r) * lamθ * Real.sin ψ') := by
    ext ψ'; rw [hamiltonianDG_eq_separated]; simp only [div_eq_mul_inv]; ring
  rw [h_eq]
  convert (hasDerivAt_const ψ _).sub (((Real.hasDerivAt_cos ψ).const_mul (β * lamr)).add
    ((Real.hasDerivAt_sin ψ).const_mul ((β / r) * lamθ))) using 1
  ring

/-- Second partial derivative of `hamiltonianDG` with respect to the Defender heading `ψ`:
`∂²H/∂ψ² = β λ_r cos ψ + (β / r) λ_θ sin ψ`. -/
theorem hasDerivAt_deriv_hamiltonianDG_psi (β r lamr lamθ ψ : ℝ) :
    HasDerivAt (fun ψ' ↦ β * lamr * Real.sin ψ' - (β / r) * lamθ * Real.cos ψ')
      (β * lamr * Real.cos ψ + (β / r) * lamθ * Real.sin ψ) ψ := by
  convert ((Real.hasDerivAt_sin ψ).const_mul (β * lamr)).sub
    ((Real.hasDerivAt_cos ψ).const_mul ((β / r) * lamθ)) using 1
  ring

/-- First partial derivative of `hamiltonianDG` with respect to the Target heading `φ`:
`∂H/∂φ = α (1 - λ_R) sin φ - (α / R) λ_θ cos φ`. -/
theorem hasDerivAt_hamiltonianDG_phi (α β R r θ lamR lamr lamθ φ ψ χ : ℝ) :
    HasDerivAt (fun φ' ↦ hamiltonianDG α β R r θ lamR lamr lamθ φ' ψ χ)
      (α * (1 - lamR) * Real.sin φ - (α / R) * lamθ * Real.cos φ) φ := by
  have h_eq : (fun φ' ↦ hamiltonianDG α β R r θ lamR lamr lamθ φ' ψ χ) =
      fun φ' : ℝ ↦ ((attackerChiSinComp R r θ lamR lamθ * Real.sin χ +
          attackerChiCosComp R θ lamR lamr lamθ * Real.cos χ) -
        β * (lamr * Real.cos ψ + (lamθ / r) * Real.sin ψ)) -
        (α * (1 - lamR) * Real.cos φ' + (α / R) * lamθ * Real.sin φ') := by
    ext φ'; rw [hamiltonianDG_eq_separated]; simp only [div_eq_mul_inv]; ring
  rw [h_eq]
  convert (hasDerivAt_const φ _).sub (((Real.hasDerivAt_cos φ).const_mul (α * (1 - lamR))).add
    ((Real.hasDerivAt_sin φ).const_mul ((α / R) * lamθ))) using 1
  ring

/-- Second partial derivative of `hamiltonianDG` with respect to the Target heading `φ`:
`∂²H/∂φ² = α (1 - λ_R) cos φ + (α / R) λ_θ sin φ`. -/
theorem hasDerivAt_deriv_hamiltonianDG_phi (α R lamR lamθ φ : ℝ) :
    HasDerivAt (fun φ' ↦ α * (1 - lamR) * Real.sin φ' - (α / R) * lamθ * Real.cos φ')
      (α * (1 - lamR) * Real.cos φ + (α / R) * lamθ * Real.sin φ) φ := by
  convert ((Real.hasDerivAt_sin φ).const_mul (α * (1 - lamR))).sub
    ((Real.hasDerivAt_cos φ).const_mul ((α / R) * lamθ)) using 1
  ring

/-- Trigonometric expansion of `∂H/∂χ` in terms of `χ_s` and `χ_c`. -/
theorem deriv_hamiltonianDG_chi_eq_comp (R r θ lamR lamr lamθ χ : ℝ) :
    (1 - lamR) * Real.sin (θ - χ) + lamr * Real.sin χ -
        (lamθ / R) * Real.cos (θ - χ) + (lamθ / r) * Real.cos χ =
      attackerChiSinComp R r θ lamR lamθ * Real.cos χ -
        attackerChiCosComp R θ lamR lamr lamθ * Real.sin χ := by
  simp only [attackerChiSinComp_def, attackerChiCosComp_def, Real.sin_sub, Real.cos_sub]; ring

/-- Trigonometric expansion of `∂²H/∂χ²` in terms of `χ_s` and `χ_c`. -/
theorem secondDeriv_hamiltonianDG_chi_eq_comp (R r θ lamR lamr lamθ χ : ℝ) :
    -(1 - lamR) * Real.cos (θ - χ) + lamr * Real.cos χ -
        (lamθ / R) * Real.sin (θ - χ) - (lamθ / r) * Real.sin χ =
      -(attackerChiSinComp R r θ lamR lamθ * Real.sin χ +
        attackerChiCosComp R θ lamR lamr lamθ * Real.cos χ) := by
  simp only [attackerChiSinComp_def, attackerChiCosComp_def, Real.sin_sub, Real.cos_sub]; ring

/-- First partial derivative of `hamiltonianDG` with respect to the Attacker heading `χ`:
`∂H/∂χ = (1 - λ_R) sin(θ - χ) + λ_r sin χ - (λ_θ / R) cos(θ - χ) + (λ_θ / r) cos χ`. -/
theorem hasDerivAt_hamiltonianDG_chi (α β R r θ lamR lamr lamθ φ ψ χ : ℝ) :
    HasDerivAt (fun χ' ↦ hamiltonianDG α β R r θ lamR lamr lamθ φ ψ χ')
      ((1 - lamR) * Real.sin (θ - χ) + lamr * Real.sin χ -
        (lamθ / R) * Real.cos (θ - χ) + (lamθ / r) * Real.cos χ) χ := by
  have h_eq : (fun χ' ↦ hamiltonianDG α β R r θ lamR lamr lamθ φ ψ χ') =
      fun χ' : ℝ ↦ (attackerChiSinComp R r θ lamR lamθ * Real.sin χ' +
        attackerChiCosComp R θ lamR lamr lamθ * Real.cos χ') -
        (α * ((1 - lamR) * Real.cos φ + (lamθ / R) * Real.sin φ) +
          β * (lamr * Real.cos ψ + (lamθ / r) * Real.sin ψ)) := by
    ext χ'; rw [hamiltonianDG_eq_separated]; ring
  rw [h_eq, deriv_hamiltonianDG_chi_eq_comp]
  convert (((Real.hasDerivAt_sin χ).const_mul _).add
    ((Real.hasDerivAt_cos χ).const_mul _)).sub (hasDerivAt_const χ _) using 1
  ring

/-- Second partial derivative of `hamiltonianDG` with respect to the Attacker heading `χ`:
`∂²H/∂χ² = -(1 - λ_R) cos(θ - χ) + λ_r cos χ - (λ_θ / R) sin(θ - χ) - (λ_θ / r) sin χ`. -/
theorem hasDerivAt_deriv_hamiltonianDG_chi (R r θ lamR lamr lamθ χ : ℝ) :
    HasDerivAt
      (fun χ' ↦ (1 - lamR) * Real.sin (θ - χ') + lamr * Real.sin χ' -
        (lamθ / R) * Real.cos (θ - χ') + (lamθ / r) * Real.cos χ')
      (-(1 - lamR) * Real.cos (θ - χ) + lamr * Real.cos χ -
        (lamθ / R) * Real.sin (θ - χ) - (lamθ / r) * Real.sin χ) χ := by
  have h_eq : (fun χ' ↦ (1 - lamR) * Real.sin (θ - χ') + lamr * Real.sin χ' -
        (lamθ / R) * Real.cos (θ - χ') + (lamθ / r) * Real.cos χ') =
      fun χ' ↦ attackerChiSinComp R r θ lamR lamθ * Real.cos χ' -
        attackerChiCosComp R θ lamR lamr lamθ * Real.sin χ' := by
    ext χ'; exact deriv_hamiltonianDG_chi_eq_comp R r θ lamR lamr lamθ χ'
  rw [h_eq, secondDeriv_hamiltonianDG_chi_eq_comp]
  convert ((Real.hasDerivAt_cos χ).const_mul _).sub
    ((Real.hasDerivAt_sin χ).const_mul _) using 1
  ring

/-- Converse and forward characterization of the Defender optimal heading: `(sin ψ, cos ψ)` equals
`(optSinPsi, optCosPsi)` if and only if `∂H/∂ψ = 0` and `∂²H/∂ψ² > 0`. -/
theorem eq_optPsi_iff_stationary_strictMin {β r lamr lamθ ψ : ℝ}
    (hβ : 0 < β) (hnorm : lamr ^ 2 + (lamθ / r) ^ 2 ≠ 0) :
    (Real.sin ψ = optSinPsi r lamr lamθ ∧ Real.cos ψ = optCosPsi r lamr lamθ) ↔
      (β * lamr * Real.sin ψ - (β / r) * lamθ * Real.cos ψ = 0 ∧
        0 < β * lamr * Real.cos ψ + (β / r) * lamθ * Real.sin ψ) := by
  rw [optSinPsi_def, optCosPsi_def, ← div_div, eq_normalized_iff_stationary_pos hnorm,
    show β * lamr * Real.sin ψ - (β / r) * lamθ * Real.cos ψ =
      β * (lamr * Real.sin ψ - (lamθ / r) * Real.cos ψ) by simp only [div_eq_mul_inv]; ring,
    show β * lamr * Real.cos ψ + (β / r) * lamθ * Real.sin ψ =
      β * (lamr * Real.cos ψ + (lamθ / r) * Real.sin ψ) by simp only [div_eq_mul_inv]; ring,
    mul_eq_zero, or_iff_right hβ.ne', mul_pos_iff_of_pos_left hβ]

/-- Converse and forward characterization of the Target optimal heading: `(sin φ, cos φ)` equals
`(optSinPhi, optCosPhi)` if and only if `∂H/∂φ = 0` and `∂²H/∂φ² > 0`. -/
theorem eq_optPhi_iff_stationary_strictMin {α R lamR lamθ φ : ℝ}
    (hα : 0 < α) (hnorm : (1 - lamR) ^ 2 + (lamθ / R) ^ 2 ≠ 0) :
    (Real.sin φ = optSinPhi R lamR lamθ ∧ Real.cos φ = optCosPhi R lamR lamθ) ↔
      (α * (1 - lamR) * Real.sin φ - (α / R) * lamθ * Real.cos φ = 0 ∧
        0 < α * (1 - lamR) * Real.cos φ + (α / R) * lamθ * Real.sin φ) := by
  rw [optSinPhi_def, optCosPhi_def, ← div_div, eq_normalized_iff_stationary_pos hnorm,
    show α * (1 - lamR) * Real.sin φ - (α / R) * lamθ * Real.cos φ =
      α * ((1 - lamR) * Real.sin φ - (lamθ / R) * Real.cos φ) by simp only [div_eq_mul_inv]; ring,
    show α * (1 - lamR) * Real.cos φ + (α / R) * lamθ * Real.sin φ =
      α * ((1 - lamR) * Real.cos φ + (lamθ / R) * Real.sin φ) by simp only [div_eq_mul_inv]; ring,
    mul_eq_zero, or_iff_right hα.ne', mul_pos_iff_of_pos_left hα]

/-- Converse and forward characterization of the Attacker optimal heading: `(sin χ, cos χ)` equals
`(optSinChi, optCosChi)` if and only if `∂H/∂χ = 0` and `∂²H/∂χ² < 0`. -/
theorem eq_optChi_iff_stationary_strictMax {R r θ lamR lamr lamθ χ : ℝ}
    (hnorm : attackerChiSinComp R r θ lamR lamθ ^ 2 +
      attackerChiCosComp R θ lamR lamr lamθ ^ 2 ≠ 0) :
    (Real.sin χ = optSinChi R r θ lamR lamr lamθ ∧
        Real.cos χ = optCosChi R r θ lamR lamr lamθ) ↔
      ((1 - lamR) * Real.sin (θ - χ) + lamr * Real.sin χ -
          (lamθ / R) * Real.cos (θ - χ) + (lamθ / r) * Real.cos χ = 0 ∧
        -(1 - lamR) * Real.cos (θ - χ) + lamr * Real.cos χ -
          (lamθ / R) * Real.sin (θ - χ) - (lamθ / r) * Real.sin χ < 0) := by
  rw [optSinChi_def, optCosChi_def, add_comm (attackerChiSinComp R r θ lamR lamθ ^ 2),
    eq_normalized_iff_stationary_pos (by rwa [add_comm]),
    deriv_hamiltonianDG_chi_eq_comp, secondDeriv_hamiltonianDG_chi_eq_comp]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Evaluation of `∂H/∂ψ = 0` and `∂²H/∂ψ² = β √(λ_r² + (λ_θ / r)²) > 0` at any Defender heading
`ψ` realizing `(optSinPsi, optCosPsi)`. -/
theorem optPsi_stationary_and_secondDeriv {β r lamr lamθ ψ : ℝ}
    (hβ : 0 < β) (hnorm : lamr ^ 2 + (lamθ / r) ^ 2 ≠ 0)
    (hsin : Real.sin ψ = optSinPsi r lamr lamθ) (hcos : Real.cos ψ = optCosPsi r lamr lamθ) :
    β * lamr * Real.sin ψ - (β / r) * lamθ * Real.cos ψ = 0 ∧
      β * lamr * Real.cos ψ + (β / r) * lamθ * Real.sin ψ =
        β * Real.sqrt (lamr ^ 2 + (lamθ / r) ^ 2) ∧
      0 < β * lamr * Real.cos ψ + (β / r) * lamθ * Real.sin ψ := by
  obtain ⟨h1, hpos⟩ := (eq_optPsi_iff_stationary_strictMin hβ hnorm).mp ⟨hsin, hcos⟩
  set S := Real.sqrt (lamr ^ 2 + (lamθ / r) ^ 2)
  have hrad : 0 < lamr ^ 2 + (lamθ / r) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnorm)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  refine ⟨h1, ?_, hpos⟩
  rw [hsin, hcos, optSinPsi_def, optCosPsi_def,
    show β * lamr * (lamr / S) + β / r * lamθ * (lamθ / (r * S)) =
      β * ((lamr ^ 2 + (lamθ / r) ^ 2) / S) by simp only [div_eq_mul_inv]; ring,
    ← Real.sq_sqrt hrad.le, sq, mul_div_cancel_left₀ _ hS_ne]

/-- Evaluation of `∂H/∂φ = 0` and `∂²H/∂φ² = α √((1 - λ_R)² + (λ_θ / R)²) > 0` at any Target
heading `φ` realizing `(optSinPhi, optCosPhi)`. -/
theorem optPhi_stationary_and_secondDeriv {α R lamR lamθ φ : ℝ}
    (hα : 0 < α) (hnorm : (1 - lamR) ^ 2 + (lamθ / R) ^ 2 ≠ 0)
    (hsin : Real.sin φ = optSinPhi R lamR lamθ) (hcos : Real.cos φ = optCosPhi R lamR lamθ) :
    α * (1 - lamR) * Real.sin φ - (α / R) * lamθ * Real.cos φ = 0 ∧
      α * (1 - lamR) * Real.cos φ + (α / R) * lamθ * Real.sin φ =
        α * Real.sqrt ((1 - lamR) ^ 2 + (lamθ / R) ^ 2) ∧
      0 < α * (1 - lamR) * Real.cos φ + (α / R) * lamθ * Real.sin φ := by
  obtain ⟨h1, hpos⟩ := (eq_optPhi_iff_stationary_strictMin hα hnorm).mp ⟨hsin, hcos⟩
  set S := Real.sqrt ((1 - lamR) ^ 2 + (lamθ / R) ^ 2)
  have hrad : 0 < (1 - lamR) ^ 2 + (lamθ / R) ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hnorm)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  refine ⟨h1, ?_, hpos⟩
  rw [hsin, hcos, optSinPhi_def, optCosPhi_def,
    show α * (1 - lamR) * ((1 - lamR) / S) + α / R * lamθ * (lamθ / (R * S)) =
      α * (((1 - lamR) ^ 2 + (lamθ / R) ^ 2) / S) by simp only [div_eq_mul_inv]; ring,
    ← Real.sq_sqrt hrad.le, sq, mul_div_cancel_left₀ _ hS_ne]

/-- Evaluation of `∂H/∂χ = 0` and `∂²H/∂χ² = -√(χ_s² + χ_c²) < 0` at any Attacker heading `χ`
realizing `(optSinChi, optCosChi)`. -/
theorem optChi_stationary_and_secondDeriv {R r θ lamR lamr lamθ χ : ℝ}
    (hnorm : attackerChiSinComp R r θ lamR lamθ ^ 2 +
      attackerChiCosComp R θ lamR lamr lamθ ^ 2 ≠ 0)
    (hsin : Real.sin χ = optSinChi R r θ lamR lamr lamθ)
    (hcos : Real.cos χ = optCosChi R r θ lamR lamr lamθ) :
    (1 - lamR) * Real.sin (θ - χ) + lamr * Real.sin χ -
        (lamθ / R) * Real.cos (θ - χ) + (lamθ / r) * Real.cos χ = 0 ∧
      -(1 - lamR) * Real.cos (θ - χ) + lamr * Real.cos χ -
          (lamθ / R) * Real.sin (θ - χ) - (lamθ / r) * Real.sin χ =
        -Real.sqrt (attackerChiSinComp R r θ lamR lamθ ^ 2 +
          attackerChiCosComp R θ lamR lamr lamθ ^ 2) ∧
      -(1 - lamR) * Real.cos (θ - χ) + lamr * Real.cos χ -
          (lamθ / R) * Real.sin (θ - χ) - (lamθ / r) * Real.sin χ < 0 := by
  obtain ⟨h1, hneg⟩ := (eq_optChi_iff_stationary_strictMax hnorm).mp ⟨hsin, hcos⟩
  set χs := attackerChiSinComp R r θ lamR lamθ
  set χc := attackerChiCosComp R θ lamR lamr lamθ
  set S := Real.sqrt (χs ^ 2 + χc ^ 2)
  have hrad : 0 < χs ^ 2 + χc ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnorm)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  refine ⟨h1, ?_, hneg⟩
  rw [secondDeriv_hamiltonianDG_chi_eq_comp, hsin, hcos, optSinChi_def, optCosChi_def,
    show -(χs * (χs / S) + χc * (χc / S)) = -((χs ^ 2 + χc ^ 2) / S) by ring,
    ← Real.sq_sqrt hrad.le, sq, mul_div_cancel_left₀ _ hS_ne]

/-- Explicit saddle-point value of the Pontryagin Hamiltonian:
`H* = √(χ_s² + χ_c²) - α √((1 - λ_R)² + (λ_θ / R)²) - β √(λ_r² + (λ_θ / r)²)`. -/
noncomputable def optimalHamiltonianValue (α β R r θ lamR lamr lamθ : ℝ) : ℝ :=
  Real.sqrt (attackerChiSinComp R r θ lamR lamθ ^ 2 +
      attackerChiCosComp R θ lamR lamr lamθ ^ 2) -
    α * Real.sqrt ((1 - lamR) ^ 2 + (lamθ / R) ^ 2) -
    β * Real.sqrt (lamr ^ 2 + (lamθ / r) ^ 2)

@[simp, grind =] theorem optimalHamiltonianValue_def (α β R r θ lamR lamr lamθ : ℝ) :
    optimalHamiltonianValue α β R r θ lamR lamr lamθ =
      Real.sqrt (attackerChiSinComp R r θ lamR lamθ ^ 2 +
          attackerChiCosComp R θ lamR lamr lamθ ^ 2) -
        α * Real.sqrt ((1 - lamR) ^ 2 + (lamθ / R) ^ 2) -
        β * Real.sqrt (lamr ^ 2 + (lamθ / r) ^ 2) := rfl

/-- Unconditional evaluation and global Pontryagin saddle-point inequality for the canonical
optimal control angles `(optimalPhiAngle, optimalPsiAngle, optimalChiAngle)`. -/
theorem hamiltonianDG_optimalAngles_saddle_point
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (R r θ lamR lamr lamθ φ ψ χ : ℝ) :
    let φStar := optimalPhiAngle R lamR lamθ
    let ψStar := optimalPsiAngle r lamr lamθ
    let χStar := optimalChiAngle R r θ lamR lamr lamθ
    hamiltonianDG α β R r θ lamR lamr lamθ φStar ψStar χStar =
        optimalHamiltonianValue α β R r θ lamR lamr lamθ ∧
      hamiltonianDG α β R r θ lamR lamr lamθ φStar ψStar χ ≤
        hamiltonianDG α β R r θ lamR lamr lamθ φStar ψStar χStar ∧
      hamiltonianDG α β R r θ lamR lamr lamθ φStar ψStar χStar ≤
        hamiltonianDG α β R r θ lamR lamr lamθ φ ψ χStar := by
  dsimp only
  have hφ_eq : (1 - lamR) * Real.cos (optimalPhiAngle R lamR lamθ) +
      (lamθ / R) * Real.sin (optimalPhiAngle R lamR lamθ) =
      Real.sqrt ((1 - lamR) ^ 2 + (lamθ / R) ^ 2) := cos_sin_arg_eq_sqrt (1 - lamR) (lamθ / R)
  have hψ_eq : lamr * Real.cos (optimalPsiAngle r lamr lamθ) +
      (lamθ / r) * Real.sin (optimalPsiAngle r lamr lamθ) =
      Real.sqrt (lamr ^ 2 + (lamθ / r) ^ 2) := cos_sin_arg_eq_sqrt lamr (lamθ / r)
  have hχ_eq : attackerChiSinComp R r θ lamR lamθ *
        Real.sin (optimalChiAngle R r θ lamR lamr lamθ) +
      attackerChiCosComp R θ lamR lamr lamθ *
        Real.cos (optimalChiAngle R r θ lamR lamr lamθ) =
      Real.sqrt (attackerChiSinComp R r θ lamR lamθ ^ 2 +
        attackerChiCosComp R θ lamR lamr lamθ ^ 2) := by
    have h := cos_sin_arg_eq_sqrt (attackerChiCosComp R θ lamR lamr lamθ)
      (attackerChiSinComp R r θ lamR lamθ)
    rw [optimalChiAngle, add_comm (attackerChiSinComp R r θ lamR lamθ ^ 2)]; linarith
  have hval : hamiltonianDG α β R r θ lamR lamr lamθ
      (optimalPhiAngle R lamR lamθ) (optimalPsiAngle r lamr lamθ)
      (optimalChiAngle R r θ lamR lamr lamθ) =
      optimalHamiltonianValue α β R r θ lamR lamr lamθ := by
    rw [hamiltonianDG_eq_separated, optimalHamiltonianValue_def, hχ_eq, hφ_eq, hψ_eq]
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, hamiltonianDG_eq_separated, optimalHamiltonianValue_def, hφ_eq, hψ_eq]
    have h := cos_sin_linear_le_sqrt (attackerChiCosComp R θ lamR lamr lamθ)
      (attackerChiSinComp R r θ lamR lamθ) χ
    rw [add_comm (attackerChiCosComp R θ lamR lamr lamθ ^ 2)] at h; linarith
  · rw [hval, hamiltonianDG_eq_separated, optimalHamiltonianValue_def, hχ_eq]
    linarith [mul_le_mul_of_nonneg_left (cos_sin_linear_le_sqrt (1 - lamR) (lamθ / R) φ) hα,
      mul_le_mul_of_nonneg_left (cos_sin_linear_le_sqrt lamr (lamθ / r) ψ) hβ]

/-- Global Pontryagin saddle-point inequality and value formula for any heading triple
`(φStar, ψStar, χStar)` realizing `(optSinPhi, optCosPhi)`, `(optSinPsi, optCosPsi)`, and
`(optSinChi, optCosChi)` under non-vanishing costate norms. -/
theorem hamiltonianDG_saddle_point
    {α β R r θ lamR lamr lamθ φStar ψStar χStar : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hψ_norm : lamr ^ 2 + (lamθ / r) ^ 2 ≠ 0) (hφ_norm : (1 - lamR) ^ 2 + (lamθ / R) ^ 2 ≠ 0)
    (hχ_norm : attackerChiSinComp R r θ lamR lamθ ^ 2 +
      attackerChiCosComp R θ lamR lamr lamθ ^ 2 ≠ 0)
    (hsin_ψ : Real.sin ψStar = optSinPsi r lamr lamθ)
    (hcos_ψ : Real.cos ψStar = optCosPsi r lamr lamθ)
    (hsin_φ : Real.sin φStar = optSinPhi R lamR lamθ)
    (hcos_φ : Real.cos φStar = optCosPhi R lamR lamθ)
    (hsin_χ : Real.sin χStar = optSinChi R r θ lamR lamr lamθ)
    (hcos_χ : Real.cos χStar = optCosChi R r θ lamR lamr lamθ) (φ ψ χ : ℝ) :
    hamiltonianDG α β R r θ lamR lamr lamθ φStar ψStar χStar =
        optimalHamiltonianValue α β R r θ lamR lamr lamθ ∧
      hamiltonianDG α β R r θ lamR lamr lamθ φStar ψStar χ ≤
        hamiltonianDG α β R r θ lamR lamr lamθ φStar ψStar χStar ∧
      hamiltonianDG α β R r θ lamR lamr lamθ φStar ψStar χStar ≤
        hamiltonianDG α β R r θ lamR lamr lamθ φ ψ χStar := by
  obtain ⟨hsψ0, hcψ0⟩ := sin_cos_optimalPsiAngle hψ_norm
  obtain ⟨hsφ0, hcφ0⟩ := sin_cos_optimalPhiAngle hφ_norm
  obtain ⟨hsχ0, hcχ0⟩ := sin_cos_optimalChiAngle hχ_norm
  have h_star : hamiltonianDG α β R r θ lamR lamr lamθ φStar ψStar χStar =
      hamiltonianDG α β R r θ lamR lamr lamθ (optimalPhiAngle R lamR lamθ)
        (optimalPsiAngle r lamr lamθ) (optimalChiAngle R r θ lamR lamr lamθ) := by
    simp only [hamiltonianDG_eq_separated, hsin_φ, hcos_φ, hsin_ψ, hcos_ψ, hsin_χ, hcos_χ,
      hsφ0, hcφ0, hsψ0, hcψ0, hsχ0, hcχ0]
  have h_lhs : hamiltonianDG α β R r θ lamR lamr lamθ φStar ψStar χ =
      hamiltonianDG α β R r θ lamR lamr lamθ (optimalPhiAngle R lamR lamθ)
        (optimalPsiAngle r lamr lamθ) χ := by
    simp only [hamiltonianDG_eq_separated, hsin_φ, hcos_φ, hsin_ψ, hcos_ψ, hsφ0, hcφ0, hsψ0, hcψ0]
  have h_rhs : hamiltonianDG α β R r θ lamR lamr lamθ φ ψ χStar =
      hamiltonianDG α β R r θ lamR lamr lamθ φ ψ (optimalChiAngle R r θ lamR lamr lamθ) := by
    simp only [hamiltonianDG_eq_separated, hsin_χ, hcos_χ, hsχ0, hcχ0]
  rw [h_star, h_lhs, h_rhs]
  exact hamiltonianDG_optimalAngles_saddle_point hα hβ R r θ lamR lamr lamθ φ ψ χ

/-! ### Terminal Transversality Conditions and Unique Fast-Defender Range Costate -/

/-- Terminal quadratic expression in `λ_r(t_f)` obtained from free-final-time transversality:
`α² + 2 (α β + cos θ) λ_r + (β² - 1) λ_r² - 1`. -/
noncomputable def terminalCostateQuadratic (α β θ lamr : ℝ) : ℝ :=
  α ^ 2 + 2 * (α * β + Real.cos θ) * lamr + (β ^ 2 - 1) * lamr ^ 2 - 1

@[simp, grind =] theorem terminalCostateQuadratic_def (α β θ lamr : ℝ) :
    terminalCostateQuadratic α β θ lamr =
      α ^ 2 + 2 * (α * β + Real.cos θ) * lamr + (β ^ 2 - 1) * lamr ^ 2 - 1 := rfl

/-- Complete terminal boundary condition bundle at interception time `t_f` with capture radius
`r_c`. -/
structure TerminalConditionsDG (α β r_c r_tf θ_tf lamR_tf lamr_tf lamθ_tf : ℝ) : Prop where
  /-- Terminal Defender–Attacker range capture condition `r(t_f) = r_c`. -/
  capture_range : r_tf = r_c
  /-- Free-terminal-range transversality condition `λ_R(t_f) = 0`. -/
  costate_R_zero : lamR_tf = 0
  /-- Free-terminal-angle transversality condition `λ_θ(t_f) = 0`. -/
  costate_theta_zero : lamθ_tf = 0
  /-- Free-terminal-time Hamiltonian transversality quadratic equation in `λ_r(t_f)`. -/
  costate_r_quadratic : terminalCostateQuadratic α β θ_tf lamr_tf = 0

/-- At `λ_R = 0` and `λ_θ = 0`, for `0 ≤ α`, `0 ≤ β`, and `0 < λ_r` (the closing-range costate
branch where `cos ψ* = 1`), the optimal Hamiltonian vanishes if and only if `λ_r` satisfies
`terminalCostateQuadratic α β θ lamr = 0`. -/
theorem optimalHamiltonian_terminal_eq_zero_iff
    {α β lamr : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hlamr : 0 < lamr) (R r θ : ℝ) :
    hamiltonianDG α β R r θ 0 lamr 0
        (optimalPhiAngle R 0 0) (optimalPsiAngle r lamr 0) (optimalChiAngle R r θ 0 lamr 0) = 0 ↔
      terminalCostateQuadratic α β θ lamr = 0 := by
  rw [(hamiltonianDG_optimalAngles_saddle_point hα hβ R r θ 0 lamr 0 0 0 0).1,
    optimalHamiltonianValue_def]
  have hχ_sq : attackerChiSinComp R r θ 0 0 ^ 2 + attackerChiCosComp R θ 0 lamr 0 ^ 2 =
      1 - 2 * lamr * Real.cos θ + lamr ^ 2 := by
    simp only [attackerChiSinComp_def, attackerChiCosComp_def, sub_zero, zero_div, zero_mul,
      add_zero, one_mul]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hφ_sqrt : Real.sqrt ((1 - (0 : ℝ)) ^ 2 + ((0 : ℝ) / R) ^ 2) = 1 := by norm_num
  have hψ_sqrt : Real.sqrt (lamr ^ 2 + ((0 : ℝ) / r) ^ 2) = lamr := by simp [Real.sqrt_sq hlamr.le]
  rw [hχ_sq, hφ_sqrt, hψ_sqrt, mul_one]
  have h_nonneg_rad : 0 ≤ 1 - 2 * lamr * Real.cos θ + lamr ^ 2 := by rw [← hχ_sq]; positivity
  have h_nonneg_rhs : 0 ≤ α + β * lamr := by positivity
  refine ⟨fun h0 ↦ ?_, fun hquad ↦ ?_⟩
  · have h_eq : Real.sqrt (1 - 2 * lamr * Real.cos θ + lamr ^ 2) = α + β * lamr := by linarith
    have h_sq : 1 - 2 * lamr * Real.cos θ + lamr ^ 2 = (α + β * lamr) ^ 2 := by
      rw [← Real.sq_sqrt h_nonneg_rad, h_eq]
    rw [terminalCostateQuadratic_def]; linarith
  · have h_sq : Real.sqrt (1 - 2 * lamr * Real.cos θ + lamr ^ 2) ^ 2 = (α + β * lamr) ^ 2 := by
      rw [Real.sq_sqrt h_nonneg_rad]; rw [terminalCostateQuadratic_def] at hquad; linarith
    linarith [(sq_eq_sq₀ (Real.sqrt_nonneg _) h_nonneg_rhs).mp h_sq]

/-- Explicit positive root of `terminalCostateQuadratic α β θ` in the fast-Defender regime. -/
noncomputable def terminalPositiveCostater (α β θ : ℝ) : ℝ :=
  (-(α * β + Real.cos θ) +
      Real.sqrt ((α * β + Real.cos θ) ^ 2 + (β ^ 2 - 1) * (1 - α ^ 2))) / (β ^ 2 - 1)

/-- Companion negative root of `terminalCostateQuadratic α β θ` in the fast-Defender regime. -/
noncomputable def terminalNegativeCostater (α β θ : ℝ) : ℝ :=
  (-(α * β + Real.cos θ) -
      Real.sqrt ((α * β + Real.cos θ) ^ 2 + (β ^ 2 - 1) * (1 - α ^ 2))) / (β ^ 2 - 1)

/-- Factorization of `terminalCostateQuadratic` into its positive and negative roots whenever
`0 ≤ α ≤ 1` and `1 < β`. -/
theorem terminalCostateQuadratic_factorization {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 1 < β) (θ lamr : ℝ) :
    terminalCostateQuadratic α β θ lamr =
      (β ^ 2 - 1) * (lamr - terminalPositiveCostater α β θ) *
        (lamr - terminalNegativeCostater α β θ) := by
  have hβ_sq : 0 < β ^ 2 - 1 := by nlinarith
  have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hΔ : 0 ≤ (α * β + Real.cos θ) ^ 2 + (β ^ 2 - 1) * (1 - α ^ 2) := by positivity
  have hS_sq : Real.sqrt ((α * β + Real.cos θ) ^ 2 + (β ^ 2 - 1) * (1 - α ^ 2)) ^ 2 =
      (α * β + Real.cos θ) ^ 2 + (β ^ 2 - 1) * (1 - α ^ 2) := Real.sq_sqrt hΔ
  rw [terminalCostateQuadratic_def, terminalPositiveCostater, terminalNegativeCostater]
  have hβ_ne : β ^ 2 - 1 ≠ 0 := hβ_sq.ne'
  field_simp [hβ_ne]; linear_combination hS_sq

/-- In the fast-Defender regime `0 ≤ α < 1` and `1 < β`, `terminalPositiveCostater` is strictly
positive and `terminalNegativeCostater` is strictly negative for every terminal angle `θ`. -/
theorem terminalCostater_signs {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) (θ : ℝ) :
    0 < terminalPositiveCostater α β θ ∧ terminalNegativeCostater α β θ < 0 := by
  have hβ_sq : 0 < β ^ 2 - 1 := by nlinarith
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  set B := α * β + Real.cos θ
  have habs_lt : |B| < Real.sqrt (B ^ 2 + (β ^ 2 - 1) * (1 - α ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith [mul_pos hβ_sq h1α])
  obtain ⟨hnegB, hposB⟩ := abs_lt.mp habs_lt
  exact ⟨div_pos (by linarith) hβ_sq, div_neg_of_neg_of_pos (by linarith) hβ_sq⟩

/-- Unique positive root theorem for the terminal transversality quadratic: for `0 ≤ α < 1` and
`1 < β`, `terminalPositiveCostater α β θ` is the unique `lamr > 0` satisfying
`terminalCostateQuadratic α β θ lamr = 0`. -/
theorem existsUnique_pos_terminalCostateQuadratic {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) (θ : ℝ) :
    ∃! lamr : ℝ, 0 < lamr ∧ terminalCostateQuadratic α β θ lamr = 0 := by
  refine ⟨terminalPositiveCostater α β θ, ⟨(terminalCostater_signs hα0 hα1 hβ θ).1, ?_⟩, ?_⟩
  · rw [terminalCostateQuadratic_factorization hα0 hα1.le hβ]; ring
  · rintro lamr ⟨hpos, hquad⟩
    rw [terminalCostateQuadratic_factorization hα0 hα1.le hβ] at hquad
    have hβ_sq : 0 < β ^ 2 - 1 := by nlinarith
    have hfac_pos : 0 < lamr - terminalNegativeCostater α β θ := by
      linarith [(terminalCostater_signs hα0 hα1 hβ θ).2]
    rcases mul_eq_zero.mp hquad with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact absurd h1 hβ_sq.ne'
      · linarith
    · exact absurd h3 hfac_pos.ne'

/-- Rejection of the negative quadratic root: whenever `0 < α < 1` and `1 < β`, the negative root
`terminalNegativeCostater α β θ` strictly violates `H* = 0` (`optimalHamiltonianValue < 0`) and
induces a strictly increasing Defender–Attacker range rate `ṙ > 0`. -/
theorem terminalNegativeCostater_violates_transversality {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 1 < β) (R r θ χ : ℝ) :
    let lamr := terminalNegativeCostater α β θ
    optimalHamiltonianValue α β R r θ 0 lamr 0 < 0 ∧
      0 < rangeDDot β χ (optimalPsiAngle r lamr 0) := by
  intro lamr
  have hneg : lamr < 0 := (terminalCostater_signs hα0.le hα1 hβ θ).2
  have hquad : terminalCostateQuadratic α β θ lamr = 0 := by
    rw [terminalCostateQuadratic_factorization hα0.le hα1.le hβ]; ring
  have hχ_sq : attackerChiSinComp R r θ 0 0 ^ 2 + attackerChiCosComp R θ 0 lamr 0 ^ 2 =
      (α + β * lamr) ^ 2 := by
    simp only [attackerChiSinComp_def, attackerChiCosComp_def, sub_zero, zero_div, zero_mul,
      add_zero, one_mul]
    rw [terminalCostateQuadratic_def] at hquad; linarith [Real.sin_sq_add_cos_sq θ]
  constructor
  · rw [optimalHamiltonianValue_def, hχ_sq, Real.sqrt_sq_eq_abs]
    have hφ_sqrt : Real.sqrt ((1 - (0 : ℝ)) ^ 2 + ((0 : ℝ) / R) ^ 2) = 1 := by norm_num
    have hψ_sqrt : Real.sqrt (lamr ^ 2 + ((0 : ℝ) / r) ^ 2) = -lamr := by
      simp [Real.sqrt_sq_eq_abs, abs_of_neg hneg]
    rw [hφ_sqrt, hψ_sqrt, mul_one]
    by_cases hsign : 0 ≤ α + β * lamr
    · rw [abs_of_nonneg hsign]; nlinarith
    · push Not at hsign; rw [abs_of_neg hsign]; linarith
  · have hnorm : lamr ^ 2 + ((0 : ℝ) / r) ^ 2 ≠ 0 := by simp [hneg.ne]
    have hcos := (sin_cos_optimalPsiAngle (r := r) (lamr := lamr) (lamθ := 0) hnorm).2
    have hcos_val : Real.cos (optimalPsiAngle r lamr 0) = -1 := by
      rw [hcos, optCosPsi_def]
      simp [Real.sqrt_sq_eq_abs, abs_of_neg hneg, div_neg, div_self hneg.ne]
    rw [rangeDDot_def, hcos_val]; linarith [Real.cos_le_one χ]

/-! ### Non-Vacuity Fast-Defender Benchmark -/

/-- Concrete fast-Defender benchmark (`α = 1/4`, `β = 5/4`, `R = 4`, `r = 2`, `θ = 0`)
simultaneously witnessing `TerminalConditionsDG`, strict second-order optimality, the global
Pontryagin saddle-point inequality, and the exact terminal transversality root `λ_r(t_f) = 1/3`. -/
theorem fastDefender_benchmark_nonvacuous :
    let α : ℝ := 1 / 4
    let β : ℝ := 5 / 4
    let R : ℝ := 4
    let r : ℝ := 2
    let θ : ℝ := 0
    let lamr : ℝ := 1 / 3
    let φStar := optimalPhiAngle R 0 0
    let ψStar := optimalPsiAngle r lamr 0
    let χStar := optimalChiAngle R r θ 0 lamr 0
    (0 < α ∧ α < 1 ∧ 1 < β) ∧
      TerminalConditionsDG α β r r θ 0 lamr 0 ∧
      terminalPositiveCostater α β θ = lamr ∧
      hamiltonianDG α β R r θ 0 lamr 0 φStar ψStar χStar = 0 ∧
      0 < β * lamr * Real.cos ψStar + (β / r) * 0 * Real.sin ψStar ∧
      0 < α * (1 - 0) * Real.cos φStar + (α / R) * 0 * Real.sin φStar ∧
      -(1 - 0) * Real.cos (θ - χStar) + lamr * Real.cos χStar -
        (0 / R) * Real.sin (θ - χStar) - (0 / r) * Real.sin χStar < 0 ∧
      ∀ φ ψ χ : ℝ,
        hamiltonianDG α β R r θ 0 lamr 0 φStar ψStar χ ≤
            hamiltonianDG α β R r θ 0 lamr 0 φStar ψStar χStar ∧
          hamiltonianDG α β R r θ 0 lamr 0 φStar ψStar χStar ≤
            hamiltonianDG α β R r θ 0 lamr 0 φ ψ χStar := by
  dsimp only
  have hparam : (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (1 : ℝ) < 5 / 4 := by norm_num
  have hquad : terminalCostateQuadratic (1 / 4) (5 / 4) 0 (1 / 3) = 0 := by
    simp only [terminalCostateQuadratic_def, Real.cos_zero]; norm_num
  have htc : TerminalConditionsDG (1 / 4) (5 / 4) 2 2 0 0 (1 / 3) 0 := ⟨rfl, rfl, rfl, hquad⟩
  have hroot : terminalPositiveCostater (1 / 4) (5 / 4) 0 = 1 / 3 := by
    obtain ⟨r0, _, huniq⟩ := existsUnique_pos_terminalCostateQuadratic (α := 1 / 4) (β := 5 / 4)
      (by norm_num) (by norm_num) (by norm_num) 0
    have hr0 := huniq (terminalPositiveCostater (1 / 4) (5 / 4) 0)
      ⟨(terminalCostater_signs (α := 1 / 4) (β := 5 / 4)
        (by norm_num) (by norm_num) (by norm_num) 0).1, by
        rw [terminalCostateQuadratic_factorization (α := 1 / 4) (β := 5 / 4)
          (by norm_num) (by norm_num) (by norm_num)]; ring⟩
    exact hr0.trans (huniq (1 / 3) ⟨by norm_num, hquad⟩).symm
  have hH0 := (optimalHamiltonian_terminal_eq_zero_iff (α := 1 / 4) (β := 5 / 4) (lamr := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) 4 2 0).mpr hquad
  have hψ_norm : (1 / 3 : ℝ) ^ 2 + ((0 : ℝ) / 2) ^ 2 ≠ 0 := by norm_num
  have hφ_norm : (1 - (0 : ℝ)) ^ 2 + ((0 : ℝ) / 4) ^ 2 ≠ 0 := by norm_num
  have hχ_norm : attackerChiSinComp 4 2 0 0 0 ^ 2 +
      attackerChiCosComp 4 0 0 (1 / 3) 0 ^ 2 ≠ 0 := by
    simp only [attackerChiSinComp_def, attackerChiCosComp_def, Real.sin_zero, Real.cos_zero]
    norm_num
  obtain ⟨hsψ, hcψ⟩ := sin_cos_optimalPsiAngle hψ_norm
  obtain ⟨hsφ, hcφ⟩ := sin_cos_optimalPhiAngle hφ_norm
  obtain ⟨hsχ, hcχ⟩ := sin_cos_optimalChiAngle hχ_norm
  refine ⟨hparam, htc, hroot, hH0,
    (optPsi_stationary_and_secondDeriv (β := 5 / 4) (by norm_num) hψ_norm hsψ hcψ).2.2,
    (optPhi_stationary_and_secondDeriv (α := 1 / 4) (by norm_num) hφ_norm hsφ hcφ).2.2,
    (optChi_stationary_and_secondDeriv hχ_norm hsχ hcχ).2.2, fun φ ψ χ ↦ ?_⟩
  have hsad := hamiltonianDG_optimalAngles_saddle_point (α := 1 / 4) (β := 5 / 4)
    (by norm_num) (by norm_num) 4 2 0 0 (1 / 3) 0 φ ψ χ
  exact ⟨hsad.2.1, hsad.2.2⟩

end Papers.arxiv_1502_02747
