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

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Active Target Defense Differential Game: Polar Parametrization and Aimpoint Objectives

This module formalizes the polar parametrization of the Defender–Attacker Apollonius circle,
center-based target and attacker parameters `(M, N, λ)`, and the Cartesian and aimpoint payoff
objectives for both the outside-circle and inside-circle regimes under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1502.02747».apolloniusPolarPoint`,
  `Papers.«arxiv-1502.02747».apolloniusPolarPoint_mem_apolloniusSphere`,
  `Papers.«arxiv-1502.02747».exists_apolloniusPolarPoint_eq`: polar parametrization of the
  Defender–Attacker Apollonius circle `C_DA`.
* `Papers.«arxiv-1502.02747».apolloniusAttackerCenterDist`,
  `Papers.«arxiv-1502.02747».apolloniusTargetCenterDist`,
  `Papers.«arxiv-1502.02747».apolloniusTargetAngle`: center-based polar distances `(M, N)` and
  target polar angle `λ`.
* `Papers.«arxiv-1502.02747».outsideTargetTerminal`,
  `Papers.«arxiv-1502.02747».outsideAimpointPayoff`,
  `Papers.«arxiv-1502.02747».outsideCartesianCost`,
  `Papers.«arxiv-1502.02747».outsideAimpointPayoff_le_diag`: outside-circle aimpoint game payoff,
  diagonal reduction, and Target best response `v*(u) = u`.
* `Papers.«arxiv-1502.02747».insideTargetTerminal`,
  `Papers.«arxiv-1502.02747».insideAimpointPayoff`,
  `Papers.«arxiv-1502.02747».insideCartesianCost`: inside-circle aimpoint game payoff and diagonal
  reduction along the escaping arc.

## Source correspondence

* Section V, Theorem 1 inline polar parameters (line 449) and Figure 4 (`fig:Optimal`):
  `apolloniusPolarPoint`, `apolloniusAttackerCenterDist`, `apolloniusTargetCenterDist`,
  `apolloniusTargetAngle`.
* Section V-A (`eq:JxyProb`, `eq:Jxy`) and Section V-B (`eq:JxyProb2`, `eq:Jxy2`):
  `outsideTargetTerminal`, `outsideAimpointPayoff`, `outsideCartesianCost`,
  `outsideAimpointPayoff_le_diag`, `insideTargetTerminal`, `insideAimpointPayoff`,
  `insideCartesianCost`.

## Formalization Notes

* None in this setup module; see `Papers.«arxiv-1502.02747».OptimalEquilibria` and
  `Papers/arxiv-1502.02747/README.md` for the Section V notes on `dJ/dφ` and off-equilibrium
  `u*(v) = v`.
-/

@[expose] public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace Papers.arxiv_1502_02747

/-! ### Polar Parametrization of the Defender–Attacker Apollonius Circle and Polar Parameters -/

/-- Polar point `(a - r_A cos φ, r_A sin φ)` on the Defender–Attacker Apollonius circle in the
symmetric Cartesian frame with anchors `(x_A, 0)` and `(-x_A, 0)`, measured from the center
`(a, 0)` so that `φ = 0` points toward the Attacker `(x_A, 0)`. -/
noncomputable def apolloniusPolarPoint (x_A γ φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A -
      ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.cos φ,
    ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.sin φ]

/-- Definitional coordinate formula for `apolloniusPolarPoint`. -/
theorem apolloniusPolarPoint_def (x_A γ φ : ℝ) :
    apolloniusPolarPoint x_A γ φ =
      WithLp.toLp 2 ![((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A -
          ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.cos φ,
        ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.sin φ] := rfl

@[simp, grind =] theorem apolloniusPolarPoint_zero (x_A γ φ : ℝ) :
    apolloniusPolarPoint x_A γ φ 0 =
      ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.cos φ := rfl

@[simp, grind =] theorem apolloniusPolarPoint_one (x_A γ φ : ℝ) :
    apolloniusPolarPoint x_A γ φ 1 = ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.sin φ := rfl

/-- `2π`-periodicity of `apolloniusPolarPoint` in the polar angle `φ`. -/
@[simp] theorem apolloniusPolarPoint_add_two_pi (x_A γ φ : ℝ) :
    apolloniusPolarPoint x_A γ (φ + 2 * Real.pi) = apolloniusPolarPoint x_A γ φ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Continuity of `φ ↦ apolloniusPolarPoint x_A γ φ`. -/
theorem continuous_apolloniusPolarPoint (x_A γ : ℝ) :
    Continuous (apolloniusPolarPoint x_A γ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  intro i; fin_cases i
  · exact continuous_const.sub (continuous_const.mul Real.continuous_cos)
  · exact continuous_const.mul Real.continuous_sin

/-- Velocity vector of the curve `φ ↦ apolloniusPolarPoint x_A γ φ` at angle `φ`. -/
theorem hasDerivAt_apolloniusPolarPoint (x_A γ φ : ℝ) :
    HasDerivAt (apolloniusPolarPoint x_A γ)
      (WithLp.toLp 2 ![((2 * γ / (1 - γ ^ 2)) * x_A) * Real.sin φ,
        ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.cos φ]) φ := by
  let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
  let a := ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A
  have h0 : HasDerivAt (fun s ↦ a - r_A * Real.cos s) (r_A * Real.sin φ) φ := by
    convert (hasDerivAt_const φ a).sub ((Real.hasDerivAt_cos φ).const_mul r_A) using 1
    ring
  have h1 : HasDerivAt (fun s ↦ r_A * Real.sin s) (r_A * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul r_A
  have hpi : HasDerivAt (fun s ↦ WithLp.ofLp (apolloniusPolarPoint x_A γ s))
      (WithLp.ofLp (WithLp.toLp 2 ![r_A * Real.sin φ, r_A * Real.cos φ])) φ := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa using h0
    · simpa using h1
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    φ hpi)

/-- Every `apolloniusPolarPoint x_A γ φ` lies on the Defender–Attacker Apollonius sphere whenever
`0 ≤ x_A`, `0 ≤ γ`, and `γ < 1`. -/
theorem apolloniusPolarPoint_mem_apolloniusSphere {x_A γ : ℝ}
    (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (φ : ℝ) :
    apolloniusPolarPoint x_A γ φ ∈
      EuclideanGeometry.apolloniusSphere
        (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ := by
  have hγ2 : γ ^ 2 ≠ 1 := by nlinarith
  have hr_nonneg : 0 ≤ (2 * γ / (1 - γ ^ 2)) * x_A :=
    mul_nonneg (div_nonneg (by linarith) (by nlinarith)) hxA
  rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
    EuclideanGeometry.apolloniusSphere_radius,
    EuclideanGeometry.apolloniusCenter_symm_xAxis x_A hγ2,
    EuclideanGeometry.apolloniusRadius_symm_xAxis hxA hγ0 hγ1,
    ← sq_eq_sq₀ dist_nonneg hr_nonneg, EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, apolloniusPolarPoint_zero, apolloniusPolarPoint_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, sub_zero]
  linear_combination ((2 * γ / (1 - γ ^ 2)) * x_A) ^ 2 * Real.cos_sq_add_sin_sq φ

private theorem re_im_eq_norm_mul_arg (x y : ℝ) :
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    let θ := Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)
    x = r * Real.cos θ ∧ y = r * Real.sin θ := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_eq : z = ⟨x, y⟩ := Complex.ext (by simp [z]) (by simp [z])
  have hnorm : ‖z‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [hz_eq, Complex.norm_eq_sqrt_sq_add_sq]
  by_cases hz : z = 0
  · have hx : x = 0 := by simpa [z] using congrArg Complex.re hz
    have hy : y = 0 := by simpa [z] using congrArg Complex.im hz
    simp [hx, hy]
  · have hcos : Real.cos (Complex.arg z) = x / ‖z‖ := by
      rw [Complex.cos_arg hz]; simp [z]
    have hsin : Real.sin (Complex.arg z) = y / ‖z‖ := by
      rw [Complex.sin_arg]; simp [z]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨?_, ?_⟩
    · rw [← hnorm, hcos, mul_div_cancel₀ _ hpos.ne']
    · rw [← hnorm, hsin, mul_div_cancel₀ _ hpos.ne']

/-- Surjectivity of `apolloniusPolarPoint` onto the Defender–Attacker Apollonius sphere: for
`0 ≤ x_A`, `0 ≤ γ`, and `γ < 1`, every point `I` on the sphere equals
`apolloniusPolarPoint x_A γ φ` for some `φ ∈ (-π, π]`. -/
theorem exists_apolloniusPolarPoint_eq {x_A γ : ℝ} (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {I : EuclideanSpace ℝ (Fin 2)}
    (hI : I ∈ EuclideanGeometry.apolloniusSphere
      (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ) :
    ∃ φ ∈ Set.Ioc (-Real.pi) Real.pi, apolloniusPolarPoint x_A γ φ = I := by
  have hγ2 : γ ^ 2 ≠ 1 := by nlinarith
  let a := ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A
  let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
  have hr_nonneg : 0 ≤ r_A := mul_nonneg (div_nonneg (by linarith) (by nlinarith)) hxA
  have hdist : dist I (WithLp.toLp 2 ![a, 0]) = r_A := by
    rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius,
      EuclideanGeometry.apolloniusCenter_symm_xAxis x_A hγ2,
      EuclideanGeometry.apolloniusRadius_symm_xAxis hxA hγ0 hγ1] at hI
    exact hI
  have hsq : (a - I 0) ^ 2 + (I 1) ^ 2 = r_A ^ 2 := by
    have hsq' := (sq_eq_sq₀ dist_nonneg hr_nonneg).mpr hdist
    rw [EuclideanSpace.dist_sq_eq] at hsq'
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs, sub_zero] at hsq'
    linarith
  have hsqrt : Real.sqrt ((a - I 0) ^ 2 + (I 1) ^ 2) = r_A := by
    rw [hsq, Real.sqrt_sq hr_nonneg]
  let z : ℂ := ((a - I 0 : ℝ) : ℂ) + (I 1 : ℂ) * Complex.I
  let φ := Complex.arg z
  refine ⟨φ, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, ?_⟩
  obtain ⟨hx, hy⟩ := re_im_eq_norm_mul_arg (a - I 0) (I 1)
  rw [hsqrt] at hx hy
  ext i; fin_cases i
  · change a - r_A * Real.cos φ = I 0; linarith
  · change r_A * Real.sin φ = I 1; linarith

/-- Distance `M = (2 γ² / (1 - γ²)) x_A` between the Attacker `(x_A, 0)` and the center `(a, 0)` of
the Defender–Attacker Apollonius circle. -/
noncomputable def apolloniusAttackerCenterDist (x_A γ : ℝ) : ℝ :=
  (2 * γ ^ 2 / (1 - γ ^ 2)) * x_A

@[simp, grind =] theorem apolloniusAttackerCenterDist_def (x_A γ : ℝ) :
    apolloniusAttackerCenterDist x_A γ = (2 * γ ^ 2 / (1 - γ ^ 2)) * x_A := rfl

/-- Geometric verification that `apolloniusAttackerCenterDist x_A γ` equals the Euclidean distance
between `(x_A, 0)` and the Defender–Attacker Apollonius center when `0 ≤ x_A`, `0 ≤ γ < 1`. -/
theorem apolloniusAttackerCenterDist_eq_dist {x_A γ : ℝ}
    (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    apolloniusAttackerCenterDist x_A γ =
      dist (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2))
        (EuclideanGeometry.apolloniusCenter
          (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ) := by
  have hγ2 : γ ^ 2 < 1 := by nlinarith
  rw [dist_comm, EuclideanGeometry.dist_apolloniusCenter_left_of_lt_one _ _ hγ2,
    EuclideanGeometry.dist_symm_xAxis, abs_of_nonneg hxA, apolloniusAttackerCenterDist_def]
  ring

/-- Exact algebraic relation `a - x_A = apolloniusAttackerCenterDist x_A γ` when `γ ^ 2 ≠ 1`. -/
theorem sub_attackerAbscissa_eq_apolloniusAttackerCenterDist (x_A : ℝ) {γ : ℝ} (hγ : γ ^ 2 ≠ 1) :
    ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - x_A = apolloniusAttackerCenterDist x_A γ := by
  have h1γ : 1 - γ ^ 2 ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [apolloniusAttackerCenterDist_def]
  field_simp [h1γ]
  ring

/-- For `0 < x_A` and `0 < γ < 1`, `0 < M` and `M < r_A` (`M = γ r_A`). -/
theorem apolloniusAttackerCenterDist_pos_and_lt_radius {x_A γ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < apolloniusAttackerCenterDist x_A γ ∧
      apolloniusAttackerCenterDist x_A γ < (2 * γ / (1 - γ ^ 2)) * x_A := by
  have h1γ : 0 < 1 - γ ^ 2 := by nlinarith
  have hpos : 0 < (2 * γ / (1 - γ ^ 2)) * x_A :=
    mul_pos (div_pos (by linarith) h1γ) hxA
  have hrel : apolloniusAttackerCenterDist x_A γ = γ * ((2 * γ / (1 - γ ^ 2)) * x_A) := by
    rw [apolloniusAttackerCenterDist_def]; ring
  exact ⟨by rw [hrel]; exact mul_pos hγ0 hpos, by rw [hrel]; nlinarith⟩

/-- Distance `N = √((a - x_T)² + y_T²)` between the Target `(x_T, y_T)` and the center `(a, 0)` of
the Defender–Attacker Apollonius circle. -/
noncomputable def apolloniusTargetCenterDist (x_A x_T y_T γ : ℝ) : ℝ :=
  Real.sqrt ((((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - x_T) ^ 2 + y_T ^ 2)

@[simp, grind =] theorem apolloniusTargetCenterDist_def (x_A x_T y_T γ : ℝ) :
    apolloniusTargetCenterDist x_A x_T y_T γ =
      Real.sqrt ((((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - x_T) ^ 2 + y_T ^ 2) := rfl

/-- Geometric verification that `apolloniusTargetCenterDist x_A x_T y_T γ` equals the Euclidean
distance between `(x_T, y_T)` and the Defender–Attacker Apollonius center when `γ ^ 2 ≠ 1`. -/
theorem apolloniusTargetCenterDist_eq_dist (x_A x_T y_T : ℝ) {γ : ℝ} (hγ : γ ^ 2 ≠ 1) :
    apolloniusTargetCenterDist x_A x_T y_T γ =
      dist (WithLp.toLp 2 ![x_T, y_T] : EuclideanSpace ℝ (Fin 2))
        (EuclideanGeometry.apolloniusCenter
          (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ) := by
  rw [EuclideanGeometry.apolloniusCenter_symm_xAxis x_A hγ, apolloniusTargetCenterDist_def,
    ← sq_eq_sq₀ (Real.sqrt_nonneg _) dist_nonneg, EuclideanSpace.dist_sq_eq,
    Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs, sub_zero]
  ring

/-- Polar angle `λ ∈ (-π, π]` of the Target `(x_T, y_T)` relative to the Defender–Attacker
Apollonius center `(a, 0)`, measured from the ray pointing toward the Attacker `(x_A, 0)`. -/
noncomputable def apolloniusTargetAngle (x_A x_T y_T γ : ℝ) : ℝ :=
  Complex.arg ((((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - x_T : ℝ) + (y_T : ℂ) * Complex.I)

@[simp, grind =] theorem apolloniusTargetAngle_def (x_A x_T y_T γ : ℝ) :
    apolloniusTargetAngle x_A x_T y_T γ =
      Complex.arg ((((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - x_T : ℝ) + (y_T : ℂ) * Complex.I) := rfl

/-- Polar decomposition `a - x_T = N cos λ` and `y_T = N sin λ` of the Target coordinates. -/
theorem apolloniusTargetCenterDist_mul_cos_sin (x_A x_T y_T γ : ℝ) :
    ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - x_T =
        apolloniusTargetCenterDist x_A x_T y_T γ *
          Real.cos (apolloniusTargetAngle x_A x_T y_T γ) ∧
      y_T =
        apolloniusTargetCenterDist x_A x_T y_T γ *
          Real.sin (apolloniusTargetAngle x_A x_T y_T γ) :=
  re_im_eq_norm_mul_arg (((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - x_T) y_T

/-! ### Aimpoint Terminal Positions and Payoff Objectives -/

/-- Terminal position of the Target when starting outside the Defender–Attacker Apollonius circle:
the Target runs directly away from its chosen aimpoint `v` until the Defender intercepts the
Attacker at `u`. -/
noncomputable def outsideTargetTerminal (x_A α : ℝ)
    (T u v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  T + (α * dist u (WithLp.toLp 2 ![x_A, 0]) / dist T v) • (T - v)

@[simp, grind =] theorem outsideTargetTerminal_def (x_A α : ℝ)
    (T u v : EuclideanSpace ℝ (Fin 2)) :
    outsideTargetTerminal x_A α T u v =
      T + (α * dist u (WithLp.toLp 2 ![x_A, 0]) / dist T v) • (T - v) := rfl

/-- Aimpoint game payoff `J(u, v)` when the Target starts outside the Apollonius circle: terminal
Euclidean distance between `outsideTargetTerminal x_A α T u v` and the interception point `u`. -/
noncomputable def outsideAimpointPayoff (x_A α : ℝ)
    (T u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist (outsideTargetTerminal x_A α T u v) u

@[simp, grind =] theorem outsideAimpointPayoff_def (x_A α : ℝ)
    (T u v : EuclideanSpace ℝ (Fin 2)) :
    outsideAimpointPayoff x_A α T u v = dist (outsideTargetTerminal x_A α T u v) u := rfl

/-- Cartesian single-point objective `J(x_I, y_I) = √((x_I - x_T)² + (y_I - y_T)²) +
α √((x_A - x_I)² + y_I²)` when the Target starts outside the Apollonius circle. -/
noncomputable def outsideCartesianCost (x_A x_T y_T α x_I y_I : ℝ) : ℝ :=
  Real.sqrt ((x_I - x_T) ^ 2 + (y_I - y_T) ^ 2) + α * Real.sqrt ((x_A - x_I) ^ 2 + y_I ^ 2)

@[simp, grind =] theorem outsideCartesianCost_def (x_A x_T y_T α x_I y_I : ℝ) :
    outsideCartesianCost x_A x_T y_T α x_I y_I =
      Real.sqrt ((x_I - x_T) ^ 2 + (y_I - y_T) ^ 2) +
        α * Real.sqrt ((x_A - x_I) ^ 2 + y_I ^ 2) := rfl

/-- Euclidean distance on `ℝ²` as a square root of coordinate differences. -/
theorem dist_fin_two_eq_sqrt (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), EuclideanSpace.dist_sq_eq,
    Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Metric representation of `outsideCartesianCost` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem outsideCartesianCost_eq_dist (x_A : ℝ) (T : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (I : EuclideanSpace ℝ (Fin 2)) :
    outsideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1) =
      dist I T + α * dist I (WithLp.toLp 2 ![x_A, 0]) := by
  rw [outsideCartesianCost_def, dist_fin_two_eq_sqrt I T,
    dist_fin_two_eq_sqrt I (WithLp.toLp 2 ![x_A, 0])]
  congr 2; congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]; ring

/-- Along the diagonal `u = v = I`, `outsideAimpointPayoff x_A α T I I` equals
`dist I T + α * dist I (x_A, 0)` whenever `0 ≤ α` and `I ≠ T`. -/
theorem outsideAimpointPayoff_diag_eq_dist {x_A α : ℝ} {T I : EuclideanSpace ℝ (Fin 2)}
    (hα : 0 ≤ α) (hIT : I ≠ T) :
    outsideAimpointPayoff x_A α T I I = dist I T + α * dist I (WithLp.toLp 2 ![x_A, 0]) := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  have hd : 0 < dist T I := dist_pos.mpr hIT.symm
  have hsub : outsideTargetTerminal x_A α T I I - I =
      (1 + α * dist I A / dist T I) • (T - I) := by
    rw [outsideTargetTerminal_def]
    calc T + (α * dist I A / dist T I) • (T - I) - I
        = (1 : ℝ) • (T - I) + (α * dist I A / dist T I) • (T - I) := by rw [one_smul]; abel
      _ = (1 + α * dist I A / dist T I) • (T - I) := (add_smul _ _ _).symm
  have hc_nonneg : 0 ≤ 1 + α * dist I A / dist T I :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg hα dist_nonneg) hd.le)
  rw [outsideAimpointPayoff_def, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hc_nonneg,
    ← dist_eq_norm, dist_comm T I]
  have hd' : 0 < dist I T := by rwa [dist_comm]
  change (1 + α * dist I A / dist I T) * dist I T = dist I T + α * dist I A
  field_simp [hd'.ne']

/-- Along the diagonal `u = v = I`, `outsideAimpointPayoff` coincides with `outsideCartesianCost`
whenever `0 ≤ α` and `I ≠ (x_T, y_T)`. -/
theorem outsideAimpointPayoff_diag_eq_outsideCartesianCost {x_A x_T y_T α : ℝ}
    {I : EuclideanSpace ℝ (Fin 2)} (hα : 0 ≤ α)
    (hIT : I ≠ WithLp.toLp 2 ![x_T, y_T]) :
    outsideAimpointPayoff x_A α (WithLp.toLp 2 ![x_T, y_T]) I I =
      outsideCartesianCost x_A x_T y_T α (I 0) (I 1) := by
  rw [outsideAimpointPayoff_diag_eq_dist hα hIT,
    ← outsideCartesianCost_eq_dist x_A (WithLp.toLp 2 ![x_T, y_T]) α I]
  rfl

/-- Target best response when `u ≠ T` and `0 ≤ α`: running directly away from `v = u` maximizes
`v ↦ outsideAimpointPayoff x_A α T u v` over all `v : EuclideanSpace ℝ (Fin 2)`. -/
theorem outsideAimpointPayoff_le_diag {x_A α : ℝ} {T u : EuclideanSpace ℝ (Fin 2)}
    (hα : 0 ≤ α) (huT : u ≠ T) (v : EuclideanSpace ℝ (Fin 2)) :
    outsideAimpointPayoff x_A α T u v ≤ outsideAimpointPayoff x_A α T u u := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  rw [outsideAimpointPayoff_diag_eq_dist hα huT, outsideAimpointPayoff_def,
    outsideTargetTerminal_def, dist_eq_norm]
  have hrew : T + (α * dist u A / dist T v) • (T - v) - u =
      (T - u) + (α * dist u A / dist T v) • (T - v) := by abel
  rw [hrew]
  have hnorm_step : ‖(α * dist u A / dist T v) • (T - v)‖ ≤ α * dist u A := by
    by_cases hTv : T = v
    · simp [hTv, mul_nonneg hα dist_nonneg]
    · have hd : 0 < dist T v := dist_pos.mpr hTv
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hα dist_nonneg) hd.le),
        ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']
  calc ‖(T - u) + (α * dist u A / dist T v) • (T - v)‖
      ≤ ‖T - u‖ + ‖(α * dist u A / dist T v) • (T - v)‖ := norm_add_le _ _
    _ ≤ dist u T + α * dist u A := by rw [← dist_eq_norm, dist_comm]; linarith

/-- Terminal position of the Target when starting inside the Defender–Attacker Apollonius circle:
the Target runs directly toward and through its chosen escaping aimpoint `v` until the Defender
intercepts the Attacker at `u`. -/
noncomputable def insideTargetTerminal (x_A α : ℝ)
    (T u v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  T + (α * dist u (WithLp.toLp 2 ![x_A, 0]) / dist v T) • (v - T)

@[simp, grind =] theorem insideTargetTerminal_def (x_A α : ℝ)
    (T u v : EuclideanSpace ℝ (Fin 2)) :
    insideTargetTerminal x_A α T u v =
      T + (α * dist u (WithLp.toLp 2 ![x_A, 0]) / dist v T) • (v - T) := rfl

/-- Aimpoint game payoff `J(u, v)` when the Target starts inside the Apollonius circle: terminal
Euclidean distance between `insideTargetTerminal x_A α T u v` and the interception point `u`. -/
noncomputable def insideAimpointPayoff (x_A α : ℝ)
    (T u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist (insideTargetTerminal x_A α T u v) u

@[simp, grind =] theorem insideAimpointPayoff_def (x_A α : ℝ)
    (T u v : EuclideanSpace ℝ (Fin 2)) :
    insideAimpointPayoff x_A α T u v = dist (insideTargetTerminal x_A α T u v) u := rfl

/-- Cartesian single-point objective `J(x_I, y_I) = α √((x_A - x_I)² + y_I²) -
√((x_I - x_T)² + (y_I - y_T)²)` when the Target starts inside the Apollonius circle. -/
noncomputable def insideCartesianCost (x_A x_T y_T α x_I y_I : ℝ) : ℝ :=
  α * Real.sqrt ((x_A - x_I) ^ 2 + y_I ^ 2) - Real.sqrt ((x_I - x_T) ^ 2 + (y_I - y_T) ^ 2)

@[simp, grind =] theorem insideCartesianCost_def (x_A x_T y_T α x_I y_I : ℝ) :
    insideCartesianCost x_A x_T y_T α x_I y_I =
      α * Real.sqrt ((x_A - x_I) ^ 2 + y_I ^ 2) -
        Real.sqrt ((x_I - x_T) ^ 2 + (y_I - y_T) ^ 2) := rfl

/-- Metric representation of `insideCartesianCost` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem insideCartesianCost_eq_dist (x_A : ℝ) (T : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (I : EuclideanSpace ℝ (Fin 2)) :
    insideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1) =
      α * dist I (WithLp.toLp 2 ![x_A, 0]) - dist I T := by
  rw [insideCartesianCost_def, dist_fin_two_eq_sqrt I T,
    dist_fin_two_eq_sqrt I (WithLp.toLp 2 ![x_A, 0])]
  congr 2; congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]; ring

/-- Along the diagonal `u = v = I`, whenever `dist I T ≤ α * dist I (x_A, 0)` and `I ≠ T`,
`insideAimpointPayoff x_A α T I I` equals `α * dist I (x_A, 0) - dist I T`. -/
theorem insideAimpointPayoff_diag_eq_dist {x_A α : ℝ} {T I : EuclideanSpace ℝ (Fin 2)}
    (hesc : dist I T ≤ α * dist I (WithLp.toLp 2 ![x_A, 0])) (hIT : I ≠ T) :
    insideAimpointPayoff x_A α T I I = α * dist I (WithLp.toLp 2 ![x_A, 0]) - dist I T := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  have hd : 0 < dist I T := dist_pos.mpr hIT
  have hsub : insideTargetTerminal x_A α T I I - I =
      (α * dist I A / dist I T - 1) • (I - T) := by
    rw [insideTargetTerminal_def]
    calc T + (α * dist I A / dist I T) • (I - T) - I
        = (α * dist I A / dist I T) • (I - T) - (1 : ℝ) • (I - T) := by rw [one_smul]; abel
      _ = (α * dist I A / dist I T - 1) • (I - T) := (sub_smul _ _ _).symm
  have hc_nonneg : 0 ≤ α * dist I A / dist I T - 1 := by
    rw [sub_nonneg, one_le_div hd]; exact hesc
  rw [insideAimpointPayoff_def, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hc_nonneg,
    ← dist_eq_norm]
  change (α * dist I A / dist I T - 1) * dist I T = α * dist I A - dist I T
  field_simp [hd.ne']

/-- Along any escaping aimpoint `I` (`dist I T ≤ α * dist I (x_A, 0)` and `I ≠ T`),
`insideAimpointPayoff x_A α T I I` coincides with `insideCartesianCost`. -/
theorem insideAimpointPayoff_diag_eq_insideCartesianCost {x_A α : ℝ}
    {T I : EuclideanSpace ℝ (Fin 2)}
    (hesc : dist I T ≤ α * dist I (WithLp.toLp 2 ![x_A, 0])) (hIT : I ≠ T) :
    insideAimpointPayoff x_A α T I I = insideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1) := by
  rw [insideAimpointPayoff_diag_eq_dist hesc hIT, insideCartesianCost_eq_dist]

end Papers.arxiv_1502_02747
