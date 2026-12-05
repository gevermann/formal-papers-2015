/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fiedler, Fabian J. Theis, Jan
   Hasenauer, "A simulation-based approach for solving optimisation problems with ODE-type
   steady state constraints", arXiv:1511.01658v1, https://arxiv.org/abs/1511.01658. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Steady-State Constrained Optimization Problem and Simulation-Based Optimizer Fields

This module formalizes the core definitions and structural identities of Sections 1, 2, and 3.1 of
Anna Fiedler, Fabian J. Theis, and Jan Hasenauer (`arXiv:1511.01658v1`,
`SimualtionbasedOptiODE.tex`):

1. **ODE model, steady states, and constrained optimization problem** (Equations 1–3): ODE
   trajectories `IsOdeTrajectory`, global existence and uniqueness under Lipschitz continuity
   `existsUnique_isOdeTrajectory_of_lipschitzWith`, steady-state equilibrium predicate
   `IsSteadyState`, constrained global and local optima (`IsConstrainedGlobalMin`,
   `IsConstrainedLocalMin`), and reduced objective `reducedObjective`.
2. **Partial differential operators and sensitivities** (Equations 4–6): state and parameter
   partial Jacobians and gradients (`jacX`, `jacTheta`, `gradX`, `gradTheta`), exact steady-state
   sensitivity `sensitivity`, and Moore--Penrose pseudoinverse sensitivity `pseudoSensitivity`.
3. **Simulation-based optimizer vector fields** (Equations 9–12): total parameter gradient
   `totalGrad`, pseudoinverse total gradient `pseudoTotalGrad`, unretracted optimizer vector field
   `unretractedOptimizerField`, retracted simulation-based optimizer vector field `optimizerField`,
   agreement on the invertible-Jacobian locus, and vanishing at regular constrained critical
   points.

## Main declarations

- `Papers.arxiv_1511_01658.IsOdeTrajectory`,
  `Papers.arxiv_1511_01658.existsUnique_isOdeTrajectory_of_lipschitzWith`,
  `Papers.arxiv_1511_01658.IsSteadyState`,
  `Papers.arxiv_1511_01658.IsConstrainedGlobalMin`,
  `Papers.arxiv_1511_01658.IsConstrainedLocalMin`,
  `Papers.arxiv_1511_01658.reducedObjective`.
- `Papers.arxiv_1511_01658.jacX`, `Papers.arxiv_1511_01658.jacTheta`,
  `Papers.arxiv_1511_01658.gradX`, `Papers.arxiv_1511_01658.gradTheta`,
  `Papers.arxiv_1511_01658.sensitivity`, `Papers.arxiv_1511_01658.pseudoSensitivity`,
  `Papers.arxiv_1511_01658.totalGrad`, `Papers.arxiv_1511_01658.pseudoTotalGrad`,
  `Papers.arxiv_1511_01658.unretractedOptimizerField`,
  `Papers.arxiv_1511_01658.optimizerField`.
- `Papers.arxiv_1511_01658.pseudoSensitivity_eq_sensitivity_of_isUnit`,
  `Papers.arxiv_1511_01658.pseudoTotalGrad_eq_totalGrad_of_isUnit`,
  `Papers.arxiv_1511_01658.optimizerField_eq_unretracted_add_of_isUnit`,
  `Papers.arxiv_1511_01658.optimizerField_eq_zero_of_isSteadyState`.

## Source correspondence

Anchored to `SimualtionbasedOptiODE.tex` (`arXiv:1511.01658v1`):

- Section 1 (Equations 1–3): `IsOdeTrajectory`, `existsUnique_isOdeTrajectory_of_lipschitzWith`,
  `IsSteadyState`, `IsConstrainedGlobalMin`, `IsConstrainedLocalMin`, `reducedObjective`.
- Section 2 (Equations 4–6): `jacX`, `jacTheta`, `gradX`, `gradTheta`, `sensitivity`.
- Section 3.1 (Equations 9–12): `pseudoSensitivity`, `totalGrad`, `pseudoTotalGrad`,
  `unretractedOptimizerField`, `optimizerField`, `pseudoSensitivity_eq_sensitivity_of_isUnit`,
  `pseudoTotalGrad_eq_totalGrad_of_isUnit`, `optimizerField_eq_unretracted_add_of_isUnit`,
  `optimizerField_eq_zero_of_isSteadyState`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1511_01658

open Filter Matrix Metric Topology
open scoped Matrix

/-! ### 1. ODE Model, Steady States, and Constrained Optimization Problem -/

section ProblemDefs

variable {UIdx XIdx : Type*}

/-- An ODE trajectory `x : ℝ → XIdx → ℝ` solving `dx/dt = f θ (x t)` with initial state
`x 0 = x₀`. -/
def IsOdeTrajectory (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θ : UIdx → ℝ) (x₀ : XIdx → ℝ) (x : ℝ → XIdx → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (f θ (x t)) t

theorem isOdeTrajectory_def (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θ : UIdx → ℝ) (x₀ : XIdx → ℝ) (x : ℝ → XIdx → ℝ) :
    IsOdeTrajectory f θ x₀ x = (x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (f θ (x t)) t) := rfl

@[simp, grind =]
theorem isOdeTrajectory_iff (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θ : UIdx → ℝ) (x₀ : XIdx → ℝ) (x : ℝ → XIdx → ℝ) :
    IsOdeTrajectory f θ x₀ x ↔ x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (f θ (x t)) t := Iff.rfl

/-- Steady-state constraint `f θ xs = 0` for parameter vector `θ` and state `xs`. -/
def IsSteadyState (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θ : UIdx → ℝ) (xs : XIdx → ℝ) : Prop :=
  f θ xs = 0

theorem isSteadyState_def (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θ : UIdx → ℝ) (xs : XIdx → ℝ) :
    IsSteadyState f θ xs = (f θ xs = 0) := rfl

@[simp, grind =]
theorem isSteadyState_iff (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θ : UIdx → ℝ) (xs : XIdx → ℝ) :
    IsSteadyState f θ xs ↔ f θ xs = 0 := Iff.rfl

/-- Global minimum `(θStar, xsStar)` of `J` subject to the steady-state constraint
`f θ xs = 0`. -/
def IsConstrainedGlobalMin (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ) : Prop :=
  IsSteadyState f θStar xsStar ∧ ∀ θ xs, IsSteadyState f θ xs → J θStar xsStar ≤ J θ xs

theorem isConstrainedGlobalMin_def (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ) :
    IsConstrainedGlobalMin J f θStar xsStar =
      (IsSteadyState f θStar xsStar ∧ ∀ θ xs, IsSteadyState f θ xs → J θStar xsStar ≤ J θ xs) :=
  rfl

@[simp, grind =]
theorem isConstrainedGlobalMin_iff (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ) :
    IsConstrainedGlobalMin J f θStar xsStar ↔
      IsSteadyState f θStar xsStar ∧ ∀ θ xs, IsSteadyState f θ xs → J θStar xsStar ≤ J θ xs :=
  Iff.rfl

/-- Local minimum `(θStar, xsStar)` of `J` subject to the steady-state constraint
`f θ xs = 0`. -/
def IsConstrainedLocalMin [Fintype UIdx] [Fintype XIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ) : Prop :=
  IsSteadyState f θStar xsStar ∧
    ∃ δ > 0, ∀ θ xs, dist (θ, xs) (θStar, xsStar) < δ →
      IsSteadyState f θ xs → J θStar xsStar ≤ J θ xs

theorem isConstrainedLocalMin_def [Fintype UIdx] [Fintype XIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ) :
    IsConstrainedLocalMin J f θStar xsStar =
      (IsSteadyState f θStar xsStar ∧
        ∃ δ > 0, ∀ θ xs, dist (θ, xs) (θStar, xsStar) < δ →
          IsSteadyState f θ xs → J θStar xsStar ≤ J θ xs) := rfl

@[simp, grind =]
theorem isConstrainedLocalMin_iff [Fintype UIdx] [Fintype XIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θStar : UIdx → ℝ) (xsStar : XIdx → ℝ) :
    IsConstrainedLocalMin J f θStar xsStar ↔
      IsSteadyState f θStar xsStar ∧
        ∃ δ > 0, ∀ θ xs, dist (θ, xs) (θStar, xsStar) < δ →
          IsSteadyState f θ xs → J θStar xsStar ≤ J θ xs := Iff.rfl

/-- Every constrained global minimum is a constrained local minimum. -/
theorem IsConstrainedGlobalMin.isConstrainedLocalMin [Fintype UIdx] [Fintype XIdx]
    {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ} {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {θStar : UIdx → ℝ} {xsStar : XIdx → ℝ}
    (hmin : IsConstrainedGlobalMin J f θStar xsStar) :
    IsConstrainedLocalMin J f θStar xsStar :=
  ⟨hmin.1, 1, one_pos, fun θ xs _ hss ↦ hmin.2 θ xs hss⟩

/-- Reduced objective function `θ ↦ J θ (xMap θ)` evaluated along a steady-state branch
`xMap`. -/
def reducedObjective (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) : ℝ :=
  J θ (xMap θ)

theorem reducedObjective_def (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) :
    reducedObjective J xMap θ = J θ (xMap θ) := rfl

@[simp, grind =]
theorem reducedObjective_apply (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (xMap : (UIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) :
    reducedObjective J xMap θ = J θ (xMap θ) := rfl

/-- **Global existence and uniqueness (Equation 1)**: when `f θ` is globally Lipschitz
on `XIdx → ℝ`, there exists a unique global trajectory solving `dx/dt = f θ (x t)` with
`x 0 = x₀`. -/
theorem existsUnique_isOdeTrajectory_of_lipschitzWith [Fintype XIdx]
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)} {θ : UIdx → ℝ} {K : NNReal}
    (hf : LipschitzWith K (f θ)) (x₀ : XIdx → ℝ) :
    ∃! x : ℝ → XIdx → ℝ, IsOdeTrajectory f θ x₀ x :=
  ⟨ODE.globalSolution (f θ) hf x₀,
    ⟨ODE.globalSolution_zero (f θ) hf x₀, ODE.hasDerivAt_globalSolution (f θ) hf x₀⟩,
    fun x hx ↦ by
      have heq := ODE.eq_globalSolution (f θ) hf hx.2
      rwa [hx.1] at heq⟩

end ProblemDefs

/-! ### 2. Partial Differential Operators, Sensitivities, and Optimizer Vector Fields -/

section DifferentialAndFields

variable {UIdx XIdx RIdx : Type*}

/-- State partial Jacobian `∇_x f(θ, x)` with respect to `x : XIdx → ℝ`. -/
noncomputable def jacX [DecidableEq XIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (RIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    Matrix RIdx XIdx ℝ :=
  AdjointSensitivity.partialJacX (fun x' θ' ↦ f θ' x') x θ

theorem jacX_def [DecidableEq XIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (RIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    jacX f θ x = AdjointSensitivity.partialJacX (fun x' θ' ↦ f θ' x') x θ := rfl

@[simp, grind =]
theorem jacX_apply [DecidableEq XIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (RIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ)
    (i : RIdx) (j : XIdx) :
    jacX f θ x i j = fderiv ℝ (fun x' ↦ f θ x' i) x (Pi.single j 1) := rfl

/-- Parameter partial Jacobian `∇_θ f(θ, x)` with respect to `θ : UIdx → ℝ`. -/
noncomputable def jacTheta [DecidableEq UIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (RIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    Matrix RIdx UIdx ℝ :=
  AdjointSensitivity.partialJacU (fun x' θ' ↦ f θ' x') x θ

theorem jacTheta_def [DecidableEq UIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (RIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    jacTheta f θ x = AdjointSensitivity.partialJacU (fun x' θ' ↦ f θ' x') x θ := rfl

@[simp, grind =]
theorem jacTheta_apply [DecidableEq UIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (RIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ)
    (i : RIdx) (j : UIdx) :
    jacTheta f θ x i j = fderiv ℝ (fun θ' ↦ f θ' x i) θ (Pi.single j 1) := rfl

/-- State partial gradient `∇_x J(θ, x)` with respect to `x : XIdx → ℝ`. -/
noncomputable def gradX [DecidableEq XIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ) (θ : UIdx → ℝ) (x : XIdx → ℝ) : XIdx → ℝ :=
  AdjointSensitivity.partialGradX (fun x' θ' ↦ J θ' x') x θ

theorem gradX_def [DecidableEq XIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    gradX J θ x = AdjointSensitivity.partialGradX (fun x' θ' ↦ J θ' x') x θ := rfl

@[simp, grind =]
theorem gradX_apply [DecidableEq XIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ) (θ : UIdx → ℝ) (x : XIdx → ℝ) (i : XIdx) :
    gradX J θ x i = fderiv ℝ (fun x' ↦ J θ x') x (Pi.single i 1) := rfl

/-- Parameter partial gradient `∇_θ J(θ, x)` with respect to `θ : UIdx → ℝ`. -/
noncomputable def gradTheta [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ) (θ : UIdx → ℝ) (x : XIdx → ℝ) : UIdx → ℝ :=
  AdjointSensitivity.partialGradU (fun x' θ' ↦ J θ' x') x θ

theorem gradTheta_def [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    gradTheta J θ x = AdjointSensitivity.partialGradU (fun x' θ' ↦ J θ' x') x θ := rfl

@[simp, grind =]
theorem gradTheta_apply [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ) (θ : UIdx → ℝ) (x : XIdx → ℝ) (j : UIdx) :
    gradTheta J θ x j = fderiv ℝ (fun θ' ↦ J θ' x) θ (Pi.single j 1) := rfl

/-- Steady-state sensitivity matrix `S(θ, x) = -(∇_x f(θ, x))⁻¹ ∇_θ f(θ, x)`. -/
noncomputable def sensitivity [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    Matrix XIdx UIdx ℝ :=
  -(jacX f θ x)⁻¹ * jacTheta f θ x

theorem sensitivity_def [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    sensitivity f θ x = -(jacX f θ x)⁻¹ * jacTheta f θ x := rfl

theorem sensitivity_eq_sensitivityMatrix [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    sensitivity f θ x = AdjointSensitivity.sensitivityMatrix (fun x' θ' ↦ f θ' x') x θ :=
  rfl

/-- Pseudoinverse sensitivity approximation
`Ŝ(θ, x) = -(∇_x f(θ, x))⁺ ∇_θ f(θ, x)` using the Moore--Penrose pseudoinverse. -/
noncomputable def pseudoSensitivity [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    Matrix XIdx UIdx ℝ :=
  -(jacX f θ x).pinv * jacTheta f θ x

theorem pseudoSensitivity_def [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    pseudoSensitivity f θ x = -(jacX f θ x).pinv * jacTheta f θ x := rfl

/-- Total parameter gradient `(dJ/dθ)|_{(θ, x)}ᵀ = ∇_θ J(θ, x) + S(θ, x)ᵀ ∇_x J(θ, x)`. -/
noncomputable def totalGrad [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) : UIdx → ℝ :=
  gradTheta J θ x + (sensitivity f θ x)ᵀ *ᵥ gradX J θ x

theorem totalGrad_def [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    totalGrad J f θ x = gradTheta J θ x + (sensitivity f θ x)ᵀ *ᵥ gradX J θ x := rfl

/-- Total parameter gradient evaluated with the pseudoinverse sensitivity `Ŝ(θ, x)`. -/
noncomputable def pseudoTotalGrad [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) : UIdx → ℝ :=
  gradTheta J θ x + (pseudoSensitivity f θ x)ᵀ *ᵥ gradX J θ x

theorem pseudoTotalGrad_def [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    pseudoTotalGrad J f θ x = gradTheta J θ x + (pseudoSensitivity f θ x)ᵀ *ᵥ gradX J θ x := rfl

/-- Unretracted continuous gradient-descent optimizer vector field
`(dθ/dr, dx_s/dr) = (-totalGrad J f θ x, -S(θ, x) *ᵥ totalGrad J f θ x)`. -/
noncomputable def unretractedOptimizerField [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) :
    ((UIdx → ℝ) × (XIdx → ℝ)) → ((UIdx → ℝ) × (XIdx → ℝ)) :=
  fun p ↦ (-totalGrad J f p.1 p.2, -(sensitivity f p.1 p.2 *ᵥ totalGrad J f p.1 p.2))

theorem unretractedOptimizerField_def [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (p : (UIdx → ℝ) × (XIdx → ℝ)) :
    unretractedOptimizerField J f p =
      (-totalGrad J f p.1 p.2, -(sensitivity f p.1 p.2 *ᵥ totalGrad J f p.1 p.2)) := rfl

@[simp, grind =]
theorem unretractedOptimizerField_apply [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    unretractedOptimizerField J f (θ, x) =
      (-totalGrad J f θ x, -(sensitivity f θ x *ᵥ totalGrad J f θ x)) := rfl

/-- Simulation-based optimizer vector field with continuous retraction factor `lam`:
`(dθ/dr, dx_s/dr) = (-pseudoTotalGrad, -Ŝ *ᵥ pseudoTotalGrad + lam • f)`. -/
noncomputable def optimizerField [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (lam : ℝ) :
    ((UIdx → ℝ) × (XIdx → ℝ)) → ((UIdx → ℝ) × (XIdx → ℝ)) :=
  fun p ↦
    (-pseudoTotalGrad J f p.1 p.2,
      -(pseudoSensitivity f p.1 p.2 *ᵥ pseudoTotalGrad J f p.1 p.2) + lam • f p.1 p.2)

theorem optimizerField_def [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (lam : ℝ) (p : (UIdx → ℝ) × (XIdx → ℝ)) :
    optimizerField J f lam p =
      (-pseudoTotalGrad J f p.1 p.2,
        -(pseudoSensitivity f p.1 p.2 *ᵥ pseudoTotalGrad J f p.1 p.2) + lam • f p.1 p.2) :=
  rfl

@[simp, grind =]
theorem optimizerField_apply [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (lam : ℝ) (θ : UIdx → ℝ) (x : XIdx → ℝ) :
    optimizerField J f lam (θ, x) =
      (-pseudoTotalGrad J f θ x,
        -(pseudoSensitivity f θ x *ᵥ pseudoTotalGrad J f θ x) + lam • f θ x) := rfl

/-- On any invertible-Jacobian point, `pseudoSensitivity` equals `sensitivity`. -/
theorem pseudoSensitivity_eq_sensitivity_of_isUnit [Fintype XIdx] [DecidableEq XIdx]
    [DecidableEq UIdx] {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {θ : UIdx → ℝ} {x : XIdx → ℝ} (hJ : IsUnit (jacX f θ x)) :
    pseudoSensitivity f θ x = sensitivity f θ x := by
  rw [pseudoSensitivity_def, hJ.pinv_eq_inv, sensitivity_def]

/-- On any invertible-Jacobian point, `pseudoTotalGrad` equals `totalGrad`. -/
theorem pseudoTotalGrad_eq_totalGrad_of_isUnit [Fintype XIdx] [DecidableEq XIdx]
    [DecidableEq UIdx] {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ}
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {θ : UIdx → ℝ} {x : XIdx → ℝ} (hJ : IsUnit (jacX f θ x)) :
    pseudoTotalGrad J f θ x = totalGrad J f θ x := by
  rw [pseudoTotalGrad_def, totalGrad_def, pseudoSensitivity_eq_sensitivity_of_isUnit hJ]

/-- On the invertible-Jacobian locus, `optimizerField J f lam (θ, x)` equals the unretracted
optimizer vector field plus the retraction `(0, lam • f θ x)`. -/
theorem optimizerField_eq_unretracted_add_of_isUnit [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx] {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ}
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {θ : UIdx → ℝ} {x : XIdx → ℝ} (lam : ℝ) (hJ : IsUnit (jacX f θ x)) :
    optimizerField J f lam (θ, x) =
      unretractedOptimizerField J f (θ, x) + (0, lam • f θ x) := by
  rw [optimizerField_apply, unretractedOptimizerField_apply,
    pseudoSensitivity_eq_sensitivity_of_isUnit hJ,
    pseudoTotalGrad_eq_totalGrad_of_isUnit hJ]
  ext <;> simp

/-- Every steady state with invertible state Jacobian and vanishing total gradient is an
equilibrium of `optimizerField J f lam` for every `lam : ℝ`. -/
theorem optimizerField_eq_zero_of_isSteadyState [Fintype UIdx] [Fintype XIdx]
    [DecidableEq XIdx] [DecidableEq UIdx] {J : (UIdx → ℝ) → (XIdx → ℝ) → ℝ}
    {f : (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)} {θ : UIdx → ℝ} {xs : XIdx → ℝ}
    (lam : ℝ) (hss : IsSteadyState f θ xs) (hJ : IsUnit (jacX f θ xs))
    (hgrad : totalGrad J f θ xs = 0) :
    optimizerField J f lam (θ, xs) = 0 := by
  rw [optimizerField_eq_unretracted_add_of_isUnit lam hJ, unretractedOptimizerField_apply,
    (isSteadyState_iff f θ xs).mp hss, hgrad]
  ext <;> simp

end DifferentialAndFields

end Papers.arxiv_1511_01658
