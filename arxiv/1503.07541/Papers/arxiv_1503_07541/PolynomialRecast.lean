module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "Stability and
   Control of Power Systems using Vector Lyapunov Functions and Sum-of-Squares Methods",
   arXiv:1503.07541v1, https://arxiv.org/abs/1503.07541. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1503_07541.PowerNetwork
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Trigonometric-to-Polynomial DAE Recasting for Power Systems

Formalization of the exact trigonometric-to-polynomial recasting `δ̃_i ↦ (sin δ̃_i, 1 - cos δ̃_i)`
for the structure-preserving power network model, polynomial constraint tangency, global forward
solution transfer (`recast_ode_to_dae` and `dae_to_rel_ode_local` via `Real.arcsin`), and
asymptotic stability equivalence (`asympStableOn_relField_of_recast`), together with the WSCC
9-bus network instantiation (`wscc9BusNetwork`) and exact nonzero-conductance equilibrium proof
(`wscc9Bus_isEquilibrium`).

## Main declarations

* `Papers.arxiv_1503_07541.recastDim`, `recastConstrDim`, `recastMap`, `recastConstraints`,
  `recastField`, `recastMap_zero`, `recastConstraints_eval_recastMap`, `recastField_eval_recastMap`,
  `recastField_zero`, `recastConstraints_tangent`, `recast_ode_to_dae`, `localAngleLift`,
  `localAngleLift_zero`, `recastMap_localAngleLift`, `localAngleLift_recastMap`,
  `dae_to_rel_ode_local`, `asympStableOn_relField_of_recast`.
* `Papers.arxiv_1503_07541.wscc9BusNetwork`, `wscc9BusEqAngles`, `wscc9Bus_isValidParams`,
  `wscc9Bus_hasUniformDamping`, `wscc9Bus_loadDamping_mem`, `wscc9Bus_theta_ne_pi_div_two`,
  `wscc9Bus_Gdiag_pos`, `wscc9Bus_eqAngles_ne_zero`, `wscc9Bus_isEquilibrium`,
  `recastDim_wscc9Bus`, `recastConstrDim_wscc9Bus`.

## Source correspondence

* Source paper: Soumya Kundu and Marian Anghel, *Stability and Control of Power Systems using
  Vector Lyapunov Functions and Sum-of-Squares Methods*, `arXiv:1503.07541v1` (`ecc_v8.tex`).
* Polynomial DAE recasting (Section VI.B, Eqs. (28)–(29)): `recastMap`, `recastConstraints`,
  `recastField`, `recastConstraints_tangent`, `recast_ode_to_dae`, `localAngleLift`,
  `dae_to_rel_ode_local`, `asympStableOn_relField_of_recast`.
* WSCC 9-bus test case (Section VI.C): `wscc9BusNetwork`, `wscc9BusEqAngles`,
  `wscc9Bus_isEquilibrium`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_1503_07541

private lemma hasDerivWithinAt_euclideanSpace_iff' {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt x d s t ↔
      ∀ i : Fin n, HasDerivWithinAt (fun u ↦ (x u).ofLp i) (d.ofLp i) s t := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have h1 : HasDerivWithinAt x d s t ↔ HasDerivWithinAt (fun u ↦ e (x u)) (e d) s t := by
    refine ⟨fun h ↦ e.hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
    have hcomp := e.symm.hasFDerivAt.comp_hasDerivWithinAt t h
    change HasDerivWithinAt (fun u ↦ e.symm (e (x u))) (e.symm (e d)) s t at hcomp
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hcomp
  exact h1.trans hasDerivWithinAt_pi

private lemma continuous_euclideanSpace_symm' {n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Fin n → ℝ} (hf : ∀ i, Continuous (fun x ↦ f x i)) :
    Continuous (fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (f x)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi hf)

private lemma continuous_euclideanSpace_coord' {n : ℕ} (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

private lemma euclideanSpace_ext' {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : ∀ i : Fin n, x.ofLp i = y.ofLp i) : x = y :=
  (EuclideanSpace.equiv (Fin n) ℝ).injective (funext h)

@[simp]
private lemma toLp_ofLp_apply' {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f).ofLp i = f i := rfl

/-! ## 1. Trigonometric-to-Polynomial DAE Recasting -/

section Recasting

/-- State dimension `2 * (L + G - 1) + G` of the recasted polynomial DAE. -/
def recastDim (L G : ℕ) : ℕ := 2 * (L + G - 1) + G

/-- Defining equality for `recastDim`. -/
theorem recastDim_def (L G : ℕ) : recastDim L G = 2 * (L + G - 1) + G := rfl

/-- Number of algebraic equality constraints `L + G - 1` introduced by recasting. -/
def recastConstrDim (L G : ℕ) : ℕ := L + G - 1

/-- Defining equality for `recastConstrDim`. -/
theorem recastConstrDim_def (L G : ℕ) : recastConstrDim L G = L + G - 1 := rfl

/-- Nonlinear recasting map `δ̃_i ↦ (sin δ̃_i, 1 - cos δ̃_i)` and `ω̃_r ↦ ω̃_r`. -/
noncomputable def recastMap {L G : ℕ} (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) :
    EuclideanSpace ℝ (Fin (recastDim L G)) :=
  (EuclideanSpace.equiv (Fin (recastDim L G)) ℝ).symm fun k ↦
    if hk : k.1 < 2 * (L + G - 1) then
      if k.1 % 2 = 0 then
        Real.sin (x.ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩)
      else
        1 - Real.cos (x.ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩)
    else
      x.ofLp ⟨(L + G - 1) + (k.1 - 2 * (L + G - 1)), by
        have := k.2; simp only [recastDim] at this; simp only [relCoordDim_def]; omega⟩

private lemma recastMap_apply_sin {L G : ℕ} (x : EuclideanSpace ℝ (Fin (relCoordDim L G)))
    {i : ℕ} (hi : i < L + G - 1) :
    (recastMap x).ofLp ⟨2 * i, by simp only [recastDim]; omega⟩ =
      Real.sin (x.ofLp ⟨i, by simp only [relCoordDim_def]; omega⟩) := by
  have hk : 2 * i < 2 * (L + G - 1) := by omega
  have hmod : (2 * i) % 2 = 0 := by omega
  dsimp [recastMap]
  change (if hk' : 2 * i < 2 * (L + G - 1) then
    if (2 * i) % 2 = 0 then _ else _ else _) = _
  rw [dite_eq_left hk, ite_eq_left hmod]
  exact congrArg (fun j ↦ Real.sin (x.ofLp j)) (Fin.ext (by dsimp; omega))

private lemma recastMap_apply_cos {L G : ℕ} (x : EuclideanSpace ℝ (Fin (relCoordDim L G)))
    {i : ℕ} (hi : i < L + G - 1) :
    (recastMap x).ofLp ⟨2 * i + 1, by simp only [recastDim]; omega⟩ =
      1 - Real.cos (x.ofLp ⟨i, by simp only [relCoordDim_def]; omega⟩) := by
  have hk : 2 * i + 1 < 2 * (L + G - 1) := by omega
  have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
  dsimp [recastMap]
  change (if hk' : 2 * i + 1 < 2 * (L + G - 1) then
    if (2 * i + 1) % 2 = 0 then _ else _ else _) = _
  rw [dite_eq_left hk, ite_eq_right hmod]
  exact congrArg (fun j ↦ 1 - Real.cos (x.ofLp j)) (Fin.ext (by dsimp; omega))

private lemma recastMap_apply_speed {L G : ℕ} (x : EuclideanSpace ℝ (Fin (relCoordDim L G)))
    {r : ℕ} (hr : r < G) :
    (recastMap x).ofLp ⟨2 * (L + G - 1) + r, by simp only [recastDim]; omega⟩ =
      x.ofLp ⟨(L + G - 1) + r, by simp only [relCoordDim_def]; omega⟩ := by
  have hk : ¬ (2 * (L + G - 1) + r < 2 * (L + G - 1)) := by omega
  dsimp [recastMap]
  change (if hk' : 2 * (L + G - 1) + r < 2 * (L + G - 1) then _ else _) = _
  rw [dite_eq_right hk]
  exact congrArg x.ofLp (Fin.ext (by dsimp; omega))

/-- The recasting map sends the origin `0` to `0`. -/
@[simp]
theorem recastMap_zero (L G : ℕ) :
    recastMap (0 : EuclideanSpace ℝ (Fin (relCoordDim L G))) = 0 := by
  refine euclideanSpace_ext' fun k ↦ ?_
  change (recastMap (0 : EuclideanSpace ℝ (Fin (relCoordDim L G)))).ofLp k = 0
  rw [recastMap, toLp_ofLp_apply']
  split_ifs <;> simp

/-- Continuity of `recastMap`. -/
theorem continuous_recastMap (L G : ℕ) :
    Continuous (recastMap (L := L) (G := G)) := by
  refine continuous_euclideanSpace_symm' fun k ↦ ?_
  dsimp only
  split_ifs
  · exact Real.continuous_sin.comp (continuous_euclideanSpace_coord' _)
  · exact continuous_const.sub (Real.continuous_cos.comp (continuous_euclideanSpace_coord' _))
  · exact continuous_euclideanSpace_coord' _

/-- Polynomial algebraic constraints `z_{2i}^2 + z_{2i+1}^2 - 2 z_{2i+1} = 0` for
`i < L + G - 1`. -/
noncomputable def recastConstraints (L G : ℕ) (k : Fin (recastConstrDim L G)) :
    MvPolynomial (Fin (recastDim L G)) ℝ :=
  MvPolynomial.X ⟨2 * k.1, by
      have := k.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ ^ 2 +
    MvPolynomial.X ⟨2 * k.1 + 1, by
      have := k.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ ^ 2 -
    2 * MvPolynomial.X ⟨2 * k.1 + 1, by
      have := k.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩

/-- Defining equality for `recastConstraints`. -/
theorem recastConstraints_def (L G : ℕ) (k : Fin (recastConstrDim L G)) :
    recastConstraints L G k =
      MvPolynomial.X ⟨2 * k.1, by
          have := k.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ ^ 2 +
        MvPolynomial.X ⟨2 * k.1 + 1, by
          have := k.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ ^ 2 -
        2 * MvPolynomial.X ⟨2 * k.1 + 1, by
          have := k.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ := rfl

/-- The image of `recastMap` lies on the zero locus of `recastConstraints`. -/
theorem recastConstraints_eval_recastMap {L G : ℕ}
    (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) (k : Fin (recastConstrDim L G)) :
    MvPolynomial.eval (recastMap x).ofLp (recastConstraints L G k) = 0 := by
  have hk : k.1 < L + G - 1 := k.2
  simp only [recastConstraints, map_sub, map_add, map_pow, map_mul, map_ofNat,
    MvPolynomial.eval_X, recastMap_apply_sin x hk, recastMap_apply_cos x hk]
  have htrig := Real.sin_sq_add_cos_sq (x.ofLp ⟨k.1, by simp only [relCoordDim_def]; omega⟩)
  linarith [show (1 - Real.cos (x.ofLp ⟨k.1, by simp only [relCoordDim_def]; omega⟩)) ^ 2 -
    2 * (1 - Real.cos (x.ofLp ⟨k.1, by simp only [relCoordDim_def]; omega⟩)) =
    Real.cos (x.ofLp ⟨k.1, by simp only [relCoordDim_def]; omega⟩) ^ 2 - 1 by ring]

/-- Polynomial representative of `sin δ̃_i` in the recasted coordinates. -/
noncomputable def sinPoly (L G : ℕ) (i : Fin (L + G)) :
    MvPolynomial (Fin (recastDim L G)) ℝ :=
  if _ : i.1 < L + G - 1 then MvPolynomial.X ⟨2 * i.1, by simp only [recastDim]; omega⟩ else 0

/-- Defining equality for `sinPoly`. -/
theorem sinPoly_def (L G : ℕ) (i : Fin (L + G)) :
    sinPoly L G i = if _ : i.1 < L + G - 1 then
      MvPolynomial.X ⟨2 * i.1, by simp only [recastDim]; omega⟩ else 0 := rfl

/-- Polynomial representative of `cos δ̃_i` in the recasted coordinates. -/
noncomputable def cosPoly (L G : ℕ) (i : Fin (L + G)) :
    MvPolynomial (Fin (recastDim L G)) ℝ :=
  if _ : i.1 < L + G - 1 then
    1 - MvPolynomial.X ⟨2 * i.1 + 1, by simp only [recastDim]; omega⟩
  else 1

/-- Defining equality for `cosPoly`. -/
theorem cosPoly_def (L G : ℕ) (i : Fin (L + G)) :
    cosPoly L G i = if _ : i.1 < L + G - 1 then
      1 - MvPolynomial.X ⟨2 * i.1 + 1, by simp only [recastDim]; omega⟩ else 1 := rfl

private lemma eval_sinPoly_recastMap {L G : ℕ} (x : EuclideanSpace ℝ (Fin (relCoordDim L G)))
    (i : Fin (L + G)) :
    MvPolynomial.eval (recastMap x).ofLp (sinPoly L G i) = Real.sin (relAngle x i) := by
  rw [relAngle_def]
  dsimp [sinPoly]
  split_ifs with hi
  · simp [recastMap_apply_sin x hi]
  · simp

private lemma eval_cosPoly_recastMap {L G : ℕ} (x : EuclideanSpace ℝ (Fin (relCoordDim L G)))
    (i : Fin (L + G)) :
    MvPolynomial.eval (recastMap x).ofLp (cosPoly L G i) = Real.cos (relAngle x i) := by
  rw [relAngle_def]
  dsimp [cosPoly]
  split_ifs with hi
  · simp [recastMap_apply_cos x hi]
  · simp

/-- Polynomial representative of `cos(δ̃_i - δ̃_j + α)` in the recasted coordinates. -/
noncomputable def recastCosDiffPoly (L G : ℕ) (α : ℝ) (i j : Fin (L + G)) :
    MvPolynomial (Fin (recastDim L G)) ℝ :=
  MvPolynomial.C (Real.cos α) * (cosPoly L G i * cosPoly L G j + sinPoly L G i * sinPoly L G j) -
    MvPolynomial.C (Real.sin α) * (sinPoly L G i * cosPoly L G j - cosPoly L G i * sinPoly L G j)

/-- Defining equality for `recastCosDiffPoly`. -/
theorem recastCosDiffPoly_def (L G : ℕ) (α : ℝ) (i j : Fin (L + G)) :
    recastCosDiffPoly L G α i j =
      MvPolynomial.C (Real.cos α) *
          (cosPoly L G i * cosPoly L G j + sinPoly L G i * sinPoly L G j) -
        MvPolynomial.C (Real.sin α) *
          (sinPoly L G i * cosPoly L G j - cosPoly L G i * sinPoly L G j) := rfl

private lemma eval_recastCosDiffPoly_recastMap {L G : ℕ}
    (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) (α : ℝ) (i j : Fin (L + G)) :
    MvPolynomial.eval (recastMap x).ofLp (recastCosDiffPoly L G α i j) =
      Real.cos (relAngle x i - relAngle x j + α) := by
  simp only [recastCosDiffPoly, map_sub, map_add, map_mul, MvPolynomial.eval_C,
    eval_sinPoly_recastMap, eval_cosPoly_recastMap]
  rw [Real.cos_add, Real.cos_sub, Real.sin_sub]
  ring

/-- Polynomial representative of bus electrical power injection `P_{e,i}` in recasted
coordinates. -/
noncomputable def recastElecPowerPoly {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (i : Fin (L + G)) : MvPolynomial (Fin (recastDim L G)) ℝ :=
  MvPolynomial.C (net.E i ^ 2 * net.Gdiag i) +
    ∑ j ∈ Finset.univ.erase i,
      MvPolynomial.C (net.E i * net.E j * net.Y i j) *
        recastCosDiffPoly L G (δs i - δs j - net.theta i j) i j

/-- Defining equality for `recastElecPowerPoly`. -/
theorem recastElecPowerPoly_def {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (i : Fin (L + G)) :
    recastElecPowerPoly net δs i =
      MvPolynomial.C (net.E i ^ 2 * net.Gdiag i) +
        ∑ j ∈ Finset.univ.erase i,
          MvPolynomial.C (net.E i * net.E j * net.Y i j) *
            recastCosDiffPoly L G (δs i - δs j - net.theta i j) i j := rfl

private lemma eval_recastElecPowerPoly_recastMap {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) (i : Fin (L + G)) :
    MvPolynomial.eval (recastMap x).ofLp (recastElecPowerPoly net δs i) =
      net.electricalPower i (fun j ↦ relAngle x j + δs j) := by
  simp only [recastElecPowerPoly, PowerNetwork.electricalPower_def, map_add, map_sum, map_mul,
    MvPolynomial.eval_C, eval_recastCosDiffPoly_recastMap]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ring

/-- Polynomial representative of absolute generator speed `ω_r` in recasted coordinates. -/
noncomputable def recastSpeedPoly (L G : ℕ) (hG : 0 < G) (r : Fin G) :
    MvPolynomial (Fin (recastDim L G)) ℝ :=
  if _ : r.1 < G - 1 then
    MvPolynomial.X ⟨2 * (L + G - 1) + r.1, by simp only [recastDim]; omega⟩ +
      MvPolynomial.X ⟨2 * (L + G - 1) + (G - 1), by simp only [recastDim]; omega⟩
  else
    MvPolynomial.X ⟨2 * (L + G - 1) + (G - 1), by simp only [recastDim]; omega⟩

/-- Defining equality for `recastSpeedPoly`. -/
theorem recastSpeedPoly_def (L G : ℕ) (hG : 0 < G) (r : Fin G) :
    recastSpeedPoly L G hG r =
      if _ : r.1 < G - 1 then
        MvPolynomial.X ⟨2 * (L + G - 1) + r.1, by simp only [recastDim]; omega⟩ +
          MvPolynomial.X ⟨2 * (L + G - 1) + (G - 1), by simp only [recastDim]; omega⟩
      else
        MvPolynomial.X ⟨2 * (L + G - 1) + (G - 1), by simp only [recastDim]; omega⟩ := rfl

private lemma eval_recastSpeedPoly_recastMap {L G : ℕ} (hG : 0 < G)
    (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) (r : Fin G) :
    MvPolynomial.eval (recastMap x).ofLp (recastSpeedPoly L G hG r) = relSpeed hG x r := by
  rw [relSpeed_def]
  dsimp [recastSpeedPoly]
  split_ifs with hr
  · simp [recastMap_apply_speed x r.2, recastMap_apply_speed x (by omega : G - 1 < G)]
  · simp [recastMap_apply_speed x (by omega : G - 1 < G)]

/-- Polynomial representative of generator acceleration `ω̇_r` in recasted coordinates. -/
noncomputable def recastGenAccelPoly {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (r : Fin G) : MvPolynomial (Fin (recastDim L G)) ℝ :=
  MvPolynomial.C (1 / net.M r) *
    (MvPolynomial.C (net.P_M r) - recastElecPowerPoly net δs ⟨L + r.1, by omega⟩ -
      MvPolynomial.C (net.D ⟨L + r.1, by omega⟩) * recastSpeedPoly L G hG r)

/-- Defining equality for `recastGenAccelPoly`. -/
theorem recastGenAccelPoly_def {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (r : Fin G) :
    recastGenAccelPoly net δs hG r = MvPolynomial.C (1 / net.M r) *
      (MvPolynomial.C (net.P_M r) - recastElecPowerPoly net δs ⟨L + r.1, by omega⟩ -
        MvPolynomial.C (net.D ⟨L + r.1, by omega⟩) * recastSpeedPoly L G hG r) := rfl

private lemma eval_recastGenAccelPoly_recastMap {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (x : EuclideanSpace ℝ (Fin (relCoordDim L G)))
    (r : Fin G) :
    MvPolynomial.eval (recastMap x).ofLp (recastGenAccelPoly net δs hG r) =
      (net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ (fun j ↦ relAngle x j + δs j) -
        net.D ⟨L + r.1, by omega⟩ * relSpeed hG x r) / net.M r := by
  simp only [recastGenAccelPoly, map_mul, map_sub, MvPolynomial.eval_C,
    eval_recastElecPowerPoly_recastMap, eval_recastSpeedPoly_recastMap]
  ring

/-- Polynomial representative of the relative angle rate `δ̃̇_i` in recasted coordinates. -/
noncomputable def recastAngleRatePoly {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (i : ℕ) (hi : i < L + G - 1) :
    MvPolynomial (Fin (recastDim L G)) ℝ :=
  let ωref : MvPolynomial (Fin (recastDim L G)) ℝ :=
    MvPolynomial.X ⟨2 * (L + G - 1) + (G - 1), by simp only [recastDim]; omega⟩
  if hL : i < L then
    MvPolynomial.C (1 / net.D ⟨i, by omega⟩) *
      (MvPolynomial.C (-net.P_D ⟨i, hL⟩) - recastElecPowerPoly net δs ⟨i, by omega⟩) - ωref
  else
    MvPolynomial.X ⟨2 * (L + G - 1) + (i - L), by simp only [recastDim]; omega⟩

/-- Defining equality for `recastAngleRatePoly`. -/
theorem recastAngleRatePoly_def {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (i : ℕ) (hi : i < L + G - 1) :
    recastAngleRatePoly net δs hG i hi =
      let ωref : MvPolynomial (Fin (recastDim L G)) ℝ :=
        MvPolynomial.X ⟨2 * (L + G - 1) + (G - 1), by simp only [recastDim]; omega⟩
      if hL : i < L then
        MvPolynomial.C (1 / net.D ⟨i, by omega⟩) *
          (MvPolynomial.C (-net.P_D ⟨i, hL⟩) - recastElecPowerPoly net δs ⟨i, by omega⟩) - ωref
      else
        MvPolynomial.X ⟨2 * (L + G - 1) + (i - L), by simp only [recastDim]; omega⟩ := rfl

private lemma eval_recastAngleRatePoly_recastMap {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (x : EuclideanSpace ℝ (Fin (relCoordDim L G)))
    {i : ℕ} (hi : i < L + G - 1) :
    MvPolynomial.eval (recastMap x).ofLp (recastAngleRatePoly net δs hG i hi) =
      (net.relField δs x).ofLp ⟨i, by simp only [relCoordDim_def]; omega⟩ := by
  dsimp [recastAngleRatePoly]
  rw [PowerNetwork.relField_def, toLp_ofLp_apply', dite_eq_left hG, dite_eq_left hi]
  split_ifs with hL
  · simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      eval_recastElecPowerPoly_recastMap, recastMap_apply_speed x (by omega : G - 1 < G)]
    ring
  · simp only [MvPolynomial.eval_X, recastMap_apply_speed x (by omega : i - L < G)]

/-- Exact polynomial vector field `F` of the recasted power system DAE. -/
noncomputable def recastField {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (k : Fin (recastDim L G)) : MvPolynomial (Fin (recastDim L G)) ℝ :=
  if hG : 0 < G then
    if _ : k.1 < 2 * (L + G - 1) then
      let i : ℕ := k.1 / 2
      have hi : i < L + G - 1 := by omega
      let rate := recastAngleRatePoly net δs hG i hi
      if k.1 % 2 = 0 then cosPoly L G ⟨i, by omega⟩ * rate
      else sinPoly L G ⟨i, by omega⟩ * rate
    else
      let r : Fin G := ⟨k.1 - 2 * (L + G - 1), by have := k.2; simp only [recastDim] at this; omega⟩
      if _ : r.1 < G - 1 then
        recastGenAccelPoly net δs hG r - recastGenAccelPoly net δs hG ⟨G - 1, by omega⟩
      else
        recastGenAccelPoly net δs hG ⟨G - 1, by omega⟩
  else 0

/-- Defining equality for `recastField`. -/
theorem recastField_def {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (k : Fin (recastDim L G)) :
    recastField net δs k =
      if hG : 0 < G then
        if _ : k.1 < 2 * (L + G - 1) then
          let i : ℕ := k.1 / 2
          have hi : i < L + G - 1 := by omega
          let rate := recastAngleRatePoly net δs hG i hi
          if k.1 % 2 = 0 then cosPoly L G ⟨i, by omega⟩ * rate
          else sinPoly L G ⟨i, by omega⟩ * rate
        else
          let r : Fin G := ⟨k.1 - 2 * (L + G - 1), by
            have := k.2; simp only [recastDim] at this; omega⟩
          if _ : r.1 < G - 1 then
            recastGenAccelPoly net δs hG r - recastGenAccelPoly net δs hG ⟨G - 1, by omega⟩
          else
            recastGenAccelPoly net δs hG ⟨G - 1, by omega⟩
      else 0 := rfl

/-- Evaluation of `recastField` along `recastMap x` matches the pushforward of `relField`. -/
theorem recastField_eval_recastMap {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) (k : Fin (recastDim L G)) :
    MvPolynomial.eval (recastMap x).ofLp (recastField net δs k) =
      if _ : k.1 < 2 * (L + G - 1) then
        if k.1 % 2 = 0 then
          Real.cos (x.ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩) *
            (net.relField δs x).ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩
        else
          Real.sin (x.ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩) *
            (net.relField δs x).ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩
      else
        (net.relField δs x).ofLp ⟨(L + G - 1) + (k.1 - 2 * (L + G - 1)), by
          have := k.2; simp only [recastDim] at this; simp only [relCoordDim_def]; omega⟩ := by
  dsimp [recastField]
  by_cases hG : 0 < G
  · rw [dite_eq_left hG]
    by_cases hk : k.1 < 2 * (L + G - 1)
    · rw [dite_eq_left hk, dite_eq_left hk]
      by_cases hmod : k.1 % 2 = 0
      · rw [ite_eq_left hmod, ite_eq_left hmod]
        simp only [map_mul, eval_cosPoly_recastMap,
          eval_recastAngleRatePoly_recastMap net δs hG x (by omega : k.1 / 2 < L + G - 1)]
        have hrel : relAngle x ⟨k.1 / 2, by omega⟩ =
            x.ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩ := by
          simp [relAngle_def, dite_eq_left (by omega : k.1 / 2 < L + G - 1)]
        rw [hrel]
      · rw [ite_eq_right hmod, ite_eq_right hmod]
        simp only [map_mul, eval_sinPoly_recastMap,
          eval_recastAngleRatePoly_recastMap net δs hG x (by omega : k.1 / 2 < L + G - 1)]
        have hrel : relAngle x ⟨k.1 / 2, by omega⟩ =
            x.ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩ := by
          simp [relAngle_def, dite_eq_left (by omega : k.1 / 2 < L + G - 1)]
        rw [hrel]
    · rw [dite_eq_right hk, dite_eq_right hk]
      have hlt : k.1 - 2 * (L + G - 1) < G := by
        have := k.2; simp only [recastDim] at this; omega
      have hnot : ¬ ((L + G - 1) + (k.1 - 2 * (L + G - 1)) < L + G - 1) := by omega
      rw [PowerNetwork.relField_def, toLp_ofLp_apply', dite_eq_left hG, dite_eq_right hnot]
      have hfin : (⟨(L + G - 1) + (k.1 - 2 * (L + G - 1)) - (L + G - 1), by omega⟩ : Fin G) =
          ⟨k.1 - 2 * (L + G - 1), hlt⟩ := by
        ext; dsimp; omega
      dsimp only
      have hsub1 : ∀ r : Fin G,
          ((net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ (fun i ↦ relAngle x i + δs i) -
            net.D ⟨L + r.1, by omega⟩ * relSpeed hG x r) / net.M r) =
          MvPolynomial.eval (recastMap x).ofLp (recastGenAccelPoly net δs hG r) := fun r ↦
        (eval_recastGenAccelPoly_recastMap net δs hG x r).symm
      by_cases hr : k.1 - 2 * (L + G - 1) < G - 1
      · have hr' : (⟨(L + G - 1) + (k.1 - 2 * (L + G - 1)) - (L + G - 1), by omega⟩ :
            Fin G).1 < G - 1 := by dsimp; omega
        rw [dite_eq_left hr, dite_eq_left hr']
        simp only [map_sub, eval_recastGenAccelPoly_recastMap]
        exact congrArg (fun r ↦ (net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩
            (fun j ↦ relAngle x j + δs j) -
          net.D ⟨L + r.1, by omega⟩ * relSpeed hG x r) / net.M r - _) hfin.symm
      · have hr' : ¬ (⟨(L + G - 1) + (k.1 - 2 * (L + G - 1)) - (L + G - 1), by omega⟩ :
            Fin G).1 < G - 1 := by dsimp; omega
        rw [dite_eq_right hr, dite_eq_right hr']
        simp only [eval_recastGenAccelPoly_recastMap]
  · rw [dite_eq_right hG, map_zero]
    rw [PowerNetwork.relField_def]
    change (0 : ℝ) = if _ : k.1 < 2 * (L + G - 1) then _ else _
    split_ifs <;> simp only [toLp_ofLp_apply', mul_zero]

/-- At an equilibrium `δs`, the origin `0` is an equilibrium of `recastField`. -/
theorem recastField_zero {L G : ℕ} (net : PowerNetwork L G) {δs : Fin (L + G) → ℝ}
    (heq : net.IsEquilibrium δs) (k : Fin (recastDim L G)) :
    MvPolynomial.eval 0 (recastField net δs k) = 0 := by
  have h0 : (recastMap (0 : EuclideanSpace ℝ (Fin (relCoordDim L G)))).ofLp = 0 := by
    rw [recastMap_zero]; rfl
  rw [← h0, recastField_eval_recastMap, net.relField_zero_of_isEquilibrium heq]
  split_ifs <;> simp

/-- Exact polynomial tangency identity: `∑ j, ∂_j G_k · F_j = 0` in `MvPolynomial`. -/
theorem recastConstraints_tangent {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (k : Fin (recastConstrDim L G)) :
    ∑ j : Fin (recastDim L G),
      MvPolynomial.pderiv j (recastConstraints L G k) * recastField net δs j = 0 := by
  have hk_lt : k.1 < L + G - 1 := k.2
  let j0 : Fin (recastDim L G) := ⟨2 * k.1, by simp only [recastDim]; omega⟩
  let j1 : Fin (recastDim L G) := ⟨2 * k.1 + 1, by simp only [recastDim]; omega⟩
  have hne : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have hp : ∀ j : Fin (recastDim L G), MvPolynomial.pderiv j (recastConstraints L G k) =
      if j = j0 then 2 * MvPolynomial.X j0
      else if j = j1 then 2 * (MvPolynomial.X j1 - 1)
      else 0 := fun j ↦ by
    have hcon : recastConstraints L G k =
        MvPolynomial.X j0 ^ 2 + MvPolynomial.X j1 ^ 2 - MvPolynomial.C 2 * MvPolynomial.X j1 := by
      dsimp [recastConstraints]
      change MvPolynomial.X j0 ^ 2 + MvPolynomial.X j1 ^ 2 - 2 * MvPolynomial.X j1 = _
      rw [map_ofNat]
    rw [hcon, map_sub, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C_mul]
    split_ifs with h0 h1
    · subst h0
      rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hne.symm]
      norm_num
    · subst h1
      rw [MvPolynomial.pderiv_X_of_ne hne, MvPolynomial.pderiv_X_self]
      norm_num [map_ofNat]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h0), MvPolynomial.pderiv_X_of_ne (Ne.symm h1)]
      simp
  have hsum : ∑ j : Fin (recastDim L G),
      MvPolynomial.pderiv j (recastConstraints L G k) * recastField net δs j =
      (2 * MvPolynomial.X j0) * recastField net δs j0 +
        (2 * (MvPolynomial.X j1 - 1)) * recastField net δs j1 := by
    let g : Fin (recastDim L G) → MvPolynomial (Fin (recastDim L G)) ℝ := fun j ↦
      if j = j0 then 2 * MvPolynomial.X j0 * recastField net δs j0
      else if j = j1 then 2 * (MvPolynomial.X j1 - 1) * recastField net δs j1 else 0
    have hcong : ∑ j : Fin (recastDim L G),
        MvPolynomial.pderiv j (recastConstraints L G k) * recastField net δs j =
        ∑ j : Fin (recastDim L G), g j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hp j]
      dsimp [g]
      split_ifs with h0 h1
      · subst h0; rfl
      · subst h1; rfl
      · ring
    rw [hcong, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have hj0 : g j0 = 2 * MvPolynomial.X j0 * recastField net δs j0 := ite_eq_left rfl
    have hrest : ∑ j ∈ Finset.univ.erase j0, g j =
        ∑ j ∈ Finset.univ.erase j0,
          (if j = j1 then 2 * (MvPolynomial.X j1 - 1) * recastField net δs j1 else 0) :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1
    have hj1 : (∑ j ∈ Finset.univ.erase j0,
        if j = j1 then 2 * (MvPolynomial.X j1 - 1) * recastField net δs j1 else 0) =
        2 * (MvPolynomial.X j1 - 1) * recastField net δs j1 := by
      rw [Finset.sum_ite_eq' (Finset.univ.erase j0) j1,
        ite_eq_left (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j1⟩)]
    rw [hj0, hrest, hj1]
  rw [hsum]
  by_cases hG : 0 < G
  · have hlt0 : j0.1 < 2 * (L + G - 1) := by dsimp [j0]; omega
    have hlt1 : j1.1 < 2 * (L + G - 1) := by dsimp [j1]; omega
    have hmod0 : j0.1 % 2 = 0 := by dsimp [j0]; omega
    have hmod1 : j1.1 % 2 ≠ 0 := by dsimp [j1]; omega
    have hdiv0 : j0.1 / 2 = k.1 := by dsimp [j0]; omega
    have hdiv1 : j1.1 / 2 = k.1 := by dsimp [j1]; omega
    have hf0 : recastField net δs j0 =
        cosPoly L G ⟨k.1, by omega⟩ * recastAngleRatePoly net δs hG k.1 hk_lt := by
      rw [recastField, dite_eq_left hG, dite_eq_left hlt0, ite_eq_left hmod0]
      simp only [hdiv0]
    have hf1 : recastField net δs j1 =
        sinPoly L G ⟨k.1, by omega⟩ * recastAngleRatePoly net δs hG k.1 hk_lt := by
      rw [recastField, dite_eq_left hG, dite_eq_left hlt1, ite_eq_right hmod1]
      simp only [hdiv1]
    have hcos : cosPoly L G ⟨k.1, by omega⟩ = 1 - MvPolynomial.X j1 := by
      simp only [cosPoly, dite_eq_left hk_lt]; rfl
    have hsin : sinPoly L G ⟨k.1, by omega⟩ = MvPolynomial.X j0 := by
      simp only [sinPoly, dite_eq_left hk_lt]; rfl
    rw [hf0, hf1, hcos, hsin]
    ring
  · have hf0 : recastField net δs j0 = 0 := by rw [recastField, dite_eq_right hG]
    have hf1 : recastField net δs j1 = 0 := by rw [recastField, dite_eq_right hG]
    rw [hf0, hf1]
    ring

/-- Every global forward ODE solution of `relField net δs` maps under `recastMap` to a global
forward solution of the recasted polynomial DAE inside the algebraic constraint manifold. -/
theorem recast_ode_to_dae {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin (relCoordDim L G))}
    {x : ℝ → EuclideanSpace ℝ (Fin (relCoordDim L G))}
    (hx : ODE.IsGlobalForwardODESol (net.relField δs) Set.univ x₀ x) :
    ODE.IsGlobalForwardODESol
      (fun z ↦ (EuclideanSpace.equiv (Fin (recastDim L G)) ℝ).symm
        (fun k ↦ MvPolynomial.eval z.ofLp (recastField net δs k)))
      {z | ∀ k, MvPolynomial.eval z.ofLp (recastConstraints L G k) = 0}
      (recastMap x₀) (fun t ↦ recastMap (x t)) := by
  refine ⟨by dsimp; rw [hx.apply_zero], fun t _ k ↦ recastConstraints_eval_recastMap (x t) k,
    fun t ht ↦ ?_⟩
  rw [hasDerivWithinAt_euclideanSpace_iff']
  intro k
  have hcoord := hasDerivWithinAt_euclideanSpace_iff'.mp (hx.hasDerivWithinAt ht)
  rw [toLp_ofLp_apply', recastField_eval_recastMap]
  have hrec_eq : (fun u ↦ (recastMap (x u)).ofLp k) = fun u ↦
      if _ : k.1 < 2 * (L + G - 1) then
        if k.1 % 2 = 0 then
          Real.sin ((x u).ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩)
        else
          1 - Real.cos ((x u).ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩)
      else
        (x u).ofLp ⟨(L + G - 1) + (k.1 - 2 * (L + G - 1)), by
          have := k.2; simp only [recastDim] at this; simp only [relCoordDim_def]; omega⟩ := by
    ext u
    dsimp [recastMap]
  rw [hrec_eq]
  split_ifs with hk hmod
  · exact (Real.hasDerivAt_sin ((x t).ofLp ⟨k.1 / 2, by
      simp only [relCoordDim_def]; omega⟩)).comp_hasDerivWithinAt t
      (hcoord ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩)
  · have h1 := (hasDerivAt_const ((x t).ofLp ⟨k.1 / 2, by
        simp only [relCoordDim_def]; omega⟩) (1 : ℝ)).sub
      (Real.hasDerivAt_cos ((x t).ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩))
    have h2 := h1.comp_hasDerivWithinAt t (hcoord ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩)
    change HasDerivWithinAt (fun u ↦ 1 - Real.cos ((x u).ofLp ⟨k.1 / 2, _⟩))
      (Real.sin ((x t).ofLp ⟨k.1 / 2, _⟩) * (net.relField δs (x t)).ofLp ⟨k.1 / 2, _⟩)
      (Set.Ici 0) t
    have h2' : HasDerivWithinAt (fun u ↦ 1 - Real.cos ((x u).ofLp ⟨k.1 / 2, by
        simp only [relCoordDim_def]; omega⟩))
        ((0 - -Real.sin ((x t).ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩)) *
          (net.relField δs (x t)).ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩)
        (Set.Ici 0) t := h2
    simpa only [zero_sub, neg_neg] using h2'
  · exact hcoord ⟨(L + G - 1) + (k.1 - 2 * (L + G - 1)), by
      have := k.2; simp only [recastDim] at this; simp only [relCoordDim_def]; omega⟩

/-- Local angle-lifting inverse `z_{2i} ↦ arcsin z_{2i}` and `z_{2(L+G-1)+r} ↦ z_{2(L+G-1)+r}`
defined globally using `Real.arcsin` (exact inverse on `{z | ∀ i, z_{2i+1} < 1}` intersecting the
constraint manifold). -/
noncomputable def localAngleLift {L G : ℕ} (z : EuclideanSpace ℝ (Fin (recastDim L G))) :
    EuclideanSpace ℝ (Fin (relCoordDim L G)) :=
  (EuclideanSpace.equiv (Fin (relCoordDim L G)) ℝ).symm fun k ↦
    if _ : k.1 < L + G - 1 then
      Real.arcsin (z.ofLp ⟨2 * k.1, by simp only [recastDim]; omega⟩)
    else
      z.ofLp ⟨2 * (L + G - 1) + (k.1 - (L + G - 1)), by
        have := k.2; simp only [relCoordDim_def] at this; simp only [recastDim]; omega⟩

/-- `localAngleLift` maps `0` to `0`. -/
@[simp]
theorem localAngleLift_zero (L G : ℕ) :
    localAngleLift (0 : EuclideanSpace ℝ (Fin (recastDim L G))) = 0 := by
  refine euclideanSpace_ext' fun k ↦ ?_
  change (localAngleLift (0 : EuclideanSpace ℝ (Fin (recastDim L G)))).ofLp k = 0
  rw [localAngleLift, toLp_ofLp_apply']
  split_ifs <;> simp

/-- Global continuity of `localAngleLift`. -/
theorem continuous_localAngleLift (L G : ℕ) :
    Continuous (localAngleLift (L := L) (G := G)) := by
  refine continuous_euclideanSpace_symm' fun k ↦ ?_
  dsimp only
  split_ifs
  · exact Real.continuous_arcsin.comp (continuous_euclideanSpace_coord' _)
  · exact continuous_euclideanSpace_coord' _

private lemma abs_sin_coord_lt_one_of_constraint {L G : ℕ}
    {z : EuclideanSpace ℝ (Fin (recastDim L G))}
    (hconstr : ∀ k, MvPolynomial.eval z.ofLp (recastConstraints L G k) = 0)
    (hlt : ∀ i : Fin (recastConstrDim L G), z.ofLp ⟨2 * i.1 + 1, by
      have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ < 1)
    (i : Fin (recastConstrDim L G)) :
    |z.ofLp ⟨2 * i.1, by
        have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩| < 1 ∧
      1 - z.ofLp ⟨2 * i.1 + 1, by
          have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ =
        √(1 - z.ofLp ⟨2 * i.1, by
            have := i.2; simp only [recastConstrDim] at this
            simp only [recastDim]; omega⟩ ^ 2) := by
  have hc := hconstr i
  simp only [recastConstraints, map_sub, map_add, map_pow, map_mul, map_ofNat,
    MvPolynomial.eval_X] at hc
  have h1 : 0 < 1 - z.ofLp ⟨2 * i.1 + 1, by
      have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ :=
    sub_pos.mpr (hlt i)
  have hsq : z.ofLp ⟨2 * i.1, by
        have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ ^ 2 +
      (1 - z.ofLp ⟨2 * i.1 + 1, by
        have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩) ^ 2 =
      1 := by
    linarith
  have hlt_sq : z.ofLp ⟨2 * i.1, by
      have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ ^ 2 < 1 := by
    nlinarith [sq_pos_of_pos h1]
  refine ⟨?_, ?_⟩
  · rwa [← sq_lt_one_iff_abs_lt_one]
  · have heq : 1 - z.ofLp ⟨2 * i.1, by
        have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ ^ 2 =
        (1 - z.ofLp ⟨2 * i.1 + 1, by
          have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩) ^ 2 := by
      linarith
    rw [heq, Real.sqrt_sq h1.le]

/-- `recastMap` is a right inverse to `localAngleLift` on the positive-cosine half-space of the
constraint manifold. -/
theorem recastMap_localAngleLift {L G : ℕ} {z : EuclideanSpace ℝ (Fin (recastDim L G))}
    (hconstr : ∀ k, MvPolynomial.eval z.ofLp (recastConstraints L G k) = 0)
    (hlt : ∀ i : Fin (recastConstrDim L G), z.ofLp ⟨2 * i.1 + 1, by
      have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ < 1) :
    recastMap (localAngleLift z) = z := by
  refine euclideanSpace_ext' fun k ↦ ?_
  rw [recastMap, toLp_ofLp_apply']
  by_cases hk : k.1 < 2 * (L + G - 1)
  · rw [dite_eq_left hk]
    have hi : k.1 / 2 < L + G - 1 := by omega
    have hlift : (localAngleLift z).ofLp ⟨k.1 / 2, by simp only [relCoordDim_def]; omega⟩ =
        Real.arcsin (z.ofLp ⟨2 * (k.1 / 2), by simp only [recastDim]; omega⟩) := by
      dsimp [localAngleLift]
      change (if hk' : k.1 / 2 < L + G - 1 then _ else _) = _
      rw [dite_eq_left hi]
    by_cases hmod : k.1 % 2 = 0
    · rw [ite_eq_left hmod, hlift]
      have hidx : 2 * (k.1 / 2) = k.1 := by omega
      have ⟨habs, _⟩ := abs_sin_coord_lt_one_of_constraint hconstr hlt ⟨k.1 / 2, hi⟩
      have hbd := abs_lt.mp habs
      rw [Real.sin_arcsin hbd.1.le hbd.2.le]
      exact congrArg (z.ofLp ·) (Fin.ext hidx)
    · rw [ite_eq_right hmod, hlift, Real.cos_arcsin]
      have hidx : 2 * (k.1 / 2) + 1 = k.1 := by omega
      have ⟨_, hsqrt⟩ := abs_sin_coord_lt_one_of_constraint hconstr hlt ⟨k.1 / 2, hi⟩
      rw [← hsqrt]
      have hzeq : z.ofLp ⟨2 * (k.1 / 2) + 1, by simp only [recastDim]; omega⟩ = z.ofLp k :=
        congrArg (z.ofLp ·) (Fin.ext hidx)
      rw [hzeq]; ring
  · rw [dite_eq_right hk]
    have hnot : ¬ ((L + G - 1) + (k.1 - 2 * (L + G - 1)) < L + G - 1) := by omega
    dsimp [localAngleLift]
    change (if hk' : (L + G - 1) + (k.1 - 2 * (L + G - 1)) < L + G - 1 then _ else _) = _
    rw [dite_eq_right hnot]
    exact congrArg (z.ofLp ·) (Fin.ext (by dsimp; omega))

/-- `localAngleLift` is a left inverse to `recastMap` whenever all relative angles lie in
`[-π/2, π/2]`. -/
theorem localAngleLift_recastMap {L G : ℕ} {x : EuclideanSpace ℝ (Fin (relCoordDim L G))}
    (hx : ∀ i : Fin (L + G - 1),
      x.ofLp ⟨i.1, by simp only [relCoordDim_def]; omega⟩ ∈
        Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    localAngleLift (recastMap x) = x := by
  refine euclideanSpace_ext' fun k ↦ ?_
  rw [localAngleLift, toLp_ofLp_apply']
  by_cases hk : k.1 < L + G - 1
  · rw [dite_eq_left hk, recastMap_apply_sin x hk]
    exact Real.arcsin_sin' (hx ⟨k.1, hk⟩)
  · rw [dite_eq_right hk]
    have hlt : k.1 - (L + G - 1) < G := by
      have := k.2; simp only [relCoordDim_def] at this; omega
    rw [recastMap_apply_speed x hlt]
    exact congrArg (x.ofLp ·) (Fin.ext (by dsimp; omega))

/-- Any global forward solution of the recasted polynomial DAE remaining in
`{z | ∀ i, z_{2i+1} < 1}` lifts under `localAngleLift` to a global forward ODE solution of
`PowerNetwork.relField`. -/
theorem dae_to_rel_ode_local {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    {z₀ : EuclideanSpace ℝ (Fin (recastDim L G))}
    {z : ℝ → EuclideanSpace ℝ (Fin (recastDim L G))}
    (hz : ODE.IsGlobalForwardODESol
      (fun w ↦ (EuclideanSpace.equiv (Fin (recastDim L G)) ℝ).symm
        (fun k ↦ MvPolynomial.eval w.ofLp (recastField net δs k)))
      {w | (∀ k, MvPolynomial.eval w.ofLp (recastConstraints L G k) = 0) ∧
        (∀ i : Fin (recastConstrDim L G), w.ofLp ⟨2 * i.1 + 1, by
          have := i.2; simp only [recastConstrDim] at this; simp only [recastDim]; omega⟩ < 1)}
      z₀ z) :
    ODE.IsGlobalForwardODESol (net.relField δs) Set.univ
      (localAngleLift z₀) (fun t ↦ localAngleLift (z t)) := by
  refine ⟨by dsimp; rw [hz.apply_zero], fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
  rw [hasDerivWithinAt_euclideanSpace_iff']
  intro k
  have hmem := hz.mem_domain ht
  have hconstr := hmem.1
  have hlt := hmem.2
  have hrec : recastMap (localAngleLift (z t)) = z t := recastMap_localAngleLift hconstr hlt
  have hz_deriv := hasDerivWithinAt_euclideanSpace_iff'.mp (hz.hasDerivWithinAt ht)
  have hlift_eq : (fun u ↦ (localAngleLift (z u)).ofLp k) = fun u ↦
      if _ : k.1 < L + G - 1 then
        Real.arcsin ((z u).ofLp ⟨2 * k.1, by simp only [recastDim]; omega⟩)
      else
        (z u).ofLp ⟨2 * (L + G - 1) + (k.1 - (L + G - 1)), by
          have := k.2; simp only [relCoordDim_def] at this; simp only [recastDim]; omega⟩ := by
    ext u
    dsimp [localAngleLift]
  rw [hlift_eq]
  split_ifs with hk
  · have ⟨habs, hsqrt⟩ := abs_sin_coord_lt_one_of_constraint hconstr hlt ⟨k.1, hk⟩
    have hne_neg1 : (z t).ofLp ⟨2 * k.1, by simp only [recastDim]; omega⟩ ≠ -1 := fun h ↦ by
      rw [h, abs_neg, abs_one] at habs; exact lt_irrefl 1 habs
    have hne_pos1 : (z t).ofLp ⟨2 * k.1, by simp only [recastDim]; omega⟩ ≠ 1 := fun h ↦ by
      rw [h, abs_one] at habs; exact lt_irrefl 1 habs
    have harcsin := (Real.hasDerivAt_arcsin hne_neg1 hne_pos1).comp_hasDerivWithinAt t
      (hz_deriv ⟨2 * k.1, by simp only [recastDim]; omega⟩)
    rw [toLp_ofLp_apply'] at harcsin
    have heval : MvPolynomial.eval (z t).ofLp (recastField net δs ⟨2 * k.1, by
        simp only [recastDim]; omega⟩) =
        (1 - (z t).ofLp ⟨2 * k.1 + 1, by simp only [recastDim]; omega⟩) *
          (net.relField δs (localAngleLift (z t))).ofLp k := by
      have hre : MvPolynomial.eval (z t).ofLp (recastField net δs ⟨2 * k.1, by
          simp only [recastDim]; omega⟩) =
          MvPolynomial.eval (recastMap (localAngleLift (z t))).ofLp
            (recastField net δs ⟨2 * k.1, by simp only [recastDim]; omega⟩) := by rw [hrec]
      rw [hre, recastField_eval_recastMap]
      change (if _ : 2 * k.1 < 2 * (L + G - 1) then _ else _) = _
      rw [dite_eq_left (by omega : 2 * k.1 < 2 * (L + G - 1)),
        ite_eq_left (by omega : (2 * k.1) % 2 = 0)]
      have hdiv : (⟨(2 * k.1) / 2, by simp only [relCoordDim_def]; omega⟩ :
          Fin (relCoordDim L G)) = k := by ext; dsimp; omega
      have hcos : Real.cos ((localAngleLift (z t)).ofLp k) =
          1 - (z t).ofLp ⟨2 * k.1 + 1, by simp only [recastDim]; omega⟩ := by
        have h1 : (localAngleLift (z t)).ofLp k =
            Real.arcsin ((z t).ofLp ⟨2 * k.1, by simp only [recastDim]; omega⟩) := by
          dsimp [localAngleLift]
          change (if _ : k.1 < L + G - 1 then _ else _) = _
          rw [dite_eq_left hk]
        rw [h1, Real.cos_arcsin, ← hsqrt]
      rw [hdiv, hcos]
    have hpos : 0 < 1 - (z t).ofLp ⟨2 * k.1 + 1, by simp only [recastDim]; omega⟩ :=
      sub_pos.mpr (hlt ⟨k.1, hk⟩)
    have hsimp : (1 / √(1 - (z t).ofLp ⟨2 * k.1, by simp only [recastDim]; omega⟩ ^ 2)) *
        MvPolynomial.eval (z t).ofLp (recastField net δs ⟨2 * k.1, by
          simp only [recastDim]; omega⟩) =
        (net.relField δs (localAngleLift (z t))).ofLp k := by
      rw [← hsqrt, heval]
      field_simp [hpos.ne']
    change HasDerivWithinAt (fun u ↦ Real.arcsin ((z u).ofLp ⟨2 * k.1, _⟩)) _ (Set.Ici 0) t
    simpa only [Function.comp_def, hsimp] using harcsin
  · have hzd := hz_deriv ⟨2 * (L + G - 1) + (k.1 - (L + G - 1)), by
      have := k.2; simp only [relCoordDim_def] at this; simp only [recastDim]; omega⟩
    rw [toLp_ofLp_apply'] at hzd
    have heval : MvPolynomial.eval (z t).ofLp
        (recastField net δs ⟨2 * (L + G - 1) + (k.1 - (L + G - 1)), by
          have := k.2; simp only [relCoordDim_def] at this; simp only [recastDim]; omega⟩) =
        (net.relField δs (localAngleLift (z t))).ofLp k := by
      have hre : MvPolynomial.eval (z t).ofLp
          (recastField net δs ⟨2 * (L + G - 1) + (k.1 - (L + G - 1)), by
            have := k.2; simp only [relCoordDim_def] at this; simp only [recastDim]; omega⟩) =
          MvPolynomial.eval (recastMap (localAngleLift (z t))).ofLp
            (recastField net δs ⟨2 * (L + G - 1) + (k.1 - (L + G - 1)), by
              have := k.2; simp only [relCoordDim_def] at this; simp only [recastDim]; omega⟩) := by
        rw [hrec]
      rw [hre, recastField_eval_recastMap]
      change (if _ : 2 * (L + G - 1) + (k.1 - (L + G - 1)) < 2 * (L + G - 1) then _ else _) = _
      rw [dite_eq_right (by omega : ¬ (2 * (L + G - 1) + (k.1 - (L + G - 1)) < 2 * (L + G - 1)))]
      exact congrArg ((net.relField δs (localAngleLift (z t))).ofLp ·) (Fin.ext (by dsimp; omega))
    rwa [heval] at hzd

private lemma relAngle_in_Ioo_of_cos_gt_zero {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Set.Ici 0)) {i : Fin n}
    (hx0 : |(x 0).ofLp i| < Real.pi / 2)
    (hcos : ∀ t, 0 ≤ t → 0 < Real.cos ((x t).ofLp i)) :
    ∀ t, 0 ≤ t → (x t).ofLp i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun t ht ↦ by
  have hcont_i : ContinuousOn (fun s ↦ (x s).ofLp i) (Set.Icc 0 t) :=
    (continuous_euclideanSpace_coord' i).comp_continuousOn (hx_cont.mono Set.Icc_subset_Ici_self)
  have hno_pos : Real.pi / 2 ∉ (fun s ↦ (x s).ofLp i) '' Set.Icc 0 t := by
    rintro ⟨s, hs, hs_eq⟩
    have h := hcos s hs.1
    change (x s).ofLp i = Real.pi / 2 at hs_eq
    rw [hs_eq, Real.cos_pi_div_two] at h
    exact lt_irrefl 0 h
  have hno_neg : -(Real.pi / 2) ∉ (fun s ↦ (x s).ofLp i) '' Set.Icc 0 t := by
    rintro ⟨s, hs, hs_eq⟩
    have h := hcos s hs.1
    change (x s).ofLp i = -(Real.pi / 2) at hs_eq
    rw [hs_eq, Real.cos_neg, Real.cos_pi_div_two] at h
    exact lt_irrefl 0 h
  have h0_lt := abs_lt.mp hx0
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    exact hno_neg (isPreconnected_Icc.intermediate_value
      (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht) hcont_i ⟨hle, h0_lt.1.le⟩)
  · by_contra hle; push Not at hle
    exact hno_pos (isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) hcont_i ⟨h0_lt.2.le, hle⟩)

/-- Asymptotic stability of `0` for the recasted polynomial DAE on the constraint manifold
implies asymptotic stability of `0` for `PowerNetwork.relField`. -/
theorem asympStableOn_relField_of_recast {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ)
    (hstab : ODE.IsAsympStableOn
      (fun z ↦ (EuclideanSpace.equiv (Fin (recastDim L G)) ℝ).symm
        (fun k ↦ MvPolynomial.eval z.ofLp (recastField net δs k)))
      {z | ∀ k, MvPolynomial.eval z.ofLp (recastConstraints L G k) = 0} 0) :
    ODE.IsAsympStableOn (net.relField δs) Set.univ 0 := by
  let M : Set (EuclideanSpace ℝ (Fin (recastDim L G))) :=
    {z | ∀ k, MvPolynomial.eval z.ofLp (recastConstraints L G k) = 0}
  have hlift_cont0 : Tendsto (localAngleLift (L := L) (G := G)) (𝓝 0) (𝓝 0) := by
    have h0 : localAngleLift (0 : EuclideanSpace ℝ (Fin (recastDim L G))) = 0 :=
      localAngleLift_zero L G
    rw [← h0]
    exact (continuous_localAngleLift L G).continuousAt.tendsto
  have hrec_cont0 : Tendsto (recastMap (L := L) (G := G)) (𝓝 0) (𝓝 0) := by
    have h0 : recastMap (0 : EuclideanSpace ℝ (Fin (relCoordDim L G))) = 0 := recastMap_zero L G
    rw [← h0]
    exact (continuous_recastMap L G).continuousAt.tendsto
  have hpi_gt : (1 : ℝ) / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hstay_lift : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin (relCoordDim L G)),
      dist x₀ 0 < δ → ∀ x, ODE.IsGlobalForwardODESol (net.relField δs) Set.univ x₀ x →
        (∀ t, 0 ≤ t → localAngleLift (recastMap (x t)) = x t) ∧
          (∀ t, 0 ≤ t → dist (x t) 0 < ε) := fun ε hε ↦ by
    obtain ⟨ρ₁, hρ₁, hball_lift⟩ := Metric.tendsto_nhds_nhds.mp hlift_cont0 ε hε
    let ρ : ℝ := min ρ₁ (1 / 2)
    have hρ_pos : 0 < ρ := lt_min hρ₁ (by norm_num)
    obtain ⟨η, hη, hlyap⟩ := hstab.1 ρ hρ_pos
    obtain ⟨δ₁, hδ₁, hball_rec⟩ := Metric.tendsto_nhds_nhds.mp hrec_cont0 η hη
    refine ⟨min δ₁ (1 / 2), lt_min hδ₁ (by norm_num), fun x₀ hx₀ x hx ↦ ?_⟩
    have hz := recast_ode_to_dae net δs hx
    have hx₀_rec : dist (recastMap x₀) 0 < η := by
      simpa only [recastMap_zero] using hball_rec (hx₀.trans_le (min_le_left _ _))
    have hmem_M : recastMap x₀ ∈ M := fun k ↦ recastConstraints_eval_recastMap x₀ k
    have hz_bd : ∀ t, 0 ≤ t → dist (recastMap (x t)) 0 < ρ := fun t ht ↦
      hlyap (recastMap x₀) hmem_M hx₀_rec (fun s ↦ recastMap (x s)) hz t ht
    have hcos_pos : ∀ (i : Fin (L + G - 1)) (t : ℝ), 0 ≤ t →
        0 < Real.cos ((x t).ofLp ⟨i.1, by simp only [relCoordDim_def]; omega⟩) := fun i t ht ↦ by
      have hcoord_le :
          |(recastMap (x t)).ofLp ⟨2 * i.1 + 1, by simp only [recastDim]; omega⟩| ≤
          dist (recastMap (x t)) 0 := by
        simpa only [dist_zero_right, Real.norm_eq_abs] using
          PiLp.norm_apply_le (recastMap (x t)) ⟨2 * i.1 + 1, by simp only [recastDim]; omega⟩
      have hlt1 : (recastMap (x t)).ofLp ⟨2 * i.1 + 1, by simp only [recastDim]; omega⟩ < 1 :=
        (le_abs_self _).trans_lt (hcoord_le.trans_lt ((hz_bd t ht).trans_le (min_le_right _ _))
          |>.trans (by norm_num))
      rw [recastMap_apply_cos (x t) i.2] at hlt1
      linarith
    have hx0_bd : ∀ i : Fin (L + G - 1),
        |(x 0).ofLp ⟨i.1, by simp only [relCoordDim_def]; omega⟩| < Real.pi / 2 := fun i ↦ by
      have hle : |(x 0).ofLp ⟨i.1, by simp only [relCoordDim_def]; omega⟩| ≤ dist x₀ 0 := by
        rw [hx.apply_zero, dist_zero_right]
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le x₀ ⟨i.1, by simp only [relCoordDim_def]; omega⟩
      exact hle.trans_lt ((hx₀.trans_le (min_le_right _ _)).trans hpi_gt)
    have hlift_eq : ∀ t, 0 ≤ t → localAngleLift (recastMap (x t)) = x t := fun t ht ↦
      localAngleLift_recastMap fun i ↦ Set.Ioo_subset_Icc_self
        (relAngle_in_Ioo_of_cos_gt_zero hx.continuousOn (hx0_bd i) (hcos_pos i) t ht)
    refine ⟨hlift_eq, fun t ht ↦ ?_⟩
    rw [← hlift_eq t ht]
    simpa only [localAngleLift_zero] using hball_lift ((hz_bd t ht).trans_le (min_le_left _ _))
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hstay⟩ := hstay_lift ε hε
    exact ⟨δ, hδ, fun x₀ _ hx₀ x hx t ht ↦ (hstay x₀ hx₀ x hx).2 t ht⟩
  · obtain ⟨δ₁, hδ₁, hstay1⟩ := hstay_lift 1 zero_lt_one
    obtain ⟨η₀, hη₀, hattr⟩ := hstab.2
    obtain ⟨δ₂, hδ₂, hball_rec⟩ := Metric.tendsto_nhds_nhds.mp hrec_cont0 η₀ hη₀
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x₀ _ hx₀ x hx ↦ ?_⟩
    have hlift_eq := (hstay1 x₀ (hx₀.trans_le (min_le_left _ _)) x hx).1
    have hx₀_rec : dist (recastMap x₀) 0 < η₀ := by
      simpa only [recastMap_zero] using hball_rec (hx₀.trans_le (min_le_right _ _))
    have hrec_lim : Tendsto (fun t ↦ recastMap (x t)) atTop (𝓝 0) :=
      hattr (recastMap x₀) (fun k ↦ recastConstraints_eval_recastMap x₀ k) hx₀_rec
        (fun s ↦ recastMap (x s)) (recast_ode_to_dae net δs hx)
    have hcomp_lim : Tendsto (fun t ↦ localAngleLift (recastMap (x t))) atTop (𝓝 0) :=
      hlift_cont0.comp hrec_lim
    refine hcomp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hlift_eq t ht

end Recasting

/-! ## 2. WSCC / IEEE 9-Bus Network Instantiation -/

section WSCC9Bus

/-- Transfer admittance magnitudes `Y_{ij}` for the WSCC 9-bus network. -/
noncomputable def wscc9BusY (i j : Fin 9) : ℝ :=
  if (i.1 = 0 ∧ j.1 = 6) ∨ (i.1 = 6 ∧ j.1 = 0) ∨
     (i.1 = 3 ∧ j.1 = 7) ∨ (i.1 = 7 ∧ j.1 = 3) ∨
     (i.1 = 5 ∧ j.1 = 8) ∨ (i.1 = 8 ∧ j.1 = 5) then 2
  else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
     (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 1) ∨
     (i.1 = 3 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 3) ∨
     (i.1 = 4 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 4) ∨
     (i.1 = 5 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 5) ∨
     (i.1 = 2 ∧ j.1 = 0) ∨ (i.1 = 0 ∧ j.1 = 2) then 1
  else 0

/-- Transfer admittance phase angles `θ_{ij}` for the WSCC 9-bus network. -/
noncomputable def wscc9BusTheta (i j : Fin 9) : ℝ :=
  if (i.1 = 0 ∧ j.1 = 6) ∨ (i.1 = 6 ∧ j.1 = 0) ∨
     (i.1 = 3 ∧ j.1 = 7) ∨ (i.1 = 7 ∧ j.1 = 3) ∨
     (i.1 = 5 ∧ j.1 = 8) ∨ (i.1 = 8 ∧ j.1 = 5) ∨
     (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 1) ∨
     (i.1 = 4 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 4) then 2 * Real.pi / 3
  else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
     (i.1 = 3 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 3) ∨
     (i.1 = 5 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 5) ∨
     (i.1 = 2 ∧ j.1 = 0) ∨ (i.1 = 0 ∧ j.1 = 2) then 5 * Real.pi / 6
  else 0

/-- Explicit non-zero equilibrium bus phase angles `δ_s` for the WSCC 9-bus network. -/
noncomputable def wscc9BusEqAngles (i : Fin 9) : ℝ :=
  if i.1 = 0 then Real.pi / 3
  else if i.1 = 1 then Real.pi / 6
  else if i.1 = 2 then Real.pi / 2
  else if i.1 = 3 then Real.pi / 2
  else if i.1 = 4 then Real.pi / 3
  else if i.1 = 5 then 2 * Real.pi / 3
  else if i.1 = 6 then 2 * Real.pi / 3
  else if i.1 = 7 then 5 * Real.pi / 6
  else Real.pi

/-- Damping / load-frequency coefficients `D_i` for the WSCC 9-bus network. -/
noncomputable def wscc9BusD (i : Fin 9) : ℝ :=
  if i.1 = 0 then 1
  else if i.1 = 1 then 5 / 4
  else if i.1 = 2 then 3 / 2
  else if i.1 = 3 then 7 / 4
  else if i.1 = 4 then 2
  else if i.1 = 5 then 3 / 2
  else if i.1 = 6 then 3 / 2
  else if i.1 = 7 then 3
  else 12

/-- Generator inertia constants `M_r` for the WSCC 9-bus network. -/
noncomputable def wscc9BusM (r : Fin 3) : ℝ :=
  if r.1 = 0 then 3 / 10
  else if r.1 = 1 then 3 / 5
  else 12 / 5

/-- Load real power demands `P_{D,i}` for the WSCC 9-bus network. -/
noncomputable def wscc9BusPD (i : Fin 6) : ℝ :=
  if i.1 = 0 then 34 / 10
  else if i.1 = 2 then 14 / 10
  else 19 / 10

/-- Generator mechanical power inputs `P_{M,r}` for the WSCC 9-bus network. -/
noncomputable def wscc9BusPM (_r : Fin 3) : ℝ := 11 / 10

/-- Explicit valid structure-preserving 9-bus network (`L = 6` loads, `G = 3` generators) with
nonzero transfer conductances (`θ_{ij} ≠ π/2`, `G_{ii} > 0`) and uniform generator damping
`D_{6+r} = 5 M_r`. Because `ecc_v8.tex` omits `net6.pdf` and the numerical Y-bus, inertia, load,
and generation tables, this constructs an explicit exact-equilibrium instantiation matching the
paper's 3-generator 6-load ring topology and parameter ranges. -/
noncomputable def wscc9BusNetwork : PowerNetwork 6 3 where
  E _ := 1
  Gdiag _ := 1 / 10
  Y := wscc9BusY
  theta := wscc9BusTheta
  D := wscc9BusD
  P_D := wscc9BusPD
  M := wscc9BusM
  P_M := wscc9BusPM

/-- All parameters of `wscc9BusNetwork` satisfy `PowerNetwork.IsValidParams`. -/
theorem wscc9Bus_isValidParams : wscc9BusNetwork.IsValidParams := by
  refine ⟨by norm_num, fun _ ↦ by dsimp [wscc9BusNetwork]; norm_num,
    fun i ↦ ?_, fun i ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · fin_cases i <;> dsimp [wscc9BusNetwork, wscc9BusD] <;> norm_num
  · fin_cases i <;> dsimp [wscc9BusNetwork, wscc9BusPD] <;> norm_num
  · fin_cases r <;> dsimp [wscc9BusNetwork, wscc9BusM] <;> norm_num
  · dsimp [wscc9BusNetwork, wscc9BusPM]; norm_num

/-- Generator damping in `wscc9BusNetwork` satisfies the uniform ratio `D_{6+r} = 5 M_r`. -/
theorem wscc9Bus_hasUniformDamping : wscc9BusNetwork.HasUniformDamping 5 := fun r ↦ by
  fin_cases r <;> dsimp [wscc9BusNetwork, wscc9BusD, wscc9BusM] <;> norm_num

/-- Load-frequency coefficients `D_i` (`i < 6`) in `wscc9BusNetwork` lie in `[1, 2]`. -/
theorem wscc9Bus_loadDamping_mem (i : Fin 6) :
    wscc9BusNetwork.D ⟨i.1, by omega⟩ ∈ Set.Icc 1 2 := by
  fin_cases i <;> dsimp [wscc9BusNetwork, wscc9BusD] <;> norm_num

/-- All active transmission lines of `wscc9BusNetwork` have nonzero transfer conductances
(`θ_{ij} ≠ π/2`). -/
theorem wscc9Bus_theta_ne_pi_div_two (i j : Fin 9) (hY : wscc9BusNetwork.Y i j ≠ 0) :
    wscc9BusNetwork.theta i j ≠ Real.pi / 2 := by
  have hpi := Real.pi_pos
  fin_cases i <;> fin_cases j <;>
    simp only [wscc9BusNetwork, wscc9BusY, wscc9BusTheta] at hY ⊢ <;>
    norm_num at hY <;>
    norm_num <;>
    (intro h; linarith)

/-- All diagonal conductances `G_{ii}` of `wscc9BusNetwork` are strictly positive. -/
theorem wscc9Bus_Gdiag_pos (i : Fin 9) : 0 < wscc9BusNetwork.Gdiag i := by
  dsimp [wscc9BusNetwork]; norm_num

/-- All equilibrium angles of `wscc9BusEqAngles` are nonzero. -/
theorem wscc9Bus_eqAngles_ne_zero (i : Fin 9) : wscc9BusEqAngles i ≠ 0 := by
  have hpi := Real.pi_pos
  fin_cases i <;> simp only [wscc9BusEqAngles] <;> norm_num

private lemma cos_neg_pi : Real.cos (-Real.pi) = -1 := by
  rw [Real.cos_neg, Real.cos_pi]

private lemma cos_pi_mul_neg_two_div_three : Real.cos (Real.pi * (-2 / 3)) = -(1 / 2) := by
  have h : Real.pi * (-2 / 3) = -(Real.pi - Real.pi / 3) := by ring
  rw [h, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_pi_mul_neg_one_div_three : Real.cos (Real.pi * (-1 / 3)) = 1 / 2 := by
  have h : Real.pi * (-1 / 3) = -(Real.pi / 3) := by ring
  rw [h, Real.cos_neg, Real.cos_pi_div_three]

private lemma sum_erase_fin9 (i : Fin 9) (f : Fin 9 → ℝ) (hii : f i = 0) :
    ∑ j ∈ Finset.univ.erase i, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have hs : ∑ j ∈ Finset.univ.erase i, f j = ∑ j : Fin 9, f j := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), hii, zero_add]
  rw [hs]
  simp only [Fin.sum_univ_succ, Fin.isValue]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + 0)))))))) = _
  ring

private lemma wscc9Bus_elecPower (i : Fin 9) :
    wscc9BusNetwork.electricalPower i wscc9BusEqAngles =
      if i.1 = 0 then -(34 / 10)
      else if i.1 = 2 then -(14 / 10)
      else if i.1 < 6 then -(19 / 10)
      else 11 / 10 := by
  rw [PowerNetwork.electricalPower_def]
  fin_cases i <;>
    rw [sum_erase_fin9 _ _ (by simp [wscc9BusNetwork, wscc9BusY])] <;>
    simp only [wscc9BusNetwork, wscc9BusY, wscc9BusTheta, wscc9BusEqAngles] <;>
    norm_num [mul_zero, zero_mul, add_zero, zero_add] <;>
    ring_nf <;>
    (repeat (first | rw [cos_neg_pi] | rw [cos_pi_mul_neg_two_div_three] |
      rw [cos_pi_mul_neg_one_div_three])) <;>
    norm_num

/-- `wscc9BusEqAngles` is an exact equilibrium of `wscc9BusNetwork`. -/
theorem wscc9Bus_isEquilibrium : wscc9BusNetwork.IsEquilibrium wscc9BusEqAngles := by
  refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
  · have h := wscc9Bus_elecPower ⟨i.1, by omega⟩
    fin_cases i <;>
      simp only [wscc9BusNetwork, wscc9BusPD] at h ⊢ <;>
      norm_num at h ⊢ <;> linarith
  · have h := wscc9Bus_elecPower ⟨6 + r.1, by omega⟩
    fin_cases r <;>
      simp only [wscc9BusNetwork, wscc9BusPM] at h ⊢ <;>
      norm_num at h ⊢ <;> linarith

/-- Recasted DAE state dimension for the WSCC 9-bus network (`L = 6, G = 3`) is `19`. -/
theorem recastDim_wscc9Bus : recastDim 6 3 = 19 := rfl

/-- Recasted DAE algebraic constraint count for the WSCC 9-bus network (`L = 6, G = 3`) is `8`. -/
theorem recastConstrDim_wscc9Bus : recastConstrDim 6 3 = 8 := rfl

end WSCC9Bus

end Papers.arxiv_1503_07541
