module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "Stability and
   Control of Power Systems using Vector Lyapunov Functions and Sum-of-Squares Methods",
   arXiv:1503.07541v1, https://arxiv.org/abs/1503.07541. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Structure-Preserving Power System Model and Relative Coordinates

Formalization of the structure-preserving power network model with frequency-dependent loads,
full-node ODE vector field, shifted relative angle and speed coordinates, solution reduction
between the full-node ODE and reduced relative-coordinate ODE, and regularity (`ContDiff ℝ 1`,
continuity, and `LocallyLipschitzOn`) of the reduced vector field.

## Main declarations

* `Papers.arxiv_1503_07541.PowerNetwork`, `PowerNetwork.IsValidParams`,
  `PowerNetwork.HasUniformDamping`, `PowerNetwork.electricalPower`, `PowerNetwork.IsEquilibrium`,
  `PowerNetwork.fullField`, `PowerNetwork.fullField_eq_zero_of_isEquilibrium`.
* `Papers.arxiv_1503_07541.relCoordDim`, `projectRelCoords`, `relAngle`, `relSpeed`,
  `PowerNetwork.relField`, `PowerNetwork.relField_zero_of_isEquilibrium`,
  `PowerNetwork.relField_uniformDamping_formula`, `PowerNetwork.full_ode_to_rel_ode`,
  `PowerNetwork.contDiff_relField`, `PowerNetwork.continuous_relField`,
  `PowerNetwork.locallyLipschitzOn_relField`.

## Source correspondence

* Source paper: Soumya Kundu and Marian Anghel, *Stability and Control of Power Systems using
  Vector Lyapunov Functions and Sum-of-Squares Methods*, `arXiv:1503.07541v1` (`ecc_v8.tex`).
* Model description (Section VI.A, Eqs. (23)–(27)): `PowerNetwork`, `electricalPower`,
  `IsEquilibrium`, `fullField`, `projectRelCoords`, `relField`, `full_ode_to_rel_ode`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_1503_07541

private lemma hasDerivWithinAt_euclideanSpace_iff {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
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

private lemma continuous_euclideanSpace_symm {n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Fin n → ℝ} (hf : ∀ i, Continuous (fun x ↦ f x i)) :
    Continuous (fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (f x)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi hf)

private lemma continuous_euclideanSpace_coord {n : ℕ} (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

private lemma euclideanSpace_ext {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : ∀ i : Fin n, x.ofLp i = y.ofLp i) : x = y :=
  (EuclideanSpace.equiv (Fin n) ℝ).injective (funext h)

@[simp]
private lemma toLp_ofLp_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f).ofLp i = f i := rfl

/-! ## 1. Structure-Preserving Power System Model -/

section PowerModel

/-- Parameters of a structure-preserving power network with `L` load buses (indexed `0, ..., L-1`)
and `G` generator buses (indexed `L, ..., L+G-1`). -/
@[ext]
structure PowerNetwork (L G : ℕ) where
  /-- Constant voltage magnitudes `E_i` at all `L + G` buses. -/
  E : Fin (L + G) → ℝ
  /-- Self-conductances `G_{ii}` at all `L + G` buses. -/
  Gdiag : Fin (L + G) → ℝ
  /-- Transfer admittance moduli `Y_{ij}` between buses `i` and `j`. -/
  Y : Fin (L + G) → Fin (L + G) → ℝ
  /-- Transfer admittance phase angles `θ_{ij}` between buses `i` and `j`. -/
  theta : Fin (L + G) → Fin (L + G) → ℝ
  /-- Load-frequency coefficients `D_i` (`i < L`) and generator dampings `D_{L+r}` (`r < G`). -/
  D : Fin (L + G) → ℝ
  /-- Real power drawn at load buses `P_{D,i}`. -/
  P_D : Fin L → ℝ
  /-- Generator inertia constants `M_r`. -/
  M : Fin G → ℝ
  /-- Mechanical power inputs `P_{M,r}` at generator buses. -/
  P_M : Fin G → ℝ

namespace PowerNetwork

variable {L G : ℕ}

/-- Positivity assumptions on the power network parameters and nonempty generator set (`0 < G`). -/
def IsValidParams (net : PowerNetwork L G) : Prop :=
  0 < G ∧ (∀ i, 0 < net.E i) ∧ (∀ i, 0 < net.D i) ∧ (∀ i, 0 < net.P_D i) ∧
    (∀ r, 0 < net.M r) ∧ (∀ r, 0 < net.P_M r)

/-- Defining equality for `PowerNetwork.IsValidParams`. -/
theorem isValidParams_def (net : PowerNetwork L G) :
    net.IsValidParams = (0 < G ∧ (∀ i, 0 < net.E i) ∧ (∀ i, 0 < net.D i) ∧
      (∀ i, 0 < net.P_D i) ∧ (∀ r, 0 < net.M r) ∧ (∀ r, 0 < net.P_M r)) := rfl

@[simp, grind =]
theorem isValidParams_iff {net : PowerNetwork L G} :
    net.IsValidParams ↔ 0 < G ∧ (∀ i, 0 < net.E i) ∧ (∀ i, 0 < net.D i) ∧
      (∀ i, 0 < net.P_D i) ∧ (∀ r, 0 < net.M r) ∧ (∀ r, 0 < net.P_M r) := Iff.rfl

/-- Uniform generator damping-to-inertia ratio `D_{L+r} = λ M_r` across all `r : Fin G`. -/
def HasUniformDamping (net : PowerNetwork L G) (lam : ℝ) : Prop :=
  ∀ r : Fin G, net.D ⟨L + r.1, by omega⟩ = lam * net.M r

/-- Defining equality for `PowerNetwork.HasUniformDamping`. -/
theorem hasUniformDamping_def (net : PowerNetwork L G) (lam : ℝ) :
    net.HasUniformDamping lam =
      (∀ r : Fin G, net.D ⟨L + r.1, by omega⟩ = lam * net.M r) := rfl

@[simp, grind =]
theorem hasUniformDamping_iff {net : PowerNetwork L G} {lam : ℝ} :
    net.HasUniformDamping lam ↔
      ∀ r : Fin G, net.D ⟨L + r.1, by omega⟩ = lam * net.M r := Iff.rfl

/-- Electrical power injected into the network at bus `i` for phase angles `δ`. -/
noncomputable def electricalPower (net : PowerNetwork L G) (i : Fin (L + G))
    (δ : Fin (L + G) → ℝ) : ℝ :=
  net.E i ^ 2 * net.Gdiag i +
    ∑ j ∈ Finset.univ.erase i,
      net.E i * net.E j * net.Y i j * Real.cos (δ i - δ j - net.theta i j)

/-- Defining equality for `PowerNetwork.electricalPower`. -/
theorem electricalPower_def (net : PowerNetwork L G) (i : Fin (L + G)) (δ : Fin (L + G) → ℝ) :
    net.electricalPower i δ =
      net.E i ^ 2 * net.Gdiag i +
        ∑ j ∈ Finset.univ.erase i,
          net.E i * net.E j * net.Y i j * Real.cos (δ i - δ j - net.theta i j) := rfl

/-- Electrical power depends only on pairwise angle differences `δ_i - δ_j`. -/
theorem electricalPower_congr_diff (net : PowerNetwork L G) (i : Fin (L + G))
    {δ₁ δ₂ : Fin (L + G) → ℝ} (hdiff : ∀ j, δ₁ i - δ₁ j = δ₂ i - δ₂ j) :
    net.electricalPower i δ₁ = net.electricalPower i δ₂ := by
  simp only [electricalPower_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hdiff j]

/-- Adding a uniform constant shift to all bus angles leaves `electricalPower` unchanged. -/
theorem electricalPower_add_const (net : PowerNetwork L G) (i : Fin (L + G))
    (δ : Fin (L + G) → ℝ) (c : ℝ) :
    net.electricalPower i (fun k ↦ δ k + c) = net.electricalPower i δ :=
  net.electricalPower_congr_diff i fun j ↦ by ring

/-- Equilibrium condition `(δ_s, 0)` for the structure-preserving power network. -/
def IsEquilibrium (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ) : Prop :=
  (∀ i : Fin L, -net.P_D i - net.electricalPower ⟨i.1, by omega⟩ δs = 0) ∧
    (∀ r : Fin G, net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ δs = 0)

/-- Defining equality for `PowerNetwork.IsEquilibrium`. -/
theorem isEquilibrium_def (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ) :
    net.IsEquilibrium δs =
      ((∀ i : Fin L, -net.P_D i - net.electricalPower ⟨i.1, by omega⟩ δs = 0) ∧
        (∀ r : Fin G, net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ δs = 0)) := rfl

@[simp, grind =]
theorem isEquilibrium_iff {net : PowerNetwork L G} {δs : Fin (L + G) → ℝ} :
    net.IsEquilibrium δs ↔
      (∀ i : Fin L, -net.P_D i - net.electricalPower ⟨i.1, by omega⟩ δs = 0) ∧
        (∀ r : Fin G, net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ δs = 0) := Iff.rfl

/-- Extract the bus phase-angle vector `δ : Fin (L + G) → ℝ` from a full-node state. -/
def fullAngles (y : EuclideanSpace ℝ (Fin (L + G + G))) : Fin (L + G) → ℝ :=
  fun i ↦ y.ofLp ⟨i.1, by omega⟩

/-- Extract the generator speed vector `ω : Fin G → ℝ` from a full-node state. -/
def fullSpeeds (y : EuclideanSpace ℝ (Fin (L + G + G))) : Fin G → ℝ :=
  fun r ↦ y.ofLp ⟨L + G + r.1, by omega⟩

/-- Full-node ODE vector field `(δ̇, ω̇)` on `EuclideanSpace ℝ (Fin (L + G + G))`. -/
noncomputable def fullField (net : PowerNetwork L G)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) : EuclideanSpace ℝ (Fin (L + G + G)) :=
  (EuclideanSpace.equiv (Fin (L + G + G)) ℝ).symm fun k ↦
    if hL : k.1 < L then
      (-net.P_D ⟨k.1, hL⟩ - net.electricalPower ⟨k.1, by omega⟩ (fullAngles y)) /
        net.D ⟨k.1, by omega⟩
    else if _ : k.1 < L + G then
      fullSpeeds y ⟨k.1 - L, by omega⟩
    else
      let r : Fin G := ⟨k.1 - (L + G), by omega⟩
      (net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ (fullAngles y) -
        net.D ⟨L + r.1, by omega⟩ * fullSpeeds y r) / net.M r

/-- Defining equality for `PowerNetwork.fullField`. -/
theorem fullField_def (net : PowerNetwork L G) (y : EuclideanSpace ℝ (Fin (L + G + G))) :
    net.fullField y = (EuclideanSpace.equiv (Fin (L + G + G)) ℝ).symm fun k ↦
      if hL : k.1 < L then
        (-net.P_D ⟨k.1, hL⟩ - net.electricalPower ⟨k.1, by omega⟩ (fullAngles y)) /
          net.D ⟨k.1, by omega⟩
      else if _ : k.1 < L + G then
        fullSpeeds y ⟨k.1 - L, by omega⟩
      else
        let r : Fin G := ⟨k.1 - (L + G), by omega⟩
        (net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ (fullAngles y) -
          net.D ⟨L + r.1, by omega⟩ * fullSpeeds y r) / net.M r := rfl

private lemma fullField_apply_load (net : PowerNetwork L G)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) (i : Fin L) :
    (net.fullField y).ofLp ⟨i.1, by omega⟩ =
      (-net.P_D i - net.electricalPower ⟨i.1, by omega⟩ (fullAngles y)) /
        net.D ⟨i.1, by omega⟩ := by
  rw [fullField_def, toLp_ofLp_apply, dite_eq_left i.2]

private lemma fullField_apply_genAngle (net : PowerNetwork L G)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) (r : Fin G) :
    (net.fullField y).ofLp ⟨L + r.1, by omega⟩ = fullSpeeds y r := by
  have h1 : ¬ (L + r.1 < L) := by omega
  have h2 : L + r.1 < L + G := by omega
  rw [fullField_def, toLp_ofLp_apply, dite_eq_right h1, dite_eq_left h2]
  congr 1; ext; dsimp; omega

private lemma fullField_apply_genSpeed (net : PowerNetwork L G)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) (r : Fin G) :
    (net.fullField y).ofLp ⟨L + G + r.1, by omega⟩ =
      (net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ (fullAngles y) -
        net.D ⟨L + r.1, by omega⟩ * fullSpeeds y r) / net.M r := by
  have h1 : ¬ (L + G + r.1 < L) := by omega
  have h2 : ¬ (L + G + r.1 < L + G) := by omega
  rw [fullField_def, toLp_ofLp_apply, dite_eq_right h1, dite_eq_right h2]
  have hr : (⟨L + G + r.1 - (L + G), by omega⟩ : Fin G) = r := by ext; dsimp; omega
  have hidx : (⟨L + (⟨L + G + r.1 - (L + G), by omega⟩ : Fin G).1, by omega⟩ : Fin (L + G)) =
      ⟨L + r.1, by omega⟩ := by ext; dsimp; omega
  dsimp only
  rw [hr, hidx]

/-- An equilibrium angle vector `δs` with zero generator speeds is a zero of `fullField`. -/
theorem fullField_eq_zero_of_isEquilibrium (net : PowerNetwork L G) {δs : Fin (L + G) → ℝ}
    (heq : net.IsEquilibrium δs) :
    net.fullField ((EuclideanSpace.equiv (Fin (L + G + G)) ℝ).symm fun k ↦
      if hk : k.1 < L + G then δs ⟨k.1, hk⟩ else 0) = 0 := by
  let y₀ : EuclideanSpace ℝ (Fin (L + G + G)) :=
    (EuclideanSpace.equiv (Fin (L + G + G)) ℝ).symm fun k ↦
      if hk : k.1 < L + G then δs ⟨k.1, hk⟩ else 0
  have hang : fullAngles y₀ = δs := by
    ext i
    change ((EuclideanSpace.equiv (Fin (L + G + G)) ℝ).symm _).ofLp ⟨i.1, _⟩ = δs i
    rw [toLp_ofLp_apply, dite_eq_left i.2]
  have hspd : ∀ r : Fin G, fullSpeeds y₀ r = 0 := fun r ↦ by
    have hnot : ¬ (L + G + r.1 < L + G) := by omega
    change ((EuclideanSpace.equiv (Fin (L + G + G)) ℝ).symm _).ofLp ⟨L + G + r.1, _⟩ = 0
    rw [toLp_ofLp_apply, dite_eq_right hnot]
  refine euclideanSpace_ext fun k ↦ ?_
  change (net.fullField y₀).ofLp k = 0
  by_cases hL : k.1 < L
  · have hk : (⟨k.1, by omega⟩ : Fin (L + G + G)) = k := by ext; rfl
    have h := net.fullField_apply_load y₀ ⟨k.1, hL⟩
    rw [hk, hang, heq.1 ⟨k.1, hL⟩, zero_div] at h
    exact h
  · by_cases hLG : k.1 < L + G
    · have hk : (⟨L + (k.1 - L), by omega⟩ : Fin (L + G + G)) = k := by ext; dsimp; omega
      have h := net.fullField_apply_genAngle y₀ ⟨k.1 - L, by omega⟩
      rw [hk, hspd] at h
      exact h
    · have hk : (⟨L + G + (k.1 - (L + G)), by omega⟩ : Fin (L + G + G)) = k := by
        ext; dsimp; omega
      have h := net.fullField_apply_genSpeed y₀ ⟨k.1 - (L + G), by omega⟩
      rw [hk, hang, hspd, mul_zero, sub_zero, heq.2, zero_div] at h
      exact h

end PowerNetwork

end PowerModel

/-! ## 2. Shifted Relative Angle and Speed Coordinates -/

section RelCoords

/-- State dimension `(L + G - 1) + G` in shifted relative angle and speed coordinates. -/
def relCoordDim (L G : ℕ) : ℕ := (L + G - 1) + G

/-- Defining equality for `relCoordDim`. -/
theorem relCoordDim_def (L G : ℕ) : relCoordDim L G = (L + G - 1) + G := rfl

private noncomputable def projectRelLinear (L G : ℕ) (hG : 0 < G) :
    EuclideanSpace ℝ (Fin (L + G + G)) →L[ℝ] EuclideanSpace ℝ (Fin (relCoordDim L G)) :=
  let e := EuclideanSpace.equiv (Fin (relCoordDim L G)) ℝ
  let f : EuclideanSpace ℝ (Fin (L + G + G)) → Fin (relCoordDim L G) → ℝ := fun y k ↦
    if _ : k.1 < L + G - 1 then
      y.ofLp ⟨k.1, by omega⟩ - y.ofLp ⟨L + G - 1, by omega⟩
    else if _ : k.1 - (L + G - 1) < G - 1 then
      y.ofLp ⟨L + G + (k.1 - (L + G - 1)), by have := k.2; simp only [relCoordDim] at this; omega⟩ -
        y.ofLp ⟨L + G + (G - 1), by omega⟩
    else
      y.ofLp ⟨L + G + (G - 1), by omega⟩
  { toFun := fun y ↦ e.symm (f y)
    map_add' := fun y₁ y₂ ↦ by
      refine euclideanSpace_ext fun k ↦ ?_
      change f (y₁ + y₂) k = f y₁ k + f y₂ k
      dsimp [f]
      split_ifs
      · change (y₁.ofLp _ + y₂.ofLp _) - (y₁.ofLp _ + y₂.ofLp _) = _
        ring
      · change (y₁.ofLp _ + y₂.ofLp _) - (y₁.ofLp _ + y₂.ofLp _) = _
        ring
      · rfl
    map_smul' := fun c y ↦ by
      refine euclideanSpace_ext fun k ↦ ?_
      change f (c • y) k = c * f y k
      dsimp [f]
      split_ifs
      · change c * y.ofLp _ - c * y.ofLp _ = _
        ring
      · change c * y.ofLp _ - c * y.ofLp _ = _
        ring
      · rfl
    cont := continuous_euclideanSpace_symm fun k ↦ by
      dsimp [f]
      split_ifs
      · exact (continuous_euclideanSpace_coord _).sub (continuous_euclideanSpace_coord _)
      · exact (continuous_euclideanSpace_coord _).sub (continuous_euclideanSpace_coord _)
      · exact continuous_euclideanSpace_coord _ }

/-- Projection from full-node coordinates `(δ, ω)` to shifted relative coordinates `(δ̃, ω̃)`
with reference node `n = L + G - 1` and equilibrium shift `δs`. -/
noncomputable def projectRelCoords (L G : ℕ) (δs : Fin (L + G) → ℝ)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) : EuclideanSpace ℝ (Fin (relCoordDim L G)) :=
  (EuclideanSpace.equiv (Fin (relCoordDim L G)) ℝ).symm fun k ↦
    if _ : 0 < G then
      if _ : k.1 < L + G - 1 then
        (y.ofLp ⟨k.1, by omega⟩ - y.ofLp ⟨L + G - 1, by omega⟩) -
          (δs ⟨k.1, by omega⟩ - δs ⟨L + G - 1, by omega⟩)
      else if _ : k.1 - (L + G - 1) < G - 1 then
        y.ofLp ⟨L + G + (k.1 - (L + G - 1)), by
            have := k.2; simp only [relCoordDim] at this; omega⟩ -
          y.ofLp ⟨L + G + (G - 1), by omega⟩
      else
        y.ofLp ⟨L + G + (G - 1), by omega⟩
    else 0

private lemma projectRelCoords_eq_sub (L G : ℕ) (hG : 0 < G) (δs : Fin (L + G) → ℝ)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) :
    projectRelCoords L G δs y =
      projectRelLinear L G hG y -
        projectRelLinear L G hG ((EuclideanSpace.equiv (Fin (L + G + G)) ℝ).symm fun k ↦
          if hk : k.1 < L + G then δs ⟨k.1, hk⟩ else 0) := by
  let δsExt : EuclideanSpace ℝ (Fin (L + G + G)) :=
    (EuclideanSpace.equiv (Fin (L + G + G)) ℝ).symm fun k ↦
      if hk : k.1 < L + G then δs ⟨k.1, hk⟩ else 0
  refine euclideanSpace_ext fun k ↦ ?_
  change (projectRelCoords L G δs y).ofLp k =
    (projectRelLinear L G hG y).ofLp k - (projectRelLinear L G hG δsExt).ofLp k
  dsimp [projectRelCoords, projectRelLinear]
  change (if _ : 0 < G then _ else 0) = _
  rw [dite_eq_left hG]
  have hda_lt : ∀ (i : ℕ) (hi1 : i < L + G) (hi2 : i < L + G + G),
      δsExt.ofLp ⟨i, hi2⟩ = δs ⟨i, hi1⟩ := fun i hi1 hi2 ↦
    dite_eq_left hi1
  have hda_ge : ∀ (i : ℕ) (hi1 : ¬ i < L + G) (hi2 : i < L + G + G),
      δsExt.ofLp ⟨i, hi2⟩ = 0 := fun i hi1 hi2 ↦
    dite_eq_right hi1
  split_ifs with h1 h2
  · rw [hda_lt k.1 (by omega) (by omega), hda_lt (L + G - 1) (by omega) (by omega)]
  · have hlt2 : L + G + (k.1 - (L + G - 1)) < L + G + G := by
      have := k.2; simp only [relCoordDim] at this; omega
    rw [hda_ge (L + G + (k.1 - (L + G - 1))) (by omega) hlt2,
      hda_ge (L + G + (G - 1)) (by omega) (by omega), sub_zero, sub_zero]
  · rw [hda_ge (L + G + (G - 1)) (by omega) (by omega), sub_zero]

private lemma projectRelCoords_apply_angle {L G : ℕ} (hG : 0 < G) (δs : Fin (L + G) → ℝ)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) {i : ℕ} (hi : i < L + G - 1) :
    (projectRelCoords L G δs y).ofLp ⟨i, by simp only [relCoordDim]; omega⟩ =
      (y.ofLp ⟨i, by omega⟩ - y.ofLp ⟨L + G - 1, by omega⟩) -
        (δs ⟨i, by omega⟩ - δs ⟨L + G - 1, by omega⟩) := by
  dsimp [projectRelCoords]
  change (if _ : 0 < G then if _ : i < L + G - 1 then _ else _ else 0) = _
  rw [dite_eq_left hG, dite_eq_left hi]

private lemma projectRelCoords_apply_relSpeed {L G : ℕ} (hG : 0 < G) (δs : Fin (L + G) → ℝ)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) {r : ℕ} (hr : r < G - 1) :
    (projectRelCoords L G δs y).ofLp ⟨(L + G - 1) + r, by simp only [relCoordDim]; omega⟩ =
      y.ofLp ⟨L + G + r, by omega⟩ - y.ofLp ⟨L + G + (G - 1), by omega⟩ := by
  have h1 : ¬ ((L + G - 1) + r < L + G - 1) := by omega
  have h2 : (L + G - 1) + r - (L + G - 1) < G - 1 := by omega
  dsimp [projectRelCoords]
  change (if _ : 0 < G then if _ : (L + G - 1) + r < L + G - 1 then _
    else if _ : (L + G - 1) + r - (L + G - 1) < G - 1 then _ else _ else 0) = _
  rw [dite_eq_left hG, dite_eq_right h1, dite_eq_left h2]
  have hr' : (L + G - 1) + r - (L + G - 1) = r := by omega
  have hidx : (⟨L + G + ((L + G - 1) + r - (L + G - 1)), by omega⟩ : Fin (L + G + G)) =
      ⟨L + G + r, by omega⟩ := by ext; dsimp; exact congrArg (L + G + ·) hr'
  rw [hidx]

private lemma projectRelCoords_apply_refSpeed {L G : ℕ} (hG : 0 < G) (δs : Fin (L + G) → ℝ)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) :
    (projectRelCoords L G δs y).ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩ =
      y.ofLp ⟨L + G + (G - 1), by omega⟩ := by
  have h1 : ¬ ((L + G - 1) + (G - 1) < L + G - 1) := by omega
  have h2 : ¬ ((L + G - 1) + (G - 1) - (L + G - 1) < G - 1) := by omega
  dsimp [projectRelCoords]
  change (if _ : 0 < G then if _ : (L + G - 1) + (G - 1) < L + G - 1 then _
    else if _ : (L + G - 1) + (G - 1) - (L + G - 1) < G - 1 then _ else _ else 0) = _
  rw [dite_eq_left hG, dite_eq_right h1, dite_eq_right h2]

/-- Relative phase angle `δ̃_i` recovered from `x : EuclideanSpace ℝ (Fin (relCoordDim L G))`,
with `δ̃_{L+G-1} = 0`. -/
def relAngle {L G : ℕ} (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) (i : Fin (L + G)) : ℝ :=
  if _ : i.1 < L + G - 1 then
    x.ofLp ⟨i.1, by simp only [relCoordDim]; omega⟩
  else 0

/-- Defining equality for `relAngle`. -/
theorem relAngle_def {L G : ℕ} (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) (i : Fin (L + G)) :
    relAngle x i = if _ : i.1 < L + G - 1 then
      x.ofLp ⟨i.1, by simp only [relCoordDim]; omega⟩ else 0 := rfl

/-- Absolute generator speed `ω_r` recovered from `x : EuclideanSpace ℝ (Fin (relCoordDim L G))`. -/
def relSpeed {L G : ℕ} (hG : 0 < G) (x : EuclideanSpace ℝ (Fin (relCoordDim L G)))
    (r : Fin G) : ℝ :=
  if _ : r.1 < G - 1 then
    x.ofLp ⟨(L + G - 1) + r.1, by simp only [relCoordDim]; omega⟩ +
      x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩
  else
    x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩

/-- Defining equality for `relSpeed`. -/
theorem relSpeed_def {L G : ℕ} (hG : 0 < G) (x : EuclideanSpace ℝ (Fin (relCoordDim L G)))
    (r : Fin G) :
    relSpeed hG x r = if _ : r.1 < G - 1 then
      x.ofLp ⟨(L + G - 1) + r.1, by simp only [relCoordDim]; omega⟩ +
        x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩
    else
      x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩ := rfl

private lemma relAngle_projectRelCoords {L G : ℕ} (hG : 0 < G) (δs : Fin (L + G) → ℝ)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) (i : Fin (L + G)) :
    relAngle (projectRelCoords L G δs y) i + δs i =
      y.ofLp ⟨i.1, by omega⟩ + (δs ⟨L + G - 1, by omega⟩ - y.ofLp ⟨L + G - 1, by omega⟩) := by
  dsimp [relAngle]
  split_ifs with hi
  · rw [projectRelCoords_apply_angle hG δs y hi]; ring
  · have hieq : i = ⟨L + G - 1, by omega⟩ := by ext; dsimp; omega
    rw [hieq]; ring

private lemma relSpeed_projectRelCoords {L G : ℕ} (hG : 0 < G) (δs : Fin (L + G) → ℝ)
    (y : EuclideanSpace ℝ (Fin (L + G + G))) (r : Fin G) :
    relSpeed hG (projectRelCoords L G δs y) r = y.ofLp ⟨L + G + r.1, by omega⟩ := by
  dsimp [relSpeed]
  split_ifs with hr
  · rw [projectRelCoords_apply_relSpeed hG δs y hr, projectRelCoords_apply_refSpeed hG δs y]
    ring
  · have hreq : r.1 = G - 1 := by omega
    rw [projectRelCoords_apply_refSpeed hG δs y]
    have hidx : (⟨L + G + (G - 1), by omega⟩ : Fin (L + G + G)) = ⟨L + G + r.1, by omega⟩ := by
      ext; dsimp; exact congrArg (L + G + ·) hreq.symm
    rw [hidx]

namespace PowerNetwork

variable {L G : ℕ}

/-- Reduced ODE vector field in shifted relative angle and speed coordinates `(δ̃, ω̃)`. -/
noncomputable def relField (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) : EuclideanSpace ℝ (Fin (relCoordDim L G)) :=
  (EuclideanSpace.equiv (Fin (relCoordDim L G)) ℝ).symm fun k ↦
    if hG : 0 < G then
      let δ : Fin (L + G) → ℝ := fun i ↦ relAngle x i + δs i
      let ωref : ℝ := x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩
      let genAccel : Fin G → ℝ := fun r ↦
        (net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ δ -
          net.D ⟨L + r.1, by omega⟩ * relSpeed hG x r) / net.M r
      if _ : k.1 < L + G - 1 then
        if hL : k.1 < L then
          (-net.P_D ⟨k.1, hL⟩ - net.electricalPower ⟨k.1, by omega⟩ δ) /
            net.D ⟨k.1, by omega⟩ - ωref
        else
          x.ofLp ⟨(L + G - 1) + (k.1 - L), by simp only [relCoordDim]; omega⟩
      else
        let r : Fin G := ⟨k.1 - (L + G - 1), by have := k.2; simp only [relCoordDim] at this; omega⟩
        if _ : r.1 < G - 1 then genAccel r - genAccel ⟨G - 1, by omega⟩
        else genAccel ⟨G - 1, by omega⟩
    else 0

/-- Defining equality for `PowerNetwork.relField`. -/
theorem relField_def (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) :
    net.relField δs x = (EuclideanSpace.equiv (Fin (relCoordDim L G)) ℝ).symm fun k ↦
      if hG : 0 < G then
        let δ : Fin (L + G) → ℝ := fun i ↦ relAngle x i + δs i
        let ωref : ℝ := x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩
        let genAccel : Fin G → ℝ := fun r ↦
          (net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ δ -
            net.D ⟨L + r.1, by omega⟩ * relSpeed hG x r) / net.M r
        if _ : k.1 < L + G - 1 then
          if hL : k.1 < L then
            (-net.P_D ⟨k.1, hL⟩ - net.electricalPower ⟨k.1, by omega⟩ δ) /
              net.D ⟨k.1, by omega⟩ - ωref
          else
            x.ofLp ⟨(L + G - 1) + (k.1 - L), by simp only [relCoordDim]; omega⟩
        else
          let r : Fin G := ⟨k.1 - (L + G - 1), by
            have := k.2; simp only [relCoordDim] at this; omega⟩
          if _ : r.1 < G - 1 then genAccel r - genAccel ⟨G - 1, by omega⟩
          else genAccel ⟨G - 1, by omega⟩
      else 0 := rfl

/-- At an equilibrium `δs`, the origin `0` is a zero of `PowerNetwork.relField`. -/
theorem relField_zero_of_isEquilibrium (net : PowerNetwork L G) {δs : Fin (L + G) → ℝ}
    (heq : net.IsEquilibrium δs) : net.relField δs 0 = 0 := by
  refine euclideanSpace_ext fun k ↦ ?_
  change (net.relField δs 0).ofLp k = 0
  rw [relField_def, toLp_ofLp_apply]
  by_cases hG : 0 < G
  · rw [dite_eq_left hG]
    have hδ : (fun i ↦ relAngle (0 : EuclideanSpace ℝ (Fin (relCoordDim L G))) i + δs i) = δs := by
      ext i; simp [relAngle]
    have hsp : ∀ r : Fin G, relSpeed hG (0 : EuclideanSpace ℝ (Fin (relCoordDim L G))) r = 0 := by
      intro r; simp [relSpeed]
    by_cases hk : k.1 < L + G - 1
    · rw [dite_eq_left hk]
      by_cases hL : k.1 < L
      · rw [dite_eq_left hL]
        change ((-net.P_D ⟨k.1, hL⟩ - net.electricalPower ⟨k.1, _⟩ _) /
          net.D ⟨k.1, _⟩ - (0 : EuclideanSpace ℝ (Fin (relCoordDim L G))).ofLp _) = 0
        rw [hδ, heq.1 ⟨k.1, hL⟩, zero_div]
        simp
      · rw [dite_eq_right hL]; simp
    · rw [dite_eq_right hk]
      dsimp only
      split_ifs
      · simp only [hδ, hsp, mul_zero, heq.2, zero_div, sub_self]
      · simp only [hδ, hsp, mul_zero, sub_zero, heq.2, zero_div]
  · rw [dite_eq_right hG]

/-- Under uniform generator damping `D_{L+r} = λ M_r` (with `0 < G` and nonzero inertias `M_r`),
the speed components of `relField` cancel the reference-speed cross-term. -/
theorem relField_uniformDamping_formula (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    {lam : ℝ} (hG : 0 < G) (hM : ∀ r, net.M r ≠ 0) (hdamp : net.HasUniformDamping lam)
    (x : EuclideanSpace ℝ (Fin (relCoordDim L G))) :
    (∀ r : Fin G, (hr : r.1 < G - 1) →
      (net.relField δs x).ofLp ⟨(L + G - 1) + r.1, by simp only [relCoordDim]; omega⟩ =
        (net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ (fun i ↦ relAngle x i + δs i)) /
          net.M r -
        (net.P_M ⟨G - 1, by omega⟩ -
          net.electricalPower ⟨L + (G - 1), by omega⟩ (fun i ↦ relAngle x i + δs i)) /
          net.M ⟨G - 1, by omega⟩ -
        lam * x.ofLp ⟨(L + G - 1) + r.1, by simp only [relCoordDim]; omega⟩) ∧
    ((net.relField δs x).ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩ =
      (net.P_M ⟨G - 1, by omega⟩ -
        net.electricalPower ⟨L + (G - 1), by omega⟩ (fun i ↦ relAngle x i + δs i)) /
        net.M ⟨G - 1, by omega⟩ -
      lam * x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩) := by
  have hnot : ∀ r : ℕ, ¬ ((L + G - 1) + r < L + G - 1) := fun _ ↦ by omega
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [relField_def, toLp_ofLp_apply, dite_eq_left hG, dite_eq_right (hnot r.1)]
    have hrval : ((L + G - 1) + r.1 - (L + G - 1)) < G - 1 := by omega
    rw [dite_eq_left hrval]
    have hre : (⟨(L + G - 1) + r.1 - (L + G - 1), by omega⟩ : Fin G) = r := by ext; dsimp; omega
    have hsp_r : relSpeed hG x r =
        x.ofLp ⟨(L + G - 1) + r.1, by simp only [relCoordDim]; omega⟩ +
          x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩ := by
      simp [relSpeed, dite_eq_left hr]
    have hsp_ref : relSpeed hG x ⟨G - 1, by omega⟩ =
        x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩ := by
      simp [relSpeed]
    dsimp only
    have hM_r : net.M ⟨(L + G - 1) + r.1 - (L + G - 1), by omega⟩ = net.M r := congrArg net.M hre
    have hP_r : net.P_M ⟨(L + G - 1) + r.1 - (L + G - 1), by omega⟩ = net.P_M r :=
      congrArg net.P_M hre
    have hsp_eq : relSpeed hG x ⟨(L + G - 1) + r.1 - (L + G - 1), by omega⟩ = relSpeed hG x r :=
      congrArg (relSpeed hG x) hre
    have hLidx : (⟨L + (⟨(L + G - 1) + r.1 - (L + G - 1), by omega⟩ : Fin G).1, by omega⟩ :
        Fin (L + G)) = ⟨L + r.1, by omega⟩ := by ext; dsimp; omega
    rw [hM_r, hP_r, hsp_eq, hLidx, hsp_r, hsp_ref, hdamp r, hdamp ⟨G - 1, by omega⟩]
    have hm1 : net.M r ≠ 0 := hM r
    have hm2 : net.M ⟨G - 1, by omega⟩ ≠ 0 := hM ⟨G - 1, by omega⟩
    field_simp [hm1, hm2]
    ring
  · rw [relField_def, toLp_ofLp_apply, dite_eq_left hG, dite_eq_right (hnot (G - 1))]
    have hdiff : ¬ (((L + G - 1) + (G - 1) - (L + G - 1)) < G - 1) := by omega
    rw [dite_eq_right hdiff]
    have hsp_ref : relSpeed hG x ⟨G - 1, by omega⟩ =
        x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩ := by
      simp [relSpeed]
    dsimp only
    rw [hsp_ref, hdamp ⟨G - 1, by omega⟩]
    have hm2 : net.M ⟨G - 1, by omega⟩ ≠ 0 := hM ⟨G - 1, by omega⟩
    field_simp [hm2]

/-- Every global forward ODE solution of `fullField` projects under `projectRelCoords` to a
global forward ODE solution of `relField`. -/
theorem full_ode_to_rel_ode (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ) (hG : 0 < G)
    {y₀ : EuclideanSpace ℝ (Fin (L + G + G))} {y : ℝ → EuclideanSpace ℝ (Fin (L + G + G))}
    (hy : ODE.IsGlobalForwardODESol net.fullField Set.univ y₀ y) :
    ODE.IsGlobalForwardODESol (net.relField δs) Set.univ
      (projectRelCoords L G δs y₀) (fun t ↦ projectRelCoords L G δs (y t)) := by
  refine ⟨by dsimp; rw [hy.apply_zero], fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
  have hderiv : HasDerivWithinAt (fun u ↦ projectRelCoords L G δs (y u))
      (projectRelLinear L G hG (net.fullField (y t))) (Set.Ici 0) t := by
    have hlin := (projectRelLinear L G hG).hasFDerivAt.comp_hasDerivWithinAt t
      (hy.hasDerivWithinAt ht)
    have hsub := hlin.sub_const (projectRelLinear L G hG
      ((EuclideanSpace.equiv (Fin (L + G + G)) ℝ).symm fun k ↦
        if hk : k.1 < L + G then δs ⟨k.1, hk⟩ else 0))
    simpa only [Function.comp_def, projectRelCoords_eq_sub L G hG δs] using hsub
  convert hderiv using 1
  let x := projectRelCoords L G δs (y t)
  have hpow : ∀ i : Fin (L + G),
      net.electricalPower i (fun j ↦ relAngle x j + δs j) =
        net.electricalPower i (fullAngles (y t)) := fun i ↦ by
    have hshift : (fun j ↦ relAngle x j + δs j) =
        fun j ↦ fullAngles (y t) j +
          (δs ⟨L + G - 1, by omega⟩ - (y t).ofLp ⟨L + G - 1, by omega⟩) := by
      ext j; exact relAngle_projectRelCoords hG δs (y t) j
    rw [hshift]
    exact net.electricalPower_add_const i (fullAngles (y t)) _
  have href_spd : x.ofLp ⟨(L + G - 1) + (G - 1), by simp only [relCoordDim]; omega⟩ =
      fullSpeeds (y t) ⟨G - 1, by omega⟩ :=
    projectRelCoords_apply_refSpeed hG δs (y t)
  have hsp : ∀ r : Fin G, relSpeed hG x r = fullSpeeds (y t) r := fun r ↦
    relSpeed_projectRelCoords hG δs (y t) r
  refine euclideanSpace_ext fun k ↦ ?_
  change (net.relField δs x).ofLp k = (projectRelLinear L G hG (net.fullField (y t))).ofLp k
  rw [relField_def]
  dsimp [projectRelLinear]
  change (if hG' : 0 < G then _ else 0) = _
  rw [dite_eq_left hG]
  by_cases hk : k.1 < L + G - 1
  · rw [dite_eq_left hk, dite_eq_left hk]
    have hfn := net.fullField_apply_genAngle (y t) ⟨G - 1, by omega⟩
    have hn_eq : (⟨L + (G - 1), by omega⟩ : Fin (L + G + G)) = ⟨L + G - 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hn_eq] at hfn
    by_cases hL : k.1 < L
    · rw [dite_eq_left hL]
      have hfi := net.fullField_apply_load (y t) ⟨k.1, hL⟩
      rw [hfi, hfn, hpow ⟨k.1, by omega⟩, href_spd]
    · rw [dite_eq_right hL]
      let r : Fin G := ⟨k.1 - L, by omega⟩
      have hfi := net.fullField_apply_genAngle (y t) r
      have hk_eq : (⟨L + r.1, by omega⟩ : Fin (L + G + G)) = ⟨k.1, by omega⟩ := by
        ext; dsimp [r]; omega
      rw [hk_eq] at hfi
      rw [hfi, hfn]
      change x.ofLp ⟨(L + G - 1) + (k.1 - L), _⟩ =
        fullSpeeds (y t) r - fullSpeeds (y t) ⟨G - 1, by omega⟩
      exact projectRelCoords_apply_relSpeed hG δs (y t) (r := k.1 - L) (by omega)
  · rw [dite_eq_right hk, dite_eq_right hk]
    have hlt_G : k.1 - (L + G - 1) < G := by
      have := k.2; simp only [relCoordDim] at this; omega
    let r : Fin G := ⟨k.1 - (L + G - 1), hlt_G⟩
    by_cases hr : r.1 < G - 1
    · have hr' : k.1 - (L + G - 1) < G - 1 := hr
      rw [dite_eq_left hr, ite_eq_left hr']
      have hf1 := net.fullField_apply_genSpeed (y t) r
      have hf2 := net.fullField_apply_genSpeed (y t) ⟨G - 1, by omega⟩
      have heq1 : (⟨L + G + (k.1 - (L + G - 1)), by omega⟩ : Fin (L + G + G)) =
          ⟨L + G + r.1, by omega⟩ := by ext; rfl
      rw [heq1, hf1, hf2]
      change _ = (net.P_M r - net.electricalPower ⟨L + r.1, by omega⟩ (fullAngles (y t)) -
        net.D ⟨L + r.1, by omega⟩ * fullSpeeds (y t) r) / net.M r - _
      rw [hpow ⟨L + r.1, by omega⟩, hpow ⟨L + (G - 1), by omega⟩, hsp r, hsp ⟨G - 1, by omega⟩]
    · have hr' : ¬ (k.1 - (L + G - 1) < G - 1) := hr
      rw [dite_eq_right hr, ite_eq_right hr']
      have hf2 := net.fullField_apply_genSpeed (y t) ⟨G - 1, by omega⟩
      rw [hf2, hpow ⟨L + (G - 1), by omega⟩, hsp ⟨G - 1, by omega⟩]

/-- Smoothness (`ContDiff ℝ 1`) of `PowerNetwork.relField`. -/
theorem contDiff_relField (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ) :
    ContDiff ℝ 1 (net.relField δs) := by
  have hcoord : ∀ k : Fin (relCoordDim L G),
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (relCoordDim L G)) ↦ x.ofLp k) := fun k ↦
    (ContinuousLinearMap.contDiff (EuclideanSpace.proj k :
      EuclideanSpace ℝ (Fin (relCoordDim L G)) →L[ℝ] ℝ))
  have hrelAng : ∀ i : Fin (L + G),
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (relCoordDim L G)) ↦ relAngle x i) := fun i ↦ by
    dsimp [relAngle]
    split_ifs
    · exact hcoord _
    · exact contDiff_const
  have hpow : ∀ i : Fin (L + G),
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (relCoordDim L G)) ↦
        net.electricalPower i (fun j ↦ relAngle x j + δs j)) := fun i ↦ by
    simp only [electricalPower_def]
    refine contDiff_const.add (ContDiff.sum fun j _ ↦ ?_)
    exact contDiff_const.mul (Real.contDiff_cos.comp
      (((hrelAng i).add contDiff_const).sub ((hrelAng j).add contDiff_const) |>.sub contDiff_const))
  refine (EuclideanSpace.equiv (Fin (relCoordDim L G)) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun k ↦ ?_)
  dsimp only
  split_ifs with hG hk hL hr
  · exact ((contDiff_const.sub (hpow _)).div_const _).sub (hcoord _)
  · exact hcoord _
  · have hrelSpd : ∀ r : Fin G,
        ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (relCoordDim L G)) ↦
          relSpeed hG x r) := fun r ↦ by
      dsimp [relSpeed]
      split_ifs
      · exact (hcoord _).add (hcoord _)
      · exact hcoord _
    refine ((contDiff_const.sub (hpow _) |>.sub (contDiff_const.mul (hrelSpd _))).div_const _).sub
      ((contDiff_const.sub (hpow _) |>.sub (contDiff_const.mul (hrelSpd _))).div_const _)
  · have hrelSpd : ∀ r : Fin G,
        ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (relCoordDim L G)) ↦
          relSpeed hG x r) := fun r ↦ by
      dsimp [relSpeed]
      split_ifs
      · exact (hcoord _).add (hcoord _)
      · exact hcoord _
    exact (contDiff_const.sub (hpow _) |>.sub (contDiff_const.mul (hrelSpd _))).div_const _
  · exact contDiff_const

/-- Continuity of `PowerNetwork.relField`. -/
theorem continuous_relField (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ) :
    Continuous (net.relField δs) :=
  (contDiff_relField net δs).continuous

/-- Local Lipschitz regularity of `PowerNetwork.relField` on any domain `X`. -/
theorem locallyLipschitzOn_relField (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin (relCoordDim L G)))) :
    LocallyLipschitzOn X (net.relField δs) :=
  (contDiff_relField net δs).locallyLipschitz.locallyLipschitzOn

end PowerNetwork

end RelCoords

end Papers.arxiv_1503_07541
