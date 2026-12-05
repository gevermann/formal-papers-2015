module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karina Gulyaeva, Sergei Kalmykov, Elena
   Prilepkina, "Extremal decomposition problems in the Euclidean space", arXiv:1511.01662v1,
   https://arxiv.org/abs/1511.01662. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Definitions and Variational Framework for Spatial Extremal Decomposition

Foundational geometric and potential-theoretic definitions for extremal decomposition problems and
generalized reduced moduli in $\mathbb{R}^n$ ($n \ge 3$), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1511_01662.unitSphereArea`, `Papers.arxiv_1511_01662.fundamentalConst`:
  unit sphere area $\omega_{n-1}$ and Newtonian constant $\lambda_n = ((n - 2)\omega_{n-1})^{-1}$.
* `Papers.arxiv_1511_01662.IsBoundedDomain`, `Papers.arxiv_1511_01662.boundaryArea`:
  bounded connected nonempty open sets $D \subset \mathbb{R}^n$ and area $\mu_{n-1}(\partial D)$.
* `Papers.arxiv_1511_01662.IsRobinFunction`,
  `Papers.arxiv_1511_01662.isRobinFunction_frontier_of_harmonicOnNhd`,
  `Papers.arxiv_1511_01662.IsWeakRobinPair`, `Papers.arxiv_1511_01662.HasRobinRadius`,
  `Papers.arxiv_1511_01662.IsAdmissiblePair`, `Papers.arxiv_1511_01662.robinFunction`,
  `Papers.arxiv_1511_01662.robinRadius`, `Papers.arxiv_1511_01662.harmonicRadius`: weak Sobolev
  Robin functions $g_\Gamma(\cdot, z_0, D)$ and Robin/harmonic radii.
* `Papers.arxiv_1511_01662.IsValidPoleConfig`, `Papers.arxiv_1511_01662.potentialFun`,
  `Papers.arxiv_1511_01662.expansionConst`, `Papers.arxiv_1511_01662.puncturedDomain`,
  `Papers.arxiv_1511_01662.dirichletIntegral`, `Papers.arxiv_1511_01662.reducedModulus`,
  `Papers.arxiv_1511_01662.IsAdmissibleFunc`,
  `Papers.arxiv_1511_01662.IsLocallyLipOffFiniteAdmissible`: multipole potentials, reduced moduli,
  and Sobolev/locally-Lipschitz admissibility with finite-set removability in dimension $n \ge 3$.

## Source correspondence

* Section 1 (Eqs. (1)–(5)) and Section 2 (definition of $M(D, \Gamma, Z, \Delta)$) of
  `arXiv:1511.01662v1`.

## Formalization notes

In Eq. (3), writing the regular constant $c$ of $g_\Gamma(z, z_0, D)$ as
$-\lambda_n r(D, z_0, \Gamma)^{2-n}$ ($r > 0$) requires $c < 0$; while true for
$\Gamma = \partial D$, for proper $\Gamma \subsetneq \partial D$ ($n \ge 3$) one can have $c \ge 0$,
distinguished here by `IsWeakRobinPair` versus `IsAdmissiblePair`.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Dimensional constants -/

/-- Surface area $\omega_{n-1} = 2\pi^{n/2} / \Gamma(n/2)$ of the unit sphere in $\mathbb{R}^n$. -/
def unitSphereArea (n : ℕ) : ℝ := 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)

theorem unitSphereArea_def (n : ℕ) :
    unitSphereArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by rfl

@[simp, grind =]
theorem unitSphereArea_zero : unitSphereArea 0 = 0 := by simp [unitSphereArea, Real.Gamma_zero]

/-- For $n \ge 1$, the unit sphere area $\omega_{n-1}$ is strictly positive. -/
theorem unitSphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < unitSphereArea n := by
  rw [unitSphereArea_def]
  have hG : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

theorem unitSphereArea_nonneg (n : ℕ) : 0 ≤ unitSphereArea n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  exact (unitSphereArea_pos hn).le

/-- The $(n - 1)$-dimensional Hausdorff measure of the unit sphere in $\mathbb{R}^n$. -/
theorem euclideanHausdorffMeasure_unitSphere (n : ℕ) :
    μHE[n - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ENNReal.ofReal (unitSphereArea n) := by
  simpa [finrank_euclideanSpace_fin, unitSphereArea_def] using
    (TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := EuclideanSpace ℝ (Fin n)))

theorem unitSphereArea_eq_hausdorff (n : ℕ) :
    unitSphereArea n =
      (μHE[n - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  rw [euclideanHausdorffMeasure_unitSphere, ENNReal.toReal_ofReal (unitSphereArea_nonneg n)]

/-- Relation $\omega_{n-1} = n |B(0, 1)|$ between unit sphere area and unit ball volume. -/
theorem unitSphereArea_eq_mul_volume_unitBall (n : ℕ) :
    unitSphereArea n =
      (n : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin] at h
  rw [unitSphereArea_eq_hausdorff, h, ENNReal.toReal_mul, ENNReal.toReal_natCast, Measure.real_def]

/-- Scaling formula for the $(n - 1)$-dimensional Hausdorff measure of a sphere of radius
$r > 0$. -/
theorem euclideanHausdorffMeasure_sphere_eq_ofReal (n : ℕ)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    μHE[n - 1] (Metric.sphere c r) = ENNReal.ofReal (unitSphereArea n * r ^ (n - 1)) := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere (E := EuclideanSpace ℝ (Fin n)) c hr
  have h0 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin, euclideanHausdorffMeasure_unitSphere] at h0
  rw [finrank_euclideanSpace_fin, ← h0, ← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (unitSphereArea_nonneg n)] at h
  exact h

theorem euclideanHausdorffMeasure_sphere_lt_top (n : ℕ)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    μHE[n - 1] (Metric.sphere c r) < ⊤ :=
  euclideanHausdorffMeasure_sphere_eq_ofReal n c hr ▸ ENNReal.ofReal_lt_top

theorem measure_sphere_eq_zero {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    MeasureTheory.volume (Metric.sphere c r) = 0 :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume c r

@[simp, grind =]
theorem unitSphereArea_three : unitSphereArea 3 = 4 * Real.pi := by
  have hvol : MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]; exact ENNReal.toReal_ofReal (by positivity)
  rw [unitSphereArea_eq_mul_volume_unitBall 3, hvol]; ring

/-- Fundamental-solution normalization constant $\lambda_n = ((n - 2)\omega_{n-1})^{-1}$. -/
def fundamentalConst (n : ℕ) : ℝ := (((n : ℝ) - 2) * unitSphereArea n)⁻¹

theorem fundamentalConst_def (n : ℕ) :
    fundamentalConst n = (((n : ℝ) - 2) * unitSphereArea n)⁻¹ := by rfl

/-- For $n \ge 3$, the fundamental constant $\lambda_n$ is strictly positive. -/
theorem fundamentalConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < fundamentalConst n := by
  rw [fundamentalConst_def]
  have hsub : 0 < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
  exact inv_pos.mpr (mul_pos hsub (unitSphereArea_pos (by omega)))

theorem fundamentalConst_ne_zero {n : ℕ} (hn : 3 ≤ n) : fundamentalConst n ≠ 0 :=
  (fundamentalConst_pos hn).ne'

theorem sub_two_mul_unitSphereArea_mul_fundamentalConst {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 2) * unitSphereArea n * fundamentalConst n = 1 := by
  rw [fundamentalConst_def]
  have hsub : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 2 by omega))
  exact mul_inv_cancel₀ (mul_ne_zero hsub (unitSphereArea_pos (by omega)).ne')

theorem two_sub_mul_fundamentalConst_mul_unitSphereArea {n : ℕ} (hn : 3 ≤ n) :
    (2 - (n : ℝ)) * fundamentalConst n * unitSphereArea n = -1 := by
  linarith [sub_two_mul_unitSphereArea_mul_fundamentalConst hn]

@[simp, grind =]
theorem fundamentalConst_three : fundamentalConst 3 = (4 * Real.pi)⁻¹ := by
  rw [fundamentalConst_def, unitSphereArea_three]; norm_num

/-- Connection between `TauCeti.newtonianKernel` and `fundamentalConst`. -/
theorem newtonianKernel_eq_fundamentalConst_mul (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.newtonianKernel n x = fundamentalConst n * ‖x‖ ^ (2 - (n : ℝ)) := by
  rw [TauCeti.newtonianKernel_def, fundamentalConst_def, unitSphereArea_eq_mul_volume_unitBall]
  ring_nf

/-! ### 2. Bounded domains and boundary area -/

section Domain

variable {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}

/-- A subset $D \subset \mathbb{R}^n$ is a bounded domain if it is open, nonempty, preconnected,
and bounded. -/
def IsBoundedDomain (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen D ∧ D.Nonempty ∧ IsPreconnected D ∧ Bornology.IsBounded D
@[simp, grind =]
theorem isBoundedDomain_iff :
    IsBoundedDomain D ↔ IsOpen D ∧ D.Nonempty ∧ IsPreconnected D ∧ Bornology.IsBounded D := by rfl
theorem IsBoundedDomain.isOpen (h : IsBoundedDomain D) : IsOpen D := h.1
theorem IsBoundedDomain.nonempty (h : IsBoundedDomain D) : D.Nonempty := h.2.1
theorem IsBoundedDomain.isPreconnected (h : IsBoundedDomain D) : IsPreconnected D := h.2.2.1
theorem IsBoundedDomain.isBounded (h : IsBoundedDomain D) : Bornology.IsBounded D := h.2.2.2
theorem IsBoundedDomain.isConnected (h : IsBoundedDomain D) : IsConnected D :=
  ⟨h.nonempty, h.isPreconnected⟩
theorem IsBoundedDomain.isCompact_closure (h : IsBoundedDomain D) : IsCompact (closure D) :=
  h.isBounded.isCompact_closure
theorem IsBoundedDomain.isCompact_frontier (h : IsBoundedDomain D) : IsCompact (frontier D) :=
  h.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
theorem IsBoundedDomain.measure_lt_top (h : IsBoundedDomain D) : MeasureTheory.volume D < ⊤ :=
  h.isBounded.measure_lt_top

/-- In dimension $n \ge 1$, the boundary $\partial D$ of a bounded domain is nonempty. -/
theorem IsBoundedDomain.frontier_nonempty (hn : 1 ≤ n) (h : IsBoundedDomain D) :
    (frontier D).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hempty
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hempty)) with rfl | rfl
  · exact Set.not_nonempty_empty h.nonempty
  · obtain ⟨R, hR⟩ := h.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
    have hv_mem := hR (Set.mem_univ (EuclideanSpace.single ⟨0, hn⟩ (max R 1)))
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right R 1))] at hv_mem
    exact not_le_of_gt hv_mem (le_max_left R 1)

theorem isBoundedDomain_ball (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsBoundedDomain (Metric.ball c r) :=
  ⟨Metric.isOpen_ball, Metric.nonempty_ball.mpr hr, (convex_ball c r).isPreconnected,
    Metric.isBounded_ball⟩

/-- The $(n - 1)$-dimensional Hausdorff area $\mu_{n-1}(\partial D)$ of the boundary of $D$. -/
def boundaryArea (D : Set (EuclideanSpace ℝ (Fin n))) : ℝ := (μHE[n - 1] (frontier D)).toReal
theorem boundaryArea_def (D : Set (EuclideanSpace ℝ (Fin n))) :
    boundaryArea D = (μHE[n - 1] (frontier D)).toReal := by rfl
theorem boundaryArea_nonneg (D : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ boundaryArea D :=
  ENNReal.toReal_nonneg
theorem boundaryArea_ball (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    boundaryArea (Metric.ball c r) = unitSphereArea n * r ^ (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [boundaryArea_def, frontier_ball c hr.ne', euclideanHausdorffMeasure_sphere_eq_ofReal n c hr,
    ENNReal.toReal_ofReal (mul_nonneg (unitSphereArea_nonneg n) (pow_nonneg hr.le _))]
theorem boundaryArea_unitBall (hn : 1 ≤ n) :
    boundaryArea (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = unitSphereArea n := by
  rw [boundaryArea_ball hn 0 zero_lt_one, one_pow, mul_one]

end Domain

/-! ### 3. Weak Robin functions and admissible domain-boundary pairs -/

section Robin

variable {n : ℕ} {D Γ : Set (EuclideanSpace ℝ (Fin n))} {z₀ : EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}

/-- Weak Sobolev formulation of the Robin function $g_\Gamma(\cdot, z_0, D)$ on a bounded domain
$D \subset \mathbb{R}^n$ with closed Dirichlet boundary portion $\Gamma \subseteq \partial D$,
pole $z_0 \in D$, and regular constant $c \in \mathbb{R}$. -/
def IsRobinFunction (D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z₀ : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) : Prop :=
  ∃ hD : IsBoundedDomain D, Γ ⊆ frontier D ∧ IsClosed Γ ∧ z₀ ∈ D ∧
    InnerProductSpace.HarmonicOnNhd g (D \ {z₀}) ∧ ContinuousOn g (closure D \ {z₀}) ∧
    (∀ z ∈ Γ, g z = 0) ∧
    Filter.Tendsto (fun z ↦ g z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)))
      (nhdsWithin z₀ {z₀}ᶜ) (nhds c) ∧
    (∀ r > 0, MeasureTheory.IntegrableOn (fun z ↦ ‖∇ g z‖ ^ 2) (D \ Metric.ball z₀ r)
      MeasureTheory.volume) ∧
    (Γ.Nonempty → ∀ r > 0, ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨D, hD.isOpen⟩ 2,
      ∀ φ₀ : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn φ₀ (closure D) →
        TauCeti.W1p.value φ =ᵐ[MeasureTheory.volume.restrict D] φ₀ →
        (∀ z ∈ Γ, φ₀ z = 0) → (∀ z ∈ Metric.closedBall z₀ r, φ₀ z = 0) →
        ∫ z in D \ Metric.ball z₀ r, ⟪∇ g z, TauCeti.W1p.gradient φ z⟫_ℝ = 0) ∧
    (Γ = ∅ → 0 < boundaryArea D ∧ μHE[n - 1] (frontier D) < ⊤ ∧
      ∀ r > 0, ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨D, hD.isOpen⟩ 2,
      ∀ φ₀ : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn φ₀ (closure D) →
        TauCeti.W1p.value φ =ᵐ[MeasureTheory.volume.restrict D] φ₀ →
        (∀ z ∈ Metric.closedBall z₀ r, φ₀ z = 0) →
        ∫ z in D \ Metric.ball z₀ r, ⟪∇ g z, TauCeti.W1p.gradient φ z⟫_ℝ =
          -(boundaryArea D)⁻¹ * ∫ z in frontier D, φ₀ z ∂μHE[n - 1])

@[simp, grind =]
theorem isRobinFunction_iff : IsRobinFunction D Γ z₀ g c ↔
    ∃ hD : IsBoundedDomain D, Γ ⊆ frontier D ∧ IsClosed Γ ∧ z₀ ∈ D ∧
      InnerProductSpace.HarmonicOnNhd g (D \ {z₀}) ∧ ContinuousOn g (closure D \ {z₀}) ∧
      (∀ z ∈ Γ, g z = 0) ∧
      Filter.Tendsto (fun z ↦ g z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)))
        (nhdsWithin z₀ {z₀}ᶜ) (nhds c) ∧
      (∀ r > 0, MeasureTheory.IntegrableOn (fun z ↦ ‖∇ g z‖ ^ 2) (D \ Metric.ball z₀ r)
        MeasureTheory.volume) ∧
      (Γ.Nonempty → ∀ r > 0, ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨D, hD.isOpen⟩ 2,
        ∀ φ₀ : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn φ₀ (closure D) →
          TauCeti.W1p.value φ =ᵐ[MeasureTheory.volume.restrict D] φ₀ →
          (∀ z ∈ Γ, φ₀ z = 0) → (∀ z ∈ Metric.closedBall z₀ r, φ₀ z = 0) →
          ∫ z in D \ Metric.ball z₀ r, ⟪∇ g z, TauCeti.W1p.gradient φ z⟫_ℝ = 0) ∧
      (Γ = ∅ → 0 < boundaryArea D ∧ μHE[n - 1] (frontier D) < ⊤ ∧
        ∀ r > 0, ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨D, hD.isOpen⟩ 2,
        ∀ φ₀ : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn φ₀ (closure D) →
          TauCeti.W1p.value φ =ᵐ[MeasureTheory.volume.restrict D] φ₀ →
          (∀ z ∈ Metric.closedBall z₀ r, φ₀ z = 0) →
          ∫ z in D \ Metric.ball z₀ r, ⟪∇ g z, TauCeti.W1p.gradient φ z⟫_ℝ =
            -(boundaryArea D)⁻¹ * ∫ z in frontier D, φ₀ z ∂μHE[n - 1]) := by rfl

theorem IsRobinFunction.isBoundedDomain (h : IsRobinFunction D Γ z₀ g c) : IsBoundedDomain D := h.1
theorem IsRobinFunction.subset_frontier (h : IsRobinFunction D Γ z₀ g c) : Γ ⊆ frontier D := h.2.1
theorem IsRobinFunction.isClosed (h : IsRobinFunction D Γ z₀ g c) : IsClosed Γ := h.2.2.1
theorem IsRobinFunction.mem (h : IsRobinFunction D Γ z₀ g c) : z₀ ∈ D := h.2.2.2.1
theorem IsRobinFunction.harmonicOnNhd (h : IsRobinFunction D Γ z₀ g c) :
    InnerProductSpace.HarmonicOnNhd g (D \ {z₀}) := h.2.2.2.2.1
theorem IsRobinFunction.contDiffOn (h : IsRobinFunction D Γ z₀ g c) :
    ContDiffOn ℝ 2 g (D \ {z₀}) := fun x hx ↦ (h.harmonicOnNhd x hx).1.contDiffWithinAt
theorem IsRobinFunction.continuousOn (h : IsRobinFunction D Γ z₀ g c) :
    ContinuousOn g (closure D \ {z₀}) := h.2.2.2.2.2.1
theorem IsRobinFunction.eq_zero_on (h : IsRobinFunction D Γ z₀ g c) : ∀ z ∈ Γ, g z = 0 :=
  h.2.2.2.2.2.2.1
theorem IsRobinFunction.tendsto_sub (h : IsRobinFunction D Γ z₀ g c) :
    Filter.Tendsto (fun z ↦ g z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)))
      (nhdsWithin z₀ {z₀}ᶜ) (nhds c) := h.2.2.2.2.2.2.2.1
theorem IsRobinFunction.integrableOn_norm_gradient_sq_sdiff_ball
    (h : IsRobinFunction D Γ z₀ g c) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun z ↦ ‖∇ g z‖ ^ 2) (D \ Metric.ball z₀ r)
      MeasureTheory.volume := h.2.2.2.2.2.2.2.2.1 r hr
theorem IsRobinFunction.integrableOn_norm_gradient_sq_sdiff_closedBall
    (h : IsRobinFunction D Γ z₀ g c) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun z ↦ ‖∇ g z‖ ^ 2) (D \ Metric.closedBall z₀ r)
      MeasureTheory.volume :=
  (h.integrableOn_norm_gradient_sq_sdiff_ball hr).mono_set
    (fun _ hx ↦ ⟨hx.1, fun hb ↦ hx.2 (Metric.ball_subset_closedBall hb)⟩)
theorem IsRobinFunction.integral_inner_gradient_eq_zero (h : IsRobinFunction D Γ z₀ g c)
    (hΓ : Γ.Nonempty) {r : ℝ} (hr : 0 < r)
    (φ : TauCeti.W1p MeasureTheory.volume ⟨D, h.isBoundedDomain.isOpen⟩ 2)
    {φ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₀_cont : ContinuousOn φ₀ (closure D))
    (hφ_val : TauCeti.W1p.value φ =ᵐ[MeasureTheory.volume.restrict D] φ₀)
    (hφ₀_dir : ∀ z ∈ Γ, φ₀ z = 0) (hφ₀_pole : ∀ z ∈ Metric.closedBall z₀ r, φ₀ z = 0) :
    ∫ z in D \ Metric.ball z₀ r, ⟪∇ g z, TauCeti.W1p.gradient φ z⟫_ℝ = 0 :=
  h.2.2.2.2.2.2.2.2.2.1 hΓ r hr φ φ₀ hφ₀_cont hφ_val hφ₀_dir hφ₀_pole
theorem IsRobinFunction.boundaryArea_pos_of_empty (h : IsRobinFunction D Γ z₀ g c)
    (hΓ : Γ = ∅) : 0 < boundaryArea D := (h.2.2.2.2.2.2.2.2.2.2 hΓ).1
theorem IsRobinFunction.hausdorff_frontier_lt_top_of_empty (h : IsRobinFunction D Γ z₀ g c)
    (hΓ : Γ = ∅) : μHE[n - 1] (frontier D) < ⊤ := (h.2.2.2.2.2.2.2.2.2.2 hΓ).2.1
theorem IsRobinFunction.integral_inner_gradient_eq_of_empty (h : IsRobinFunction D Γ z₀ g c)
    (hΓ : Γ = ∅) {r : ℝ} (hr : 0 < r)
    (φ : TauCeti.W1p MeasureTheory.volume ⟨D, h.isBoundedDomain.isOpen⟩ 2)
    {φ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₀_cont : ContinuousOn φ₀ (closure D))
    (hφ_val : TauCeti.W1p.value φ =ᵐ[MeasureTheory.volume.restrict D] φ₀)
    (hφ₀_pole : ∀ z ∈ Metric.closedBall z₀ r, φ₀ z = 0) :
    ∫ z in D \ Metric.ball z₀ r, ⟪∇ g z, TauCeti.W1p.gradient φ z⟫_ℝ =
      -(boundaryArea D)⁻¹ * ∫ z in frontier D, φ₀ z ∂μHE[n - 1] :=
  (h.2.2.2.2.2.2.2.2.2.2 hΓ).2.2 r hr φ φ₀ hφ₀_cont hφ_val hφ₀_pole

private lemma exists_w1p_away_of_harmonicOnNhd (hD : IsBoundedDomain D)
    (hharm : InnerProductSpace.HarmonicOnNhd g (D \ {z₀}))
    (hcont : ContinuousOn g (closure D \ {z₀})) {r : ℝ} (hr : 0 < r)
    (hint : MeasureTheory.IntegrableOn (fun z ↦ ‖∇ g z‖ ^ 2) (D \ Metric.ball z₀ r)
      MeasureTheory.volume) :
    let Ω_r : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨D \ Metric.closedBall z₀ r, hD.isOpen.sdiff Metric.isClosed_closedBall⟩
    ∃ W : TauCeti.W1p MeasureTheory.volume Ω_r 2,
      TauCeti.W1p.value W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] g ∧
      TauCeti.W1p.gradient W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] ∇ g := by
  intro Ω_r
  have hsub1 : (Ω_r : Set _) ⊆ D \ {z₀} :=
    fun _ hx ↦ ⟨hx.1, fun h0 ↦ hx.2 (h0 ▸ Metric.mem_closedBall_self hr.le)⟩
  have hc2 : ContDiffOn ℝ 2 g (D \ {z₀}) := fun x hx ↦ (hharm x hx).1.contDiffWithinAt
  have hc1 : ContDiffOn ℝ 1 g Ω_r := (hc2.mono hsub1).of_le one_le_two
  let K : Set (EuclideanSpace ℝ (Fin n)) := closure D \ Metric.ball z₀ r
  have hK_cpt : IsCompact K :=
    hD.isCompact_closure.of_isClosed_subset (isClosed_closure.sdiff Metric.isOpen_ball) sdiff_subset
  have hK_sub : K ⊆ closure D \ {z₀} :=
    fun _ hx ↦ ⟨hx.1, fun h0 ↦ hx.2 (h0 ▸ Metric.mem_ball_self hr)⟩
  have hΩK : (Ω_r : Set _) ⊆ K :=
    fun _ hx ↦ ⟨subset_closure hx.1, fun hb ↦ hx.2 (Metric.ball_subset_closedBall hb)⟩
  have hv : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Ω_r : Set _)) :=
    (hcont.mono hK_sub).memLp_restrict_of_subset_isCompact hK_cpt Ω_r.isOpen.measurableSet hΩK 2
  have hsub_b : (Ω_r : Set _) ⊆ D \ Metric.ball z₀ r :=
    fun _ hx ↦ ⟨hx.1, fun hb ↦ hx.2 (Metric.ball_subset_closedBall hb)⟩
  have hg := (memLp_two_iff_integrable_sq_norm
    (TauCeti.measurable_gradient g).aestronglyMeasurable).mpr (hint.mono_set hsub_b)
  exact TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hc1 hv hg

/-- Every Robin function $g$ represents an element of $W^{1,2}(D \setminus \overline{B(z_0, r)})$
for every $r > 0$, with weak gradient $\nabla g$. -/
theorem IsRobinFunction.exists_w1p_away (h : IsRobinFunction D Γ z₀ g c) {r : ℝ} (hr : 0 < r) :
    let Ω_r : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨D \ Metric.closedBall z₀ r, h.isBoundedDomain.isOpen.sdiff Metric.isClosed_closedBall⟩
    ∃ W : TauCeti.W1p MeasureTheory.volume Ω_r 2,
      TauCeti.W1p.value W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] g ∧
      TauCeti.W1p.gradient W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] ∇ g :=
  exists_w1p_away_of_harmonicOnNhd h.isBoundedDomain h.harmonicOnNhd h.continuousOn hr
    (h.integrableOn_norm_gradient_sq_sdiff_ball hr)

/-- Equivalence between punctured $L^2$ gradient integrability and $W^{1,2}$ representability. -/
theorem integrableOn_norm_gradient_sq_iff_exists_w1p_away (hD : IsBoundedDomain D)
    (hharm : InnerProductSpace.HarmonicOnNhd g (D \ {z₀}))
    (hcont : ContinuousOn g (closure D \ {z₀})) :
    (∀ r > 0, MeasureTheory.IntegrableOn (fun z ↦ ‖∇ g z‖ ^ 2) (D \ Metric.ball z₀ r)
      MeasureTheory.volume) ↔ ∀ r > 0,
      let Ω_r : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
        ⟨D \ Metric.closedBall z₀ r, hD.isOpen.sdiff Metric.isClosed_closedBall⟩
      ∃ W : TauCeti.W1p MeasureTheory.volume Ω_r 2,
        TauCeti.W1p.value W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] g := by
  refine ⟨fun hint r hr ↦ ?_, fun hw12 r hr ↦ ?_⟩
  · obtain ⟨W, hW_val, -⟩ := exists_w1p_away_of_harmonicOnNhd hD hharm hcont hr (hint r hr)
    exact ⟨W, hW_val⟩
  · have hr2 : 0 < r / 2 := half_pos hr
    let Ω_r : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨D \ Metric.closedBall z₀ (r / 2), hD.isOpen.sdiff Metric.isClosed_closedBall⟩
    obtain ⟨W, hW_val⟩ := hw12 (r / 2) hr2
    have hsub1 : (Ω_r : Set _) ⊆ D \ {z₀} :=
      fun _ hx ↦ ⟨hx.1, fun h0 ↦ hx.2 (h0 ▸ Metric.mem_closedBall_self hr2.le)⟩
    have hc2 : ContDiffOn ℝ 2 g (D \ {z₀}) := fun x hx ↦ (hharm x hx).1.contDiffWithinAt
    have hc1 : ContDiffOn ℝ 1 g Ω_r := (hc2.mono hsub1).of_le one_le_two
    have hweak_g := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := MeasureTheory.volume) hc1
    have hgrad_eq : TauCeti.W1p.gradient W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] ∇ g :=
      (((TauCeti.W1p.hasWeakFDerivOn W).congr_ae hW_val).ae_eq hweak_g).mono
        fun _ hx ↦ innerSL_inj.mp hx
    have hint : MeasureTheory.IntegrableOn (fun z ↦ ‖∇ g z‖ ^ 2) (Ω_r : Set _)
        MeasureTheory.volume :=
      (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient W)).norm.integrable_sq.congr
        (hgrad_eq.mono fun _ hx ↦ by dsimp only; rw [hx])
    exact hint.mono_set fun _ hx ↦
      ⟨hx.1, fun hcb ↦ hx.2 (Metric.closedBall_subset_ball (half_lt_self hr) hcb)⟩

private lemma harmonicAt_congr_nhds {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : InnerProductSpace.HarmonicAt f₁ x)
    (heq : f₁ =ᶠ[𝓝 x] f₂) : InnerProductSpace.HarmonicAt f₂ x :=
  ⟨h.1.congr_of_eventuallyEq heq.symm,
    (h.2.and (laplacian_congr_nhds heq)).mono fun _ ⟨hy₁, hy₂⟩ ↦ hy₂ ▸ hy₁⟩

private lemma isRobinFunction_of_grad_eq {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ}
    (h : IsRobinFunction D Γ z₀ g₁ c₁) (hgrad : ∀ z ∈ D \ {z₀}, ∇ g₂ z = ∇ g₁ z)
    (hharm : InnerProductSpace.HarmonicOnNhd g₂ (D \ {z₀}))
    (hcont : ContinuousOn g₂ (closure D \ {z₀})) (hdir : ∀ z ∈ Γ, g₂ z = 0)
    (hexp : Filter.Tendsto (fun z ↦ g₂ z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)))
      (nhdsWithin z₀ {z₀}ᶜ) (nhds c₂)) :
    IsRobinFunction D Γ z₀ g₂ c₂ := by
  have hD := h.isBoundedDomain
  have hmeas : ∀ r : ℝ, MeasurableSet (D \ Metric.ball z₀ r) :=
    fun _ ↦ hD.isOpen.measurableSet.diff Metric.isOpen_ball.measurableSet
  refine ⟨hD, h.subset_frontier, h.isClosed, h.mem, hharm, hcont, hdir, hexp,
    fun r hr ↦ (h.integrableOn_norm_gradient_sq_sdiff_ball hr).congr_fun
      (fun z hz ↦ by
        dsimp only; rw [hgrad z ⟨hz.1, fun hzeq ↦ hz.2 (hzeq ▸ Metric.mem_ball_self hr)⟩])
      (hmeas r),
    fun hΓ r hr φ φ₀ hφ₀_c hφ_v hφ₀_d hφ₀_p ↦
      (MeasureTheory.setIntegral_congr_fun (hmeas r) fun z hz ↦ by
        rw [hgrad z ⟨hz.1, fun hzeq ↦ hz.2 (hzeq ▸ Metric.mem_ball_self hr)⟩]).trans
        (h.integral_inner_gradient_eq_zero hΓ hr φ hφ₀_c hφ_v hφ₀_d hφ₀_p),
    fun hΓ ↦ ⟨h.boundaryArea_pos_of_empty hΓ, h.hausdorff_frontier_lt_top_of_empty hΓ,
      fun r hr φ φ₀ hφ₀_c hφ_v hφ₀_p ↦
        (MeasureTheory.setIntegral_congr_fun (hmeas r) fun z hz ↦ by
          rw [hgrad z ⟨hz.1, fun hzeq ↦ hz.2 (hzeq ▸ Metric.mem_ball_self hr)⟩]).trans
          (h.integral_inner_gradient_eq_of_empty hΓ hr φ hφ₀_c hφ_v hφ₀_p)⟩⟩

/-- Congruence of `IsRobinFunction` under pointwise equality on $\overline{D} \setminus \{z_0\}$. -/
theorem IsRobinFunction.congr_of_eqOn {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsRobinFunction D Γ z₀ g₁ c) (heq : Set.EqOn g₁ g₂ (closure D \ {z₀})) :
    IsRobinFunction D Γ z₀ g₂ c := by
  have hD := h.isBoundedDomain
  have hnhds : ∀ x ∈ D \ {z₀}, g₁ =ᶠ[𝓝 x] g₂ := fun x hx ↦
    Filter.eventually_of_mem ((hD.isOpen.sdiff isClosed_singleton).mem_nhds hx)
      fun _ hy ↦ heq ⟨subset_closure hy.1, hy.2⟩
  have hz₀_nf : z₀ ∉ frontier D := by
    rw [frontier_eq_closure_inter_closure, hD.isOpen.isClosed_compl.closure_eq]
    exact fun ⟨_, hnot⟩ ↦ hnot h.mem
  refine isRobinFunction_of_grad_eq h
    (fun x hx ↦ by simp only [gradient, (hnhds x hx).fderiv_eq])
    (fun x hx ↦ harmonicAt_congr_nhds (h.harmonicOnNhd x hx) (hnhds x hx))
    (h.continuousOn.congr heq.symm)
    (fun z hz ↦ (heq ⟨frontier_subset_closure (h.subset_frontier hz),
      fun hzeq ↦ hz₀_nf (hzeq ▸ h.subset_frontier hz)⟩).symm.trans (h.eq_zero_on z hz))
    (h.tendsto_sub.congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (hD.isOpen.mem_nhds h.mem), self_mem_nhdsWithin]
    with z hzD hzne; rw [heq ⟨subset_closure hzD, hzne⟩]

theorem isRobinFunction_update_pole {c' : ℝ} :
    IsRobinFunction D Γ z₀ (Function.update g z₀ c') c ↔ IsRobinFunction D Γ z₀ g c := by
  classical
  exact ⟨fun h ↦ h.congr_of_eqOn fun _ hz ↦ Function.update_of_ne hz.2 c' g,
    fun h ↦ h.congr_of_eqOn fun _ hz ↦ (Function.update_of_ne hz.2 c' g).symm⟩

/-- For $\Gamma = \emptyset$, adding a constant $d \in \mathbb{R}$ shifts the regular constant by
$d$. -/
theorem IsRobinFunction.add_const_of_empty (h : IsRobinFunction D ∅ z₀ g c) (d : ℝ) :
    IsRobinFunction D ∅ z₀ (fun z ↦ g z + d) (c + d) := by
  refine isRobinFunction_of_grad_eq h (fun z hz ↦ ?_)
    (fun x hx ↦ (h.harmonicOnNhd x hx).add
      ⟨contDiffAt_const, Filter.Eventually.of_forall fun _ ↦ by simp⟩)
    (h.continuousOn.add continuousOn_const) (fun _ hz ↦ False.elim hz)
    (by simpa [sub_right_comm, add_sub_right_comm] using h.tendsto_sub.add_const d)
  have hd : DifferentiableAt ℝ g z := (h.harmonicOnNhd z hz).1.differentiableAt (by norm_num)
  change (toDual ℝ _).symm (fderiv ℝ (g + fun _ ↦ d) z) = (toDual ℝ _).symm (fderiv ℝ g z)
  rw [fderiv_add hd (differentiableAt_const d), (hasFDerivAt_const d z).fderiv, add_zero]

private theorem exists_cutoff_dirichlet_away (hD : IsBoundedDomain D)
    {δ : ℝ} (hδ : 0 < δ) (hball_sub : Metric.ball z₀ δ ⊆ D)
    (hharm : InnerProductSpace.HarmonicOnNhd g (D \ {z₀}))
    (hcont : ContinuousOn g (closure D \ {z₀})) (hdir : ∀ z ∈ frontier D, g z = 0)
    {r : ℝ} (hr : 0 < r) :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨D, hD.isOpen⟩
    ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ) (u : TauCeti.W1p0 MeasureTheory.volume Ω 2),
      ContDiffOn ℝ 2 w D ∧
      (TauCeti.W1p.value (u : TauCeti.W1p MeasureTheory.volume Ω 2)
        =ᵐ[MeasureTheory.volume.restrict D] w) ∧
      (TauCeti.W1p.gradient (u : TauCeti.W1p MeasureTheory.volume Ω 2)
        =ᵐ[MeasureTheory.volume.restrict D] ∇ w) ∧
      (∀ z, z ∉ Metric.ball z₀ (r / 2) → w =ᶠ[𝓝 z] g) ∧
      (∀ z ∈ D, z ∉ Metric.closedBall z₀ (min (r / 2) (δ / 2)) → Δ w z = 0) ∧
      MeasureTheory.MemLp (Δ w) 2 (MeasureTheory.volume.restrict D) := by
  intro Ω
  let r₂ : ℝ := min (r / 2) (δ / 2)
  have hr₂ : 0 < r₂ := lt_min (half_pos hr) (half_pos hδ)
  have hr₁ : 0 < r₂ / 2 := half_pos hr₂
  have hcb₂_D : Metric.closedBall z₀ r₂ ⊆ D :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))).trans
      hball_sub
  obtain ⟨ψ, hψ_smooth, _, hψ_one, _, hψ_tsupp⟩ :=
    (isCompact_closedBall z₀ (r₂ / 2)).exists_contDiff_cutoff Metric.isOpen_ball
      (Metric.closedBall_subset_ball (half_lt_self hr₂))
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 - ψ z) * g z
  have hw_zero : ∀ y ∈ Metric.ball z₀ (r₂ / 2), w y = 0 := fun y hy ↦ by
    have hy1 : ψ y = 1 := Set.mem_singleton_iff.mp
      (Set.mem_preimage.mp (interior_subset (hψ_one (Metric.ball_subset_closedBall hy))))
    simp [w, hy1]
  have hw_eq_g : ∀ z, z ∉ tsupport ψ → w =ᶠ[𝓝 z] g := fun z hz ↦
    (notMem_tsupport_iff_eventuallyEq.mp hz).mono fun y hy ↦ by simp [w, hy]
  have hw_c2 : ContDiffOn ℝ 2 w D := fun x hxD ↦ by
    by_cases hx₁ : x ∈ Metric.ball z₀ (r₂ / 2)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx₁) hw_zero) |>.contDiffWithinAt
    · exact ((contDiff_const.sub (hψ_smooth.of_le (by simp))).contDiffAt.mul
        (hharm x ⟨hxD, fun h ↦ hx₁ (h ▸ Metric.mem_ball_self hr₁)⟩).1).contDiffWithinAt
  have hw_cont : ContinuousOn w (closure D) := fun x hxcl ↦ by
    by_cases hx₁ : x ∈ Metric.ball z₀ (r₂ / 2)
    · have hw0 : w =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx₁) hw_zero
      exact (continuousAt_const.congr hw0.symm).continuousWithinAt
    · have hxne : x ≠ z₀ := fun h ↦ hx₁ (h ▸ Metric.mem_ball_self hr₁)
      exact (continuous_const.sub hψ_smooth.continuous).continuousWithinAt.mul
        ((hcont x ⟨hxcl, hxne⟩).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (eventually_ne_nhds hxne))))
  have hΔ_zero : ∀ z ∈ D, z ∉ Metric.closedBall z₀ r₂ → Δ w z = 0 := fun z hzD hz_out ↦ by
    rw [(laplacian_congr_nhds (hw_eq_g z fun h ↦ hz_out
      (Metric.ball_subset_closedBall (hψ_tsupp h)))).eq_of_nhds]
    exact (hharm z ⟨hzD, fun h ↦ hz_out (h ▸ Metric.mem_closedBall_self hr₂.le)⟩).2.self_of_nhds
  have hΔ_cont : ContinuousOn (Δ w) D := hw_c2.continuousOn_laplacian hD.isOpen
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₂).exists_bound_of_continuousOn (hΔ_cont.mono hcb₂_D)
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have hΔ_memLp : MeasureTheory.MemLp (Δ w) 2 (MeasureTheory.volume.restrict D) := by
    refine MeasureTheory.MemLp.of_bound (hΔ_cont.aestronglyMeasurable hD.isOpen.measurableSet)
      (max M 0) ((ae_restrict_iff' hD.isOpen.measurableSet).mpr (ae_of_all _ fun z hzD ↦ ?_))
    by_cases hz_in : z ∈ Metric.closedBall z₀ r₂
    · exact (hM z hz_in).trans (le_max_left M 0)
    · simp [hΔ_zero z hzD hz_in]
  obtain ⟨u, hu_val, -⟩ := TauCeti.PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn
    (mu := MeasureTheory.volume) (Omega := Ω) hD.isBounded hw_c2 hw_cont
    (fun z hz ↦ by simp [w, hdir z hz]) hΔ_memLp
  let u₁ : TauCeti.W1p MeasureTheory.volume Ω 2 := u
  have hweak_w := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
    (μ := MeasureTheory.volume) (Ω := Ω) (hw_c2.of_le one_le_two)
  exact ⟨w, u, hw_c2, hu_val,
    (((TauCeti.W1p.hasWeakFDerivOn u₁).congr_ae hu_val).ae_eq hweak_w).mono
      fun _ hx ↦ innerSL_inj.mp hx,
    fun z hz ↦ hw_eq_g z fun h ↦ hz (Metric.ball_subset_ball (min_le_left _ _) (hψ_tsupp h)),
    hΔ_zero, hΔ_memLp⟩

/-- **Automatic weak Robin regularity for the full Dirichlet boundary $\Gamma = \partial D$.** -/
theorem isRobinFunction_frontier_of_harmonicOnNhd (hn : 1 ≤ n) (hD : IsBoundedDomain D)
    (hz₀ : z₀ ∈ D) (hharm : InnerProductSpace.HarmonicOnNhd g (D \ {z₀}))
    (hcont : ContinuousOn g (closure D \ {z₀})) (hdir : ∀ z ∈ frontier D, g z = 0)
    (hexp : Filter.Tendsto (fun z ↦ g z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)))
      (nhdsWithin z₀ {z₀}ᶜ) (nhds c)) :
    IsRobinFunction D (frontier D) z₀ g c := by
  have hfront_ne : (frontier D).Nonempty := hD.frontier_nonempty hn
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hD.isOpen z₀ hz₀
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨D, hD.isOpen⟩
  refine ⟨hD, subset_rfl, isClosed_frontier, hz₀, hharm, hcont, hdir, hexp, ?_, ?_,
    fun hempty ↦ False.elim (Set.not_nonempty_empty (hempty ▸ hfront_ne))⟩
  · intro r hr
    obtain ⟨w, u, -, -, hgrad_u, hw_eq_g, -, -⟩ :=
      exists_cutoff_dirichlet_away hD hδ hball_sub hharm hcont hdir hr
    let u₁ : TauCeti.W1p MeasureTheory.volume Ω 2 := u
    have hint_w : MeasureTheory.IntegrableOn (fun z ↦ ‖∇ w z‖ ^ 2) D MeasureTheory.volume :=
      (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient u₁)).norm.integrable_sq.congr
        (hgrad_u.mono fun _ hz ↦ by dsimp only; rw [hz])
    refine (hint_w.mono_set sdiff_subset).congr_fun (fun z hz ↦ ?_)
      (hD.isOpen.measurableSet.diff Metric.isOpen_ball.measurableSet)
    dsimp only
    simp only [gradient,
      (hw_eq_g z fun h ↦ hz.2 (Metric.ball_subset_ball (half_le_self hr.le) h)).fderiv_eq]
  · intro _ r hr φ φ₀ hφ₀_cont hφ_val hφ₀_dir hφ₀_pole
    obtain ⟨w, u, hw_c2, hu_val, hgrad_u, hw_eq_g, hΔ_zero_off, hΔ_memLp⟩ :=
      exists_cutoff_dirichlet_away hD hδ hball_sub hharm hcont hdir hr
    let u₁ : TauCeti.W1p MeasureTheory.volume Ω 2 := u
    have hφ0 : φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume Ω 2 :=
      TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure
        ENNReal.ofNat_ne_top hD.isBounded hφ₀_cont hφ₀_dir hφ_val
    have hgreen := TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      (mu := MeasureTheory.volume) (Omega := Ω) hw_c2 hu_val hΔ_memLp ⟨φ, hφ0⟩
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply] at hgreen
    have hrhs : ∫ x in D, -Δ w x * TauCeti.W1p.value φ x = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [hφ_val, ae_restrict_mem hD.isOpen.measurableSet] with z hz_val hzD
      by_cases hzr : z ∈ Metric.closedBall z₀ r
      · simp [hz_val, hφ₀_pole z hzr]
      · simp [hΔ_zero_off z hzD fun h ↦ hzr (Metric.closedBall_subset_closedBall
          ((min_le_left _ _).trans (half_le_self hr.le)) h)]
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨D ∩ Metric.ball z₀ r, hD.isOpen.inter Metric.isOpen_ball⟩
    have hgrad_φ_zero : ∀ᵐ z ∂MeasureTheory.volume.restrict (V : Set _),
        TauCeti.W1p.gradient φ z = 0 :=
      TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero
        (Omega := Ω) (Set.inter_subset_left : (V : Set _) ⊆ D) <| by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hφ_val,
          ae_restrict_mem V.isOpen.measurableSet] with z hz_val hzV
        rw [hz_val, hφ₀_pole z (Metric.ball_subset_closedBall hzV.2)]
    have hint_prod : MeasureTheory.IntegrableOn
        (fun z ↦ (TauCeti.W1p.gradient φ z).ofLp ⬝ᵥ (TauCeti.W1p.gradient u₁ z).ofLp)
        D MeasureTheory.volume :=
      (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient φ)
        (TauCeti.W1p.gradient u₁)).congr
        (ae_of_all _ fun _ ↦ by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm])
    have hlhs_V : ∫ z in D ∩ Metric.ball z₀ r,
        (TauCeti.W1p.gradient φ z).ofLp ⬝ᵥ (TauCeti.W1p.gradient u₁ z).ofLp = 0 :=
      MeasureTheory.integral_eq_zero_of_ae (hgrad_φ_zero.mono fun _ hz ↦ by simp [hz])
    have hunion := MeasureTheory.setIntegral_union
      (Set.disjoint_sdiff_left.mono_right Set.inter_subset_right)
      V.isOpen.measurableSet (hint_prod.mono_set sdiff_subset)
      (hint_prod.mono_set Set.inter_subset_left)
    rw [Set.sdiff_union_inter] at hunion
    have hgreen0 : ∫ x in D,
        (TauCeti.W1p.gradient φ x).ofLp ⬝ᵥ (TauCeti.W1p.gradient u₁ x).ofLp = 0 :=
      hgreen.trans hrhs
    have hdiff_zero : ∫ z in D \ Metric.ball z₀ r,
        (TauCeti.W1p.gradient φ z).ofLp ⬝ᵥ (TauCeti.W1p.gradient u₁ z).ofLp = 0 := by linarith
    rw [← hdiff_zero]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hgrad_u,
      ae_restrict_mem (hD.isOpen.measurableSet.diff Metric.isOpen_ball.measurableSet)]
      with z hz_g hz_m
    have hzr2 : z ∉ Metric.ball z₀ (r / 2) :=
      fun h ↦ hz_m.2 (Metric.ball_subset_ball (half_le_self hr.le) h)
    have hgw : ∇ w z = ∇ g z := by simp only [gradient, (hw_eq_g z hzr2).fderiv_eq]
    rw [hz_g, hgw, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- A pair $(D, \Gamma)$ in $\mathbb{R}^n$ ($n \ge 3$) is a weak Robin pair if $D$ is a bounded
domain, $\Gamma \subseteq \partial D$ is closed, and every $z_0 \in D$ admits a Robin function. -/
def IsWeakRobinPair (D Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  3 ≤ n ∧ IsBoundedDomain D ∧ Γ ⊆ frontier D ∧ IsClosed Γ ∧
    ∀ z₀ ∈ D, ∃ g c, IsRobinFunction D Γ z₀ g c
@[simp, grind =]
theorem isWeakRobinPair_iff : IsWeakRobinPair D Γ ↔ 3 ≤ n ∧ IsBoundedDomain D ∧
    Γ ⊆ frontier D ∧ IsClosed Γ ∧ ∀ z₀ ∈ D, ∃ g c, IsRobinFunction D Γ z₀ g c := by rfl
theorem IsWeakRobinPair.dim_ge_three (h : IsWeakRobinPair D Γ) : 3 ≤ n := h.1
theorem IsWeakRobinPair.isBoundedDomain (h : IsWeakRobinPair D Γ) : IsBoundedDomain D := h.2.1
theorem IsWeakRobinPair.subset_frontier (h : IsWeakRobinPair D Γ) : Γ ⊆ frontier D := h.2.2.1
theorem IsWeakRobinPair.isClosed (h : IsWeakRobinPair D Γ) : IsClosed Γ := h.2.2.2.1
theorem IsWeakRobinPair.exists_isRobinFunction (h : IsWeakRobinPair D Γ) (hz₀ : z₀ ∈ D) :
    ∃ g c, IsRobinFunction D Γ z₀ g c := h.2.2.2.2 z₀ hz₀

/-- $(D, \Gamma)$ has Robin radius $r > 0$ at $z_0 \in D$. -/
def HasRobinRadius (D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Prop :=
  0 < r ∧ ∃ g, IsRobinFunction D Γ z₀ g (-fundamentalConst n * r ^ (2 - (n : ℝ)))
@[simp, grind =]
theorem hasRobinRadius_iff {r : ℝ} : HasRobinRadius D Γ z₀ r ↔
    0 < r ∧ ∃ g, IsRobinFunction D Γ z₀ g (-fundamentalConst n * r ^ (2 - (n : ℝ))) := by rfl
theorem HasRobinRadius.pos {r : ℝ} (h : HasRobinRadius D Γ z₀ r) : 0 < r := h.1
theorem HasRobinRadius.exists_isRobinFunction {r : ℝ} (h : HasRobinRadius D Γ z₀ r) :
    ∃ g, IsRobinFunction D Γ z₀ g (-fundamentalConst n * r ^ (2 - (n : ℝ))) := h.2

/-- Admissibility of $(D, \Gamma)$ in $\mathbb{R}^n$ ($n \ge 3$) with positive Robin radius. -/
def IsAdmissiblePair (D Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  3 ≤ n ∧ IsBoundedDomain D ∧ Γ ⊆ frontier D ∧ IsClosed Γ ∧
    ∀ z₀ ∈ D, ∃ r > 0, HasRobinRadius D Γ z₀ r
@[simp, grind =]
theorem isAdmissiblePair_iff : IsAdmissiblePair D Γ ↔ 3 ≤ n ∧ IsBoundedDomain D ∧
    Γ ⊆ frontier D ∧ IsClosed Γ ∧ ∀ z₀ ∈ D, ∃ r > 0, HasRobinRadius D Γ z₀ r := by rfl
theorem IsAdmissiblePair.dim_ge_three (h : IsAdmissiblePair D Γ) : 3 ≤ n := h.1
theorem IsAdmissiblePair.isBoundedDomain (h : IsAdmissiblePair D Γ) : IsBoundedDomain D := h.2.1
theorem IsAdmissiblePair.subset_frontier (h : IsAdmissiblePair D Γ) : Γ ⊆ frontier D := h.2.2.1
theorem IsAdmissiblePair.isClosed (h : IsAdmissiblePair D Γ) : IsClosed Γ := h.2.2.2.1
theorem IsAdmissiblePair.exists_hasRobinRadius (h : IsAdmissiblePair D Γ) (hz₀ : z₀ ∈ D) :
    ∃ r > 0, HasRobinRadius D Γ z₀ r := h.2.2.2.2 z₀ hz₀

theorem IsAdmissiblePair.isWeakRobinPair (h : IsAdmissiblePair D Γ) : IsWeakRobinPair D Γ := by
  refine ⟨h.dim_ge_three, h.isBoundedDomain, h.subset_frontier, h.isClosed, fun x hx ↦ ?_⟩
  obtain ⟨r, -, hr⟩ := h.exists_hasRobinRadius hx; obtain ⟨g, hg⟩ := hr.exists_isRobinFunction
  exact ⟨g, _, hg⟩

theorem IsWeakRobinPair.isAdmissiblePair_empty (h : IsWeakRobinPair D ∅) :
    IsAdmissiblePair D ∅ := by
  refine ⟨h.dim_ge_three, h.isBoundedDomain, h.subset_frontier, h.isClosed, fun x hx ↦ ?_⟩
  obtain ⟨g, c, hg⟩ := h.exists_isRobinFunction hx
  exact ⟨1, zero_lt_one, zero_lt_one,
    fun z ↦ g z + (-fundamentalConst n * (1 : ℝ) ^ (2 - (n : ℝ)) - c),
    by simpa using hg.add_const_of_empty (-fundamentalConst n * (1 : ℝ) ^ (2 - (n : ℝ)) - c)⟩

end Robin

/-! ### 4. Selected Robin function, regular constant, Robin radius, and harmonic radius -/

section SelectedRobin

variable {n : ℕ} {D Γ : Set (EuclideanSpace ℝ (Fin n))} {z₀ : EuclideanSpace ℝ (Fin n)}

private def robinWitness (D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z₀ : EuclideanSpace ℝ (Fin n)) : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ := by
  classical
  exact if h₁ : 3 ≤ n ∧ ∃ p : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ,
      0 < p.2 ∧ IsRobinFunction D Γ z₀ p.1 (-fundamentalConst n * p.2 ^ (2 - (n : ℝ))) then
      let p := Classical.choose h₁.2; (p.1, -fundamentalConst n * p.2 ^ (2 - (n : ℝ)))
    else if h₂ : ∃ p : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ, IsRobinFunction D Γ z₀ p.1 p.2 then
      Classical.choose h₂
    else (0, 0)

/-- Regular constant $g_\Gamma(z_0, z_0, D)$ of the selected Robin function at its pole $z_0$. -/
def robinRegularConst (D Γ : Set (EuclideanSpace ℝ (Fin n))) (z₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (robinWitness D Γ z₀).2

/-- Selected Robin function $g_\Gamma(\cdot, z_0, D)$, normalized at the pole by
$g_\Gamma(z_0, z_0, D) = \mathrm{robinRegularConst}\, D\, \Gamma\, z_0$. -/
def robinFunction (D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical exact Function.update (robinWitness D Γ z₀).1 z₀ (robinWitness D Γ z₀).2
@[simp, grind =]
theorem robinFunction_self : robinFunction D Γ z₀ z₀ = robinRegularConst D Γ z₀ := by
  classical simp [robinFunction, robinRegularConst]
theorem robinRegularConst_def : robinRegularConst D Γ z₀ = robinFunction D Γ z₀ z₀ :=
  robinFunction_self.symm

/-- Whenever a Robin function exists for $(D, \Gamma, z_0)$, `robinFunction D Γ z₀` satisfies
`IsRobinFunction` with regular constant `robinFunction D Γ z₀ z₀`. -/
theorem isRobinFunction_robinFunction (h : ∃ g c, IsRobinFunction D Γ z₀ g c) :
    IsRobinFunction D Γ z₀ (robinFunction D Γ z₀) (robinFunction D Γ z₀ z₀) := by
  classical
  rw [robinFunction_self, robinFunction, robinRegularConst, isRobinFunction_update_pole]
  dsimp only [robinWitness]; split_ifs with h₁ h₂
  · exact (Classical.choose_spec h₁.2).2
  · exact Classical.choose_spec h₂
  · exfalso; obtain ⟨g, c, hg⟩ := h; exact h₂ ⟨(g, c), hg⟩

theorem IsWeakRobinPair.isRobinFunction_robinFunction (h : IsWeakRobinPair D Γ) (hz₀ : z₀ ∈ D) :
    IsRobinFunction D Γ z₀ (robinFunction D Γ z₀) (robinFunction D Γ z₀ z₀) :=
  Papers.arxiv_1511_01662.isRobinFunction_robinFunction (h.exists_isRobinFunction hz₀)

/-- The Robin radius $r(D, z_0, \Gamma) = (-g_\Gamma(z_0, z_0, D) / \lambda_n)^{1/(2-n)}$. -/
def robinRadius (D Γ : Set (EuclideanSpace ℝ (Fin n))) (z₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((-robinFunction D Γ z₀ z₀) / fundamentalConst n) ^ ((2 - (n : ℝ))⁻¹)
theorem robinRadius_def : robinRadius D Γ z₀ =
    ((-robinFunction D Γ z₀ z₀) / fundamentalConst n) ^ ((2 - (n : ℝ))⁻¹) := by rfl

theorem robinRadius_eq_of_diag (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    (hdiag : robinFunction D Γ z₀ z₀ = -fundamentalConst n * r ^ (2 - (n : ℝ))) :
    robinRadius D Γ z₀ = r := by
  have hexp_ne : 2 - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 2 ≠ n by omega))
  rw [robinRadius_def, hdiag, neg_mul, neg_neg,
    mul_div_cancel_left₀ _ (fundamentalConst_ne_zero hn), ← Real.rpow_mul hr.le,
    mul_inv_cancel₀ hexp_ne, Real.rpow_one]

/-- On an `IsAdmissiblePair D Γ`, for every $z_0 \in D$ the Robin radius $r(D, z_0, \Gamma)$ is
strictly positive and satisfies $g_\Gamma(z_0, z_0, D) = -\lambda_n r(D, z_0, \Gamma)^{2-n}$. -/
theorem IsAdmissiblePair.robinFunction_self_eq (h : IsAdmissiblePair D Γ) (hz₀ : z₀ ∈ D) :
    0 < robinRadius D Γ z₀ ∧
      robinFunction D Γ z₀ z₀ = -fundamentalConst n * (robinRadius D Γ z₀) ^ (2 - (n : ℝ)) := by
  classical
  have h₁ : 3 ≤ n ∧ ∃ p : (EuclideanSpace ℝ (Fin n) → ℝ) × ℝ,
      0 < p.2 ∧ IsRobinFunction D Γ z₀ p.1 (-fundamentalConst n * p.2 ^ (2 - (n : ℝ))) := by
    obtain ⟨r, hr, _, g, hg⟩ := h.exists_hasRobinRadius hz₀
    exact ⟨h.dim_ge_three, (g, r), hr, hg⟩
  have hdiag : robinFunction D Γ z₀ z₀ =
      -fundamentalConst n * (Classical.choose h₁.2).2 ^ (2 - (n : ℝ)) := by
    rw [robinFunction_self, robinRegularConst]; dsimp only [robinWitness]
    split_ifs with h'
    · rfl
    · exact False.elim (h' h₁)
  have hr_pos : 0 < (Classical.choose h₁.2).2 := (Classical.choose_spec h₁.2).1
  have hrad := robinRadius_eq_of_diag h.dim_ge_three hr_pos hdiag
  exact ⟨hrad.symm ▸ hr_pos, hrad.symm ▸ hdiag⟩

theorem IsAdmissiblePair.robinRadius_pos (h : IsAdmissiblePair D Γ) (hz₀ : z₀ ∈ D) :
    0 < robinRadius D Γ z₀ := (h.robinFunction_self_eq hz₀).1
theorem IsAdmissiblePair.hasRobinRadius_robinRadius (h : IsAdmissiblePair D Γ) (hz₀ : z₀ ∈ D) :
    HasRobinRadius D Γ z₀ (robinRadius D Γ z₀) := by
  obtain ⟨hr, hdiag⟩ := h.robinFunction_self_eq hz₀
  exact ⟨hr, robinFunction D Γ z₀, hdiag ▸ h.isWeakRobinPair.isRobinFunction_robinFunction hz₀⟩

/-- The harmonic radius $r(D, x) = r(D, x, \partial D)$ of a domain $D$ at $x$. -/
def harmonicRadius (D : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  robinRadius D (frontier D) x
theorem harmonicRadius_def {x : EuclideanSpace ℝ (Fin n)} :
    harmonicRadius D x = robinRadius D (frontier D) x := by rfl
@[simp, grind =]
theorem harmonicRadius_apply {x : EuclideanSpace ℝ (Fin n)} :
    harmonicRadius D x = robinRadius D (frontier D) x := by rfl

end SelectedRobin

/-! ### 5. Potential functions, expansion constants, punctured domains, and reduced modulus -/

section Multipole

variable {n m : ℕ} {D Γ : Set (EuclideanSpace ℝ (Fin n))}
  {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}

/-- Valid pole-weight configuration $(Z, \Delta)$ on $(D, \Gamma)$: distinct poles in $D$, with
$\sum_k \delta_k = 0$ when $\Gamma = \emptyset$. -/
def IsValidPoleConfig (D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z : Fin m → EuclideanSpace ℝ (Fin n)) (δ : Fin m → ℝ) : Prop :=
  (∀ k, z k ∈ D) ∧ Function.Injective z ∧ (Γ = ∅ → ∑ k : Fin m, δ k = 0)

@[simp, grind =]
theorem isValidPoleConfig_iff : IsValidPoleConfig D Γ z δ ↔
    (∀ k, z k ∈ D) ∧ Function.Injective z ∧ (Γ = ∅ → ∑ k : Fin m, δ k = 0) := by rfl
theorem IsValidPoleConfig.mem (h : IsValidPoleConfig D Γ z δ) (k : Fin m) : z k ∈ D := h.1 k
theorem IsValidPoleConfig.injective (h : IsValidPoleConfig D Γ z δ) : Function.Injective z := h.2.1
theorem IsValidPoleConfig.ne_of_ne (h : IsValidPoleConfig D Γ z δ) {k l : Fin m} (hkl : k ≠ l) :
    z k ≠ z l := h.injective.ne hkl
theorem IsValidPoleConfig.sum_eq_zero (h : IsValidPoleConfig D Γ z δ) (hΓ : Γ = ∅) :
    ∑ k : Fin m, δ k = 0 := h.2.2 hΓ

/-- Multipole potential function $u(x) = \sum_{k=1}^m \delta_k g_\Gamma(x, z_k, D)$. -/
def potentialFun (D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z : Fin m → EuclideanSpace ℝ (Fin n)) (δ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin m, δ k * robinFunction D Γ (z k) x

theorem potentialFun_def :
    potentialFun D Γ z δ = fun x ↦ ∑ k : Fin m, δ k * robinFunction D Γ (z k) x := by rfl
@[simp, grind =]
theorem potentialFun_apply {x : EuclideanSpace ℝ (Fin n)} :
    potentialFun D Γ z δ x = ∑ k : Fin m, δ k * robinFunction D Γ (z k) x := by rfl

/-- Unbundled multipole potential function $\sum_{k=1}^m \delta_k g_k(x)$. -/
def potentialFunWith (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (δ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ k : Fin m, δ k * g k x

theorem potentialFunWith_def {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} :
    potentialFunWith g δ = fun x ↦ ∑ k : Fin m, δ k * g k x := by rfl
@[simp, grind =]
theorem potentialFunWith_apply {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    potentialFunWith g δ x = ∑ k : Fin m, δ k * g k x := by rfl
theorem potentialFun_eq_potentialFunWith :
    potentialFun D Γ z δ = potentialFunWith (fun k ↦ robinFunction D Γ (z k)) δ := by rfl

/-- Constant term $a_k = \sum_{l=1}^m \delta_l g_\Gamma(z_k, z_l, D)$ near the pole $z_k$. -/
def expansionConst (D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z : Fin m → EuclideanSpace ℝ (Fin n)) (δ : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ l : Fin m, δ l * robinFunction D Γ (z l) (z k)

theorem expansionConst_def :
    expansionConst D Γ z δ = fun k ↦ ∑ l : Fin m, δ l * robinFunction D Γ (z l) (z k) := by rfl
@[simp, grind =]
theorem expansionConst_apply {k : Fin m} :
    expansionConst D Γ z δ k = ∑ l : Fin m, δ l * robinFunction D Γ (z l) (z k) := by rfl

theorem expansionConst_eq_add_sum_erase {k : Fin m} :
    expansionConst D Γ z δ k = δ k * robinRegularConst D Γ (z k) +
      ∑ l ∈ Finset.univ.erase k, δ l * robinFunction D Γ (z l) (z k) := by
  rw [expansionConst_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), robinFunction_self]

theorem IsAdmissiblePair.expansionConst_eq_neg_mul_rpow_add_sum_erase
    (h : IsAdmissiblePair D Γ) {k : Fin m} (hzk : z k ∈ D) :
    expansionConst D Γ z δ k =
      -δ k * fundamentalConst n * (robinRadius D Γ (z k)) ^ (2 - (n : ℝ)) +
        ∑ l ∈ Finset.univ.erase k, δ l * robinFunction D Γ (z l) (z k) := by
  rw [expansionConst_eq_add_sum_erase, ← robinFunction_self, (h.robinFunction_self_eq hzk).2]; ring

/-- Unbundled expansion constant $a_k = \delta_k c_k + \sum_{l \ne k} \delta_l g_l(z_k)$. -/
def expansionConstWith (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (c : Fin m → ℝ) (z : Fin m → EuclideanSpace ℝ (Fin n)) (δ : Fin m → ℝ) (k : Fin m) : ℝ :=
  δ k * c k + ∑ l ∈ Finset.univ.erase k, δ l * g l (z k)

theorem expansionConstWith_def {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ} :
    expansionConstWith g c z δ =
      fun k ↦ δ k * c k + ∑ l ∈ Finset.univ.erase k, δ l * g l (z k) := by rfl
@[simp, grind =]
theorem expansionConstWith_apply {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    {k : Fin m} :
    expansionConstWith g c z δ k = δ k * c k + ∑ l ∈ Finset.univ.erase k, δ l * g l (z k) := by rfl
theorem expansionConst_eq_expansionConstWith {k : Fin m} :
    expansionConst D Γ z δ k = expansionConstWith (fun l ↦ robinFunction D Γ (z l))
      (fun l ↦ robinRegularConst D Γ (z l)) z δ k := expansionConst_eq_add_sum_erase

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Asymptotic expansion $u(x) = \delta_k \lambda_n \|x - z_k\|^{2-n} + a_k + o(1)$ near $z_k$. -/
theorem tendsto_potentialFunWith_sub (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ l : Fin m, IsRobinFunction D Γ (z l) (g l) (c l)) (k : Fin m) :
    Filter.Tendsto
      (fun x ↦ potentialFunWith g δ x - δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)))
      (nhdsWithin (z k) {z k}ᶜ) (nhds (expansionConstWith g c z δ k)) := by
  have hfun : (fun x ↦ potentialFunWith g δ x -
        δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ))) =
      fun x ↦ δ k * (g k x - fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ))) +
        ∑ l ∈ Finset.univ.erase k, δ l * g l x := by
    funext x; rw [potentialFunWith_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; ring
  rw [hfun, expansionConstWith_apply]
  refine ((hg k).tendsto_sub.const_mul (δ k)).add (tendsto_sum_finset _ fun l hl ↦ ?_)
  have hopen : IsOpen (D \ {z l}) := (hg l).isBoundedDomain.isOpen.sdiff isClosed_singleton
  have hsub : D \ {z l} ⊆ closure D \ {z l} := fun _ hx ↦ ⟨subset_closure hx.1, hx.2⟩
  exact ((((hg l).continuousOn.mono hsub).continuousAt
    (hopen.mem_nhds ⟨hz.mem k, hz.ne_of_ne (Finset.ne_of_mem_erase hl).symm⟩)).tendsto.mono_left
    nhdsWithin_le_nhds).const_mul (δ l)

theorem IsWeakRobinPair.tendsto_potentialFun_sub (hpair : IsWeakRobinPair D Γ)
    (hz : IsValidPoleConfig D Γ z δ) (k : Fin m) :
    Filter.Tendsto
      (fun x ↦ potentialFun D Γ z δ x - δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)))
      (nhdsWithin (z k) {z k}ᶜ) (nhds (expansionConst D Γ z δ k)) := by
  rw [potentialFun_eq_potentialFunWith, expansionConst_eq_expansionConstWith]
  exact tendsto_potentialFunWith_sub hz
    (fun l ↦ robinFunction_self ▸ hpair.isRobinFunction_robinFunction (hz.mem l)) k

/-- Punctured domain $D_r = D \setminus \bigcup_{k=1}^m B(z_k, r)$. -/
def puncturedDomain (D : Set (EuclideanSpace ℝ (Fin n)))
    (z : Fin m → EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  D \ ⋃ k : Fin m, Metric.ball (z k) r

theorem puncturedDomain_def {r : ℝ} :
    puncturedDomain D z r = D \ ⋃ k : Fin m, Metric.ball (z k) r := by rfl
@[simp, grind =]
theorem mem_puncturedDomain_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ puncturedDomain D z r ↔ x ∈ D ∧ ∀ k : Fin m, r ≤ dist x (z k) := by
  simp [puncturedDomain, Metric.mem_ball, not_lt]

/-- Open punctured domain $D \setminus \bigcup_{k=1}^m \overline{B(z_k, r)}$. -/
def closedPuncturedDomain (D : Set (EuclideanSpace ℝ (Fin n)))
    (z : Fin m → EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  D \ ⋃ k : Fin m, Metric.closedBall (z k) r

theorem closedPuncturedDomain_def {r : ℝ} :
    closedPuncturedDomain D z r = D \ ⋃ k : Fin m, Metric.closedBall (z k) r := by rfl
@[simp, grind =]
theorem mem_closedPuncturedDomain_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedPuncturedDomain D z r ↔ x ∈ D ∧ ∀ k : Fin m, r < dist x (z k) := by
  simp [closedPuncturedDomain, Metric.mem_closedBall, not_le]
theorem isOpen_closedPuncturedDomain (hD : IsOpen D)
    (z : Fin m → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsOpen (closedPuncturedDomain D z r) :=
  hD.sdiff (isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall)

theorem restrict_closedPuncturedDomain_eq (hn : 1 ≤ n) {r : ℝ} :
    MeasureTheory.volume.restrict (closedPuncturedDomain D z r) =
      MeasureTheory.volume.restrict (puncturedDomain D z r) := by
  refine MeasureTheory.Measure.restrict_congr_set ?_
  have hsub : closedPuncturedDomain D z r ⊆ puncturedDomain D z r :=
    fun _ hx ↦ ⟨hx.1, fun hb ↦ hx.2 (Set.iUnion_mono (fun _ ↦ Metric.ball_subset_closedBall) hb)⟩
  have hdiff : puncturedDomain D z r \ closedPuncturedDomain D z r ⊆
      ⋃ k : Fin m, Metric.sphere (z k) r := fun x ⟨hx_in, hx_not⟩ ↦ by
    rw [mem_puncturedDomain_iff] at hx_in
    rw [mem_closedPuncturedDomain_iff, not_and_or, not_forall] at hx_not
    rcases hx_not with hnotD | ⟨k, hk⟩
    · exact False.elim (hnotD hx_in.1)
    · exact Set.mem_iUnion.mpr ⟨k, Metric.mem_sphere.mpr (le_antisymm (not_lt.mp hk) (hx_in.2 k))⟩
  exact ae_eq_set.mpr ⟨measure_mono_null (fun _ ⟨hxA, hxB⟩ ↦ hxB (hsub hxA)) measure_empty,
    measure_mono_null hdiff (measure_iUnion_null_iff.mpr fun k ↦ measure_sphere_eq_zero hn (z k) r)⟩

/-- Dirichlet integral $I(f, S) = \int_S \|\nabla f(x)\|^2 \, dx$. -/
def dirichletIntegral (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ := ∫ x in S, ‖∇ f x‖ ^ 2

theorem dirichletIntegral_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : dirichletIntegral f S = ∫ x in S, ‖∇ f x‖ ^ 2 := by rfl
theorem dirichletIntegral_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ dirichletIntegral f S :=
  MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
@[simp, grind =]
theorem dirichletIntegral_zero (S : Set (EuclideanSpace ℝ (Fin n))) :
    dirichletIntegral (0 : EuclideanSpace ℝ (Fin n) → ℝ) S = 0 := by
  simp [dirichletIntegral, gradient]
@[simp, grind =]
theorem dirichletIntegral_empty (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    dirichletIntegral f ∅ = 0 := by simp [dirichletIntegral]

theorem dirichletIntegral_congr_ae {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : ∇ f =ᵐ[MeasureTheory.volume.restrict S] ∇ g) :
    dirichletIntegral f S = dirichletIntegral g S := by
  rw [dirichletIntegral_def, dirichletIntegral_def]
  exact MeasureTheory.integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

theorem dirichletIntegral_congr_on_open {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S) (heq : Set.EqOn f g S) :
    dirichletIntegral f S = dirichletIntegral g S :=
  dirichletIntegral_congr_ae ((ae_restrict_mem hS.measurableSet).mono fun x hx ↦ by
    have hfg : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hS.mem_nhds hx) heq
    simp only [gradient, hfg.fderiv_eq])

theorem dirichletIntegral_mono_set {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))} (hsub : S₁ ⊆ S₂)
    (hint : MeasureTheory.IntegrableOn (fun x ↦ ‖∇ f x‖ ^ 2) S₂ MeasureTheory.volume) :
    dirichletIntegral f S₁ ≤ dirichletIntegral f S₂ :=
  MeasureTheory.setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset

theorem dirichletIntegral_closedPuncturedDomain_eq (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {r : ℝ} :
    dirichletIntegral f (closedPuncturedDomain D z r) =
      dirichletIntegral f (puncturedDomain D z r) := by
  rw [dirichletIntegral_def, dirichletIntegral_def, restrict_closedPuncturedDomain_eq hn]

theorem dirichletIntegral_biUnion_finset {ι : Type*} (I : Finset ι)
    {S : ι → Set (EuclideanSpace ℝ (Fin n))} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hmeas : ∀ i ∈ I, MeasurableSet (S i)) (hdisj : (I : Set ι).PairwiseDisjoint S)
    (hint : ∀ i ∈ I, MeasureTheory.IntegrableOn (fun x ↦ ‖∇ f x‖ ^ 2) (S i) MeasureTheory.volume) :
    dirichletIntegral f (⋃ i ∈ I, S i) = ∑ i ∈ I, dirichletIntegral f (S i) :=
  MeasureTheory.integral_biUnion_finset I hmeas hdisj hint

/-- Reduced modulus $M(D, \Gamma, Z, \Delta) = \sum_{k=1}^m \sum_{l=1}^m \delta_k \delta_l
g_\Gamma(z_k, z_l, D)$. -/
def reducedModulus (D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z : Fin m → EuclideanSpace ℝ (Fin n)) (δ : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, ∑ l : Fin m, δ k * δ l * robinFunction D Γ (z l) (z k)

theorem reducedModulus_def : reducedModulus D Γ z δ =
    ∑ k : Fin m, ∑ l : Fin m, δ k * δ l * robinFunction D Γ (z l) (z k) := by rfl

theorem reducedModulus_eq_sum_mul_expansionConst :
    reducedModulus D Γ z δ = ∑ k : Fin m, δ k * expansionConst D Γ z δ k := by
  rw [reducedModulus_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [expansionConst_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unbundled reduced modulus $\sum_{k=1}^m \delta_k a_k$ for an explicit family $(g_l, c_l)$. -/
def reducedModulusWith (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (c : Fin m → ℝ) (z : Fin m → EuclideanSpace ℝ (Fin n)) (δ : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, δ k * expansionConstWith g c z δ k

theorem reducedModulusWith_def {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ} :
    reducedModulusWith g c z δ = ∑ k : Fin m, δ k * expansionConstWith g c z δ k := by rfl
theorem reducedModulus_eq_reducedModulusWith :
    reducedModulus D Γ z δ = reducedModulusWith (fun l ↦ robinFunction D Γ (z l))
      (fun l ↦ robinRegularConst D Γ (z l)) z δ := by
  rw [reducedModulus_eq_sum_mul_expansionConst, reducedModulusWith_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [expansionConst_eq_expansionConstWith]

@[simp, grind =]
theorem reducedModulus_fin_one {z₁ : Fin 1 → EuclideanSpace ℝ (Fin n)} {δ₁ : Fin 1 → ℝ} :
    reducedModulus D Γ z₁ δ₁ = (δ₁ 0) ^ 2 * robinRegularConst D Γ (z₁ 0) := by
  simp [reducedModulus_def, sq]

theorem IsAdmissiblePair.reducedModulus_fin_one (h : IsAdmissiblePair D Γ)
    {z₁ : Fin 1 → EuclideanSpace ℝ (Fin n)} (hz : z₁ 0 ∈ D) (δ₁ : Fin 1 → ℝ) :
    reducedModulus D Γ z₁ δ₁ =
      -(δ₁ 0) ^ 2 * fundamentalConst n * (robinRadius D Γ (z₁ 0)) ^ (2 - (n : ℝ)) := by
  rw [Papers.arxiv_1511_01662.reducedModulus_fin_one, ← robinFunction_self,
    (h.robinFunction_self_eq hz).2]; ring

end Multipole

/-! ### 6. Admissible test functions and removability of finite exceptional sets -/

section Admissible

variable {n m : ℕ} {D Γ : Set (EuclideanSpace ℝ (Fin n))}
  {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ b : Fin m → ℝ}
  {v : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Classical gradient vanishes almost everywhere on any measurable set where $v = 0$. -/
theorem gradient_ae_eq_zero_of_eq_zero_on {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hv : ∀ x ∈ S, v x = 0) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict S, ∇ v x = 0 := by
  have hnull_coord : ∀ i : Fin n,
      MeasureTheory.volume {x | x ∈ S ∧ fderiv ℝ v x (EuclideanSpace.single i 1) ≠ 0} = 0 := by
    intro i; rcases n with _ | d; · exact i.elim0
    let e := EuclideanSpace.single i (1 : ℝ)
    let A : Set (EuclideanSpace ℝ (Fin (d + 1))) := {x | x ∈ S ∧ fderiv ℝ v x e ≠ 0}
    have hA_meas : MeasurableSet A :=
      hS.inter (((ContinuousLinearMap.apply ℝ ℝ e).measurable.comp (measurable_fderiv ℝ v))
        (measurableSet_singleton (0 : ℝ)).compl)
    let φ : ℝ × (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ))
    have hmp : MeasureTheory.MeasurePreserving φ :=
      ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i).symm _).trans
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm
    rw [← hmp.measure_preimage hA_meas.nullMeasurableSet, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_apply_symm (hA_meas.preimage φ.measurable)]
    have hslice : ∀ w : Fin d → ℝ,
        MeasureTheory.volume ((fun t : ℝ ↦ (t, w)) ⁻¹' (φ ⁻¹' A)) = 0 := fun w ↦ by
      let T : Set ℝ := (fun t : ℝ ↦ (t, w)) ⁻¹' (φ ⁻¹' A)
      have hdisc : DiscreteTopology T := by
        rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨t₀, ht₀⟩
        have hx₀ : φ (t₀, w) ∈ A := ht₀
        have hdiff : DifferentiableAt ℝ v (φ (t₀, w)) :=
          by_contra fun hnd ↦ hx₀.2 (by simp [fderiv_zero_of_not_differentiableAt hnd])
        have hline : ∀ t : ℝ, φ (t, w) = φ (t₀, w) + (t - t₀) • e := fun t ↦ by
          ext j; simp only [φ, e, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
            MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply,
            WithLp.ofLp_toLp, smul_eq_mul, PiLp.single_apply]
          by_cases hji : j = i
          · subst hji; simp
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji; simp [Fin.succAbove_ne]
        have hg : HasDerivAt (fun t : ℝ ↦ φ (t, w)) e t₀ := by
          have h0 : HasDerivAt (fun t : ℝ ↦ φ (t₀, w) + (t - t₀) • e) ((1 : ℝ) • e) t₀ :=
            (((hasDerivAt_id t₀).sub_const t₀).smul_const e).const_add (φ (t₀, w))
          simpa [one_smul] using h0.congr_of_eventuallyEq (Filter.Eventually.of_forall hline)
        have hderiv : HasDerivAt (fun t ↦ v (φ (t, w))) (fderiv ℝ v (φ (t₀, w)) e) t₀ :=
          hdiff.hasFDerivAt.comp_hasDerivAt t₀ hg
        have hev : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, v (φ (t, w)) ≠ 0 := by
          simpa [hv _ hx₀.1] using hderiv.eventually_ne hx₀.2
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
        rw [isOpen_induced_iff]; refine ⟨Metric.ball t₀ ε, Metric.isOpen_ball, ?_⟩; ext ⟨t, ht⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
        exact ⟨fun hm ↦ by_contra fun hne ↦ hball ⟨hm, hne⟩ (hv _ ht.1),
          fun h ↦ h ▸ Metric.mem_ball_self hε⟩
      exact ((HereditarilyLindelofSpace.isLindelof T).countable_of_isDiscrete ⟨hdisc⟩).measure_zero
        MeasureTheory.volume
    simp_rw [hslice]; exact MeasureTheory.lintegral_zero
  have hU_null : MeasureTheory.volume {x | x ∈ S ∧ ∇ v x ≠ 0} = 0 := by
    refine measure_mono_null (s := {x | x ∈ S ∧ ∇ v x ≠ 0})
      (t := ⋃ i : Fin n, {x | x ∈ S ∧ fderiv ℝ v x (EuclideanSpace.single i 1) ≠ 0})
      (fun x ⟨hxS, hxg⟩ ↦ ?_) (measure_iUnion_null_iff.mpr hnull_coord)
    by_contra hnot; rw [Set.mem_iUnion, not_exists] at hnot
    apply mt TauCeti.gradient_eq_zero_iff.mpr hxg; ext w
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w, map_sum, zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, EuclideanSpace.basisFun_apply,
        not_not.mp fun hne ↦ hnot i ⟨hxS, hne⟩, smul_zero]
  rw [ae_restrict_iff' hS]
  exact (measure_eq_zero_iff_ae_notMem.mp hU_null).mono fun x hx hxS ↦
    not_not.mp fun hne ↦ hx ⟨hxS, hne⟩

/-- Sobolev admissibility of a test function $v$ for $(D, \Gamma, Z, \Delta)$. -/
def IsAdmissibleFunc (D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z : Fin m → EuclideanSpace ℝ (Fin n)) (δ b : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ hD : IsBoundedDomain D, ContinuousOn v (closure D \ Set.range z) ∧ (∀ x ∈ Γ, v x = 0) ∧
    (∀ k : Fin m, Filter.Tendsto
      (fun x ↦ v x - δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)))
      (nhdsWithin (z k) {z k}ᶜ) (nhds (b k))) ∧
    ∀ r > 0, let Ω_r : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩
    ∃ W : TauCeti.W1p MeasureTheory.volume Ω_r 2,
      TauCeti.W1p.value W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] v ∧
      TauCeti.W1p.gradient W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] ∇ v

@[simp, grind =]
theorem isAdmissibleFunc_iff : IsAdmissibleFunc D Γ z δ b v ↔
    ∃ hD : IsBoundedDomain D, ContinuousOn v (closure D \ Set.range z) ∧ (∀ x ∈ Γ, v x = 0) ∧
      (∀ k : Fin m, Filter.Tendsto
        (fun x ↦ v x - δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)))
        (nhdsWithin (z k) {z k}ᶜ) (nhds (b k))) ∧
      ∀ r > 0, let Ω_r : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
        ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩
      ∃ W : TauCeti.W1p MeasureTheory.volume Ω_r 2,
        TauCeti.W1p.value W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] v ∧
        TauCeti.W1p.gradient W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] ∇ v := by rfl

theorem IsAdmissibleFunc.isBoundedDomain (h : IsAdmissibleFunc D Γ z δ b v) :
    IsBoundedDomain D := h.1
theorem IsAdmissibleFunc.continuousOn (h : IsAdmissibleFunc D Γ z δ b v) :
    ContinuousOn v (closure D \ Set.range z) := h.2.1
theorem IsAdmissibleFunc.eq_zero_on (h : IsAdmissibleFunc D Γ z δ b v) :
    ∀ x ∈ Γ, v x = 0 := h.2.2.1
theorem IsAdmissibleFunc.tendsto_sub (h : IsAdmissibleFunc D Γ z δ b v) (k : Fin m) :
    Filter.Tendsto (fun x ↦ v x - δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)))
      (nhdsWithin (z k) {z k}ᶜ) (nhds (b k)) := h.2.2.2.1 k
theorem IsAdmissibleFunc.exists_w1p_away (h : IsAdmissibleFunc D Γ z δ b v) {r : ℝ} (hr : 0 < r) :
    let Ω_r : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain h.isBoundedDomain.isOpen z r⟩
    ∃ W : TauCeti.W1p MeasureTheory.volume Ω_r 2,
      TauCeti.W1p.value W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] v ∧
      TauCeti.W1p.gradient W =ᵐ[MeasureTheory.volume.restrict (Ω_r : Set _)] ∇ v := h.2.2.2.2 r hr

theorem IsAdmissibleFunc.integrableOn_norm_gradient_sq_puncturedDomain (hn : 1 ≤ n)
    (h : IsAdmissibleFunc D Γ z δ b v) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun x ↦ ‖∇ v x‖ ^ 2) (puncturedDomain D z r)
      MeasureTheory.volume := by
  obtain ⟨W, -, hW_grad⟩ := h.exists_w1p_away hr
  rw [MeasureTheory.IntegrableOn, ← restrict_closedPuncturedDomain_eq hn]
  exact (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient W)).norm.integrable_sq.congr
    (hW_grad.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (I : Finset ι) {f : ι → X → ℝ} (h : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert j I hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j I)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Any multipole potential function `potentialFunWith g δ` built from Robin functions $(g_k, c_k)$
is Sobolev-admissible with expansion constants `expansionConstWith g c z δ`. -/
theorem isAdmissibleFunc_potentialFunWith (hD : IsBoundedDomain D)
    (hz : IsValidPoleConfig D Γ z δ) {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) :
    IsAdmissibleFunc D Γ z δ (expansionConstWith g c z δ) (potentialFunWith g δ) := by
  refine ⟨hD, continuousOn_sum_finset _ fun k _ ↦ continuousOn_const.mul
      ((hg k).continuousOn.mono fun _ hx ↦ ⟨hx.1, fun h0 ↦ hx.2 (h0 ▸ Set.mem_range_self k)⟩),
    fun x hx ↦ by
      simp only [potentialFunWith_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [(hg k).eq_zero_on x hx, mul_zero],
    tendsto_potentialFunWith_sub hz hg, fun r hr ↦ ?_⟩
  let Ω_r : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩
  have hle : ∀ k : Fin m, Ω_r ≤ (⟨D \ Metric.closedBall (z k) r,
      hD.isOpen.sdiff Metric.isClosed_closedBall⟩ : TopologicalSpace.Opens _) :=
    fun k _ hx ↦ ⟨hx.1, fun hcb ↦ hx.2 (Set.subset_iUnion
      (fun j ↦ Metric.closedBall (z j) r) k hcb)⟩
  choose W hW_val hW_grad using fun k ↦ (hg k).exists_w1p_away hr
  let W_sum : TauCeti.W1p MeasureTheory.volume Ω_r 2 :=
    ∑ k : Fin m, δ k • TauCeti.W1p.restrictL (hle k) (W k)
  have hc1_each : ∀ k : Fin m, ∀ x ∈ (Ω_r : Set _), DifferentiableAt ℝ (g k) x := fun k x hx ↦ by
    change x ∈ closedPuncturedDomain D z r at hx; rw [mem_closedPuncturedDomain_iff] at hx
    have hne : x ≠ z k := fun h ↦ by have := hx.2 k; simp [h] at this; linarith
    exact ((hg k).harmonicOnNhd x ⟨hx.1, hne⟩).1.differentiableAt (by norm_num)
  have hgrad_sum : ∀ x ∈ (Ω_r : Set _),
      ∇ (potentialFunWith g δ) x = ∑ k : Fin m, δ k • ∇ (g k) x := fun x hx ↦ by
    change (toDual ℝ _).symm (fderiv ℝ (potentialFunWith g δ) x) = _
    rw [potentialFunWith_def, fderiv_fun_sum fun k _ ↦ (hc1_each k x hx).const_mul (δ k), map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [fderiv_const_mul (hc1_each k x hx) (δ k), map_smul]; rfl
  refine ⟨W_sum, ?_, ?_⟩
  · have hterm_val : ∀ k : Fin m, ∀ᵐ x ∂MeasureTheory.volume.restrict (Ω_r : Set _),
        TauCeti.W1p.value (δ k • TauCeti.W1p.restrictL (hle k) (W k)) x = δ k * g k x := fun k ↦ by
      filter_upwards [TauCeti.W1p.value_smul_ae (δ k) (TauCeti.W1p.restrictL (hle k) (W k)),
        TauCeti.W1p.value_restrictL_ae (hle k) (W k),
        ae_restrict_of_ae_restrict_of_subset (hle k) (hW_val k)] with x h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul]
    filter_upwards [TauCeti.W1p.value_finsetSum_ae Finset.univ
      (fun k : Fin m ↦ δ k • TauCeti.W1p.restrictL (hle k) (W k)),
      ae_all_iff.mpr hterm_val] with x hx hkx
    rw [hx, potentialFunWith_apply]; exact Finset.sum_congr rfl fun k _ ↦ hkx k
  · have hgrad_lin : TauCeti.W1p.gradient W_sum =
        ∑ k : Fin m, δ k • TauCeti.W1p.gradient (TauCeti.W1p.restrictL (hle k) (W k)) := by
      simp only [W_sum, ← TauCeti.W1p.gradientL_apply, map_sum, map_smul]
    have hterm_grad : ∀ k : Fin m, ∀ᵐ x ∂MeasureTheory.volume.restrict (Ω_r : Set _),
        (δ k • TauCeti.W1p.gradient (TauCeti.W1p.restrictL (hle k) (W k))) x =
          δ k • ∇ (g k) x := fun k ↦ by
      filter_upwards [MeasureTheory.Lp.coeFn_smul (δ k)
          (TauCeti.W1p.gradient (TauCeti.W1p.restrictL (hle k) (W k))),
        TauCeti.W1p.gradient_restrictL_ae (hle k) (W k),
        ae_restrict_of_ae_restrict_of_subset (hle k) (hW_grad k)] with x h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3]
    filter_upwards [MeasureTheory.Lp.coeFn_fun_finsetSum Finset.univ
        (fun k : Fin m ↦ δ k • TauCeti.W1p.gradient (TauCeti.W1p.restrictL (hle k) (W k))),
      ae_all_iff.mpr hterm_grad, ae_restrict_mem Ω_r.isOpen.measurableSet] with x hx hkx hxΩ
    rw [hgrad_lin, hx, hgrad_sum x hxΩ]; exact Finset.sum_congr rfl fun k _ ↦ hkx k

theorem IsWeakRobinPair.isAdmissibleFunc_potentialFun (hpair : IsWeakRobinPair D Γ)
    (hz : IsValidPoleConfig D Γ z δ) :
    IsAdmissibleFunc D Γ z δ (expansionConst D Γ z δ) (potentialFun D Γ z δ) := by
  have hexp_eq : expansionConst D Γ z δ = expansionConstWith (fun l ↦ robinFunction D Γ (z l))
      (fun l ↦ robinRegularConst D Γ (z l)) z δ :=
    funext fun _ ↦ expansionConst_eq_expansionConstWith
  rw [potentialFun_eq_potentialFunWith, hexp_eq]
  exact isAdmissibleFunc_potentialFunWith hpair.isBoundedDomain hz
    (fun l ↦ robinFunction_self ▸ hpair.isRobinFunction_robinFunction (hz.mem l))

/-- Locally-Lipschitz-off-finite-set admissibility predicate for $(D, \Gamma, Z, \Delta)$. -/
def IsLocallyLipOffFiniteAdmissible (D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z : Fin m → EuclideanSpace ℝ (Fin n)) (δ b : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsBoundedDomain D ∧
  (∃ E : Set (EuclideanSpace ℝ (Fin n)), E.Finite ∧ LocallyLipschitzOn (D \ (Set.range z ∪ E)) v) ∧
  ContinuousOn v (closure D \ Set.range z) ∧ (∀ x ∈ Γ, v x = 0) ∧
  (∀ k : Fin m, Filter.Tendsto
    (fun x ↦ v x - δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)))
    (nhdsWithin (z k) {z k}ᶜ) (nhds (b k))) ∧
  ∀ r > 0, MeasureTheory.IntegrableOn (fun x ↦ ‖∇ v x‖ ^ 2) (puncturedDomain D z r)
    MeasureTheory.volume
@[simp, grind =]
theorem isLocallyLipOffFiniteAdmissible_iff : IsLocallyLipOffFiniteAdmissible D Γ z δ b v ↔
    IsBoundedDomain D ∧
    (∃ E : Set (EuclideanSpace ℝ (Fin n)), E.Finite ∧
      LocallyLipschitzOn (D \ (Set.range z ∪ E)) v) ∧
    ContinuousOn v (closure D \ Set.range z) ∧ (∀ x ∈ Γ, v x = 0) ∧
    (∀ k : Fin m, Filter.Tendsto
      (fun x ↦ v x - δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)))
      (nhdsWithin (z k) {z k}ᶜ) (nhds (b k))) ∧
    ∀ r > 0, MeasureTheory.IntegrableOn (fun x ↦ ‖∇ v x‖ ^ 2) (puncturedDomain D z r)
      MeasureTheory.volume := by rfl

private lemma tendsto_integral_one_sub_mul {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cont : ∀ k, Continuous (ψ k)) (h1ψ_abs : ∀ k x, |1 - ψ k x| ≤ 1)
    (hψ_tendsto : ∀ᵐ x ∂MeasureTheory.volume, Filter.Tendsto (fun k ↦ 1 - ψ k x) atTop (𝓝 1))
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Integrable F MeasureTheory.volume) :
    Filter.Tendsto (fun k ↦ ∫ x, (1 - ψ k x) * F x) atTop (𝓝 (∫ x, F x)) := by
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖)
    (fun k ↦ ((continuous_const.sub (hψ_cont k)).aestronglyMeasurable).mul hF.aestronglyMeasurable)
    hF.norm (fun k ↦ ae_of_all _ fun x ↦ ?_)
    (hψ_tendsto.mono fun x hx ↦ by simpa using hx.mul_const (F x))
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (h1ψ_abs k x)

private lemma tendsto_integral_cutoff_err_zero (hn : 2 ≤ n)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (p w : EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφs : tsupport φ ⊆ Ω)
    {Kφ M c : ℝ} (hKφ0 : 0 ≤ Kφ) (hM0 : 0 ≤ M) (hc0 : 0 ≤ c)
    (hφ_bdd : ∀ x, |φ x| ≤ Kφ) (hv_bdd : ∀ x ∈ (Ω : Set _), |v x| ≤ M)
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hψ_smooth : ∀ k, ContDiff ℝ ∞ (ψ k))
    (hψ_tsupp : ∀ k, tsupport (ψ k) ⊆ Metric.closedBall p (2 * ((k : ℝ) + 1)⁻¹))
    (hψ_grad : ∀ k x, ‖∇ (ψ k) x‖ ≤ c / (2 * ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 1)⁻¹)) :
    Filter.Tendsto (fun k ↦ ∫ x, lineDeriv ℝ (ψ k) x w * φ x * v x) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let V₁ : ℝ := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let C_err : ℝ := c * ‖w‖ * Kφ * M * 2 ^ n * V₁
  have hpow_tend : Filter.Tendsto (fun k : ℕ ↦ C_err * (ε k) ^ (n - 1)) atTop (𝓝 0) := by
    have h0 : Filter.Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [zero_pow (show n - 1 ≠ 0 by omega)] using (h0.pow (n - 1)).const_mul C_err
  refine squeeze_zero_norm (fun k ↦ ?_) hpow_tend
  have hε_pos : 0 < ε k := by positivity
  have hgrad_bound : ∀ x, ‖lineDeriv ℝ (ψ k) x w * φ x * v x‖ ≤
      (Metric.closedBall p (2 * ε k)).indicator (fun _ ↦ c / ε k * ‖w‖ * Kφ * M) x := fun x ↦ by
    have hld : lineDeriv ℝ (ψ k) x w = ⟪∇ (ψ k) x, w⟫_ℝ := by
      rw [(((hψ_smooth k).differentiable (by simp) x).lineDeriv_eq_fderiv), ← inner_gradient_left]
    by_cases hx_cb : x ∈ Metric.closedBall p (2 * ε k)
    · rw [Set.indicator_of_mem hx_cb, hld, norm_mul, norm_mul, Real.norm_eq_abs (φ x),
        Real.norm_eq_abs (v x), mul_assoc ‖_‖]
      have hφv : |φ x| * |v x| ≤ Kφ * M := by
        by_cases hxΩ : x ∈ (Ω : Set _)
        · exact mul_le_mul (hφ_bdd x) (hv_bdd x hxΩ) (abs_nonneg _) hKφ0
        · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (hφs h), mul_nonneg hKφ0 hM0]
      have hg_le : ‖⟪∇ (ψ k) x, w⟫_ℝ‖ ≤ c / ε k * ‖w‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (by simpa [ε, show 2 * ε k - ε k = ε k by ring] using hψ_grad k x) (norm_nonneg w))
      exact (mul_le_mul hg_le hφv (by positivity) (by positivity)).trans_eq (by ring)
    · simp [Set.indicator_of_notMem hx_cb, hld,
        TauCeti.gradient_of_notMem_tsupport fun h ↦ hx_cb (hψ_tsupp k h)]
  refine ((MeasureTheory.norm_integral_le_integral_norm _).trans
    (MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)) (ae_of_all _ hgrad_bound))).trans_eq ?_
  have h2ε : 0 ≤ 2 * ε k := by positivity
  rw [MeasureTheory.integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm,
    Measure.real_def, MeasureTheory.Measure.addHaar_closedBall _ p h2ε, ENNReal.toReal_mul,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg h2ε n), ← Measure.real_def,
    mul_pow, show (ε k) ^ n = ε k * (ε k) ^ (n - 1) by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]]
  dsimp only [C_err, V₁]; field_simp [hε_pos.ne']

private theorem hasWeakFDerivOn_of_sdiff_singleton (hn : 2 ≤ n)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {D' : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (p : EuclideanSpace ℝ (Fin n)) (hv_loc : LocallyIntegrableOn v Ω MeasureTheory.volume)
    (hD'_loc : LocallyIntegrableOn D' Ω MeasureTheory.volume)
    {M : ℝ} (hM0 : 0 ≤ M) (hv_bdd : ∀ x ∈ (Ω : Set _), |v x| ≤ M)
    (hweak : TauCeti.HasWeakFDerivOn MeasureTheory.volume
      ⟨(Ω : Set _) \ {p}, Ω.isOpen.sdiff isClosed_singleton⟩ v D') :
    TauCeti.HasWeakFDerivOn MeasureTheory.volume Ω v D' := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [TauCeti.hasWeakFDerivOn_iff]; intro w
  have hD'w_loc : LocallyIntegrableOn (fun x ↦ D' x w) Ω MeasureTheory.volume := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ w).locallyIntegrableOn_comp hD'_loc
  rw [TauCeti.hasWeakLineDerivOn_iff hv_loc hD'w_loc]; intro φ hφ hφc hφs
  let Φ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨c, hc0, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  choose ψ hψ_smooth hψ_range hψ_one hψ_tsupp hψ_grad _ using
    fun k ↦ hcut p (hε_pos k).le (lt_two_mul_self (hε_pos k))
  have hid_k : ∀ k : ℕ, ∫ x, lineDeriv ℝ (fun y ↦ (1 - ψ k y) * φ y) x w • v x =
      -∫ x, (1 - ψ k x) * (φ x • D' x w) := fun k ↦ by
    have hts : tsupport (fun y ↦ (1 - ψ k y) * φ y) ⊆ (Ω : Set _) \ {p} := fun x hx ↦ by
      refine ⟨(tsupport_mul_subset_right.trans hφs) hx, ?_⟩; rintro rfl
      exact (notMem_tsupport_iff_eventuallyEq.mpr (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hε_pos k)))
        fun y hy ↦ by simp [hψ_one k (Metric.ball_subset_closedBall hy)])) hx
    simpa only [smul_eq_mul, mul_assoc] using (TauCeti.hasWeakLineDerivOn_iff
      (hv_loc.mono_set sdiff_subset) (hD'w_loc.mono_set sdiff_subset)).mp
      (hweak.hasWeakLineDerivOn w) _ ((contDiff_const.sub (hψ_smooth k)).mul hφ) hφc.mul_left hts
  have h1ψ_abs : ∀ k x, |1 - ψ k x| ≤ 1 := fun k x ↦ by
    have hm := hψ_range k (Set.mem_range_self x)
    rw [abs_of_nonneg (sub_nonneg.mpr hm.2)]; linarith [hm.1]
  have hψ_tendsto : ∀ᵐ x ∂MeasureTheory.volume,
      Filter.Tendsto (fun k ↦ 1 - ψ k x) atTop (𝓝 1) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton p)] with x (hxp : x ≠ p)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / dist x p)
    refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop N).mono fun k hk ↦ ?_)
    have hlt : 2 * ε k < dist x p := by
      dsimp only [ε]; rw [mul_inv_lt_iff₀ (by positivity)]
      have hN' : 2 < dist x p * (N : ℝ) := (div_lt_iff₀' (dist_pos.mpr hxp)).mp hN
      have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [dist_pos.mpr hxp]
    simp [image_eq_zero_of_notMem_tsupport fun h ↦ not_le_of_gt hlt
      (Metric.mem_closedBall.mp (hψ_tsupp k h))]
  have hint_lhs1 : Integrable (fun x ↦ lineDeriv ℝ φ x w • v x) MeasureTheory.volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hv_loc Φ w
  have hlhs_split : ∀ k : ℕ, ∫ x, lineDeriv ℝ (fun y ↦ (1 - ψ k y) * φ y) x w • v x =
      (∫ x, (1 - ψ k x) * (lineDeriv ℝ φ x w • v x)) -
        ∫ x, lineDeriv ℝ (ψ k) x w * φ x * v x := fun k ↦ by
    have hprod : ∀ x, lineDeriv ℝ (fun y ↦ (1 - ψ k y) * φ y) x w • v x =
        (1 - ψ k x) * (lineDeriv ℝ φ x w • v x) - lineDeriv ℝ (ψ k) x w * φ x * v x := fun x ↦ by
      have hdψ := ((hψ_smooth k).differentiable (by simp)) x
      have hd1 := (differentiableAt_const (1 : ℝ)).sub hdψ
      have hd2 := (hφ.differentiable (by simp)) x
      change lineDeriv ℝ (((fun _ ↦ (1 : ℝ)) - ψ k) * φ) x w • v x = _
      rw [(hd1.mul hd2).lineDeriv_eq_fderiv, fderiv_mul hd1 hd2,
        fderiv_sub (differentiableAt_const (1 : ℝ)) hdψ, (hasFDerivAt_const (1 : ℝ) x).fderiv,
        zero_sub, hd2.lineDeriv_eq_fderiv, hdψ.lineDeriv_eq_fderiv]
      simp only [Pi.sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul]; ring
    have hint1 := hint_lhs1.bdd_mul
      (contDiff_const.sub (hψ_smooth k)).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact h1ψ_abs k x)
    have hΨ_eq : (fun x ↦ lineDeriv ℝ (ψ k) x w * φ x) = fun x ↦ fderiv ℝ (ψ k) x w * φ x := by
      ext x; rw [(((hψ_smooth k).differentiable (by simp)) x).lineDeriv_eq_fderiv]
    let Ψk : 𝓓(Ω, ℝ) := ⟨fun x ↦ lineDeriv ℝ (ψ k) x w * φ x,
      hΨ_eq ▸ (((hψ_smooth k).fderiv_right (by simp)).clm_apply contDiff_const).mul hφ,
      hφc.mul_left, tsupport_mul_subset_right.trans hφs⟩
    simp_rw [hprod]; exact MeasureTheory.integral_sub hint1
      (by simpa [Ψk, mul_assoc, smul_eq_mul] using Ψk.integrable_smul hv_loc)
  have htend_lhs : Filter.Tendsto
      (fun k ↦ ∫ x, lineDeriv ℝ (fun y ↦ (1 - ψ k y) * φ y) x w • v x)
      atTop (𝓝 (∫ x, lineDeriv ℝ φ x w • v x)) := by
    simp_rw [hlhs_split]
    simpa using (tendsto_integral_one_sub_mul (fun k ↦ (hψ_smooth k).continuous) h1ψ_abs
      hψ_tendsto hint_lhs1).sub (tendsto_integral_cutoff_err_zero hn p w hφs (le_max_right Mφ 0)
      hM0 hc0 (fun x ↦ (Real.norm_eq_abs (φ x) ▸ hMφ x).trans (le_max_left Mφ 0)) hv_bdd
      hψ_smooth hψ_tsupp hψ_grad)
  have htend_rhs := (tendsto_integral_one_sub_mul (fun k ↦ (hψ_smooth k).continuous) h1ψ_abs
    hψ_tendsto (Φ.integrable_smul hD'w_loc)).neg
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr fun k ↦ (hid_k k).symm)

private theorem hasWeakFDerivOn_of_sdiff_finite (hn : 2 ≤ n)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : E.Finite)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {D' : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)} {M : ℝ} :
    0 ≤ M → (∀ x ∈ (Ω : Set _), |v x| ≤ M) → LocallyIntegrableOn v Ω MeasureTheory.volume →
    LocallyIntegrableOn D' Ω MeasureTheory.volume →
    TauCeti.HasWeakFDerivOn MeasureTheory.volume
      ⟨(Ω : Set _) \ E, Ω.isOpen.sdiff hE.isClosed⟩ v D' →
    TauCeti.HasWeakFDerivOn MeasureTheory.volume Ω v D' := by
  refine Set.Finite.induction_on E hE (fun _ _ _ _ hweak ↦
    (TopologicalSpace.Opens.ext (by ext x; simp) :
      (⟨(Ω : Set _) \ ∅, Ω.isOpen.sdiff isClosed_empty⟩ : TopologicalSpace.Opens _) = Ω) ▸ hweak)
    fun {p F} _ hF ih hM0 hv_bdd hv_loc hD'_loc hweak ↦ ?_
  let Ω_F : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set _) \ F, Ω.isOpen.sdiff hF.isClosed⟩
  have hopen_eq : (⟨(Ω_F : Set _) \ {p}, Ω_F.isOpen.sdiff isClosed_singleton⟩ :
      TopologicalSpace.Opens _) =
      ⟨(Ω : Set _) \ insert p F, Ω.isOpen.sdiff (hF.insert p).isClosed⟩ :=
    TopologicalSpace.Opens.ext (by
      ext x; dsimp only [Ω_F]; simp only [TopologicalSpace.Opens.coe_mk, Set.mem_sdiff,
        Set.mem_singleton_iff, Set.mem_insert_iff]; tauto)
  exact ih hM0 hv_bdd hv_loc hD'_loc (hasWeakFDerivOn_of_sdiff_singleton hn p
    (hv_loc.mono_set sdiff_subset) (hD'_loc.mono_set sdiff_subset)
    hM0 (fun x hx ↦ hv_bdd x hx.1) (hopen_eq.symm ▸ hweak))

/-- **Every locally-Lipschitz-off-finite-set admissible function is Sobolev-admissible.** -/
theorem IsLocallyLipOffFiniteAdmissible.isAdmissibleFunc (hn : 3 ≤ n)
    (h : IsLocallyLipOffFiniteAdmissible D Γ z δ b v) : IsAdmissibleFunc D Γ z δ b v := by
  rcases h with ⟨hD, ⟨E, hE_fin, hlip⟩, hcont, hdir, hexp, hint⟩
  refine ⟨hD, hcont, hdir, hexp, fun r hr ↦ ?_⟩
  let Ω_r : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) := closure D \ ⋃ k : Fin m, Metric.ball (z k) r
  have hK_cpt : IsCompact K := hD.isCompact_closure.of_isClosed_subset
    (isClosed_closure.sdiff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)) sdiff_subset
  have hK_sub : K ⊆ closure D \ Set.range z := fun _ hx ↦
    ⟨hx.1, by rintro ⟨k, rfl⟩; exact hx.2 (Set.mem_iUnion.mpr ⟨k, Metric.mem_ball_self hr⟩)⟩
  have hΩK : (Ω_r : Set _) ⊆ K := fun _ hx ↦
    ⟨subset_closure hx.1,
      fun hb ↦ hx.2 (Set.iUnion_mono (fun _ ↦ Metric.ball_subset_closedBall) hb)⟩
  have hv_memLp : MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (Ω_r : Set _)) :=
    (hcont.mono hK_sub).memLp_restrict_of_subset_isCompact hK_cpt Ω_r.isOpen.measurableSet hΩK 2
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hcont.mono hK_sub)
  have hsub_punct : (Ω_r : Set _) ⊆ puncturedDomain D z r := fun _ hx ↦
    ⟨hx.1, fun hb ↦ hx.2 (Set.iUnion_mono (fun _ ↦ Metric.ball_subset_closedBall) hb)⟩
  have hD'_memLp : MeasureTheory.MemLp (fderiv ℝ v) 2
      (MeasureTheory.volume.restrict (Ω_r : Set _)) :=
    (memLp_two_iff_integrable_sq_norm (measurable_fderiv ℝ v).aestronglyMeasurable).mpr
      (((hint r hr).mono_set hsub_punct).congr_fun
        (fun _ _ ↦ by dsimp only; rw [TauCeti.norm_gradient_eq_norm_fderiv])
        Ω_r.isOpen.measurableSet)
  have hlt_Ω : MeasureTheory.volume (Ω_r : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
    (measure_mono (fun _ hx ↦ hx.1 : (Ω_r : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)).trans_lt
      hD.measure_lt_top
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Ω_r : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa using hlt_Ω⟩
  let U' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω_r : Set _) \ E, Ω_r.isOpen.sdiff hE_fin.isClosed⟩
  have hU'_sub : (U' : Set _) ⊆ D \ (Set.range z ∪ E) := fun _ ⟨⟨hxD, hx_cb⟩, hxE⟩ ↦
    ⟨hxD, fun h ↦ h.elim
      (by rintro ⟨k, rfl⟩; exact hx_cb (Set.mem_iUnion.mpr ⟨k, Metric.mem_closedBall_self hr.le⟩))
      hxE⟩
  exact TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hv_memLp hD'_memLp
    (hasWeakFDerivOn_of_sdiff_finite (by omega) E hE_fin (le_max_right M₀ 0)
      (fun x hx ↦ (Real.norm_eq_abs (v x) ▸ hM₀ x (hΩK hx)).trans (le_max_left M₀ 0))
      (MeasureTheory.IntegrableOn.locallyIntegrableOn (hv_memLp.integrable one_le_two))
      (MeasureTheory.IntegrableOn.locallyIntegrableOn (hD'_memLp.integrable one_le_two))
      ((hlip.mono hU'_sub).hasWeakFDerivOn_fderiv))
end Admissible
end Papers.arxiv_1511_01662
end
