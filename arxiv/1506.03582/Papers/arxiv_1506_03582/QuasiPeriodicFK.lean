module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xifeng Su, Rafael de la Llave, "A
   continuous family of equilibria in ferromagnetic media are ground states", arXiv:1506.03582
   (v1), https://arxiv.org/abs/1506.03582. Original paper copyright (c) 2015 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_1506_03582.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Quasi-Periodic Frenkel–Kontorova Models on `UnitAddTorus (Fin d)`

This module formalizes Section 3.2 of Xifeng Su and Rafael de la Llave (`arXiv:1506.03582v1`)
under standard Lean axioms: torus calculus on `UnitAddTorus (Fin d)`, the standalone discrete
Hilbert-integral / finite-segment proof of Theorem 15, embedding into
`InteractionPotential ℤ` verifying `IsFerromagnetic`, `IsStrictFoliation`,
`IsFerromagneticTransitive`, `IsCoerciveInteraction`, `IsFiniteRangeInteraction`, and
`IsSummableInteraction` together with `isGroundState_qpFKPotential_via_main`, and a non-flat
nonlinear witness on `UnitAddTorus (Fin 2)` with `α = ![1, √2]`.

## Source correspondence

* `paper5.tex`, lines 941–1051 (Eqs. (25)–(31), Theorem 15).
-/

public section

namespace Papers.arxiv_1506_03582

open Filter Topology Set MeasureTheory

/-! ### Torus calculus and quasi-periodic FK setup -/

section TorusCalculus

/-- Canonical quotient lift from `Fin d → ℝ` to `UnitAddTorus (Fin d)`. -/
noncomputable def torusLift {d : ℕ} (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun r ↦ (x r : UnitAddCircle)

/-- Unfolding identity for `torusLift`. -/
theorem torusLift_def {d : ℕ} :
    (torusLift : (Fin d → ℝ) → UnitAddTorus (Fin d)) = fun x r ↦ (x r : UnitAddCircle) := by rfl

/-- Pointwise evaluation of `torusLift`. -/
@[simp]
theorem torusLift_apply {d : ℕ} (x : Fin d → ℝ) (r : Fin d) :
    torusLift x r = (x r : UnitAddCircle) := by rfl

/-- `torusLift` preserves addition. -/
theorem torusLift_add {d : ℕ} (x y : Fin d → ℝ) :
    torusLift (x + y) = torusLift x + torusLift y := by
  rfl

/-- `torusLift` preserves subtraction. -/
theorem torusLift_sub {d : ℕ} (x y : Fin d → ℝ) :
    torusLift (x - y) = torusLift x - torusLift y := by
  rfl

/-- The linear ray `t ↦ (t • α) mod ℤᵈ` on `UnitAddTorus (Fin d)`. -/
noncomputable def torusRay {d : ℕ} (α : Fin d → ℝ) (t : ℝ) : UnitAddTorus (Fin d) :=
  fun r ↦ ((t * α r : ℝ) : UnitAddCircle)

/-- Unfolding identity for `torusRay`. -/
theorem torusRay_def {d : ℕ} (α : Fin d → ℝ) :
    torusRay α = fun t r ↦ ((t * α r : ℝ) : UnitAddCircle) := by rfl

/-- Pointwise evaluation of `torusRay`. -/
@[simp]
theorem torusRay_apply {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (r : Fin d) :
    torusRay α t r = ((t * α r : ℝ) : UnitAddCircle) := by rfl

/-- `torusRay α t` equals `torusLift (t • α)`. -/
theorem torusRay_eq_torusLift {d : ℕ} (α : Fin d → ℝ) (t : ℝ) :
    torusRay α t = torusLift (t • α) := by rfl

/-- `torusRay α 0` is the zero element on the torus. -/
@[simp]
theorem torusRay_zero {d : ℕ} (α : Fin d → ℝ) : torusRay α 0 = 0 := by
  ext r; simp [torusRay_apply]

/-- `torusRay` is additive in the scalar parameter `t`. -/
theorem torusRay_add {d : ℕ} (α : Fin d → ℝ) (s t : ℝ) :
    torusRay α (s + t) = torusRay α s + torusRay α t := by ext r; simp [torusRay_apply, add_mul]

/-- `torusRay` respects subtraction in the scalar parameter. -/
theorem torusRay_sub {d : ℕ} (α : Fin d → ℝ) (s t : ℝ) :
    torusRay α (s - t) = torusRay α s - torusRay α t := by ext r; simp [torusRay_apply, sub_mul]

/-- `torusLift` is an open quotient map onto `UnitAddTorus (Fin d)`. -/
theorem isOpenQuotientMap_torusLift (d : ℕ) :
    IsOpenQuotientMap (torusLift : (Fin d → ℝ) → UnitAddTorus (Fin d)) := by
  change IsOpenQuotientMap (Pi.map fun _ : Fin d ↦ (QuotientAddGroup.mk : ℝ → UnitAddCircle))
  exact IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

/-- A torus function `f` is `C^n` when `x ↦ f (torusLift x)` is `ContDiff ℝ n`. -/
def IsContDiffTorus {d : ℕ} (n : ℕ∞) (f : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ContDiff ℝ n (fun x : Fin d → ℝ ↦ f (torusLift x))

/-- Characterization of `IsContDiffTorus`. -/
@[simp]
theorem isContDiffTorus_iff {d : ℕ} {n : ℕ∞} {f : UnitAddTorus (Fin d) → ℝ} :
    IsContDiffTorus n f ↔ ContDiff ℝ n (fun x : Fin d → ℝ ↦ f (torusLift x)) := by rfl

/-- Lowering the regularity order of `IsContDiffTorus`. -/
theorem IsContDiffTorus.of_le {d : ℕ} {m n : ℕ∞} (hmn : m ≤ n)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : IsContDiffTorus n f) : IsContDiffTorus m f :=
  (isContDiffTorus_iff.mp hf).of_le (WithTop.coe_le_coe.mpr hmn)

/-- Every `C^n` function on `UnitAddTorus (Fin d)` is continuous. -/
theorem IsContDiffTorus.continuous {d : ℕ} {n : ℕ∞} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsContDiffTorus n f) : Continuous f :=
  (isOpenQuotientMap_torusLift d).isQuotientMap.continuous_iff.mpr
    (isContDiffTorus_iff.mp hf).continuous

/-- Every `C^n` function on compact `UnitAddTorus (Fin d)` is uniformly bounded. -/
theorem IsContDiffTorus.exists_bounded {d : ℕ} {n : ℕ∞} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsContDiffTorus n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : UnitAddTorus (Fin d), |f σ| ≤ C := by
  obtain ⟨σ₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hf.continuous.abs.continuousOn
  exact ⟨|f σ₀|, abs_nonneg _, fun σ ↦ hmax (Set.mem_univ σ)⟩

/-- Directional derivative `(α · ∇) f` along `α : Fin d → ℝ` on `UnitAddTorus (Fin d)`. -/
noncomputable def torusDirDeriv {d : ℕ} (α : Fin d → ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) (σ : UnitAddTorus (Fin d)) : ℝ :=
  deriv (fun t : ℝ ↦ f (σ + torusRay α t)) 0

/-- Unfolding identity for `torusDirDeriv`. -/
theorem torusDirDeriv_def {d : ℕ} (α : Fin d → ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    torusDirDeriv α f = fun σ ↦ deriv (fun t : ℝ ↦ f (σ + torusRay α t)) 0 := by rfl

/-- Pointwise evaluation of `torusDirDeriv`. -/
theorem torusDirDeriv_apply {d : ℕ} (α : Fin d → ℝ) (f : UnitAddTorus (Fin d) → ℝ)
    (σ : UnitAddTorus (Fin d)) :
    torusDirDeriv α f σ = deriv (fun t : ℝ ↦ f (σ + torusRay α t)) 0 := by rfl

private theorem hasDerivAt_torusLift_line {d : ℕ} (x₀ α : Fin d → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ x₀ + t • α) α t₀ := by
  simpa using (hasDerivAt_id' t₀).smul_const α |>.const_add x₀

private theorem torusDirDeriv_torusLift_eq {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsContDiffTorus 1 f) (α : Fin d → ℝ) :
    (fun x : Fin d → ℝ ↦ torusDirDeriv α f (torusLift x)) =
      fun x : Fin d → ℝ ↦ fderiv ℝ (fun y ↦ f (torusLift y)) x α := by
  have hg : Differentiable ℝ (fun y : Fin d → ℝ ↦ f (torusLift y)) :=
    (isContDiffTorus_iff.mp hf).differentiable (by simp)
  ext x
  have heq0 : (fun t : ℝ ↦ f (torusLift x + torusRay α t)) =
      fun t : ℝ ↦ f (torusLift (x + t • α)) := by
    ext t; rw [torusRay_eq_torusLift, ← torusLift_add]
  have hx0 : x + (0 : ℝ) • α = x := by simp
  have h_at : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ f (torusLift y)) (x + (0 : ℝ) • α) :=
    hx0.symm ▸ hg x
  have hd : HasDerivAt ((fun y : Fin d → ℝ ↦ f (torusLift y)) ∘ fun t : ℝ ↦ x + t • α)
      (fderiv ℝ (fun y ↦ f (torusLift y)) x α) 0 := by
    have h1 := h_at.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_torusLift_line x α 0)
    rwa [hx0] at h1
  have hline : HasDerivAt (fun t : ℝ ↦ f (torusLift x + torusRay α t))
      (fderiv ℝ (fun y ↦ f (torusLift y)) x α) 0 := by rw [heq0]; exact hd
  rw [torusDirDeriv_apply, hline.deriv]

/-- For a `C^1` torus function `f`, `t ↦ f (σ + torusRay α t)` has derivative
`torusDirDeriv α f (σ + torusRay α t₀)` at every `t₀ : ℝ`. -/
theorem IsContDiffTorus.hasDerivAt_torusRay {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsContDiffTorus 1 f) (α : Fin d → ℝ) (σ : UnitAddTorus (Fin d)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (σ + torusRay α t))
      (torusDirDeriv α f (σ + torusRay α t₀)) t₀ := by
  have hg : Differentiable ℝ (fun y : Fin d → ℝ ↦ f (torusLift y)) :=
    (isContDiffTorus_iff.mp hf).differentiable (by simp)
  obtain ⟨x₀, rfl⟩ := (isOpenQuotientMap_torusLift d).surjective σ
  have heq : (fun t : ℝ ↦ f (torusLift x₀ + torusRay α t)) =
      fun t : ℝ ↦ f (torusLift (x₀ + t • α)) := by
    ext t; rw [torusRay_eq_torusLift, ← torusLift_add]
  have h1 : HasDerivAt (fun t : ℝ ↦ f (torusLift x₀ + torusRay α t))
      (fderiv ℝ (fun y ↦ f (torusLift y)) (x₀ + t₀ • α) α) t₀ := by
    rw [heq]
    exact (hg (x₀ + t₀ • α)).hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_torusLift_line x₀ α t₀)
  have hrep : torusLift x₀ + torusRay α t₀ = torusLift (x₀ + t₀ • α) := by
    rw [torusRay_eq_torusLift, ← torusLift_add]
  rw [hrep, congrFun (torusDirDeriv_torusLift_eq hf α) _]; exact h1

/-- At `t = 0`, `IsContDiffTorus.hasDerivAt_torusRay` gives `torusDirDeriv α f σ`. -/
theorem IsContDiffTorus.hasDerivAt_torusRay_zero {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsContDiffTorus 1 f) (α : Fin d → ℝ) (σ : UnitAddTorus (Fin d)) :
    HasDerivAt (fun t : ℝ ↦ f (σ + torusRay α t)) (torusDirDeriv α f σ) 0 := by
  simpa using hf.hasDerivAt_torusRay α σ 0

/-- If `f` is `C^2` on `UnitAddTorus (Fin d)`, then `torusDirDeriv α f` is `C^1`. -/
theorem torusDirDeriv_isContDiffTorus {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsContDiffTorus 2 f) (α : Fin d → ℝ) : IsContDiffTorus 1 (torusDirDeriv α f) := by
  rw [isContDiffTorus_iff, torusDirDeriv_torusLift_eq (hf.of_le (by simp)) α]
  have hfderiv : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ (fun y : Fin d → ℝ ↦ f (torusLift y))) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp (isContDiffTorus_iff.mp hf)).2.2
  exact hfderiv.clm_apply contDiff_const

/-- If `f` is `C^1` on `UnitAddTorus (Fin d)`, then `torusDirDeriv α f` is continuous. -/
theorem continuous_torusDirDeriv {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsContDiffTorus 1 f) (α : Fin d → ℝ) : Continuous (torusDirDeriv α f) := by
  refine (isOpenQuotientMap_torusLift d).isQuotientMap.continuous_iff.mpr ?_
  change Continuous (fun x : Fin d → ℝ ↦ torusDirDeriv α f (torusLift x))
  rw [torusDirDeriv_torusLift_eq hf α]
  exact ((isContDiffTorus_iff.mp hf).continuous_fderiv (by simp)).clm_apply continuous_const

/-- Nearest-neighbor FK bond energy `H(x, y) = (1 / 2) * (x - y)^2 - V (torusRay α x)`. -/
noncomputable def qpFKBondEnergy {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (α : Fin d → ℝ)
    (x y : ℝ) : ℝ := (1 / 2) * (x - y) ^ 2 - V (torusRay α x)

/-- Unfolding identity for `qpFKBondEnergy`. -/
theorem qpFKBondEnergy_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (α : Fin d → ℝ) (x y : ℝ) :
    qpFKBondEnergy V α x y = (1 / 2) * (x - y) ^ 2 - V (torusRay α x) := by rfl

/-- Finite-segment energy `S_m^n(v) = ∑ i ∈ Icc m n, H(v i, v (i + 1))`. -/
noncomputable def qpFKSegmentEnergy {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (α : Fin d → ℝ)
    (m n : ℤ) (v : ℤ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc m n, qpFKBondEnergy V α (v i) (v (i + 1))

/-- Unfolding identity for `qpFKSegmentEnergy`. -/
theorem qpFKSegmentEnergy_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (α : Fin d → ℝ)
    (m n : ℤ) (v : ℤ → ℝ) :
    qpFKSegmentEnergy V α m n v =
      ∑ i ∈ Finset.Icc m n, qpFKBondEnergy V α (v i) (v (i + 1)) := by rfl

/-- Discrete FK equilibrium equation `u(n + 1) + u(n - 1) - 2 u(n) + ∂_α V(u(n) α) = 0`. -/
def IsQPFKEquilibrium {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (α : Fin d → ℝ) (u : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, u (n + 1) + u (n - 1) - 2 * u n + torusDirDeriv α V (torusRay α (u n)) = 0

/-- Characterization of `IsQPFKEquilibrium`. -/
@[simp]
theorem isQPFKEquilibrium_iff {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} {α : Fin d → ℝ}
    {u : ℤ → ℝ} :
    IsQPFKEquilibrium V α u ↔ ∀ n : ℤ,
      u (n + 1) + u (n - 1) - 2 * u n + torusDirDeriv α V (torusRay α (u n)) = 0 := by rfl

/-- Hull equation for the quasi-periodic FK model on `UnitAddTorus (Fin d)`. -/
def IsQPFKHullSolution {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (α : Fin d → ℝ)
    (ω : ℝ) (h : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ σ : UnitAddTorus (Fin d), h (σ + torusRay α ω) + h (σ - torusRay α ω) - 2 * h σ +
    torusDirDeriv α V (σ + torusRay α (h σ)) = 0

/-- Characterization of `IsQPFKHullSolution`. -/
@[simp]
theorem isQPFKHullSolution_iff {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ} {α : Fin d → ℝ}
    {ω : ℝ} {h : UnitAddTorus (Fin d) → ℝ} :
    IsQPFKHullSolution V α ω h ↔ ∀ σ : UnitAddTorus (Fin d),
      h (σ + torusRay α ω) + h (σ - torusRay α ω) - 2 * h σ +
        torusDirDeriv α V (σ + torusRay α (h σ)) = 0 := by rfl

/-- Phase-shifted hull function `h_β(σ) = h(σ + β α) + β`. -/
noncomputable def qpFKShiftedHull {d : ℕ} (α : Fin d → ℝ)
    (h : UnitAddTorus (Fin d) → ℝ) (β : ℝ) (σ : UnitAddTorus (Fin d)) : ℝ :=
  h (σ + torusRay α β) + β

/-- Pointwise evaluation of `qpFKShiftedHull`. -/
@[simp]
theorem qpFKShiftedHull_apply {d : ℕ} (α : Fin d → ℝ) (h : UnitAddTorus (Fin d) → ℝ)
    (β : ℝ) (σ : UnitAddTorus (Fin d)) :
    qpFKShiftedHull α h β σ = h (σ + torusRay α β) + β := by rfl

/-- Quasi-periodic FK configuration leaf `u^β_n = n ω + h_β(n ω α)`. -/
noncomputable def qpFKHullConfig {d : ℕ} (α : Fin d → ℝ) (ω : ℝ)
    (h : UnitAddTorus (Fin d) → ℝ) (β : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) * ω + qpFKShiftedHull α h β (torusRay α ((n : ℝ) * ω))

/-- Pointwise evaluation of `qpFKHullConfig`. -/
theorem qpFKHullConfig_apply {d : ℕ} (α : Fin d → ℝ) (ω : ℝ) (h : UnitAddTorus (Fin d) → ℝ)
    (β : ℝ) (n : ℤ) : qpFKHullConfig α ω h β n =
      (n : ℝ) * ω + qpFKShiftedHull α h β (torusRay α ((n : ℝ) * ω)) := by rfl

/-- Every phase-shifted hull `qpFKShiftedHull α h β` also solves the hull equation. -/
theorem IsQPFKHullSolution.shifted {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    {α : Fin d → ℝ} {ω : ℝ} {h : UnitAddTorus (Fin d) → ℝ}
    (hSol : IsQPFKHullSolution V α ω h) (β : ℝ) :
    IsQPFKHullSolution V α ω (qpFKShiftedHull α h β) := by
  intro σ
  have h1 : σ + torusRay α ω + torusRay α β = (σ + torusRay α β) + torusRay α ω := by abel
  have h2 : σ - torusRay α ω + torusRay α β = (σ + torusRay α β) - torusRay α ω := by abel
  have h3 : σ + torusRay α (h (σ + torusRay α β) + β) =
      (σ + torusRay α β) + torusRay α (h (σ + torusRay α β)) := by rw [torusRay_add]; abel
  simp only [qpFKShiftedHull_apply, h1, h2, h3]; linarith [hSol (σ + torusRay α β)]

/-- Every leaf `qpFKHullConfig α ω h β` satisfies the discrete FK equilibrium equation. -/
theorem IsQPFKHullSolution.isQPFKEquilibrium {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    {α : Fin d → ℝ} {ω : ℝ} {h : UnitAddTorus (Fin d) → ℝ}
    (hSol : IsQPFKHullSolution V α ω h) (β : ℝ) :
    IsQPFKEquilibrium V α (qpFKHullConfig α ω h β) := by
  intro n; let hβ := qpFKShiftedHull α h β; let σ := torusRay α ((n : ℝ) * ω)
  have hp : torusRay α (((n + 1 : ℤ) : ℝ) * ω) = σ + torusRay α ω := by
    push_cast; rw [add_mul, one_mul, torusRay_add]
  have hm : torusRay α (((n - 1 : ℤ) : ℝ) * ω) = σ - torusRay α ω := by
    push_cast; rw [sub_mul, one_mul, torusRay_sub]
  have hr : torusRay α ((n : ℝ) * ω + hβ σ) = σ + torusRay α (hβ σ) := torusRay_add ..
  simp only [qpFKHullConfig_apply]
  change ((n + 1 : ℤ) : ℝ) * ω + hβ (torusRay α (((n + 1 : ℤ) : ℝ) * ω)) +
      (((n - 1 : ℤ) : ℝ) * ω + hβ (torusRay α (((n - 1 : ℤ) : ℝ) * ω))) -
      2 * ((n : ℝ) * ω + hβ σ) + torusDirDeriv α V (torusRay α ((n : ℝ) * ω + hβ σ)) = 0
  rw [hp, hm, hr]; have heq := hSol.shifted β σ; push_cast; linarith

/-- Derivative of `β ↦ qpFKHullConfig α ω h β n`. -/
theorem hasDerivAt_qpFKHullConfig {d : ℕ} (α : Fin d → ℝ) (ω : ℝ)
    {h : UnitAddTorus (Fin d) → ℝ} (hh : IsContDiffTorus 1 h) (n : ℤ) (β : ℝ) :
    HasDerivAt (fun s : ℝ ↦ qpFKHullConfig α ω h s n)
      (1 + torusDirDeriv α h (torusRay α ((n : ℝ) * ω + β))) β := by
  have heq : (fun s : ℝ ↦ qpFKHullConfig α ω h s n) =
      fun s : ℝ ↦ (n : ℝ) * ω + (h (torusRay α ((n : ℝ) * ω) + torusRay α s) + s) := by
    ext s; simp [qpFKHullConfig_apply, qpFKShiftedHull_apply]
  rw [heq, torusRay_add]
  simpa [add_comm] using
    ((hh.hasDerivAt_torusRay α (torusRay α ((n : ℝ) * ω)) β).add (hasDerivAt_id β)).const_add
      ((n : ℝ) * ω)

/-- Compactness positivity lemma: `∀ σ, 1 + ∂_α h(σ) ≠ 0` implies `∀ σ, 0 < 1 + ∂_α h(σ)`. -/
theorem pos_one_add_torusDirDeriv_of_ne_zero {d : ℕ} (α : Fin d → ℝ)
    {h : UnitAddTorus (Fin d) → ℝ} (hh : IsContDiffTorus 1 h)
    (hne : ∀ σ : UnitAddTorus (Fin d), 1 + torusDirDeriv α h σ ≠ 0) :
    ∀ σ : UnitAddTorus (Fin d), 0 < 1 + torusDirDeriv α h σ := by
  let F : UnitAddTorus (Fin d) → ℝ := fun σ ↦ 1 + torusDirDeriv α h σ
  have hF_cont : Continuous F := continuous_const.add (continuous_torusDirDeriv hh α)
  have hsame : (∀ σ, 0 < F σ) ∨ (∀ σ, F σ < 0) := by
    by_contra hnot; rw [not_or] at hnot; obtain ⟨h1, h2⟩ := hnot; push Not at h1 h2
    obtain ⟨σ₀, hσ₀⟩ := h1; obtain ⟨σ₁, hσ₁⟩ := h2
    obtain ⟨x₀, rfl⟩ := (isOpenQuotientMap_torusLift d).surjective σ₀
    obtain ⟨x₁, rfl⟩ := (isOpenQuotientMap_torusLift d).surjective σ₁
    let γ : ℝ → ℝ := fun t ↦ F (torusLift ((1 - t) • x₀ + t • x₁))
    have hγ_cont : Continuous γ := hF_cont.comp ((isOpenQuotientMap_torusLift d).continuous.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)))
    have h0_mem : (0 : ℝ) ∈ Set.Icc (γ 0) (γ 1) :=
      ⟨by simpa [γ] using (lt_of_le_of_ne hσ₀ (hne _)).le,
       by simpa [γ] using (lt_of_le_of_ne hσ₁ (hne _).symm).le⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hγ_cont.continuousOn h0_mem
    exact hne _ ht
  rcases hsame with hpos | hneg
  · exact hpos
  · exfalso; obtain ⟨C, _, hC⟩ := hh.exists_bounded
    let ψ : ℝ → ℝ := fun t ↦ t + h (torusRay α t)
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (F (torusRay α t)) t := fun t ↦ by
      have h0 := hh.hasDerivAt_torusRay α 0 t; simp only [zero_add] at h0
      exact (hasDerivAt_id' t).add h0
    have hanti : StrictAnti ψ :=
      strictAnti_of_deriv_neg fun t ↦ by rw [(hψ_deriv t).deriv]; exact hneg _
    have hlt := hanti (by linarith [(abs_nonneg _).trans (hC 0)] : (0 : ℝ) < 2 * C + 1)
    have hb1 := abs_le.mp (hC (torusRay α (2 * C + 1))); have hb0 := abs_le.mp (hC (torusRay α 0))
    dsimp [ψ] at hlt; linarith

/-- Strict monotonicity of `β ↦ qpFKHullConfig α ω h β n`. -/
theorem strictMono_qpFKHullConfig {d : ℕ} (α : Fin d → ℝ) (ω : ℝ)
    {h : UnitAddTorus (Fin d) → ℝ} (hh : IsContDiffTorus 1 h)
    (hne : ∀ σ : UnitAddTorus (Fin d), 1 + torusDirDeriv α h σ ≠ 0) (n : ℤ) :
    StrictMono fun β : ℝ ↦ qpFKHullConfig α ω h β n := by
  have hpos := pos_one_add_torusDirDeriv_of_ne_zero α hh hne
  refine strictMono_of_deriv_pos fun β ↦ ?_
  rw [(hasDerivAt_qpFKHullConfig α ω hh n β).deriv]; exact hpos _

/-- Upper coercivity `β ↦ qpFKHullConfig α ω h β n → +∞` as `β → +∞`. -/
theorem tendsto_qpFKHullConfig_atTop {d : ℕ} (α : Fin d → ℝ) (ω : ℝ)
    {h : UnitAddTorus (Fin d) → ℝ} (hh : IsContDiffTorus 1 h) (n : ℤ) :
    Tendsto (fun β : ℝ ↦ qpFKHullConfig α ω h β n) atTop atTop := by
  obtain ⟨C, _, hC⟩ := hh.exists_bounded
  refine tendsto_atTop_atTop.mpr fun M ↦ ⟨M + C - (n : ℝ) * ω, fun β hβ ↦ ?_⟩
  have hb := (abs_le.mp (hC (torusRay α ((n : ℝ) * ω) + torusRay α β))).1
  simp only [qpFKHullConfig_apply, qpFKShiftedHull_apply]; linarith

/-- Lower coercivity `β ↦ qpFKHullConfig α ω h β n → -∞` as `β → -∞`. -/
theorem tendsto_qpFKHullConfig_atBot {d : ℕ} (α : Fin d → ℝ) (ω : ℝ)
    {h : UnitAddTorus (Fin d) → ℝ} (hh : IsContDiffTorus 1 h) (n : ℤ) :
    Tendsto (fun β : ℝ ↦ qpFKHullConfig α ω h β n) atBot atBot := by
  obtain ⟨C, _, hC⟩ := hh.exists_bounded
  refine tendsto_atBot_atBot.mpr fun M ↦ ⟨M - C - (n : ℝ) * ω, fun β hβ ↦ ?_⟩
  have hb := (abs_le.mp (hC (torusRay α ((n : ℝ) * ω) + torusRay α β))).2
  simp only [qpFKHullConfig_apply, qpFKShiftedHull_apply]; linarith

/-- Surjectivity of `β ↦ qpFKHullConfig α ω h β n` onto `ℝ`. -/
theorem surjective_qpFKHullConfig {d : ℕ} (α : Fin d → ℝ) (ω : ℝ)
    {h : UnitAddTorus (Fin d) → ℝ} (hh : IsContDiffTorus 1 h) (n : ℤ) :
    Function.Surjective fun β : ℝ ↦ qpFKHullConfig α ω h β n :=
  (continuous_iff_continuousAt.mpr fun β ↦
    (hasDerivAt_qpFKHullConfig α ω hh n β).continuousAt).surjective
    (tendsto_qpFKHullConfig_atTop α ω hh n) (tendsto_qpFKHullConfig_atBot α ω hh n)

end TorusCalculus

/-! ### Standalone Hilbert-integral and finite-segment proof of Theorem 15 -/

section StandaloneTheorem15

/-- First partial derivative `∂_x H(x, y) = (x - y) - ∂_α V(x α)` of the FK bond energy. -/
noncomputable def qpFKBondDerivX {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (α : Fin d → ℝ) (x y : ℝ) : ℝ := (x - y) - torusDirDeriv α V (torusRay α x)

/-- Unfolding identity for `qpFKBondDerivX`. -/
theorem qpFKBondDerivX_def {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (α : Fin d → ℝ) (x y : ℝ) :
    qpFKBondDerivX V α x y = (x - y) - torusDirDeriv α V (torusRay α x) := by rfl

/-- Second partial derivative `∂_y H(x, y) = y - x` of the FK bond energy. -/
def qpFKBondDerivY (x y : ℝ) : ℝ := y - x

/-- Unfolding identity for `qpFKBondDerivY`. -/
theorem qpFKBondDerivY_def (x y : ℝ) : qpFKBondDerivY x y = y - x := by rfl

private theorem hasDerivAt_qpFKBondEnergy_left {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : IsContDiffTorus 1 V) (α : Fin d → ℝ) (x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ qpFKBondEnergy V α x' y) (qpFKBondDerivX V α x y) x := by
  let hlin := (hasDerivAt_id' x).sub_const y
  have hquad := ((hlin.mul hlin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ sq (z - y))).const_mul (1 / 2 : ℝ)
  have hpot : HasDerivAt (fun x' : ℝ ↦ V (torusRay α x'))
      (torusDirDeriv α V (torusRay α x)) x := by simpa using hV.hasDerivAt_torusRay α 0 x
  exact (hquad.sub hpot).congr_deriv (by rw [qpFKBondDerivX_def]; simp; ring)

private theorem hasDerivAt_qpFKBondEnergy_right {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (α : Fin d → ℝ) (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ qpFKBondEnergy V α x y') (qpFKBondDerivY x y) y := by
  let hlin := (hasDerivAt_id' y).const_sub x
  have hquad := ((hlin.mul hlin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ sq (x - z))).const_mul (1 / 2 : ℝ)
  exact (hquad.sub_const _).congr_deriv (by rw [qpFKBondDerivY_def]; simp; ring)

/-- Exact discrete Hilbert-integral identity along the linear segment connecting `u` and `w`. -/
theorem qpFK_hilbert_integral_eq {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ) (w u : ℤ → ℝ) (i : ℤ) :
    (qpFKBondDerivX V α (w i) (w (i + 1)) + qpFKBondDerivY (w (i - 1)) (w i)) -
      (qpFKBondDerivX V α (u i) (u (i + 1)) + qpFKBondDerivY (u (i - 1)) (u i)) =
      ∫ t in (0 : ℝ)..1,
        ((1 - torusDirDeriv α (torusDirDeriv α V)
            (torusRay α (t * w i + (1 - t) * u i))) * (w i - u i) +
          (-1) * (w (i + 1) - u (i + 1)) + (-1) * (w (i - 1) - u (i - 1)) +
          1 * (w i - u i)) := by
  let c : ℤ → ℝ → ℝ := fun k t ↦ t * w k + (1 - t) * u k
  have hc_deriv : ∀ k t, HasDerivAt (c k) (w k - u k) t := fun k t ↦
    (((hasDerivAt_id t).mul_const (w k)).add
      (((hasDerivAt_id t).const_sub 1).mul_const (u k))).congr_deriv (by ring)
  let Φ : ℝ → ℝ := fun t ↦
    qpFKBondDerivX V α (c i t) (c (i + 1) t) + qpFKBondDerivY (c (i - 1) t) (c i t)
  let Φ' : ℝ → ℝ := fun t ↦
    (1 - torusDirDeriv α (torusDirDeriv α V) (torusRay α (c i t))) * (w i - u i) +
      (-1) * (w (i + 1) - u (i + 1)) + (-1) * (w (i - 1) - u (i - 1)) + 1 * (w i - u i)
  have hV1 : IsContDiffTorus 1 (torusDirDeriv α V) := torusDirDeriv_isContDiffTorus hV α
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t := fun t ↦ by
    have houter : HasDerivAt (fun r : ℝ ↦ torusDirDeriv α V (torusRay α r))
        (torusDirDeriv α (torusDirDeriv α V) (torusRay α (c i t))) (c i t) := by
      simpa using hV1.hasDerivAt_torusRay α 0 (c i t)
    have hlin := ((hc_deriv i t).sub (hc_deriv (i + 1) t)).add
      ((hc_deriv i t).sub (hc_deriv (i - 1) t))
    refine (hlin.sub (houter.comp t (hc_deriv i t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv (by dsimp [Φ']; ring)
    dsimp [Φ]; rw [qpFKBondDerivX_def, qpFKBondDerivY_def]; ring
  have hcont_Φ' : Continuous Φ' := by
    have hray : Continuous (fun t ↦ torusRay α (c i t)) := by
      change Continuous (fun t ↦ torusLift (c i t • α))
      exact (isOpenQuotientMap_torusLift d).continuous.comp (by fun_prop)
    have hdd := (continuous_torusDirDeriv hV1 α).comp hray
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hΦ_deriv t) (hcont_Φ'.intervalIntegrable 0 1)
  have h0 : Φ 0 = qpFKBondDerivX V α (u i) (u (i + 1)) + qpFKBondDerivY (u (i - 1)) (u i) := by
    simp [Φ, c]
  have h1 : Φ 1 = qpFKBondDerivX V α (w i) (w (i + 1)) + qpFKBondDerivY (w (i - 1)) (w i) := by
    simp [Φ, c]
  rw [← h1, ← h0]; exact hftc.symm

/-- At a contact equilibrium site `i` (`w i = u i`),
`(w (i + 1) - u (i + 1)) + (w (i - 1) - u (i - 1)) = 0`. -/
theorem qpFK_contact_neighbor_sum_eq_zero {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ) {w u : ℤ → ℝ} {i : ℤ}
    (hw_eq : w (i + 1) + w (i - 1) - 2 * w i + torusDirDeriv α V (torusRay α (w i)) = 0)
    (hu_eq : u (i + 1) + u (i - 1) - 2 * u i + torusDirDeriv α V (torusRay α (u i)) = 0)
    (hcontact : w i = u i) :
    (w (i + 1) - u (i + 1)) + (w (i - 1) - u (i - 1)) = 0 := by
  have hhil := qpFK_hilbert_integral_eq hV α w u i
  have hw0 : qpFKBondDerivX V α (w i) (w (i + 1)) + qpFKBondDerivY (w (i - 1)) (w i) = 0 := by
    rw [qpFKBondDerivX_def, qpFKBondDerivY_def]; linarith
  have hu0 : qpFKBondDerivX V α (u i) (u (i + 1)) + qpFKBondDerivY (u (i - 1)) (u i) = 0 := by
    rw [qpFKBondDerivX_def, qpFKBondDerivY_def]; linarith
  rw [hw0, hu0, sub_zero] at hhil
  have hconst : (fun t : ℝ ↦ (1 - torusDirDeriv α (torusDirDeriv α V)
          (torusRay α (t * w i + (1 - t) * u i))) * (w i - u i) +
        (-1) * (w (i + 1) - u (i + 1)) + (-1) * (w (i - 1) - u (i - 1)) + 1 * (w i - u i)) =
      fun _ : ℝ ↦ -((w (i + 1) - u (i + 1)) + (w (i - 1) - u (i - 1))) := by
    ext t; rw [hcontact]; ring
  rw [hconst, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hhil; linarith

private noncomputable def patchConfig (u₀ : ℤ → ℝ) (m n : ℤ) (x : Finset.Ioc m n → ℝ) :
    ℤ → ℝ := fun i ↦ if hi : i ∈ Finset.Ioc m n then x ⟨i, hi⟩ else u₀ i

private theorem patchConfig_mem {u₀ : ℤ → ℝ} {m n : ℤ} (x : Finset.Ioc m n → ℝ)
    {i : ℤ} (hi : i ∈ Finset.Ioc m n) : patchConfig u₀ m n x i = x ⟨i, hi⟩ := by
  dsimp [patchConfig]; split_ifs; rfl

private theorem patchConfig_notMem {u₀ : ℤ → ℝ} {m n : ℤ} (x : Finset.Ioc m n → ℝ)
    {i : ℤ} (hi : i ∉ Finset.Ioc m n) : patchConfig u₀ m n x i = u₀ i := by
  dsimp [patchConfig]; split_ifs; rfl

private theorem patchConfig_outside {u₀ : ℤ → ℝ} {m n : ℤ} (x : Finset.Ioc m n → ℝ)
    {i : ℤ} (hi : i ≤ m ∨ n < i) : patchConfig u₀ m n x i = u₀ i :=
  patchConfig_notMem x (fun h ↦ by rw [Finset.mem_Ioc] at h; omega)

private theorem patchConfig_add_single {u₀ : ℤ → ℝ} {m n : ℤ} (x : Finset.Ioc m n → ℝ)
    (i : Finset.Ioc m n) (s : ℝ) :
    patchConfig u₀ m n (x + s • Pi.single i 1) =
      patchConfig u₀ m n x + s • kroneckerDelta i.1 := by
  ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k ∈ Finset.Ioc m n
  · rw [patchConfig_mem _ hk, patchConfig_mem _ hk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i.1
    · have hsub : (⟨k, hk⟩ : Finset.Ioc m n) = i := Subtype.ext hki
      rw [hsub, Pi.single_eq_same, hki, kroneckerDelta_self]
    · have hsub : (⟨k, hk⟩ : Finset.Ioc m n) ≠ i := fun h ↦ hki (congrArg Subtype.val h)
      rw [Pi.single_eq_of_ne hsub, kroneckerDelta_of_ne hki]
  · rw [patchConfig_notMem _ hk, patchConfig_notMem _ hk,
      kroneckerDelta_of_ne (by rintro rfl; exact hk i.2), mul_zero, add_zero]

private theorem telescoping_diff_Ico {m : ℤ} (w : ℤ → ℝ) :
    ∀ d : ℕ, |w (m + (d : ℤ)) - w m| ≤
      ∑ j ∈ Finset.Ico m (m + (d : ℤ)), ((w j - w (j + 1)) ^ 2 + 1) := by
  intro d; induction d with
  | zero => simp
  | succ d ih =>
    have hstep : m + ((d + 1 : ℕ) : ℤ) = (m + (d : ℤ)) + 1 := by push_cast; ring
    have hnot : m + (d : ℤ) ∉ Finset.Ico m (m + (d : ℤ)) := by simp
    have hins : Finset.Ico m (m + ((d + 1 : ℕ) : ℤ)) =
        insert (m + (d : ℤ)) (Finset.Ico m (m + (d : ℤ))) := by
      ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert hnot]
    have h1 : |w (m + (d : ℤ) + 1) - w (m + (d : ℤ))| ≤
        (w (m + (d : ℤ)) - w (m + (d : ℤ) + 1)) ^ 2 + 1 := by
      rw [abs_sub_comm]; nlinarith [sq_abs (w (m + (d : ℤ)) - w (m + (d : ℤ) + 1)),
        sq_nonneg (|w (m + (d : ℤ)) - w (m + (d : ℤ) + 1)| - 1)]
    have htri : |w (m + ((d + 1 : ℕ) : ℤ)) - w m| ≤
        |w (m + (d : ℤ) + 1) - w (m + (d : ℤ))| + |w (m + (d : ℤ)) - w m| := by
      have : w (m + ((d + 1 : ℕ) : ℤ)) - w m =
          (w (m + (d : ℤ) + 1) - w (m + (d : ℤ))) + (w (m + (d : ℤ)) - w m) := by rw [hstep]; ring
      rw [this]; exact abs_add_le ..
    linarith

private theorem exists_segment_minimizer {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ) (u₀ : ℤ → ℝ) {m n : ℤ} :
    ∃ w : ℤ → ℝ, (∀ i : ℤ, (i ≤ m ∨ n < i) → w i = u₀ i) ∧
      (∀ v : ℤ → ℝ, (∀ i : ℤ, (i ≤ m ∨ n < i) → v i = u₀ i) →
        qpFKSegmentEnergy V α m n w ≤ qpFKSegmentEnergy V α m n v) ∧
      (∀ i ∈ Finset.Ioc m n,
        w (i + 1) + w (i - 1) - 2 * w i + torusDirDeriv α V (torusRay α (w i)) = 0) := by
  let S := Finset.Ioc m n
  let E : (S → ℝ) → ℝ := fun x ↦ qpFKSegmentEnergy V α m n (patchConfig u₀ m n x)
  have hpatch_cont : ∀ k : ℤ, Continuous fun x : S → ℝ ↦ patchConfig u₀ m n x k := fun k ↦ by
    by_cases hk : k ∈ S
    · exact (funext fun x ↦ patchConfig_mem x hk : (fun x ↦ patchConfig u₀ m n x k) = _).symm ▸
        continuous_apply (⟨k, hk⟩ : S)
    · exact (funext fun x ↦ patchConfig_notMem x hk :
        (fun x ↦ patchConfig u₀ m n x k) = _).symm ▸ continuous_const
  have hE_cont : Continuous E := by
    have hterm : ∀ k : ℤ, Continuous fun x : S → ℝ ↦
        qpFKBondEnergy V α (patchConfig u₀ m n x k) (patchConfig u₀ m n x (k + 1)) := fun k ↦ by
      have hray : Continuous fun x : S → ℝ ↦ torusRay α (patchConfig u₀ m n x k) := by
        change Continuous fun x : S → ℝ ↦ torusLift (patchConfig u₀ m n x k • α)
        exact (isOpenQuotientMap_torusLift d).continuous.comp
          ((hpatch_cont k).smul continuous_const)
      exact (continuous_const.mul (((hpatch_cont k).sub (hpatch_cont (k + 1))).pow 2)).sub
        (hV.continuous.comp hray)
    dsimp [E]; simp_rw [qpFKSegmentEnergy_def]
    induction (Finset.Icc m n) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
  obtain ⟨C, _, hC⟩ := hV.exists_bounded
  have hE_coerc : Tendsto E (cocompact (S → ℝ)) atTop := by
    rw [tendsto_atTop]; intro M
    let N : ℕ := (Finset.Icc m n).card
    let B : ℝ := |u₀ m| + max (2 * (M + (N : ℝ) * C)) 0 + (N : ℝ)
    have hbox : IsCompact {x : S → ℝ | ∀ k : S, |x k| ≤ B} := by
      have heq : {x : S → ℝ | ∀ k : S, |x k| ≤ B} = Set.univ.pi (fun _ : S ↦ Set.Icc (-B) B) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
      exact heq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine Filter.mem_cocompact.mpr ⟨_, hbox, fun x hx ↦ ?_⟩
    by_contra hlt; have hlt' : E x < M := lt_of_not_ge hlt
    apply hx; intro k; let w := patchConfig u₀ m n x
    have hlow : (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc m n, (w j - w (j + 1)) ^ 2) - (N : ℝ) * C ≤
        E x := by
      dsimp [E]; rw [qpFKSegmentEnergy_def]
      have hsum : ∑ j ∈ Finset.Icc m n, ((1 / 2 : ℝ) * (w j - w (j + 1)) ^ 2 - C) ≤
          ∑ j ∈ Finset.Icc m n, qpFKBondEnergy V α (w j) (w (j + 1)) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [qpFKBondEnergy_def]; linarith [(abs_le.mp (hC (torusRay α (w j)))).2]
      simpa [Finset.sum_sub_distrib, Finset.mul_sum, N, w] using hsum
    have hk_mem := Finset.mem_Ioc.mp k.2
    have htel := telescoping_diff_Ico (m := m) w (k.1 - m).toNat
    have hkm : m + ((k.1 - m).toNat : ℤ) = k.1 := by omega
    rw [hkm] at htel
    have hsub : ∑ j ∈ Finset.Ico m k.1, ((w j - w (j + 1)) ^ 2 + 1) ≤
        ∑ j ∈ Finset.Icc m n, ((w j - w (j + 1)) ^ 2 + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ by
        rw [Finset.mem_Ico] at hz; exact Finset.mem_Icc.mpr ⟨hz.1, by omega⟩)
        (fun _ _ _ ↦ by positivity)
    have hbd_sum : ∑ j ∈ Finset.Icc m n, ((w j - w (j + 1)) ^ 2 + 1) ≤
        max (2 * (M + (N : ℝ) * C)) 0 + (N : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith [le_max_left (2 * (M + (N : ℝ) * C)) 0]
    have hwm : w m = u₀ m := patchConfig_outside x (Or.inl le_rfl)
    have hwk : w k.1 = x k := patchConfig_mem x k.2
    have htri : |x k| ≤ |w k.1 - w m| + |u₀ m| := by
      rw [← hwk, ← hwm]; simpa [sub_add_cancel] using abs_add_le (w k.1 - w m) (w m)
    dsimp [B]; linarith
  obtain ⟨xStar, hxStar_min⟩ := hE_cont.exists_forall_le hE_coerc
  let w := patchConfig u₀ m n xStar
  refine ⟨w, fun i hi ↦ patchConfig_outside xStar hi, fun v hv ↦ ?_, fun i hi ↦ ?_⟩
  · have hv_eq : v = patchConfig u₀ m n (fun j ↦ v j.1) := by
      ext k; by_cases hk : k ∈ S
      · rw [patchConfig_mem _ hk]
      · rw [patchConfig_notMem _ hk]; exact hv k (by rw [Finset.mem_Ioc] at hk; omega)
    rw [hv_eq]; exact hxStar_min _
  · let iSub : S := ⟨i, hi⟩; have hi_ioc := Finset.mem_Ioc.mp hi
    have hi_icc : i ∈ Finset.Icc m n := Finset.mem_Icc.mpr ⟨le_of_lt hi_ioc.1, hi_ioc.2⟩
    have hi1_icc : i - 1 ∈ (Finset.Icc m n).erase i :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hder_line : HasDerivAt (fun s : ℝ ↦ E (xStar + s • Pi.single iSub 1))
        (-(w (i + 1) + w (i - 1) - 2 * w i + torusDirDeriv α V (torusRay α (w i)))) 0 := by
      have heq_s : (fun s : ℝ ↦ E (xStar + s • Pi.single iSub 1)) =
          fun s : ℝ ↦ qpFKBondEnergy V α (w i + s) (w (i + 1)) +
            (qpFKBondEnergy V α (w (i - 1)) (w i + s) +
              ∑ j ∈ ((Finset.Icc m n).erase i).erase (i - 1),
                qpFKBondEnergy V α (w j) (w (j + 1))) := by
        ext s; dsimp [E]; rw [qpFKSegmentEnergy_def, ← Finset.add_sum_erase _ _ hi_icc,
          ← Finset.add_sum_erase _ _ hi1_icc]
        have hval : ∀ k : ℤ, patchConfig u₀ m n (xStar + s • Pi.single iSub 1) k =
            w k + s * kroneckerDelta i k := fun k ↦ by rw [patchConfig_add_single]; rfl
        have hwi : patchConfig u₀ m n (xStar + s • Pi.single iSub 1) i = w i + s := by
          rw [hval i, kroneckerDelta_self, mul_one]
        have hwi1 : patchConfig u₀ m n (xStar + s • Pi.single iSub 1) (i + 1) = w (i + 1) := by
          rw [hval (i + 1), kroneckerDelta_of_ne (by omega), mul_zero, add_zero]
        have hwim1 : patchConfig u₀ m n (xStar + s • Pi.single iSub 1) (i - 1) = w (i - 1) := by
          rw [hval (i - 1), kroneckerDelta_of_ne (by omega), mul_zero, add_zero]
        have hisub : (i - 1) + 1 = i := by omega
        rw [hwi, hwi1, hwim1, hisub, hwi]; congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        rcases hj with ⟨hj_sub, hj_eq, _⟩
        simp only [hval j, hval (j + 1), kroneckerDelta_of_ne hj_eq,
          kroneckerDelta_of_ne (by omega : j + 1 ≠ i), mul_zero, add_zero]
      rw [heq_s]
      have hleft : HasDerivAt (fun x' ↦ qpFKBondEnergy V α x' (w (i + 1)))
          (qpFKBondDerivX V α (w i) (w (i + 1))) (w i + 0) := by
        rw [add_zero]
        exact hasDerivAt_qpFKBondEnergy_left (hV.of_le (by simp)) α (w i) (w (i + 1))
      have hright : HasDerivAt (fun y' ↦ qpFKBondEnergy V α (w (i - 1)) y')
          (qpFKBondDerivY (w (i - 1)) (w i)) (w i + 0) := by
        rw [add_zero]; exact hasDerivAt_qpFKBondEnergy_right V α (w (i - 1)) (w i)
      refine ((hleft.comp_const_add (w i) 0).add
        ((hright.comp_const_add (w i) 0).add_const _)).congr_deriv ?_
      rw [qpFKBondDerivX_def, qpFKBondDerivY_def]; ring
    have hmin0 : IsLocalMin (fun s : ℝ ↦ E (xStar + s • Pi.single iSub 1)) 0 :=
      Filter.Eventually.of_forall fun s ↦ by simpa using hxStar_min (xStar + s • Pi.single iSub 1)
    linarith [hmin0.hasDerivAt_eq_zero hder_line]

private theorem first_contact_contradiction {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ) {m n : ℤ} {w uβ : ℤ → ℝ}
    (hw_el : ∀ i ∈ Finset.Ioc m n,
      w (i + 1) + w (i - 1) - 2 * w i + torusDirDeriv α V (torusRay α (w i)) = 0)
    (hu_eq : ∀ i : ℤ,
      uβ (i + 1) + uβ (i - 1) - 2 * uβ i + torusDirDeriv α V (torusRay α (uβ i)) = 0)
    (s : ℝ) (hle : ∀ i ∈ Finset.Icc m (n + 1), s * w i ≤ s * uβ i)
    (hm_lt : s * w m < s * uβ m) (htouch : ∃ i₁ ∈ Finset.Ioc m n, w i₁ = uβ i₁) : False := by
  classical
  let Cset := (Finset.Ioc m n).filter (fun i ↦ w i = uβ i)
  have hC_ne : Cset.Nonempty :=
    let ⟨i₁, hi₁, heq⟩ := htouch; ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, heq⟩⟩
  let i₂ := Cset.min' hC_ne; have hi₂ := Finset.mem_filter.mp (Cset.min'_mem hC_ne)
  have hi₂_ioc := Finset.mem_Ioc.mp hi₂.1
  have hprev_lt : s * w (i₂ - 1) < s * uβ (i₂ - 1) := by
    refine lt_of_le_of_ne (hle (i₂ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) fun heq ↦ ?_
    by_cases hm_eq : i₂ - 1 = m
    · rw [hm_eq] at heq; exact hm_lt.ne heq
    · have hs0 : s ≠ 0 := by rintro rfl; simp at hm_lt
      have := Cset.min'_le (i₂ - 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, mul_left_cancel₀ hs0 heq⟩); omega
  have hsum0 := qpFK_contact_neighbor_sum_eq_zero hV α (hw_el i₂ hi₂.1) (hu_eq i₂) hi₂.2
  have hnext := hle (i₂ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hmul : s * ((w (i₂ + 1) - uβ (i₂ + 1)) + (w (i₂ - 1) - uβ (i₂ - 1))) = 0 := by
    rw [hsum0, mul_zero]
  linarith

private theorem contact_contradiction {d : ℕ} {V h : UnitAddTorus (Fin d) → ℝ}
    {α : Fin d → ℝ} {ω : ℝ} (hV : IsContDiffTorus 2 V) (hh : IsContDiffTorus 1 h)
    (hSol : IsQPFKHullSolution V α ω h)
    (hNonzero : ∀ σ : UnitAddTorus (Fin d), 1 + torusDirDeriv α h σ ≠ 0)
    (β₀ : ℝ) {m n : ℤ} {w : ℤ → ℝ}
    (hw_bd : ∀ i : ℤ, (i ≤ m ∨ n < i) → w i = qpFKHullConfig α ω h β₀ i)
    (hw_el : ∀ i ∈ Finset.Ioc m n,
      w (i + 1) + w (i - 1) - 2 * w i + torusDirDeriv α V (torusRay α (w i)) = 0)
    (hw_ne : ∃ i₀ ∈ Finset.Ioc m n, w i₀ ≠ qpFKHullConfig α ω h β₀ i₀) : False := by
  let u := qpFKHullConfig α ω h; let K := Finset.Icc m (n + 1)
  have hstrict := strictMono_qpFKHullConfig α ω hh hNonzero
  have hcont : ∀ i : ℤ, Continuous fun β : ℝ ↦ u β i := fun i ↦
    continuous_iff_continuousAt.mpr fun β ↦ (hasDerivAt_qpFKHullConfig α ω hh i β).continuousAt
  obtain ⟨i₀, hi₀, hne₀⟩ := hw_ne; have hi₀_ioc := Finset.mem_Ioc.mp hi₀
  rcases lt_or_gt_of_ne hne₀ with hlt₀ | hgt₀
  · let S : Set ℝ := {β : ℝ | ∀ i ∈ K, u β i ≤ w i}
    have hS_ne : S.Nonempty := (K.eventually_all.mpr fun i _ ↦
      (tendsto_qpFKHullConfig_atBot α ω hh i).eventually_le_atBot (w i)).exists
    have hS_bdd : BddAbove S := ⟨β₀, fun β hβ ↦ by
      have hle : u β i₀ < u β₀ i₀ :=
        lt_of_le_of_lt (hβ i₀ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hlt₀
      by_contra hnot; push Not at hnot; exact absurd ((hstrict i₀).monotone hnot.le) hle.not_ge⟩
    have hS_closed : IsClosed S :=
      (by ext β; simp [S] : S = ⋂ i ∈ (K : Set ℤ), {β : ℝ | u β i ≤ w i}) ▸
        isClosed_biInter fun i _ ↦ isClosed_le (hcont i) continuous_const
    let β₁ := sSup S; have hβ₁_mem : β₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hβ₁_lt : β₁ < β₀ := by
      have hle : u β₁ i₀ < u β₀ i₀ :=
        lt_of_le_of_lt (hβ₁_mem i₀ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hlt₀
      by_contra hnot; push Not at hnot; exact absurd ((hstrict i₀).monotone hnot) hle.not_ge
    have hwm : u β₁ m < w m := hw_bd m (Or.inl le_rfl) ▸ hstrict m hβ₁_lt
    have hwn1 : u β₁ (n + 1) < w (n + 1) :=
      hw_bd (n + 1) (Or.inr (lt_add_one n)) ▸ hstrict (n + 1) hβ₁_lt
    have htouch : ∃ i₁ ∈ Finset.Ioc m n, w i₁ = u β₁ i₁ := by
      by_contra hnot; push Not at hnot
      have hall_lt : ∀ i ∈ K, u β₁ i < w i := fun i hi ↦ by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with rfl | hmi
        · exact hwm
        · rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hin
          · exact hwn1
          · exact lt_of_le_of_ne (hβ₁_mem i hi) (fun h ↦
              hnot i (Finset.mem_Ioc.mpr ⟨hmi, by omega⟩) h.symm)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (K.eventually_all.mpr fun i hi ↦
        ((hcont i).continuousAt (x := β₁)).eventually (gt_mem_nhds (hall_lt i hi)))
      linarith [le_csSup hS_bdd (fun i hi ↦ (hball (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith) i hi).le)]
    exact first_contact_contradiction hV α hw_el (hSol.isQPFKEquilibrium β₁) (-1)
      (fun i hi ↦ by linarith [hβ₁_mem i hi]) (by linarith) htouch
  · let S : Set ℝ := {β : ℝ | ∀ i ∈ K, w i ≤ u β i}
    have hS_ne : S.Nonempty := (K.eventually_all.mpr fun i _ ↦
      (tendsto_qpFKHullConfig_atTop α ω hh i).eventually_ge_atTop (w i)).exists
    have hS_bdd : BddBelow S := ⟨β₀, fun β hβ ↦ by
      have hle : u β₀ i₀ < u β i₀ :=
        lt_of_lt_of_le hgt₀ (hβ i₀ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      by_contra hnot; push Not at hnot; exact absurd ((hstrict i₀).monotone hnot.le) hle.not_ge⟩
    have hS_closed : IsClosed S :=
      (by ext β; simp [S] : S = ⋂ i ∈ (K : Set ℤ), {β : ℝ | w i ≤ u β i}) ▸
        isClosed_biInter fun i _ ↦ isClosed_le continuous_const (hcont i)
    let β₁ := sInf S; have hβ₁_mem : β₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hβ₀_lt : β₀ < β₁ := by
      have hle : u β₀ i₀ < u β₁ i₀ :=
        lt_of_lt_of_le hgt₀ (hβ₁_mem i₀ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      by_contra hnot; push Not at hnot; exact absurd ((hstrict i₀).monotone hnot) hle.not_ge
    have hwm : w m < u β₁ m := hw_bd m (Or.inl le_rfl) ▸ hstrict m hβ₀_lt
    have hwn1 : w (n + 1) < u β₁ (n + 1) :=
      hw_bd (n + 1) (Or.inr (lt_add_one n)) ▸ hstrict (n + 1) hβ₀_lt
    have htouch : ∃ i₁ ∈ Finset.Ioc m n, w i₁ = u β₁ i₁ := by
      by_contra hnot; push Not at hnot
      have hall_lt : ∀ i ∈ K, w i < u β₁ i := fun i hi ↦ by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with rfl | hmi
        · exact hwm
        · rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hin
          · exact hwn1
          · exact lt_of_le_of_ne (hβ₁_mem i hi) (hnot i (Finset.mem_Ioc.mpr ⟨hmi, by omega⟩))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (K.eventually_all.mpr fun i hi ↦
        ((hcont i).continuousAt (x := β₁)).eventually (lt_mem_nhds (hall_lt i hi)))
      linarith [csInf_le hS_bdd (fun i hi ↦ (hball (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]; linarith)
        i hi).le)]
    exact first_contact_contradiction hV α hw_el (hSol.isQPFKEquilibrium β₁) 1
      (fun i hi ↦ by linarith [hβ₁_mem i hi]) (by linarith) htouch

/-- Theorem 15, standalone finite-segment proof: every leaf
`qpFKHullConfig α ω h β₀` minimizes `qpFKSegmentEnergy V α m n` over configurations agreeing
with it outside `Finset.Ioc m n`. -/
theorem qpFKSegmentEnergy_le_of_eq_boundary {d : ℕ} {V h : UnitAddTorus (Fin d) → ℝ}
    {α : Fin d → ℝ} {ω : ℝ} (hV : IsContDiffTorus 2 V) (hh : IsContDiffTorus 1 h)
    (hSol : IsQPFKHullSolution V α ω h)
    (hNonzero : ∀ σ : UnitAddTorus (Fin d), 1 + torusDirDeriv α h σ ≠ 0)
    (β₀ : ℝ) {m n : ℤ} {v : ℤ → ℝ}
    (hv : ∀ i : ℤ, (i ≤ m ∨ n < i) → v i = qpFKHullConfig α ω h β₀ i) :
    qpFKSegmentEnergy V α m n (qpFKHullConfig α ω h β₀) ≤ qpFKSegmentEnergy V α m n v := by
  by_contra hnot; push Not at hnot
  obtain ⟨w, hw_bd, hw_min, hw_el⟩ := exists_segment_minimizer hV α (qpFKHullConfig α ω h β₀)
  have hw_lt : qpFKSegmentEnergy V α m n w <
      qpFKSegmentEnergy V α m n (qpFKHullConfig α ω h β₀) := lt_of_le_of_lt (hw_min v hv) hnot
  have hw_ne : ∃ i₀ ∈ Finset.Ioc m n, w i₀ ≠ qpFKHullConfig α ω h β₀ i₀ := by
    by_contra hall; push Not at hall
    have heq_seg : qpFKSegmentEnergy V α m n w =
        qpFKSegmentEnergy V α m n (qpFKHullConfig α ω h β₀) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj1 : w j = qpFKHullConfig α ω h β₀ j := by
        by_cases hm : j ≤ m
        · exact hw_bd j (Or.inl hm)
        · exact hall j (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hm, hj.2⟩)
      have hj2 : w (j + 1) = qpFKHullConfig α ω h β₀ (j + 1) := by
        by_cases hn : n < j + 1
        · exact hw_bd (j + 1) (Or.inr hn)
        · exact hall (j + 1) (Finset.mem_Ioc.mpr ⟨by omega, le_of_not_gt hn⟩)
      rw [hj1, hj2]
    linarith
  exact contact_contradiction hV hh hSol hNonzero β₀ hw_bd hw_el hw_ne

end StandaloneTheorem15

/-! ### Embedding into `InteractionPotential ℤ` and main-theorem verification -/

section PotentialEmbedding

private def pairCluster (k : ℤ) : Finset ℤ := Finset.Icc k (k + 1)

private theorem pairCluster_eq (k : ℤ) : pairCluster k = {k, k + 1} := by
  ext i; simp [pairCluster, Finset.mem_Icc]; omega

private theorem pairCluster_inj : Function.Injective pairCluster := fun k₁ k₂ h ↦ by
  have h1 : k₁ ∈ pairCluster k₂ := by rw [← h, pairCluster_eq]; simp
  have h2 : k₂ ∈ pairCluster k₁ := by rw [h, pairCluster_eq]; simp
  simp only [pairCluster_eq, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega

private theorem pairCluster_props (k : ℤ) : ∃ hne : (pairCluster k).Nonempty,
    (pairCluster k).card = 2 ∧ (pairCluster k).max' hne = (pairCluster k).min' hne + 1 := by
  have hne : (pairCluster k).Nonempty := ⟨k, by simp [pairCluster_eq]⟩
  have hmin : (pairCluster k).min' hne = k := le_antisymm
    (Finset.min'_le _ k (by simp [pairCluster_eq]))
    (Finset.le_min' _ _ _ fun y hy ↦ by simp [pairCluster_eq] at hy; omega)
  have hmax : (pairCluster k).max' hne = k + 1 := le_antisymm
    (Finset.max'_le _ _ _ fun y hy ↦ by simp [pairCluster_eq] at hy; omega)
    (Finset.le_max' _ (k + 1) (by simp [pairCluster_eq]))
  exact ⟨hne, by rw [pairCluster_eq, Finset.card_pair (by omega)], by rw [hmin, hmax]⟩

private theorem eq_pairCluster_of_props {B : Finset ℤ}
    (hB : ∃ hne : B.Nonempty, B.card = 2 ∧ B.max' hne = B.min' hne + 1) :
    B = pairCluster (B.min' hB.1) := by
  obtain ⟨hne, hcard_B, hmax_B⟩ := hB
  have hsub : pairCluster (B.min' hne) ⊆ B := fun y hy ↦ by
    rw [pairCluster_eq] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy2
    · exact Finset.min'_mem B hne
    · rw [Finset.mem_singleton.mp hy2, ← hmax_B]; exact Finset.max'_mem B hne
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [(pairCluster_props _).2.1, hcard_B])).symm

/-- Nearest-neighbor FK interaction potential on `ℤ`, assigning `qpFKBondEnergy` on each
consecutive pair `Finset.Icc k (k + 1)` and `0` on all other finite clusters. -/
noncomputable def qpFKPotential {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (α : Fin d → ℝ) : InteractionPotential ℤ := fun B w ↦
  if hB : B.Nonempty ∧ B.card = 2 ∧ (∀ hne : B.Nonempty, B.max' hne = B.min' hne + 1) then
    qpFKBondEnergy V α (w ⟨B.min' hB.1, B.min'_mem hB.1⟩) (w ⟨B.max' hB.1, B.max'_mem hB.1⟩)
  else 0

private theorem qpFKPotential_pairCluster {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (α : Fin d → ℝ) (k : ℤ) (v : ℤ → ℝ) :
    qpFKPotential V α (pairCluster k) ((pairCluster k).restrict v) =
      qpFKBondEnergy V α (v k) (v (k + 1)) := by
  obtain ⟨hne, hcard, hmax_eq⟩ := pairCluster_props k
  have hcond : (pairCluster k).Nonempty ∧ (pairCluster k).card = 2 ∧
      (∀ hne' : (pairCluster k).Nonempty,
        (pairCluster k).max' hne' = (pairCluster k).min' hne' + 1) :=
    ⟨hne, hcard, fun _ ↦ hmax_eq⟩
  have hmin : (pairCluster k).min' hne = k := le_antisymm
    (Finset.min'_le _ k (by simp [pairCluster_eq]))
    (Finset.le_min' _ _ _ fun y hy ↦ by simp [pairCluster_eq] at hy; omega)
  have hmax : (pairCluster k).max' hne = k + 1 := by rw [hmax_eq, hmin]
  dsimp [qpFKPotential]; split_ifs
  rw [hmin, hmax]

private theorem qpFKPotential_eq_zero_of_not_pair {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (α : Fin d → ℝ) {B : Finset ℤ} (hnot : ∀ k : ℤ, B ≠ pairCluster k) :
    qpFKPotential V α B = 0 := by
  have hfail : ¬ (B.Nonempty ∧ B.card = 2 ∧
      ∀ hne : B.Nonempty, B.max' hne = B.min' hne + 1) := fun ⟨hne, hcard, hmax⟩ ↦
    hnot (B.min' hne) (eq_pairCluster_of_props ⟨hne, hcard, hmax hne⟩)
  ext w; dsimp [qpFKPotential]; split_ifs; rfl

private theorem qpFKPotential_contDiff {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ) (B : Finset ℤ) :
    ContDiff ℝ 2 (qpFKPotential V α B) := by
  by_cases hB : B.Nonempty ∧ B.card = 2 ∧ (∀ hne : B.Nonempty, B.max' hne = B.min' hne + 1)
  · have hne := hB.1
    have heq : qpFKPotential V α B = fun w : B → ℝ ↦ (1 / 2 : ℝ) *
        (w ⟨B.min' hne, B.min'_mem hne⟩ - w ⟨B.max' hne, B.max'_mem hne⟩) ^ 2 -
        (fun t : ℝ ↦ V (torusRay α t)) (w ⟨B.min' hne, B.min'_mem hne⟩) := by
      ext w; dsimp [qpFKPotential]; split_ifs
      rw [qpFKBondEnergy_def]
    rw [heq]
    have hp1 : ContDiff ℝ 2 fun w : B → ℝ ↦ w ⟨B.min' hne, B.min'_mem hne⟩ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := B) (φ := fun _ ↦ ℝ) _).contDiff
    have hp2 : ContDiff ℝ 2 fun w : B → ℝ ↦ w ⟨B.max' hne, B.max'_mem hne⟩ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := B) (φ := fun _ ↦ ℝ) _).contDiff
    have hV_ray : ContDiff ℝ 2 fun t : ℝ ↦ V (torusRay α t) :=
      ((isContDiffTorus_iff.mp hV).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight α).contDiff :
        ContDiff ℝ 2 _)
    exact (contDiff_const.mul ((hp1.sub hp2).pow 2)).sub (hV_ray.comp hp1)
  · have hzero : qpFKPotential V α B = 0 := by
      ext w; dsimp [qpFKPotential]; split_ifs; rfl
    exact hzero ▸ contDiff_zero_fun

private theorem sitePartialDeriv_qpFKPotential_pair_left {d : ℕ}
    {V : UnitAddTorus (Fin d) → ℝ} (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ)
    (k : ℤ) (w : ℤ → ℝ) :
    sitePartialDeriv (qpFKPotential V α) (pairCluster k) k w =
      qpFKBondDerivX V α (w k) (w (k + 1)) := by
  rw [sitePartialDeriv_def]
  have heq : (fun t : ℝ ↦ qpFKPotential V α (pairCluster k)
        ((pairCluster k).restrict (w + t • kroneckerDelta k))) =
      fun t : ℝ ↦ qpFKBondEnergy V α (w k + t) (w (k + 1)) := by
    ext t; rw [qpFKPotential_pairCluster]; simp [kroneckerDelta_of_ne (by omega : k + 1 ≠ k)]
  rw [heq]
  have hd : HasDerivAt (fun x' ↦ qpFKBondEnergy V α x' (w (k + 1)))
      (qpFKBondDerivX V α (w k) (w (k + 1))) (w k + 0) := by
    rw [add_zero]; exact hasDerivAt_qpFKBondEnergy_left (hV.of_le (by simp)) α (w k) (w (k + 1))
  exact (hd.comp_const_add (w k) 0).deriv

private theorem sitePartialDeriv_qpFKPotential_pair_right {d : ℕ}
    (V : UnitAddTorus (Fin d) → ℝ) (α : Fin d → ℝ) (k : ℤ) (w : ℤ → ℝ) :
    sitePartialDeriv (qpFKPotential V α) (pairCluster k) (k + 1) w =
      qpFKBondDerivY (w k) (w (k + 1)) := by
  rw [sitePartialDeriv_def]
  have heq : (fun t : ℝ ↦ qpFKPotential V α (pairCluster k)
        ((pairCluster k).restrict (w + t • kroneckerDelta (k + 1)))) =
      fun t : ℝ ↦ qpFKBondEnergy V α (w k) (w (k + 1) + t) := by
    ext t; rw [qpFKPotential_pairCluster]; simp [kroneckerDelta_of_ne (by omega : k ≠ k + 1)]
  rw [heq]
  have hd : HasDerivAt (fun y' ↦ qpFKBondEnergy V α (w k) y')
      (qpFKBondDerivY (w k) (w (k + 1))) (w (k + 1) + 0) := by
    rw [add_zero]; exact hasDerivAt_qpFKBondEnergy_right V α (w k) (w (k + 1))
  exact (hd.comp_const_add (w (k + 1)) 0).deriv

private theorem siteSecondPartialDeriv_qpFKPotential_pair_left_right {d : ℕ}
    {V : UnitAddTorus (Fin d) → ℝ} (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ)
    (k : ℤ) (w : ℤ → ℝ) :
    siteSecondPartialDeriv (qpFKPotential V α) (pairCluster k) k (k + 1) w = -1 := by
  rw [siteSecondPartialDeriv_def]
  have heq : (fun s : ℝ ↦ sitePartialDeriv (qpFKPotential V α) (pairCluster k) k
        (w + s • kroneckerDelta (k + 1))) =
      fun s : ℝ ↦ (w k - (w (k + 1) + s)) - torusDirDeriv α V (torusRay α (w k)) := by
    ext s; rw [sitePartialDeriv_qpFKPotential_pair_left hV]
    simp [qpFKBondDerivX_def, kroneckerDelta_of_ne (by omega : k ≠ k + 1)]
  rw [heq]
  exact ((((hasDerivAt_id' 0).const_add (w (k + 1))).const_sub (w k)).sub_const _).congr_deriv
    (by ring) |>.deriv

private theorem siteSecondPartialDeriv_qpFKPotential_pair_right_left {d : ℕ}
    (V : UnitAddTorus (Fin d) → ℝ) (α : Fin d → ℝ) (k : ℤ) (w : ℤ → ℝ) :
    siteSecondPartialDeriv (qpFKPotential V α) (pairCluster k) (k + 1) k w = -1 := by
  rw [siteSecondPartialDeriv_def]
  have heq : (fun s : ℝ ↦ sitePartialDeriv (qpFKPotential V α) (pairCluster k) (k + 1)
        (w + s • kroneckerDelta k)) = fun s : ℝ ↦ w (k + 1) - (w k + s) := by
    ext s; rw [sitePartialDeriv_qpFKPotential_pair_right]
    simp [qpFKBondDerivY_def, kroneckerDelta_of_ne (by omega : k + 1 ≠ k)]
  rw [heq]
  exact (((hasDerivAt_id' 0).const_add (w k)).const_sub (w (k + 1))).congr_deriv
    (by ring) |>.deriv

/-- Theorem 15 (ground-state theorem) proved directly from
`qpFKSegmentEnergy_le_of_eq_boundary`. -/
theorem isGroundState_qpFKPotential_of_hull {d : ℕ} {V h : UnitAddTorus (Fin d) → ℝ}
    {α : Fin d → ℝ} {ω : ℝ} (hV : IsContDiffTorus 2 V) (hh : IsContDiffTorus 1 h)
    (hSol : IsQPFKHullSolution V α ω h)
    (hNonzero : ∀ σ : UnitAddTorus (Fin d), 1 + torusDirDeriv α h σ ≠ 0) (β : ℝ) :
    IsGroundState (qpFKPotential V α) (qpFKHullConfig α ω h β) := by
  classical
  rw [isGroundState_iff]; intro φ hφ
  let u := qpFKHullConfig α ω h β; let S := hφ.toFinset
  by_cases hSne : S.Nonempty
  · let m : ℤ := S.min' hSne - 1; let n : ℤ := S.max' hSne
    have hφ_out : ∀ i : ℤ, (i ≤ m ∨ n < i) → φ i = 0 := fun i hi ↦ by
      by_contra hne; have hiS := hφ.mem_toFinset.mpr hne
      have := Finset.min'_le S i hiS; have := Finset.le_max' S i hiS; dsimp [m, n] at hi; omega
    let g : Finset ℤ → ℝ := fun B ↦
      qpFKPotential V α B (B.restrict u) - qpFKPotential V α B (B.restrict (u + φ))
    let F_all : Finset (Finset ℤ) := (Finset.Icc m n).image pairCluster
    have hg_zero : ∀ B : Finset ℤ, B ∉ F_all → g B = 0 := fun B hBF ↦ by
      by_cases hpair : ∃ k : ℤ, B = pairCluster k
      · obtain ⟨k, rfl⟩ := hpair
        have hk_not : k ∉ Finset.Icc m n := fun hk ↦ hBF (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_not
        have hk_out : (k ≤ m ∨ n < k) ∧ (k + 1 ≤ m ∨ n < k + 1) := by
          rcases hk_not with hkm | hnk <;> [exact ⟨Or.inl (by omega), Or.inl (by omega)⟩;
            exact ⟨Or.inr hnk, Or.inr (by omega)⟩]
        dsimp [g]; rw [qpFKPotential_pairCluster, qpFKPotential_pairCluster]
        simp [hφ_out k hk_out.1, hφ_out (k + 1) hk_out.2]
      · push Not at hpair; dsimp [g]; rw [qpFKPotential_eq_zero_of_not_pair V α hpair]; simp
    let s : Set (Finset ℤ) := {B : Finset ℤ | ((B : Set ℤ) ∩ Function.support φ).Nonempty}
    have hsub : Function.support g ⊆ s := fun B hB ↦ by
      by_contra hnot
      exact hB (cluster_energy_diff_eq_zero_of_disjoint_support (qpFKPotential V α) u hnot)
    refine ⟨?_, ?_⟩
    · rw [summableEnergyDiff_iff]; exact (summable_of_ne_finset_zero hg_zero).subtype _
    · rw [energyDiff_def]; change (∑' B : s, g B.1) ≤ 0
      rw [tsum_subtype_eq_of_support_subset hsub, tsum_eq_sum hg_zero]
      have hsum_eq : ∑ B ∈ F_all, g B =
          qpFKSegmentEnergy V α m n u - qpFKSegmentEnergy V α m n (u + φ) := by
        dsimp [F_all]; rw [Finset.sum_image (fun x _ y _ hxy ↦ pairCluster_inj hxy)]
        simp only [g, qpFKPotential_pairCluster, qpFKSegmentEnergy_def, Finset.sum_sub_distrib]
      rw [hsum_eq]
      have hv : ∀ i : ℤ, (i ≤ m ∨ n < i) → (u + φ) i = u i := fun i hi ↦ by simp [hφ_out i hi]
      linarith [qpFKSegmentEnergy_le_of_eq_boundary hV hh hSol hNonzero β hv]
  · have hφ0 : φ = 0 := by ext i; by_contra hne; exact hSne ⟨i, hφ.mem_toFinset.mpr hne⟩
    subst hφ0; exact ⟨summableEnergyDiff_zero _ _ _, by simp [energyDiff_zero]⟩

/-- The FK potential `qpFKPotential V α` satisfies `IsFerromagnetic` when `V` is `C^2`. -/
theorem isFerromagnetic_qpFKPotential {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ) : IsFerromagnetic (qpFKPotential V α) where
  contDiff := qpFKPotential_contDiff hV α
  secondPartial_nonpos := fun B p q w hpq ↦ by
    by_cases hpair : ∃ k : ℤ, B = pairCluster k
    · obtain ⟨k, rfl⟩ := hpair
      by_cases hp : p ∈ pairCluster k
      · by_cases hq : q ∈ pairCluster k
        · rw [pairCluster_eq] at hp hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact absurd rfl hpq
          · rw [siteSecondPartialDeriv_qpFKPotential_pair_left_right hV]; norm_num
          · rw [siteSecondPartialDeriv_qpFKPotential_pair_right_left]; norm_num
          · exact absurd rfl hpq
        · simp [siteSecondPartialDeriv_eq_zero_of_notMem_right _ _ hq]
      · simp [siteSecondPartialDeriv_eq_zero_of_notMem_left _ hp]
    · push Not at hpair
      rw [siteSecondPartialDeriv_eq_zero_of_cluster_zero
        (qpFKPotential_eq_zero_of_not_pair V α hpair)]

/-- Characterization of `IsEquilibrium` for `qpFKPotential V α` via `IsQPFKEquilibrium`. -/
theorem isEquilibrium_qpFKPotential_iff {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ) (u : ℤ → ℝ) :
    IsEquilibrium (qpFKPotential V α) u ↔ IsQPFKEquilibrium V α u := by
  classical
  rw [isEquilibrium_iff, isQPFKEquilibrium_iff]; refine forall_congr' fun i ↦ ?_
  let F : Finset (Finset ℤ) := {pairCluster (i - 1), pairCluster i}
  have hzero : ∀ B : Finset ℤ, B ∉ F → sitePartialDeriv (qpFKPotential V α) B i u = 0 := by
    intro B hBF; by_cases hpair : ∃ k : ℤ, B = pairCluster k
    · obtain ⟨k, rfl⟩ := hpair
      by_cases hi : i ∈ pairCluster k
      · rw [pairCluster_eq] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exfalso; apply hBF; rcases hi with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · convert Finset.mem_insert_self (pairCluster (k + 1 - 1)) {pairCluster (k + 1)}; ring
      · exact sitePartialDeriv_eq_zero_of_notMem _ hi u
    · push Not at hpair
      exact sitePartialDeriv_eq_zero_of_cluster_zero
        (qpFKPotential_eq_zero_of_not_pair V α hpair) i u
  have hne_pair : pairCluster (i - 1) ≠ pairCluster i := fun h ↦ by
    have := pairCluster_inj h; omega
  have hEL : eulerLagrangeOp (qpFKPotential V α) i u =
      -(u (i + 1) + u (i - 1) - 2 * u i + torusDirDeriv α V (torusRay α (u i))) := by
    rw [eulerLagrangeOp_def, tsum_eq_sum hzero]; dsimp [F]; rw [Finset.sum_pair hne_pair]
    have h1 : sitePartialDeriv (qpFKPotential V α) (pairCluster (i - 1)) i u =
        qpFKBondDerivY (u (i - 1)) (u i) := by
      simpa [sub_add_cancel] using sitePartialDeriv_qpFKPotential_pair_right V α (i - 1) u
    have h2 := sitePartialDeriv_qpFKPotential_pair_left hV α i u
    rw [h1, h2, qpFKBondDerivX_def, qpFKBondDerivY_def]; ring
  rw [hEL]; exact ⟨fun ⟨_, h0⟩ ↦ by linarith, fun h0 ↦
    ⟨summableEulerLagrange_iff.mpr (summable_of_ne_finset_zero hzero), by linarith⟩⟩

/-- `qpFKHullConfig α ω h` forms a strict foliation (`IsStrictFoliation`)
for `qpFKPotential V α`. -/
theorem isStrictFoliation_qpFKHullConfig {d : ℕ} {V h : UnitAddTorus (Fin d) → ℝ}
    {α : Fin d → ℝ} {ω : ℝ} (hV : IsContDiffTorus 2 V) (hh : IsContDiffTorus 1 h)
    (hSol : IsQPFKHullSolution V α ω h)
    (hNonzero : ∀ σ : UnitAddTorus (Fin d), 1 + torusDirDeriv α h σ ≠ 0) :
    IsStrictFoliation (qpFKPotential V α) (qpFKHullConfig α ω h) where
  equilibrium β := (isEquilibrium_qpFKPotential_iff hV α _).mpr (hSol.isQPFKEquilibrium β)
  mono i := (strictMono_qpFKHullConfig α ω hh hNonzero i).monotone
  tendsto_atTop := tendsto_qpFKHullConfig_atTop α ω hh
  tendsto_atBot := tendsto_qpFKHullConfig_atBot α ω hh
  surjective := surjective_qpFKHullConfig α ω hh
  strictMono := strictMono_qpFKHullConfig α ω hh hNonzero

/-- `qpFKPotential V α` is ferromagnetically transitive with respect to `qpFKHullConfig α ω h`. -/
theorem isFerromagneticTransitive_qpFKPotential {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ) (ω : ℝ) (h : UnitAddTorus (Fin d) → ℝ) :
    IsFerromagneticTransitive (qpFKPotential V α) (qpFKHullConfig α ω h) := by
  rw [isFerromagneticTransitive_iff]; intro p q
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · refine ⟨(q - p).toNat, by omega, fun m ↦ p + (m.1 : ℤ),
      fun m ↦ pairCluster (p + (m.1 : ℤ)), by simp, by simp; omega, fun m ↦ ?_⟩
    refine ⟨by dsimp; omega, by simp [pairCluster_eq],
      by simp [pairCluster_eq, Fin.val_succ]; ring, fun _ _ _ ↦ ?_⟩
    dsimp only; rw [Fin.val_castSucc, Fin.val_succ]; push_cast
    have hadd : p + ((m.1 : ℤ) + 1) = p + (m.1 : ℤ) + 1 := by ring
    rw [hadd, siteSecondPartialDeriv_qpFKPotential_pair_left_right hV]; norm_num
  · refine ⟨2, by omega, ![p, p + 1, p], ![pairCluster p, pairCluster p], rfl, rfl, fun m ↦ ?_⟩
    fin_cases m
    · refine ⟨by simp, by simp [pairCluster_eq], by simp [pairCluster_eq], fun _ _ _ ↦ ?_⟩
      change siteSecondPartialDeriv (qpFKPotential V α) (pairCluster p) p (p + 1) _ < 0
      rw [siteSecondPartialDeriv_qpFKPotential_pair_left_right hV]; norm_num
    · refine ⟨by simp, by simp [pairCluster_eq], by simp [pairCluster_eq], fun _ _ _ ↦ ?_⟩
      change siteSecondPartialDeriv (qpFKPotential V α) (pairCluster p) (p + 1) p _ < 0
      rw [siteSecondPartialDeriv_qpFKPotential_pair_right_left]; norm_num
  · refine ⟨(p - q).toNat, by omega, fun m ↦ p - (m.1 : ℤ),
      fun m ↦ pairCluster (p - (m.1 : ℤ) - 1), by simp, by simp; omega, fun m ↦ ?_⟩
    refine ⟨by dsimp; omega,
      by simp [pairCluster_eq, Fin.val_castSucc],
      by simp [pairCluster_eq, Fin.val_succ]; ring, fun _ _ _ ↦ ?_⟩
    dsimp only; rw [Fin.val_castSucc, Fin.val_succ]; push_cast
    let k : ℤ := p - (m.1 : ℤ) - 1
    have h1 : p - (m.1 : ℤ) = k + 1 := by dsimp [k]; ring
    have h2 : p - ((m.1 : ℤ) + 1) = k := by dsimp [k]; ring
    change siteSecondPartialDeriv (qpFKPotential V α) (pairCluster k) (p - (m.1 : ℤ))
      (p - ((m.1 : ℤ) + 1)) _ < 0
    rw [h1, h2, siteSecondPartialDeriv_qpFKPotential_pair_right_left]; norm_num

/-- `qpFKPotential V α` has finite range `L₀ = 2`. -/
theorem isFiniteRangeInteraction_qpFKPotential {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (α : Fin d → ℝ) : IsFiniteRangeInteraction (qpFKPotential V α) 2 := by
  rw [isFiniteRangeInteraction_iff]; intro B hdiam
  by_cases hpair : ∃ k : ℤ, B = pairCluster k
  · obtain ⟨k, rfl⟩ := hpair
    have hle : Metric.diam ((pairCluster k : Finset ℤ) : Set ℤ) ≤ 1 :=
      Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ by
        simp only [Finset.mem_coe, pairCluster_eq, Finset.mem_insert,
          Finset.mem_singleton] at hx hy
        rw [Int.dist_eq]; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    linarith
  · push Not at hpair; exact qpFKPotential_eq_zero_of_not_pair V α hpair

/-- `qpFKPotential V α` satisfies `IsSummableInteraction` for `qpFKHullConfig α ω h`. -/
theorem isSummableInteraction_qpFKPotential {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ)
    (α : Fin d → ℝ) (ω : ℝ) (h : UnitAddTorus (Fin d) → ℝ) :
    IsSummableInteraction (qpFKPotential V α) (qpFKHullConfig α ω h) :=
  isSummableInteraction_of_finiteRange hasFiniteMetricBalls_int _
    (isFiniteRangeInteraction_qpFKPotential V α)

/-- `qpFKPotential V α` satisfies single-site coercivity `IsCoerciveInteraction`. -/
theorem isCoerciveInteraction_qpFKPotential {d : ℕ} {V : UnitAddTorus (Fin d) → ℝ}
    (hV : IsContDiffTorus 2 V) (α : Fin d → ℝ) (ω : ℝ) (h : UnitAddTorus (Fin d) → ℝ) :
    IsCoerciveInteraction (qpFKPotential V α) (qpFKHullConfig α ω h) := by
  classical
  obtain ⟨C, _, hC⟩ := hV.exists_bounded
  rw [isCoerciveInteraction_iff]; intro β φ _ i hi
  let w := qpFKHullConfig α ω h β + φ
  let B₁ : {B : Finset ℤ // ((B : Set ℤ) ∩ Function.support φ).Nonempty} :=
    ⟨pairCluster (i - 1), ⟨i, by simp [pairCluster_eq], hi⟩⟩
  let B₂ : {B : Finset ℤ // ((B : Set ℤ) ∩ Function.support φ).Nonempty} :=
    ⟨pairCluster i, ⟨i, by simp [pairCluster_eq], hi⟩⟩
  have hB_ne : B₁ ≠ B₂ := fun heq ↦ by have := pairCluster_inj (congrArg Subtype.val heq); omega
  let f : ℝ → {B : Finset ℤ // ((B : Set ℤ) ∩ Function.support φ).Nonempty} → ℝ := fun t B ↦
    qpFKPotential V α B.1 (B.1.restrict (w + t • kroneckerDelta i)) -
      qpFKPotential V α B.1 (B.1.restrict w)
  have hf_zero : ∀ t B, B ∉ ({B₁, B₂} : Finset _) → f t B = 0 := fun t B hB ↦ by
    by_cases hiB : i ∈ B.1
    · by_cases hpair : ∃ k : ℤ, B.1 = pairCluster k
      · obtain ⟨k, hk⟩ := hpair; have hi_mem := hk ▸ hiB
        rw [pairCluster_eq] at hi_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
        exfalso; apply hB; rcases hi_mem with rfl | rfl
        · exact (Subtype.ext hk : B = B₂) ▸
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact (Subtype.ext (by rw [hk]; congr 1; omega) : B = B₁) ▸ Finset.mem_insert_self _ _
      · push Not at hpair; dsimp [f]; rw [qpFKPotential_eq_zero_of_not_pair V α hpair]; simp
    · dsimp [f]; rw [restrict_add_smul_kroneckerDelta_of_notMem hiB, sub_self]
  have hf_eq : ∀ t : ℝ, (∑' B, f t B) = t ^ 2 + t * (2 * w i - w (i - 1) - w (i + 1)) -
      V (torusRay α (w i + t)) + V (torusRay α (w i)) := fun t ↦ by
    have him1 : (i - 1) + 1 = i := by omega
    rw [tsum_eq_sum (hf_zero t), Finset.sum_pair hB_ne]
    dsimp [f, B₁, B₂]; simp only [qpFKPotential_pairCluster, him1, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, kroneckerDelta_self, mul_one, kroneckerDelta_of_ne (by omega : i - 1 ≠ i),
      kroneckerDelta_of_ne (by omega : i + 1 ≠ i), mul_zero, add_zero, qpFKBondEnergy_def]
    ring
  refine ⟨fun t ↦ summable_of_ne_finset_zero (hf_zero t), ?_⟩
  rw [tendsto_atTop]; intro M; let A : ℝ := |2 * w i - w (i - 1) - w (i + 1)|
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop
    (max (A + 1) (M + 2 * C))] with t ht
  rw [Real.norm_eq_abs] at ht; rw [hf_eq t]
  have hV1 := abs_le.mp (hC (torusRay α (w i + t))); have hV2 := abs_le.mp (hC (torusRay α (w i)))
  have htA : A + 1 ≤ |t| := (le_max_left _ _).trans ht
  have htM : M + 2 * C ≤ |t| := (le_max_right _ _).trans ht
  have hlin : -(A * |t|) ≤ t * (2 * w i - w (i - 1) - w (i + 1)) := by
    have hab : |t * (2 * w i - w (i - 1) - w (i + 1))| = |t| * A := abs_mul ..
    linarith [neg_abs_le (t * (2 * w i - w (i - 1) - w (i + 1)))]
  have hquad : |t| * 1 ≤ t ^ 2 - A * |t| := by
    have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
    nlinarith [abs_nonneg t]
  linarith

/-- Theorem 15 (ground-state theorem) deduced as a particular case of the general
strict-foliation main theorem (Theorem 10, `isGroundState_of_isStrictFoliation`, `paper5.tex` lines
1002–1003). -/
theorem isGroundState_qpFKPotential_via_main {d : ℕ} {V h : UnitAddTorus (Fin d) → ℝ}
    {α : Fin d → ℝ} {ω : ℝ} (hV : IsContDiffTorus 2 V) (hh : IsContDiffTorus 1 h)
    (hSol : IsQPFKHullSolution V α ω h)
    (hNonzero : ∀ σ : UnitAddTorus (Fin d), 1 + torusDirDeriv α h σ ≠ 0) (β : ℝ) :
    IsGroundState (qpFKPotential V α) (qpFKHullConfig α ω h β) :=
  isGroundState_of_isStrictFoliation hasFiniteMetricBalls_int
    (isFerromagnetic_qpFKPotential hV α)
    (isStrictFoliation_qpFKHullConfig hV hh hSol hNonzero)
    (isFerromagneticTransitive_qpFKPotential hV α ω h)
    (isSummableInteraction_qpFKPotential V α ω h).compactSupport β

end PotentialEmbedding

/-! ### Genuine non-flat nonlinear witness on `UnitAddTorus (Fin 2)` -/

section NonVacuityWitness

/-- Non-resonant frequency vector `α = ![1, √2] ∈ ℝ²`. -/
noncomputable def nonresonantAlpha : Fin 2 → ℝ := ![1, Real.sqrt 2]

/-- Verification that `nonresonantAlpha` satisfies `k · α ≠ 0` for all nonzero `k : Fin 2 → ℤ`. -/
theorem nonresonantAlpha_ne_zero :
    ∀ k : Fin 2 → ℤ, k ≠ 0 → ∑ r : Fin 2, (k r : ℝ) * nonresonantAlpha r ≠ 0 := by
  intro k hk hsum; rw [Fin.sum_univ_two] at hsum
  simp only [nonresonantAlpha, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hsum
  by_cases hk1 : k 1 = 0
  · have hk0 : k 0 = 0 := by
      rw [hk1, Int.cast_zero, zero_mul, add_zero] at hsum; exact Int.cast_eq_zero.mp hsum
    exact hk (by ext r; fin_cases r <;> simp [hk0, hk1])
  · have hk1r : (k 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk1
    have hrat : Real.sqrt 2 = (((-k 0 : ℤ) : ℚ) / (k 1 : ℚ) : ℚ) := by
      push_cast; field_simp [hk1r]; linarith
    exact irrational_sqrt_two.ne_rat ((-k 0 : ℤ) / (k 1 : ℚ)) hrat

private noncomputable def cWitness : ℝ := 1 / (8 * Real.pi)
private noncomputable def gReal (t : ℝ) : ℝ := cWitness * Real.sin (2 * Real.pi * t)

private theorem gReal_periodic : Function.Periodic gReal 1 := fun t ↦ by
  dsimp [gReal]; rw [mul_add, mul_one, Real.sin_add_two_pi]

private theorem gReal_half_add (t : ℝ) : gReal (t + 1 / 2) = -gReal t := by
  dsimp [gReal]; have : 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi := by ring
  rw [this, Real.sin_add_pi]; ring

private theorem gReal_half_sub (t : ℝ) : gReal (t - 1 / 2) = -gReal t := by
  dsimp [gReal]; have : 2 * Real.pi * (t - 1 / 2) = 2 * Real.pi * t - Real.pi := by ring
  rw [this, Real.sin_sub_pi]; ring

private theorem contDiff_gReal : ContDiff ℝ 2 gReal :=
  (contDiff_const : ContDiff ℝ 2 _).mul (Real.contDiff_sin.comp
    ((contDiff_const : ContDiff ℝ 2 _).mul (contDiff_id : ContDiff ℝ 2 id)))

private theorem hasDerivAt_gReal (t : ℝ) :
    HasDerivAt gReal ((1 / 4 : ℝ) * Real.cos (2 * Real.pi * t)) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  refine (((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hinner).const_mul
    cWitness).congr_deriv ?_
  dsimp [cWitness]; field_simp [Real.pi_ne_zero]; ring

private noncomputable def phiMap (t : ℝ) : ℝ := t + gReal t

private theorem hasDerivAt_phiMap (t : ℝ) :
    HasDerivAt phiMap (1 + (1 / 4 : ℝ) * Real.cos (2 * Real.pi * t)) t :=
  (hasDerivAt_id t).add (hasDerivAt_gReal t)

private theorem phiMap_deriv_pos (t : ℝ) :
    (3 / 4 : ℝ) ≤ 1 + (1 / 4 : ℝ) * Real.cos (2 * Real.pi * t) := by
  linarith [Real.neg_one_le_cos (2 * Real.pi * t)]

private theorem phiMap_strictMono : StrictMono phiMap :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_phiMap t).deriv]; linarith [phiMap_deriv_pos t]

private theorem phiMap_surjective : Function.Surjective phiMap := by
  have hcont : Continuous phiMap :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_phiMap t).continuousAt
  have hbd : ∀ t : ℝ, |gReal t| ≤ 1 := fun t ↦ by
    dsimp [gReal, cWitness]
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 8 * Real.pi), abs_one]
    have hsin := Real.abs_sin_le_one (2 * Real.pi * t)
    have hinv : 1 / (8 * Real.pi) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)
    nlinarith [abs_nonneg (Real.sin (2 * Real.pi * t))]
  exact hcont.surjective
    (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun t ht ↦ by
      dsimp [phiMap]; linarith [(abs_le.mp (hbd t)).1]⟩)
    (tendsto_atBot_atBot.mpr fun M ↦ ⟨M - 1, fun t ht ↦ by
      dsimp [phiMap]; linarith [(abs_le.mp (hbd t)).2]⟩)

private noncomputable def phiHomeo : ℝ ≃ₜ ℝ :=
  let iso := phiMap_strictMono.orderIsoOfSurjective phiMap phiMap_surjective
  { toEquiv := iso.toEquiv
    continuous_toFun := iso.monotone.continuous_of_surjective iso.surjective
    continuous_invFun := iso.symm.monotone.continuous_of_surjective iso.symm.surjective }

private noncomputable def psiMap (u : ℝ) : ℝ := phiHomeo.symm u

private theorem psiMap_add_one (u : ℝ) : psiMap (u + 1) = psiMap u + 1 := by
  have h : phiMap (psiMap u + 1) = u + 1 := by
    change (psiMap u + 1) + gReal (psiMap u + 1) = u + 1
    rw [gReal_periodic]; have hp : phiMap (psiMap u) = u := phiHomeo.right_inv u
    dsimp [phiMap] at hp; linarith
  have hinv := phiHomeo.left_inv (psiMap u + 1)
  change phiHomeo.symm (phiMap (psiMap u + 1)) = psiMap u + 1 at hinv; rw [h] at hinv; exact hinv

private theorem contDiff_psiMap : ContDiff ℝ 2 psiMap :=
  phiHomeo.contDiff_symm_deriv (fun t ↦ by linarith [phiMap_deriv_pos t]) hasDerivAt_phiMap
    ((contDiff_id : ContDiff ℝ 2 id).add contDiff_gReal : ContDiff ℝ (2 : WithTop ℕ∞) _)

private noncomputable def qReal (t : ℝ) : ℝ :=
  4 * (-(cWitness / (2 * Real.pi)) * Real.cos (2 * Real.pi * t) +
    (cWitness ^ 2 / 2) * (Real.sin (2 * Real.pi * t)) ^ 2)

private theorem qReal_periodic : Function.Periodic qReal 1 := fun t ↦ by
  dsimp [qReal]; simp_rw [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem hasDerivAt_qReal (t : ℝ) :
    HasDerivAt qReal (4 * gReal t * (1 + (1 / 4 : ℝ) * Real.cos (2 * Real.pi * t))) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hcos := ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hinner).const_mul
    (-(cWitness / (2 * Real.pi)))
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hinner
  have htot := (hcos.add ((hsin.mul hsin).const_mul (cWitness ^ 2 / 2))).const_mul (4 : ℝ)
  refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · dsimp [qReal]; ring
  · dsimp [gReal, cWitness]; field_simp [Real.pi_ne_zero]; ring

private noncomputable def wReal (u : ℝ) : ℝ := qReal (psiMap u)

private theorem wReal_periodic : Function.Periodic wReal 1 := fun u ↦ by
  dsimp [wReal]; rw [psiMap_add_one, qReal_periodic]

private theorem hasDerivAt_wReal_phiMap (t : ℝ) : HasDerivAt wReal (4 * gReal t) (phiMap t) := by
  have hdiff_psi : DifferentiableAt ℝ psiMap (phiMap t) :=
    (contDiff_psiMap.differentiable (by simp)) (phiMap t)
  have hcomp_id := ((hasDerivAt_phiMap t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).comp_of_eq (phiMap t)
    hdiff_psi.hasDerivAt (phiHomeo.left_inv t).symm
  have hid : (phiMap ∘ psiMap) = id := funext fun u ↦ phiHomeo.right_inv u
  rw [hid] at hcomp_id
  have heq1 := hcomp_id.unique (hasDerivAt_id (phiMap t))
  have hne : 1 + (1 / 4 : ℝ) * Real.cos (2 * Real.pi * t) ≠ 0 := by linarith [phiMap_deriv_pos t]
  have hpsi_deriv : HasDerivAt psiMap ((1 + (1 / 4 : ℝ) * Real.cos (2 * Real.pi * t))⁻¹)
      (phiMap t) := by rw [← eq_inv_of_mul_eq_one_right heq1]; exact hdiff_psi.hasDerivAt
  have hw := (hasDerivAt_qReal t).comp_of_eq (phiMap t) hpsi_deriv (phiHomeo.left_inv t).symm
  refine hw.congr_deriv ?_; rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Explicit non-zero `C^1` hull function on `UnitAddTorus (Fin 2)` depending on
coordinate `0`. -/
noncomputable def nonflatHull (σ : UnitAddTorus (Fin 2)) : ℝ := gReal_periodic.lift (σ 0)

/-- Explicit non-constant `C^2` potential on `UnitAddTorus (Fin 2)` matched to `nonflatHull`
at `ω = 1 / 2` and `nonresonantAlpha`. -/
noncomputable def nonflatPotential (σ : UnitAddTorus (Fin 2)) : ℝ := wReal_periodic.lift (σ 0)

/-- `nonflatHull` is `C^1` on `UnitAddTorus (Fin 2)`. -/
theorem isContDiffTorus_nonflatHull : IsContDiffTorus 1 nonflatHull := by
  rw [isContDiffTorus_iff]
  exact (contDiff_gReal.of_le (by simp)).comp
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff

/-- `nonflatPotential` is `C^2` on `UnitAddTorus (Fin 2)`. -/
theorem isContDiffTorus_nonflatPotential : IsContDiffTorus 2 nonflatPotential := by
  rw [isContDiffTorus_iff]
  have hq : ContDiff ℝ 2 qReal := by
    change ContDiff ℝ 2 fun t ↦ 4 * (-(cWitness / (2 * Real.pi)) * Real.cos (2 * Real.pi * t) +
      (cWitness ^ 2 / 2) * (Real.sin (2 * Real.pi * t)) ^ 2)
    have hs : ContDiff ℝ 2 fun t : ℝ ↦ Real.sin (2 * Real.pi * t) :=
      Real.contDiff_sin.comp
        ((contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ 2 * Real.pi)).mul
          (contDiff_id : ContDiff ℝ 2 id))
    have hc : ContDiff ℝ 2 fun t : ℝ ↦ Real.cos (2 * Real.pi * t) :=
      Real.contDiff_cos.comp
        ((contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ 2 * Real.pi)).mul
          (contDiff_id : ContDiff ℝ 2 id))
    exact contDiff_const.mul ((contDiff_const.mul hc).add (contDiff_const.mul (hs.pow 2)))
  exact (hq.comp contDiff_psiMap).comp
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff

/-- `nonflatHull` satisfies `1 + torusDirDeriv nonresonantAlpha nonflatHull σ ≠ 0` everywhere. -/
theorem one_add_torusDirDeriv_nonflatHull_ne_zero (σ : UnitAddTorus (Fin 2)) :
    1 + torusDirDeriv nonresonantAlpha nonflatHull σ ≠ 0 := by
  obtain ⟨x, rfl⟩ := (isOpenQuotientMap_torusLift 2).surjective σ
  have hline : HasDerivAt (fun t : ℝ ↦ nonflatHull (torusLift x + torusRay nonresonantAlpha t))
      ((1 / 4 : ℝ) * Real.cos (2 * Real.pi * x 0)) 0 := by
    have heq : (fun t : ℝ ↦ nonflatHull (torusLift x + torusRay nonresonantAlpha t)) =
        fun t ↦ gReal (x 0 + t) := by
      ext t; change gReal (x 0 + t * nonresonantAlpha 0) = gReal (x 0 + t)
      simp [nonresonantAlpha]
    rw [heq]
    have hg : HasDerivAt gReal ((1 / 4 : ℝ) * Real.cos (2 * Real.pi * x 0)) (x 0 + 0) := by
      rw [add_zero]; exact hasDerivAt_gReal (x 0)
    exact hg.comp_const_add (x 0) 0
  rw [torusDirDeriv_apply, hline.deriv]; linarith [phiMap_deriv_pos (x 0)]

/-- `(nonflatPotential, nonflatHull)` solves the quasi-periodic FK hull equation at
`nonresonantAlpha` and `ω = 1 / 2`. -/
theorem isQPFKHullSolution_nonflat :
    IsQPFKHullSolution nonflatPotential nonresonantAlpha (1 / 2) nonflatHull := by
  intro σ; obtain ⟨x, rfl⟩ := (isOpenQuotientMap_torusLift 2).surjective σ
  have h0 : nonflatHull (torusLift x) = gReal (x 0) := rfl
  have hp : nonflatHull (torusLift x + torusRay nonresonantAlpha (1 / 2)) = -gReal (x 0) := by
    change gReal (x 0 + (1 / 2) * nonresonantAlpha 0) = -gReal (x 0)
    simp only [nonresonantAlpha, Matrix.cons_val_zero, mul_one]; exact gReal_half_add (x 0)
  have hm : nonflatHull (torusLift x - torusRay nonresonantAlpha (1 / 2)) = -gReal (x 0) := by
    change gReal (x 0 - (1 / 2) * nonresonantAlpha 0) = -gReal (x 0)
    simp only [nonresonantAlpha, Matrix.cons_val_zero, mul_one]; exact gReal_half_sub (x 0)
  have hd : torusDirDeriv nonresonantAlpha nonflatPotential
      (torusLift x + torusRay nonresonantAlpha (gReal (x 0))) = 4 * gReal (x 0) := by
    have hline : HasDerivAt (fun t : ℝ ↦ nonflatPotential
          ((torusLift x + torusRay nonresonantAlpha (gReal (x 0))) + torusRay nonresonantAlpha t))
        (4 * gReal (x 0)) 0 := by
      have heq : (fun t : ℝ ↦ nonflatPotential
            ((torusLift x + torusRay nonresonantAlpha (gReal (x 0))) +
              torusRay nonresonantAlpha t)) = fun t ↦ wReal (phiMap (x 0) + t) := by
        ext t; change wReal (x 0 + gReal (x 0) * nonresonantAlpha 0 + t * nonresonantAlpha 0) = _
        simp only [nonresonantAlpha, Matrix.cons_val_zero, mul_one, phiMap]
      rw [heq]
      have hw : HasDerivAt wReal (4 * gReal (x 0)) (phiMap (x 0) + 0) := by
        rw [add_zero]; exact hasDerivAt_wReal_phiMap (x 0)
      exact hw.comp_const_add (phiMap (x 0)) 0
    rw [torusDirDeriv_apply, hline.deriv]
  rw [h0, hp, hm, hd]; ring

/-- Non-flatness of the witness: `nonflatHull ≠ 0`, `nonflatPotential` is non-constant, and
every leaf `qpFKHullConfig` is a ground state via the standalone proof. -/
theorem nonflatWitness_nontrivial :
    (∃ σ : UnitAddTorus (Fin 2), nonflatHull σ ≠ 0) ∧
    (∃ σ₁ σ₂ : UnitAddTorus (Fin 2), nonflatPotential σ₁ ≠ nonflatPotential σ₂) ∧
    (∀ β : ℝ, IsGroundState (qpFKPotential nonflatPotential nonresonantAlpha)
      (qpFKHullConfig nonresonantAlpha (1 / 2) nonflatHull β)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨torusLift ![1 / 4, 0], ?_⟩
    change gReal ((![1 / 4, 0] : Fin 2 → ℝ) 0) ≠ 0
    simp only [Matrix.cons_val_zero, gReal, cWitness]
    have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
      have : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two]
    rw [hsin, mul_one]; exact div_ne_zero one_ne_zero (by positivity)
  · refine ⟨torusLift ![0, 0], torusLift ![1 / 2, 0], ?_⟩
    change wReal ((![0, 0] : Fin 2 → ℝ) 0) ≠ wReal ((![1 / 2, 0] : Fin 2 → ℝ) 0)
    simp only [Matrix.cons_val_zero, wReal]
    have hphi0 : phiMap 0 = 0 := by simp [phiMap, gReal]
    have hphiHalf : phiMap (1 / 2) = 1 / 2 := by
      simp only [phiMap, gReal]
      have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      rw [this, Real.sin_pi, mul_zero, add_zero]
    have hpsi0 : psiMap 0 = 0 := by
      have h := phiHomeo.left_inv 0; change psiMap (phiMap 0) = 0 at h; rw [hphi0] at h; exact h
    have hpsiHalf : psiMap (1 / 2) = 1 / 2 := by
      have h := phiHomeo.left_inv (1 / 2); change psiMap (phiMap (1 / 2)) = 1 / 2 at h
      rw [hphiHalf] at h; exact h
    rw [hpsi0, hpsiHalf]; dsimp [qReal, cWitness]
    have hcosPi : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
      have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      rw [this, Real.cos_pi]
    have hsinPi : Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
      have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      rw [this, Real.sin_pi]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, hcosPi, hsinPi, ne_eq, zero_pow,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_one]
    have hpi := Real.pi_pos; have hpos : 0 < 1 / (8 * Real.pi) / (2 * Real.pi) := by positivity
    linarith
  · exact isGroundState_qpFKPotential_of_hull isContDiffTorus_nonflatPotential
      isContDiffTorus_nonflatHull isQPFKHullSolution_nonflat
      one_add_torusDirDeriv_nonflatHull_ne_zero

/-- Non-vacuity of the main-theorem bridge on the non-resonant `UnitAddTorus (Fin 2)` witness:
`nonresonantAlpha` is non-resonant and `(nonflatPotential, nonflatHull)` jointly satisfies
`IsFerromagnetic`, `IsStrictFoliation`, `IsFerromagneticTransitive`, `IsSummableInteraction`,
`IsCoerciveInteraction`, and `isGroundState_qpFKPotential_via_main`. -/
theorem nonflatWitness_bridge_nonvacuous :
    (∀ k : Fin 2 → ℤ, k ≠ 0 → ∑ r : Fin 2, (k r : ℝ) * nonresonantAlpha r ≠ 0) ∧
    IsFerromagnetic (qpFKPotential nonflatPotential nonresonantAlpha) ∧
    IsStrictFoliation (qpFKPotential nonflatPotential nonresonantAlpha)
      (qpFKHullConfig nonresonantAlpha (1 / 2) nonflatHull) ∧
    IsFerromagneticTransitive (qpFKPotential nonflatPotential nonresonantAlpha)
      (qpFKHullConfig nonresonantAlpha (1 / 2) nonflatHull) ∧
    IsSummableInteraction (qpFKPotential nonflatPotential nonresonantAlpha)
      (qpFKHullConfig nonresonantAlpha (1 / 2) nonflatHull) ∧
    IsCoerciveInteraction (qpFKPotential nonflatPotential nonresonantAlpha)
      (qpFKHullConfig nonresonantAlpha (1 / 2) nonflatHull) ∧
    (∀ β : ℝ, IsGroundState (qpFKPotential nonflatPotential nonresonantAlpha)
      (qpFKHullConfig nonresonantAlpha (1 / 2) nonflatHull β)) :=
  ⟨nonresonantAlpha_ne_zero,
   isFerromagnetic_qpFKPotential isContDiffTorus_nonflatPotential nonresonantAlpha,
   isStrictFoliation_qpFKHullConfig isContDiffTorus_nonflatPotential
     isContDiffTorus_nonflatHull isQPFKHullSolution_nonflat
     one_add_torusDirDeriv_nonflatHull_ne_zero,
   isFerromagneticTransitive_qpFKPotential isContDiffTorus_nonflatPotential nonresonantAlpha
     (1 / 2) nonflatHull,
   isSummableInteraction_qpFKPotential nonflatPotential nonresonantAlpha (1 / 2) nonflatHull,
   isCoerciveInteraction_qpFKPotential isContDiffTorus_nonflatPotential nonresonantAlpha
     (1 / 2) nonflatHull,
   isGroundState_qpFKPotential_via_main isContDiffTorus_nonflatPotential
     isContDiffTorus_nonflatHull isQPFKHullSolution_nonflat
     one_add_torusDirDeriv_nonflatHull_ne_zero⟩

end NonVacuityWitness

end Papers.arxiv_1506_03582
