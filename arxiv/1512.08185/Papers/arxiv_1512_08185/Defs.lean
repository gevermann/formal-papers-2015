module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, M. V.
   Melikian, "Phase diagram for one-way traffic flow with local control", arXiv:1512.08185 (v1),
   https://arxiv.org/abs/1512.08185. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Order.CompleteLattice.Basic

/-!
# Core Definitions for One-Way Traffic Flow with Local Control

This module defines the deterministic one-way road traffic ODE system, its auxiliary
second-order recurrence system, inter-particle spacing extrema `infSpacing` (`I`) and
`supSpacing` (`S`) in `EReal`, equilibrium spacing `eqSpacing` (`a`), leader bound parameter
`dStar` (`d^*`), mean length `meanLength` (`L_N`), and exact coordinate reductions used
throughout the paper.

## Main declarations

- `Papers.arxiv_1512_08185.IsC2OnIci`: twice continuously right-differentiable functions on
  `[0, ∞)`.
- `Papers.arxiv_1512_08185.IsSecondOrderSol`: scalar damped harmonic oscillator ODE
  `y'' + α y' + ω^2 y = f` on `[0, ∞)`.
- `Papers.arxiv_1512_08185.IsTrafficSolution`: particle trajectories satisfying the local
  control ODE system `z_k'' = ω^2 (z_{k-1} - z_k - d) - α z_k'` for `k ≥ 1`, `t ≥ 0`.
- `Papers.arxiv_1512_08185.IsAuxiliarySolution`: auxiliary recurrence system
  `x_k'' + α x_k' + ω^2 x_k = ω^2 x_{k-1}` for `k ≥ 1`, `t ≥ 0`.
- `Papers.arxiv_1512_08185.spacing`, `Papers.arxiv_1512_08185.infSpacing`,
  `Papers.arxiv_1512_08185.supSpacing`: inter-particle spacings `r_k(t)` and their global
  infimum `I` and supremum `S` in `EReal`.
- `Papers.arxiv_1512_08185.eqSpacing`, `Papers.arxiv_1512_08185.dStar`,
  `Papers.arxiv_1512_08185.meanLength`: stationary spacing `a`, leader variation length
  `d^*`, and inverse flow density `L_N(t)`.
- `Papers.arxiv_1512_08185.isAuxiliarySolution_deviation`,
  `Papers.arxiv_1512_08185.isAuxiliarySolution_spacingDeviation`,
  `Papers.arxiv_1512_08185.isAuxiliarySolution_velocityDeviation`: exact reductions from
  `IsTrafficSolution` to `IsAuxiliarySolution`.

## Source correspondence

Corresponds to Section 1 (Equations (3)–(5)), Section 2 (Equations (7) and (14)), and Section 3
(Equations (21)–(22), (27)–(28)) of `arXiv:1512.08185v1` (`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1512_08185

open Set

/-- A function `f : ℝ → ℝ` is twice continuously differentiable on `[0, ∞)` using derivatives
within `[0, ∞)`. -/
def IsC2OnIci (f : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → HasDerivWithinAt f (derivWithin f (Ici 0) t) (Ici 0) t) ∧
  (∀ t, 0 ≤ t → HasDerivWithinAt (derivWithin f (Ici 0))
    (derivWithin (derivWithin f (Ici 0)) (Ici 0) t) (Ici 0) t) ∧
  ContinuousOn (derivWithin (derivWithin f (Ici 0)) (Ici 0)) (Ici 0)

theorem isC2OnIci_def {f : ℝ → ℝ} :
    IsC2OnIci f ↔
      (∀ t, 0 ≤ t → HasDerivWithinAt f (derivWithin f (Ici 0) t) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt (derivWithin f (Ici 0))
        (derivWithin (derivWithin f (Ici 0)) (Ici 0) t) (Ici 0) t) ∧
      ContinuousOn (derivWithin (derivWithin f (Ici 0)) (Ici 0)) (Ici 0) := by
  rfl

/-- Every `C²` function on `ℝ` is twice continuously differentiable on `[0, ∞)`. -/
theorem IsC2OnIci.of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : IsC2OnIci f := by
  have hf2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := hf
  have h1 : Differentiable ℝ f := (contDiff_succ_iff_deriv.mp hf2).1
  have hf' : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (deriv f) := (contDiff_succ_iff_deriv.mp hf2).2.2
  have h2 : Differentiable ℝ (deriv f) := (contDiff_succ_iff_deriv.mp hf').1
  have hcont : Continuous (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp hf').2.2.continuous
  have heq1 : EqOn (derivWithin f (Ici 0)) (deriv f) (Ici 0) := fun t ht ↦
    (h1 t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have heq2 : EqOn (derivWithin (derivWithin f (Ici 0)) (Ici 0)) (deriv (deriv f)) (Ici 0) := by
    intro t ht
    have hd : HasDerivWithinAt (derivWithin f (Ici 0)) (deriv (deriv f) t) (Ici 0) t :=
      (h2 t).hasDerivAt.hasDerivWithinAt.congr heq1 (heq1 ht)
    exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [heq1 ht]
    exact (h1 t).hasDerivAt.hasDerivWithinAt
  · intro t ht
    rw [heq2 ht]
    exact (h2 t).hasDerivAt.hasDerivWithinAt.congr heq1 (heq1 ht)
  · exact hcont.continuousOn.congr heq2

/-- A `C²` function on `[0, ∞)` is continuous on `[0, ∞)`. -/
theorem IsC2OnIci.continuousOn {f : ℝ → ℝ} (hf : IsC2OnIci f) : ContinuousOn f (Ici 0) :=
  fun t ht ↦ (hf.1 t ht).continuousWithinAt

/-- The first derivative on `[0, ∞)` of an `IsC2OnIci` function is continuous on `[0, ∞)`. -/
theorem IsC2OnIci.continuousOn_derivWithin {f : ℝ → ℝ} (hf : IsC2OnIci f) :
    ContinuousOn (derivWithin f (Ici 0)) (Ici 0) :=
  fun t ht ↦ (hf.2.1 t ht).continuousWithinAt

/-- A function `y : ℝ → ℝ` solves the forced damped harmonic oscillator equation
`y'' + α y' + ω^2 y = f(t)` on `[0, ∞)`. -/
def IsSecondOrderSol (α ω : ℝ) (f y : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt y (derivWithin y (Ici 0) t) (Ici 0) t ∧
    HasDerivWithinAt (derivWithin y (Ici 0))
      (f t - α * derivWithin y (Ici 0) t - ω ^ 2 * y t) (Ici 0) t

theorem isSecondOrderSol_def {α ω : ℝ} {f y : ℝ → ℝ} :
    IsSecondOrderSol α ω f y ↔
      ∀ t, 0 ≤ t →
        HasDerivWithinAt y (derivWithin y (Ici 0) t) (Ici 0) t ∧
        HasDerivWithinAt (derivWithin y (Ici 0))
          (f t - α * derivWithin y (Ici 0) t - ω ^ 2 * y t) (Ici 0) t := by
  rfl

/-- Second derivative value of a solution to `IsSecondOrderSol`. -/
theorem IsSecondOrderSol.second_derivWithin {α ω : ℝ} {f y : ℝ → ℝ}
    (hy : IsSecondOrderSol α ω f y) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (derivWithin y (Ici 0)) (Ici 0) t =
      f t - α * derivWithin y (Ici 0) t - ω ^ 2 * y t :=
  (hy t ht).2.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- A solution to `IsSecondOrderSol` is continuous on `[0, ∞)`. -/
theorem IsSecondOrderSol.continuousOn {α ω : ℝ} {f y : ℝ → ℝ}
    (hy : IsSecondOrderSol α ω f y) : ContinuousOn y (Ici 0) :=
  fun t ht ↦ (hy t ht).1.continuousWithinAt

/-- The first derivative of a solution to `IsSecondOrderSol` is continuous on `[0, ∞)`. -/
theorem IsSecondOrderSol.continuousOn_derivWithin {α ω : ℝ} {f y : ℝ → ℝ}
    (hy : IsSecondOrderSol α ω f y) : ContinuousOn (derivWithin y (Ici 0)) (Ici 0) :=
  fun t ht ↦ (hy t ht).2.continuousWithinAt

/-- A solution to `IsSecondOrderSol` with continuous forcing `f` is `IsC2OnIci`. -/
theorem IsSecondOrderSol.isC2OnIci {α ω : ℝ} {f y : ℝ → ℝ}
    (hy : IsSecondOrderSol α ω f y) (hf : ContinuousOn f (Ici 0)) : IsC2OnIci y := by
  refine ⟨fun t ht ↦ (hy t ht).1, fun t ht ↦ ?_, ?_⟩
  · rw [hy.second_derivWithin ht]
    exact (hy t ht).2
  · have hcont : ContinuousOn
        (fun t ↦ f t - α * derivWithin y (Ici 0) t - ω ^ 2 * y t) (Ici 0) :=
      (hf.sub (continuousOn_const.mul hy.continuousOn_derivWithin)).sub
        (continuousOn_const.mul hy.continuousOn)
    exact hcont.congr (fun t ht ↦ hy.second_derivWithin ht)

/-- Difference of two solutions of `IsSecondOrderSol` solves the difference forcing. -/
theorem IsSecondOrderSol.sub {α ω : ℝ} {f₁ f₂ y₁ y₂ : ℝ → ℝ}
    (h₁ : IsSecondOrderSol α ω f₁ y₁) (h₂ : IsSecondOrderSol α ω f₂ y₂) :
    IsSecondOrderSol α ω (fun t ↦ f₁ t - f₂ t) (fun t ↦ y₁ t - y₂ t) := by
  intro t ht
  have hd_eq : EqOn (derivWithin (fun s ↦ y₁ s - y₂ s) (Ici 0))
      (fun s ↦ derivWithin y₁ (Ici 0) s - derivWithin y₂ (Ici 0) s) (Ici 0) := by
    intro s hs
    exact ((h₁ s hs).1.sub (h₂ s hs).1).derivWithin (uniqueDiffOn_Ici 0 s hs)
  refine ⟨?_, ?_⟩
  · rw [hd_eq ht]
    exact (h₁ t ht).1.sub (h₂ t ht).1
  · have h2 := ((h₁ t ht).2.sub (h₂ t ht).2).congr hd_eq (hd_eq ht)
    convert h2 using 1
    rw [hd_eq ht]
    ring

/-- The deterministic one-way road traffic flow ODE system: for every particle `k ≥ 1` and time
`t ≥ 0`, `z_k''(t) = ω^2 (z_{k-1}(t) - z_k(t) - d) - α z_k'(t)`. -/
def IsTrafficSolution (α ω d : ℝ) (z : ℕ → ℝ → ℝ) : Prop :=
  ∀ k, 1 ≤ k → ∀ t, 0 ≤ t →
    HasDerivWithinAt (z k) (derivWithin (z k) (Ici 0) t) (Ici 0) t ∧
    HasDerivWithinAt (derivWithin (z k) (Ici 0))
      (ω ^ 2 * (z (k - 1) t - z k t - d) - α * derivWithin (z k) (Ici 0) t) (Ici 0) t

theorem isTrafficSolution_def {α ω d : ℝ} {z : ℕ → ℝ → ℝ} :
    IsTrafficSolution α ω d z ↔
      ∀ k, 1 ≤ k → ∀ t, 0 ≤ t →
        HasDerivWithinAt (z k) (derivWithin (z k) (Ici 0) t) (Ici 0) t ∧
        HasDerivWithinAt (derivWithin (z k) (Ici 0))
          (ω ^ 2 * (z (k - 1) t - z k t - d) - α * derivWithin (z k) (Ici 0) t) (Ici 0) t := by
  rfl

/-- Characterization of `IsTrafficSolution` in terms of `IsSecondOrderSol`. -/
theorem isTrafficSolution_iff_isSecondOrderSol {α ω d : ℝ} {z : ℕ → ℝ → ℝ} :
    IsTrafficSolution α ω d z ↔
      ∀ k, 1 ≤ k → IsSecondOrderSol α ω (fun t ↦ ω ^ 2 * (z (k - 1) t - d)) (z k) := by
  constructor <;> intro h k hk t ht
  · refine ⟨(h k hk t ht).1, ?_⟩
    convert (h k hk t ht).2 using 1
    ring
  · refine ⟨(h k hk t ht).1, ?_⟩
    convert (h k hk t ht).2 using 1
    ring

/-- The auxiliary second-order ODE chain: for every `k ≥ 1` and `t ≥ 0`,
`x_k''(t) + α x_k'(t) + ω^2 x_k(t) = ω^2 x_{k-1}(t)`. -/
def IsAuxiliarySolution (α ω : ℝ) (x : ℕ → ℝ → ℝ) : Prop :=
  ∀ k, 1 ≤ k → IsSecondOrderSol α ω (fun t ↦ ω ^ 2 * x (k - 1) t) (x k)

theorem isAuxiliarySolution_def {α ω : ℝ} {x : ℕ → ℝ → ℝ} :
    IsAuxiliarySolution α ω x ↔
      ∀ k, 1 ≤ k → IsSecondOrderSol α ω (fun t ↦ ω ^ 2 * x (k - 1) t) (x k) := by
  rfl

/-- Inter-particle spacing `r_k(t) = z_{k-1}(t) - z_k(t)` (meaningful for `k ≥ 1`). -/
def spacing (z : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  z (k - 1) t - z k t

@[simp]
theorem spacing_apply (z : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    spacing z k t = z (k - 1) t - z k t := by
  rfl

/-- Global infimum `I = inf_{k ≥ 1} inf_{t ≥ 0} r_k(t)` valued in `EReal`. -/
noncomputable def infSpacing (z : ℕ → ℝ → ℝ) : EReal :=
  ⨅ (k : ℕ) (_ : 1 ≤ k) (t : ℝ) (_ : 0 ≤ t), (spacing z k t : EReal)

theorem infSpacing_def (z : ℕ → ℝ → ℝ) :
    infSpacing z = ⨅ (k : ℕ) (_ : 1 ≤ k) (t : ℝ) (_ : 0 ≤ t), (spacing z k t : EReal) := by
  rfl

/-- Global supremum `S = sup_{k ≥ 1} sup_{t ≥ 0} r_k(t)` valued in `EReal`. -/
noncomputable def supSpacing (z : ℕ → ℝ → ℝ) : EReal :=
  ⨆ (k : ℕ) (_ : 1 ≤ k) (t : ℝ) (_ : 0 ≤ t), (spacing z k t : EReal)

theorem supSpacing_def (z : ℕ → ℝ → ℝ) :
    supSpacing z = ⨆ (k : ℕ) (_ : 1 ≤ k) (t : ℝ) (_ : 0 ≤ t), (spacing z k t : EReal) := by
  rfl

/-- The global infimum `I` never exceeds the global supremum `S`. -/
theorem infSpacing_le_supSpacing (z : ℕ → ℝ → ℝ) : infSpacing z ≤ supSpacing z := by
  refine le_trans ?_ (le_iSup_of_le 1 <| le_iSup_of_le (le_refl 1) <|
    le_iSup_of_le 0 <| le_iSup_of_le (le_refl 0) le_rfl)
  exact iInf_le_of_le 1 <| iInf_le_of_le (le_refl 1) <|
    iInf_le_of_le 0 <| iInf_le_of_le (le_refl 0) le_rfl

/-- Characterization of a lower bound on `infSpacing`. -/
theorem le_infSpacing_iff {z : ℕ → ℝ → ℝ} {c : ℝ} :
    (c : EReal) ≤ infSpacing z ↔ ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → c ≤ spacing z k t := by
  simp only [infSpacing_def, le_iInf_iff, EReal.coe_le_coe_iff]

/-- Characterization of a strict lower bound on `infSpacing` via a uniform margin. -/
theorem lt_infSpacing_of_le {z : ℕ → ℝ → ℝ} {c c' : ℝ} (hcc' : c < c')
    (h : ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → c' ≤ spacing z k t) :
    (c : EReal) < infSpacing z :=
  lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hcc') (le_infSpacing_iff.mpr h)

/-- Characterization of an upper bound on `supSpacing`. -/
theorem supSpacing_le_iff {z : ℕ → ℝ → ℝ} {c : ℝ} :
    supSpacing z ≤ (c : EReal) ↔ ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → spacing z k t ≤ c := by
  simp only [supSpacing_def, iSup_le_iff, EReal.coe_le_coe_iff]

/-- Characterization of a strict upper bound on `supSpacing` via a uniform margin. -/
theorem supSpacing_lt_of_le {z : ℕ → ℝ → ℝ} {c' c : ℝ} (hc'c : c' < c)
    (h : ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → spacing z k t ≤ c') :
    supSpacing z < (c : EReal) :=
  lt_of_le_of_lt (supSpacing_le_iff.mpr h) (EReal.coe_lt_coe_iff.mpr hc'c)

/-- `infSpacing z = -∞` iff spacings take arbitrarily negative values. -/
theorem infSpacing_eq_bot_iff {z : ℕ → ℝ → ℝ} :
    infSpacing z = ⊥ ↔ ∀ M : ℝ, ∃ k, 1 ≤ k ∧ ∃ t, 0 ≤ t ∧ spacing z k t < M := by
  constructor
  · intro h M
    by_contra hnot
    push Not at hnot
    have hle : (M : EReal) ≤ infSpacing z := le_infSpacing_iff.mpr hnot
    rw [h] at hle
    exact not_le_of_gt (EReal.bot_lt_coe M) hle
  · intro h
    refine eq_bot_iff.mpr ?_
    cases hval : infSpacing z with
    | bot => exact le_rfl
    | coe x =>
      obtain ⟨k, hk, t, ht, hlt⟩ := h x
      have hle : infSpacing z ≤ (spacing z k t : EReal) :=
        iInf_le_of_le k <| iInf_le_of_le hk <| iInf_le_of_le t <| iInf_le_of_le ht le_rfl
      rw [hval, EReal.coe_le_coe_iff] at hle
      linarith
    | top =>
      have hle : infSpacing z ≤ (spacing z 1 0 : EReal) :=
        iInf_le_of_le 1 <| iInf_le_of_le (le_refl 1) <|
          iInf_le_of_le 0 <| iInf_le_of_le (le_refl 0) le_rfl
      rw [hval] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))

/-- `supSpacing z = +∞` iff spacings take arbitrarily large positive values. -/
theorem supSpacing_eq_top_iff {z : ℕ → ℝ → ℝ} :
    supSpacing z = ⊤ ↔ ∀ M : ℝ, ∃ k, 1 ≤ k ∧ ∃ t, 0 ≤ t ∧ M < spacing z k t := by
  constructor
  · intro h M
    by_contra hnot
    push Not at hnot
    have hle : supSpacing z ≤ (M : EReal) := supSpacing_le_iff.mpr hnot
    rw [h] at hle
    exact not_le_of_gt (EReal.coe_lt_top M) hle
  · intro h
    refine eq_top_iff.mpr ?_
    cases hval : supSpacing z with
    | top => exact le_rfl
    | coe x =>
      obtain ⟨k, hk, t, ht, hgt⟩ := h x
      have hle : (spacing z k t : EReal) ≤ supSpacing z :=
        le_iSup_of_le k <| le_iSup_of_le hk <| le_iSup_of_le t <| le_iSup_of_le ht le_rfl
      rw [hval, EReal.coe_le_coe_iff] at hle
      linarith
    | bot =>
      have hle : (spacing z 1 0 : EReal) ≤ supSpacing z :=
        le_iSup_of_le 1 <| le_iSup_of_le (le_refl 1) <|
          le_iSup_of_le 0 <| le_iSup_of_le (le_refl 0) le_rfl
      rw [hval] at hle
      exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))

/-- Per-particle spacing infimum `inf_{t ≥ 0} r_k(t)` valued in `EReal`. -/
noncomputable def particleInfSpacing (z : ℕ → ℝ → ℝ) (k : ℕ) : EReal :=
  ⨅ (t : ℝ) (_ : 0 ≤ t), (spacing z k t : EReal)

theorem particleInfSpacing_def (z : ℕ → ℝ → ℝ) (k : ℕ) :
    particleInfSpacing z k = ⨅ (t : ℝ) (_ : 0 ≤ t), (spacing z k t : EReal) := by
  rfl

/-- `particleInfSpacing z k = -∞` iff `r_k(t)` takes arbitrarily negative values on `[0, ∞)`. -/
theorem particleInfSpacing_eq_bot_iff {z : ℕ → ℝ → ℝ} {k : ℕ} :
    particleInfSpacing z k = ⊥ ↔ ∀ M : ℝ, ∃ t, 0 ≤ t ∧ spacing z k t < M := by
  constructor
  · intro h M
    by_contra hnot
    push Not at hnot
    have hle : (M : EReal) ≤ particleInfSpacing z k := by
      simp only [particleInfSpacing_def, le_iInf_iff, EReal.coe_le_coe_iff]
      exact hnot
    rw [h] at hle
    exact not_le_of_gt (EReal.bot_lt_coe M) hle
  · intro h
    refine eq_bot_iff.mpr ?_
    cases hval : particleInfSpacing z k with
    | bot => exact le_rfl
    | coe x =>
      obtain ⟨t, ht, hlt⟩ := h x
      have hle : particleInfSpacing z k ≤ (spacing z k t : EReal) :=
        iInf_le_of_le t <| iInf_le_of_le ht le_rfl
      rw [hval, EReal.coe_le_coe_iff] at hle
      linarith
    | top =>
      have hle : particleInfSpacing z k ≤ (spacing z k 0 : EReal) :=
        iInf_le_of_le 0 <| iInf_le_of_le (le_refl 0) le_rfl
      rw [hval] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))

/-- Equilibrium spacing `a = d + (α / ω^2) v` for stationary motion at velocity `v`. -/
noncomputable def eqSpacing (α ω d v : ℝ) : ℝ :=
  d + α / ω ^ 2 * v

@[simp]
theorem eqSpacing_apply (α ω d v : ℝ) : eqSpacing α ω d v = d + α / ω ^ 2 * v := by
  rfl

/-- Leader variation length `d^* = (a_max + α v_max) / ω^2`. -/
noncomputable def dStar (α ω vMax aMax : ℝ) : ℝ :=
  (aMax + α * vMax) / ω ^ 2

@[simp]
theorem dStar_apply (α ω vMax aMax : ℝ) : dStar α ω vMax aMax = (aMax + α * vMax) / ω ^ 2 := by
  rfl

/-- Mean length (inverse density) `L_N(t) = (z_0(t) - z_N(t)) / N` of the first `N` cars. -/
noncomputable def meanLength (z : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (z 0 t - z N t) / (N : ℝ)

@[simp]
theorem meanLength_apply (z : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) :
    meanLength z N t = (z 0 t - z N t) / (N : ℝ) := by
  rfl

/-- Twice-differentiable leader trajectory with bounded velocity and acceleration on `[0, ∞)`. -/
def LeaderBounds (z₀ : ℝ → ℝ) (vMax aMax : ℝ) : Prop :=
  IsC2OnIci z₀ ∧
  (∀ t, 0 ≤ t → |derivWithin z₀ (Ici 0) t| ≤ vMax) ∧
  (∀ t, 0 ≤ t → |derivWithin (derivWithin z₀ (Ici 0)) (Ici 0) t| ≤ aMax)

theorem leaderBounds_def {z₀ : ℝ → ℝ} {vMax aMax : ℝ} :
    LeaderBounds z₀ vMax aMax ↔
      IsC2OnIci z₀ ∧
      (∀ t, 0 ≤ t → |derivWithin z₀ (Ici 0) t| ≤ vMax) ∧
      (∀ t, 0 ≤ t → |derivWithin (derivWithin z₀ (Ici 0)) (Ici 0) t| ≤ aMax) := by
  rfl

/-- Stationary motion `z_k(t) = v t - k a` solves the traffic ODE system for any `ω ≠ 0`. -/
theorem stationary_isTrafficSolution {α ω d v : ℝ} (hω : ω ≠ 0) :
    IsTrafficSolution α ω d (fun k t ↦ v * t - (k : ℝ) * eqSpacing α ω d v) := by
  intro k hk t ht
  have h1 : ∀ s, HasDerivAt (fun r ↦ v * r - (k : ℝ) * eqSpacing α ω d v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).const_mul v).sub_const ((k : ℝ) * eqSpacing α ω d v)
  have hd : EqOn (derivWithin (fun r ↦ v * r - (k : ℝ) * eqSpacing α ω d v) (Ici 0))
      (fun _ ↦ v) (Ici 0) :=
    fun s hs ↦ (h1 s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs)
  refine ⟨?_, ?_⟩
  · rw [hd ht]
    exact (h1 t).hasDerivWithinAt
  · have h2 : HasDerivWithinAt
        (derivWithin (fun r ↦ v * r - (k : ℝ) * eqSpacing α ω d v) (Ici 0)) 0 (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) v).congr hd (hd ht)
    convert h2 using 1
    rw [hd ht]
    dsimp only
    rw [eqSpacing_apply, Nat.cast_sub hk, Nat.cast_one]
    field_simp [hω]
    ring

/-- Deviation from stationary motion `q_k(t) = z_k(t) - (v t - k a)` satisfies the auxiliary
system `IsAuxiliarySolution α ω q` whenever `z` satisfies `IsTrafficSolution α ω d z` and
`ω ≠ 0`. -/
theorem isAuxiliarySolution_deviation {α ω d v : ℝ} (hω : ω ≠ 0) {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) :
    IsAuxiliarySolution α ω (fun k t ↦ z k t - (v * t - (k : ℝ) * eqSpacing α ω d v)) := by
  have hstat := isTrafficSolution_iff_isSecondOrderSol.mp
    (stationary_isTrafficSolution (α := α) (d := d) (v := v) hω)
  have hz' := isTrafficSolution_iff_isSecondOrderSol.mp hz
  intro k hk
  have hsub := (hz' k hk).sub (hstat k hk)
  intro t ht
  refine ⟨(hsub t ht).1, ?_⟩
  convert (hsub t ht).2 using 1
  ring

/-- Spacing deviation `x_k(t) = r_k(t) - d` (`k ≥ 1`) with leader forcing
`x_0(t) = (z_0''(t) + α z_0'(t)) / ω^2` satisfies `IsAuxiliarySolution α ω x`. -/
theorem isAuxiliarySolution_spacingDeviation {α ω d : ℝ} (hω : ω ≠ 0) {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) (hz₀ : IsC2OnIci (z 0)) :
    IsAuxiliarySolution α ω (fun k t ↦
      if k = 0 then
        (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
          α * derivWithin (z 0) (Ici 0) t) / ω ^ 2
      else spacing z k t - d) := by
  intro k hk t ht
  have hk0 : k ≠ 0 := by omega
  have hfun : (fun t ↦
      if k = 0 then
        (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
          α * derivWithin (z 0) (Ici 0) t) / ω ^ 2
      else spacing z k t - d) = (fun s ↦ z (k - 1) s - z k s - d) := by
    ext s; simp [hk0, spacing_apply]
  dsimp only
  rw [hfun]
  have hprev1 : ∀ s, 0 ≤ s →
      HasDerivWithinAt (z (k - 1)) (derivWithin (z (k - 1)) (Ici 0) s) (Ici 0) s := by
    intro s hs
    by_cases hk1 : k = 1
    · subst hk1; exact hz₀.1 s hs
    · exact (hz (k - 1) (by omega) s hs).1
  have hprev2 : ∀ s, 0 ≤ s →
      HasDerivWithinAt (derivWithin (z (k - 1)) (Ici 0))
        (derivWithin (derivWithin (z (k - 1)) (Ici 0)) (Ici 0) s) (Ici 0) s := by
    intro s hs
    by_cases hk1 : k = 1
    · subst hk1; exact hz₀.2.1 s hs
    · have h2 := (hz (k - 1) (by omega) s hs).2
      rw [h2.derivWithin (uniqueDiffOn_Ici 0 s hs)]
      exact h2
  have hd_eq : EqOn (derivWithin (fun s ↦ z (k - 1) s - z k s - d) (Ici 0))
      (fun s ↦ derivWithin (z (k - 1)) (Ici 0) s - derivWithin (z k) (Ici 0) s) (Ici 0) := by
    intro s hs
    have hd := ((hprev1 s hs).sub (hz k hk s hs).1).sub_const d
    exact hd.derivWithin (uniqueDiffOn_Ici 0 s hs)
  refine ⟨?_, ?_⟩
  · rw [hd_eq ht]
    exact ((hprev1 t ht).sub (hz k hk t ht).1).sub_const d
  · have h2 := ((hprev2 t ht).sub (hz k hk t ht).2).congr hd_eq (hd_eq ht)
    convert h2 using 1
    rw [hd_eq ht]
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.sub_self, ↓reduceIte, one_ne_zero, spacing_apply]
      have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
      field_simp [hω2]
      ring
    · have hk1' : k - 1 ≠ 0 := by omega
      simp only [hk0, hk1', ↓reduceIte, spacing_apply]
      have hsec := (hz (k - 1) (by omega) t ht).2.derivWithin (uniqueDiffOn_Ici 0 t ht)
      rw [hsec]
      ring

/-- Velocity deviation `u_k(t) = z_k'(t) - v` satisfies `IsAuxiliarySolution α ω u` whenever
`z` satisfies `IsTrafficSolution α ω d z` and `z_0` is right-differentiable on `[0, ∞)`. -/
theorem isAuxiliarySolution_velocityDeviation {α ω d v : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : ∀ t, 0 ≤ t → HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) t) (Ici 0) t) :
    IsAuxiliarySolution α ω (fun k t ↦ derivWithin (z k) (Ici 0) t - v) := by
  intro k hk t ht
  have hprev : ∀ s, 0 ≤ s →
      HasDerivWithinAt (z (k - 1)) (derivWithin (z (k - 1)) (Ici 0) s) (Ici 0) s := by
    intro s hs
    by_cases hk1 : k = 1
    · subst hk1; exact hz₀ s hs
    · exact (hz (k - 1) (by omega) s hs).1
  have hzk : ∀ s, 0 ≤ s →
      HasDerivWithinAt (fun r ↦ derivWithin (z k) (Ici 0) r - v)
        (ω ^ 2 * (z (k - 1) s - z k s - d) - α * derivWithin (z k) (Ici 0) s) (Ici 0) s :=
    fun s hs ↦ (hz k hk s hs).2.sub_const v
  have hd_eq : EqOn (derivWithin (fun r ↦ derivWithin (z k) (Ici 0) r - v) (Ici 0))
      (fun s ↦ ω ^ 2 * (z (k - 1) s - z k s - d) - α * derivWithin (z k) (Ici 0) s) (Ici 0) :=
    fun s hs ↦ (hzk s hs).derivWithin (uniqueDiffOn_Ici 0 s hs)
  refine ⟨?_, ?_⟩
  · rw [hd_eq ht]
    exact hzk t ht
  · have hrhs : HasDerivWithinAt
        (fun s ↦ ω ^ 2 * (z (k - 1) s - z k s - d) - α * derivWithin (z k) (Ici 0) s)
        (ω ^ 2 * (derivWithin (z (k - 1)) (Ici 0) t - derivWithin (z k) (Ici 0) t) -
          α * (ω ^ 2 * (z (k - 1) t - z k t - d) - α * derivWithin (z k) (Ici 0) t))
        (Ici 0) t := by
      have ha := (((hprev t ht).sub (hz k hk t ht).1).sub_const d).const_mul (ω ^ 2)
      have hb := (hz k hk t ht).2.const_mul α
      exact ha.sub hb
    have h2 := hrhs.congr hd_eq (hd_eq ht)
    convert h2 using 1
    rw [hd_eq ht]
    ring

end Papers.arxiv_1512_08185
