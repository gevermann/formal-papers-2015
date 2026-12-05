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

public import Papers.arxiv_1512_08185.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Damped Oscillator ODEs, Global Well-Posedness, and Asymptotic Stationarity

This module proves uniqueness and explicit variation-of-parameters (Duhamel) formulas for the
scalar forced damped harmonic oscillator `y'' + α y' + ω^2 y = f(t)` on `[0, ∞)` across all
three damping regimes (overdamped `α > 2ω`, critically damped `α = 2ω`, underdamped
`0 ≤ α < 2ω`), deduces global existence and uniqueness of solutions to the one-way traffic
system, and proves asymptotic convergence to stationary motion for any `α > 0, ω > 0` when
`z_0(t) = v t`.

## Main declarations

- `Papers.arxiv_1512_08185.secondOrderSol_unique`: uniqueness on `[0, ∞)` for the scalar
  second-order linear ODE.
- `Papers.arxiv_1512_08185.overdampedDuhamel`, `Papers.arxiv_1512_08185.criticalDuhamel`,
  `Papers.arxiv_1512_08185.underdampedDuhamel`: explicit Duhamel solution formulas in the
  three damping regimes, with `*_isSecondOrderSol`, `*_eq`, and `*_integral_eq` lemmas.
- `Papers.arxiv_1512_08185.exists_isAuxiliarySolution`,
  `Papers.arxiv_1512_08185.exists_isTrafficSolution`: global existence and uniqueness of
  solutions for arbitrary continuous leader trajectory and initial data (`α ≥ 0, ω > 0`).
- `Papers.arxiv_1512_08185.auxiliarySolution_tendsto_zero`: every particle deviation decays
  to `0` as `t → ∞` whenever `α > 0, ω > 0` and `q_0(t) = 0`.
- `Papers.arxiv_1512_08185.remark_finite_dim_asymptotic_stationary`: formalization of
  Remark 1 (asymptotic stationarity for all `α > 0, ω > 0`).

## Source correspondence

Corresponds to Section 1 (uniqueness of trajectories), Remark 1 (lines 277–288), and the
variation-of-parameters formulas in Section 3.1 (lines 612–636) of `arXiv:1512.08185v1`
(`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory intervalIntegral Real

/-! ### Uniqueness for the scalar second-order ODE -/

/-- Uniqueness of solutions on `[0, ∞)` to `y'' + α y' + ω^2 y = f(t)`. -/
theorem secondOrderSol_unique {α ω : ℝ} {f y₁ y₂ : ℝ → ℝ}
    (h₁ : IsSecondOrderSol α ω f y₁) (h₂ : IsSecondOrderSol α ω f y₂)
    (hy0 : y₁ 0 = y₂ 0) (hv0 : derivWithin y₁ (Ici 0) 0 = derivWithin y₂ (Ici 0) 0) :
    ∀ t, 0 ≤ t → y₁ t = y₂ t ∧ derivWithin y₁ (Ici 0) t = derivWithin y₂ (Ici 0) t := by
  let u : ℝ → ℝ := fun t ↦ y₁ t - y₂ t
  let v : ℝ → ℝ := derivWithin u (Ici 0)
  have hu : IsSecondOrderSol α ω (fun _ ↦ 0) u := by
    have hsub := h₁.sub h₂
    refine isSecondOrderSol_def.mpr fun t ht ↦ ?_
    have hsub' := isSecondOrderSol_def.mp hsub t ht
    refine ⟨hsub'.1, ?_⟩
    convert hsub'.2 using 1
    ring
  have h₁' := isSecondOrderSol_def.mp h₁
  have h₂' := isSecondOrderSol_def.mp h₂
  have hv_eq : ∀ t, 0 ≤ t → v t = derivWithin y₁ (Ici 0) t - derivWithin y₂ (Ici 0) t := by
    intro t ht
    exact ((h₁' t ht).1.sub (h₂' t ht).1).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hu0 : u 0 = 0 := sub_eq_zero.mpr hy0
  have hv0' : v 0 = 0 := by rw [hv_eq 0 le_rfl]; exact sub_eq_zero.mpr hv0
  let K : ℝ := |1 - ω ^ 2| + 2 * |α|
  let E : ℝ → ℝ := fun t ↦ u t ^ 2 + v t ^ 2
  let g : ℝ → ℝ := fun t ↦ exp (-K * t) * E t
  have hu' := isSecondOrderSol_def.mp hu
  have hE_deriv : ∀ t, 0 ≤ t →
      HasDerivWithinAt E (2 * (1 - ω ^ 2) * u t * v t - 2 * α * v t ^ 2) (Ici 0) t := by
    intro t ht
    have h1 := ((hu' t ht).1.pow 2).add ((hu' t ht).2.pow 2)
    convert h1 using 1
    ring
  have hg_deriv : ∀ t, 0 ≤ t →
      HasDerivWithinAt g
        (exp (-K * t) * (2 * (1 - ω ^ 2) * u t * v t - 2 * α * v t ^ 2 - K * E t)) (Ici 0) t := by
    intro t ht
    have hexp : HasDerivWithinAt (fun s ↦ exp (-K * s)) (exp (-K * t) * (-K)) (Ici 0) t := by
      have := (((hasDerivWithinAt_id t (Ici 0)).const_mul (-K)).exp)
      simpa [mul_comm] using this
    have hmul := hexp.mul (hE_deriv t ht)
    convert hmul using 1
    ring
  have hg_nonpos : ∀ t ∈ Ici (0 : ℝ),
      exp (-K * t) * (2 * (1 - ω ^ 2) * u t * v t - 2 * α * v t ^ 2 - K * E t) ≤ 0 := by
    intro t _
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
    have h1 : 2 * (1 - ω ^ 2) * u t * v t ≤ |1 - ω ^ 2| * (u t ^ 2 + v t ^ 2) := by
      have hab : 2 * (u t * v t) ≤ u t ^ 2 + v t ^ 2 := by nlinarith [sq_nonneg (u t - v t)]
      have hba : -(2 * (u t * v t)) ≤ u t ^ 2 + v t ^ 2 := by nlinarith [sq_nonneg (u t + v t)]
      rcases le_total 0 (1 - ω ^ 2) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonpos h]; nlinarith
    have h2 : -2 * α * v t ^ 2 ≤ 2 * |α| * v t ^ 2 := by
      have := neg_abs_le α
      nlinarith [sq_nonneg (v t)]
    have h3 : 2 * |α| * v t ^ 2 ≤ 2 * |α| * (u t ^ 2 + v t ^ 2) := by
      nlinarith [abs_nonneg α, sq_nonneg (u t)]
    dsimp only [K, E]
    linarith
  have hg_anti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hg_nonpos t (interior_subset ht))
  intro t ht
  have hgt : g t ≤ g 0 := hg_anti self_mem_Ici ht ht
  have hg0 : g 0 = 0 := by simp [g, E, hu0, hv0']
  have hE_nonneg : 0 ≤ E t := by positivity
  have hE_le : E t ≤ 0 := by
    have hmul : exp (-K * t) * E t ≤ 0 := hg0 ▸ hgt
    exact nonpos_of_mul_nonpos_right hmul (exp_pos _)
  have hE_zero : E t = 0 := le_antisymm hE_le hE_nonneg
  have hu_zero : u t = 0 := by nlinarith [sq_nonneg (u t), sq_nonneg (v t)]
  have hv_zero : v t = 0 := by nlinarith [sq_nonneg (u t), sq_nonneg (v t)]
  exact ⟨sub_eq_zero.mp hu_zero, sub_eq_zero.mp (by rw [← hv_eq t ht]; exact hv_zero)⟩

/-- Helper: right-hand derivative of `t ↦ ∫ s in 0..t, h s` on `[0, ∞)` for continuous `h`. -/
private lemma hasDerivWithinAt_integral_Ici {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, h s) (h t) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hcont_at : ContinuousWithinAt h (Ici 0) t := hh t ht
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ, hδ, hδ_bound⟩ := hcont_at (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  have hx0 : 0 ≤ x := hx.1
  have hxne : x ≠ t := hx.2
  have hint1 : IntervalIntegrable h volume 0 t :=
    (hh.mono (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hint2 : IntervalIntegrable h volume t x :=
    (hh.mono fun s hs ↦ by
      rcases le_total t x with htx | hxt
      · rw [uIcc_of_le htx] at hs; exact le_trans ht hs.1
      · rw [uIcc_of_ge hxt] at hs; exact le_trans hx0 hs.1).intervalIntegrable
  have hslope : slope (fun y ↦ ∫ s in (0 : ℝ)..y, h s) t x - h t =
      (x - t)⁻¹ * ∫ s in t..x, (h s - h t) := by
    rw [slope_def_field, ← integral_add_adjacent_intervals hint1 hint2]
    have hsub : (∫ s in (0 : ℝ)..t, h s) + (∫ s in t..x, h s) - ∫ s in (0 : ℝ)..t, h s =
        ∫ s in t..x, h s := by ring
    rw [hsub, intervalIntegral.integral_sub hint2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      div_eq_inv_mul, mul_sub, inv_mul_cancel_left₀ (sub_ne_zero.mpr hxne)]
  rw [Real.dist_eq, hslope, abs_mul, abs_inv]
  have hbound : |∫ s in t..x, (h s - h t)| ≤ ε / 2 * |x - t| := by
    have hle := norm_integral_le_of_norm_le_const (a := t) (b := x) (C := ε / 2)
      (f := fun s ↦ h s - h t) (fun s hs ↦ ?_)
    · simpa [Real.norm_eq_abs, abs_sub_comm] using hle
    · have hs0 : s ∈ Ici (0 : ℝ) := by
        rcases le_total t x with htx | hxt
        · rw [uIoc_of_le htx] at hs; exact le_trans ht hs.1.le
        · rw [uIoc_of_ge hxt] at hs; exact le_trans hx0 hs.1.le
      have hsdist : dist s t < δ := by
        rw [Real.dist_eq] at hdist ⊢
        rcases le_total t x with htx | hxt
        · rw [uIoc_of_le htx] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          rw [abs_of_nonneg (sub_nonneg.mpr htx)] at hdist
          linarith [hs.2]
        · rw [uIoc_of_ge hxt] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hxt)] at hdist
          linarith [hs.1]
      have := hδ_bound hs0 hsdist
      rw [Real.dist_eq] at this
      simpa [Real.norm_eq_abs] using this.le
  have habs_pos : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr hxne)
  calc |x - t|⁻¹ * |∫ s in t..x, (h s - h t)|
      ≤ |x - t|⁻¹ * (ε / 2 * |x - t|) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr habs_pos.le)
    _ = ε / 2 := by field_simp [habs_pos.ne']
    _ < ε := half_lt_self hε

/-! ### Characteristic parameters -/

/-- Characteristic half-discriminant `γ = √(α^2 / 4 - ω^2)` in the overdamped regime. -/
noncomputable def overdampedGamma (α ω : ℝ) : ℝ :=
  √(α ^ 2 / 4 - ω ^ 2)

theorem overdampedGamma_def (α ω : ℝ) : overdampedGamma α ω = √(α ^ 2 / 4 - ω ^ 2) := by rfl

/-- Larger characteristic root `λ_+ = -α/2 + γ` in the overdamped regime. -/
noncomputable def lambdaPlus (α ω : ℝ) : ℝ :=
  -(α / 2) + overdampedGamma α ω

theorem lambdaPlus_def (α ω : ℝ) : lambdaPlus α ω = -(α / 2) + overdampedGamma α ω := by rfl

/-- Smaller characteristic root `λ_- = -α/2 - γ` in the overdamped regime. -/
noncomputable def lambdaMinus (α ω : ℝ) : ℝ :=
  -(α / 2) - overdampedGamma α ω

theorem lambdaMinus_def (α ω : ℝ) : lambdaMinus α ω = -(α / 2) - overdampedGamma α ω := by rfl

/-- Underdamped natural frequency `τ = √(ω^2 - α^2 / 4)`. -/
noncomputable def underdampedTau (α ω : ℝ) : ℝ :=
  √(ω ^ 2 - α ^ 2 / 4)

theorem underdampedTau_def (α ω : ℝ) : underdampedTau α ω = √(ω ^ 2 - α ^ 2 / 4) := by rfl

theorem overdampedGamma_pos {α ω : ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    0 < overdampedGamma α ω := by
  rw [overdampedGamma_def]
  exact sqrt_pos.mpr (by nlinarith)

theorem overdampedGamma_sq {α ω : ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    overdampedGamma α ω ^ 2 = α ^ 2 / 4 - ω ^ 2 := by
  rw [overdampedGamma_def, sq_sqrt (by nlinarith)]

theorem overdampedGamma_lt_half_alpha {α ω : ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    overdampedGamma α ω < α / 2 := by
  have hsq : overdampedGamma α ω ^ 2 < (α / 2) ^ 2 := by
    rw [overdampedGamma_sq hω hα]; nlinarith
  nlinarith [overdampedGamma_pos hω hα]

theorem lambdaPlus_lt_zero {α ω : ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    lambdaPlus α ω < 0 := by
  rw [lambdaPlus_def]; linarith [overdampedGamma_lt_half_alpha hω hα]

theorem lambdaMinus_lt_lambdaPlus {α ω : ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    lambdaMinus α ω < lambdaPlus α ω := by
  rw [lambdaMinus_def, lambdaPlus_def]; linarith [overdampedGamma_pos hω hα]

theorem lambdaPlus_sub_lambdaMinus (α ω : ℝ) :
    lambdaPlus α ω - lambdaMinus α ω = 2 * overdampedGamma α ω := by
  rw [lambdaPlus_def, lambdaMinus_def]; ring

theorem lambdaPlus_mul_lambdaMinus {α ω : ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    lambdaPlus α ω * lambdaMinus α ω = ω ^ 2 := by
  rw [lambdaPlus_def, lambdaMinus_def]
  have hsq := overdampedGamma_sq hω hα
  nlinarith

theorem lambdaPlus_charEq {α ω : ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    lambdaPlus α ω ^ 2 + α * lambdaPlus α ω + ω ^ 2 = 0 := by
  rw [lambdaPlus_def]
  have hsq := overdampedGamma_sq hω hα
  nlinarith

theorem lambdaMinus_charEq {α ω : ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    lambdaMinus α ω ^ 2 + α * lambdaMinus α ω + ω ^ 2 = 0 := by
  rw [lambdaMinus_def]
  have hsq := overdampedGamma_sq hω hα
  nlinarith

theorem underdampedTau_pos {α ω : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) :
    0 < underdampedTau α ω := by
  rw [underdampedTau_def]
  exact sqrt_pos.mpr (by nlinarith)

theorem underdampedTau_sq {α ω : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * ω) :
    underdampedTau α ω ^ 2 = ω ^ 2 - α ^ 2 / 4 := by
  rw [underdampedTau_def, sq_sqrt (by nlinarith)]

/-! ### Explicit Duhamel formulas in the three damping regimes -/

/-- Overdamped variation-of-parameters solution formula (`α > 2ω > 0`). -/
noncomputable def overdampedDuhamel (α ω y₀ v₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let γ := overdampedGamma α ω
  let lp := lambdaPlus α ω
  let lm := lambdaMinus α ω
  let cp := ((α / 2 + γ) * y₀ + v₀) / (2 * γ)
  let cm := ((-(α / 2) + γ) * y₀ - v₀) / (2 * γ)
  cp * exp (lp * t) + cm * exp (lm * t) +
    (1 / (2 * γ)) * (exp (lp * t) * (∫ s in (0 : ℝ)..t, exp (-lp * s) * f s) -
      exp (lm * t) * (∫ s in (0 : ℝ)..t, exp (-lm * s) * f s))

/-- Integral kernel form of `overdampedDuhamel`. -/
theorem overdampedDuhamel_integral_eq {α ω y₀ v₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    overdampedDuhamel α ω y₀ v₀ f t =
      ((α / 2 + overdampedGamma α ω) * y₀ + v₀) / (2 * overdampedGamma α ω) *
          exp (lambdaPlus α ω * t) +
        ((-(α / 2) + overdampedGamma α ω) * y₀ - v₀) / (2 * overdampedGamma α ω) *
          exp (lambdaMinus α ω * t) +
        (1 / (2 * overdampedGamma α ω)) *
          ∫ s in (0 : ℝ)..t,
            (exp (lambdaPlus α ω * (t - s)) - exp (lambdaMinus α ω * (t - s))) * f s := by
  dsimp only [overdampedDuhamel]
  congr 1; congr 1
  have hint_p : IntervalIntegrable (fun s ↦ exp (-lambdaPlus α ω * s) * f s) volume 0 t :=
    (((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf).mono
      (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hint_m : IntervalIntegrable (fun s ↦ exp (-lambdaMinus α ω * s) * f s) volume 0 t :=
    (((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf).mono
      (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hint_p.const_mul _) (hint_m.const_mul _)]
  refine integral_congr fun s _ ↦ ?_
  have hp : exp (lambdaPlus α ω * (t - s)) =
      exp (lambdaPlus α ω * t) * exp (-lambdaPlus α ω * s) := by
    rw [← exp_add]; congr 1; ring
  have hm : exp (lambdaMinus α ω * (t - s)) =
      exp (lambdaMinus α ω * t) * exp (-lambdaMinus α ω * s) := by
    rw [← exp_add]; congr 1; ring
  rw [hp, hm]; ring

/-- Value of `overdampedDuhamel` at `t = 0`. -/
theorem overdampedDuhamel_zero {α ω y₀ v₀ : ℝ} {f : ℝ → ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    overdampedDuhamel α ω y₀ v₀ f 0 = y₀ := by
  have hγ : overdampedGamma α ω ≠ 0 := (overdampedGamma_pos hω hα).ne'
  dsimp only [overdampedDuhamel]
  simp only [mul_zero, exp_zero, integral_same, mul_one, sub_self, mul_zero, add_zero]
  field_simp [hγ]
  ring

/-- `overdampedDuhamel` satisfies the scalar second-order ODE and initial velocity condition. -/
theorem overdampedDuhamel_isSecondOrderSol {α ω y₀ v₀ : ℝ} {f : ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α) (hf : ContinuousOn f (Ici 0)) :
    IsSecondOrderSol α ω f (overdampedDuhamel α ω y₀ v₀ f) ∧
      derivWithin (overdampedDuhamel α ω y₀ v₀ f) (Ici 0) 0 = v₀ := by
  set γ := overdampedGamma α ω
  set lp := lambdaPlus α ω
  set lm := lambdaMinus α ω
  set cp := ((α / 2 + γ) * y₀ + v₀) / (2 * γ)
  set cm := ((-(α / 2) + γ) * y₀ - v₀) / (2 * γ)
  have hγ : γ ≠ 0 := (overdampedGamma_pos hω hα).ne'
  have hdiff_sub : lp - lm = 2 * γ := lambdaPlus_sub_lambdaMinus α ω
  have hlp_eq : lp ^ 2 + α * lp + ω ^ 2 = 0 := lambdaPlus_charEq hω hα
  have hlm_eq : lm ^ 2 + α * lm + ω ^ 2 = 0 := lambdaMinus_charEq hω hα
  let Ip : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, exp (-lp * s) * f s
  let Im : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, exp (-lm * s) * f s
  let Ep : ℝ → ℝ := fun t ↦ exp (lp * t) * Ip t
  let Em : ℝ → ℝ := fun t ↦ exp (lm * t) * Im t
  have hIp_d : ∀ t, 0 ≤ t → HasDerivWithinAt Ip (exp (-lp * t) * f t) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_integral_Ici
      ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf) ht
  have hIm_d : ∀ t, 0 ≤ t → HasDerivWithinAt Im (exp (-lm * t) * f t) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_integral_Ici
      ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf) ht
  have hEp_d : ∀ t, 0 ≤ t → HasDerivWithinAt Ep (lp * Ep t + f t) (Ici 0) t := by
    intro t ht
    have hexp : HasDerivWithinAt (fun s ↦ exp (lp * s)) (lp * exp (lp * t)) (Ici 0) t := by
      have := (((hasDerivAt_id t).const_mul lp).exp).hasDerivWithinAt (s := Ici 0)
      simpa [mul_comm] using this
    have hmul := hexp.mul (hIp_d t ht)
    have hcancel : exp (lp * t) * (exp (-lp * t) * f t) = f t := by
      rw [← mul_assoc, ← exp_add]; simp
    convert hmul using 1
    dsimp only [Ep]; rw [hcancel]; ring
  have hEm_d : ∀ t, 0 ≤ t → HasDerivWithinAt Em (lm * Em t + f t) (Ici 0) t := by
    intro t ht
    have hexp : HasDerivWithinAt (fun s ↦ exp (lm * s)) (lm * exp (lm * t)) (Ici 0) t := by
      have := (((hasDerivAt_id t).const_mul lm).exp).hasDerivWithinAt (s := Ici 0)
      simpa [mul_comm] using this
    have hmul := hexp.mul (hIm_d t ht)
    have hcancel : exp (lm * t) * (exp (-lm * t) * f t) = f t := by
      rw [← mul_assoc, ← exp_add]; simp
    convert hmul using 1
    dsimp only [Em]; rw [hcancel]; ring
  let y : ℝ → ℝ := overdampedDuhamel α ω y₀ v₀ f
  let y' : ℝ → ℝ := fun t ↦
    cp * lp * exp (lp * t) + cm * lm * exp (lm * t) + (1 / (2 * γ)) * (lp * Ep t - lm * Em t)
  have hy_d : ∀ t, 0 ≤ t → HasDerivWithinAt y (y' t) (Ici 0) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s ↦ cp * exp (lp * s)) (cp * lp * exp (lp * t)) (Ici 0) t := by
      have := (((hasDerivWithinAt_id t (Ici 0)).const_mul lp).exp).const_mul cp
      convert this using 1
      · ext s; rfl
      · dsimp; ring
    have h2 : HasDerivWithinAt (fun s ↦ cm * exp (lm * s)) (cm * lm * exp (lm * t)) (Ici 0) t := by
      have := (((hasDerivWithinAt_id t (Ici 0)).const_mul lm).exp).const_mul cm
      convert this using 1
      · ext s; rfl
      · dsimp; ring
    have h3 : HasDerivWithinAt (fun s ↦ (1 / (2 * γ)) * (Ep s - Em s))
        ((1 / (2 * γ)) * (lp * Ep t - lm * Em t)) (Ici 0) t := by
      have := ((hEp_d t ht).sub (hEm_d t ht)).const_mul (1 / (2 * γ))
      convert this using 1; ring
    exact (h1.add h2).add h3
  have hd_eq : EqOn (derivWithin y (Ici 0)) y' (Ici 0) :=
    fun t ht ↦ (hy_d t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hy'_d : ∀ t, 0 ≤ t →
      HasDerivWithinAt y' (f t - α * y' t - ω ^ 2 * y t) (Ici 0) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s ↦ cp * lp * exp (lp * s))
        (cp * lp ^ 2 * exp (lp * t)) (Ici 0) t := by
      have := (((hasDerivWithinAt_id t (Ici 0)).const_mul lp).exp).const_mul (cp * lp)
      convert this using 1
      · ext s; rfl
      · dsimp; ring
    have h2 : HasDerivWithinAt (fun s ↦ cm * lm * exp (lm * s))
        (cm * lm ^ 2 * exp (lm * t)) (Ici 0) t := by
      have := (((hasDerivWithinAt_id t (Ici 0)).const_mul lm).exp).const_mul (cm * lm)
      convert this using 1
      · ext s; rfl
      · dsimp; ring
    have h3 : HasDerivWithinAt (fun s ↦ (1 / (2 * γ)) * (lp * Ep s - lm * Em s))
        ((1 / (2 * γ)) * (lp * (lp * Ep t + f t) - lm * (lm * Em t + f t))) (Ici 0) t :=
      (((hEp_d t ht).const_mul lp).sub ((hEm_d t ht).const_mul lm)).const_mul (1 / (2 * γ))
    have hsum := (h1.add h2).add h3
    convert hsum using 1
    have hy_form : y t = cp * exp (lp * t) + cm * exp (lm * t) + (1 / (2 * γ)) * (Ep t - Em t) :=
      rfl
    rw [hy_form]
    dsimp only [y']
    have hlp2 : lp ^ 2 = -(α * lp + ω ^ 2) := by linarith
    have hlm2 : lm ^ 2 = -(α * lm + ω ^ 2) := by linarith
    have hlp3 : lp ^ 3 = (α ^ 2 - ω ^ 2) * lp + α * ω ^ 2 := by
      linear_combination (lp - α) * hlp_eq
    have hlm3 : lm ^ 3 = (α ^ 2 - ω ^ 2) * lm + α * ω ^ 2 := by
      linear_combination (lm - α) * hlm_eq
    field_simp [hγ]
    rw [show γ = (lp - lm) / 2 from by linarith [hdiff_sub]]
    ring_nf
    rw [hlp2, hlm2, hlp3, hlm3]
    ring
  refine ⟨isSecondOrderSol_def.mpr fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hd_eq ht]; exact hy_d t ht
  · rw [hd_eq ht]; exact (hy'_d t ht).congr hd_eq (hd_eq ht)
  · rw [hd_eq self_mem_Ici]
    dsimp only [y', Ep, Em, Ip, Im, cp, cm]
    simp only [mul_zero, exp_zero, integral_same, mul_one, sub_self, mul_zero, add_zero]
    rw [show lp = -(α / 2) + γ from rfl, show lm = -(α / 2) - γ from rfl]
    field_simp [hγ]; ring

/-- Any solution of `IsSecondOrderSol α ω f y` with `α > 2ω > 0` equals `overdampedDuhamel`. -/
theorem overdampedDuhamel_eq {α ω : ℝ} {f y : ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α) (hf : ContinuousOn f (Ici 0))
    (hy : IsSecondOrderSol α ω f y) {t : ℝ} (ht : 0 ≤ t) :
    y t = overdampedDuhamel α ω (y 0) (derivWithin y (Ici 0) 0) f t := by
  have hsol := overdampedDuhamel_isSecondOrderSol (y₀ := y 0)
    (v₀ := derivWithin y (Ici 0) 0) hω hα hf
  exact (secondOrderSol_unique hy hsol.1 (overdampedDuhamel_zero hω hα).symm hsol.2.symm t ht).1

/-- Critically damped variation-of-parameters solution formula (`α = 2ω > 0`). -/
noncomputable def criticalDuhamel (ω y₀ v₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (y₀ + (v₀ + ω * y₀) * t) * exp (-ω * t) +
    exp (-ω * t) * (t * (∫ s in (0 : ℝ)..t, exp (ω * s) * f s) -
      ∫ s in (0 : ℝ)..t, s * exp (ω * s) * f s)

/-- Integral kernel form of `criticalDuhamel`. -/
theorem criticalDuhamel_integral_eq {ω y₀ v₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    criticalDuhamel ω y₀ v₀ f t =
      (y₀ + (v₀ + ω * y₀) * t) * exp (-ω * t) +
        ∫ s in (0 : ℝ)..t, (t - s) * exp (-ω * (t - s)) * f s := by
  dsimp only [criticalDuhamel]
  congr 1
  have h1 : IntervalIntegrable (fun s ↦ exp (ω * s) * f s) volume 0 t :=
    (((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf).mono
      (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have h2 : IntervalIntegrable (fun s ↦ s * exp (ω * s) * f s) volume 0 t :=
    ((((continuous_id.mul (continuous_exp.comp (continuous_const.mul
      continuous_id))).continuousOn).mul hf).mono
      (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (h1.const_mul t) h2,
    ← intervalIntegral.integral_const_mul]
  refine integral_congr fun s _ ↦ ?_
  have hexp : exp (-ω * (t - s)) = exp (-ω * t) * exp (ω * s) := by
    rw [← exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Value of `criticalDuhamel` at `t = 0`. -/
theorem criticalDuhamel_zero (ω y₀ v₀ : ℝ) (f : ℝ → ℝ) :
    criticalDuhamel ω y₀ v₀ f 0 = y₀ := by
  simp [criticalDuhamel]

/-- `criticalDuhamel` satisfies the scalar second-order ODE for `α = 2ω`. -/
theorem criticalDuhamel_isSecondOrderSol {ω y₀ v₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) :
    IsSecondOrderSol (2 * ω) ω f (criticalDuhamel ω y₀ v₀ f) ∧
      derivWithin (criticalDuhamel ω y₀ v₀ f) (Ici 0) 0 = v₀ := by
  let I1 : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, exp (ω * s) * f s
  let I2 : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, s * exp (ω * s) * f s
  let P : ℝ → ℝ := fun t ↦ y₀ + (v₀ + ω * y₀) * t + t * I1 t - I2 t
  have hI1_d : ∀ t, 0 ≤ t → HasDerivWithinAt I1 (exp (ω * t) * f t) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_integral_Ici
      ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf) ht
  have hI2_d : ∀ t, 0 ≤ t → HasDerivWithinAt I2 (t * exp (ω * t) * f t) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_integral_Ici
      (((continuous_id.mul (continuous_exp.comp (continuous_const.mul
        continuous_id))).continuousOn).mul hf) ht
  have hP_d : ∀ t, 0 ≤ t → HasDerivWithinAt P (v₀ + ω * y₀ + I1 t) (Ici 0) t := by
    intro t ht
    have hlin : HasDerivWithinAt (fun s ↦ y₀ + (v₀ + ω * y₀) * s) (v₀ + ω * y₀) (Ici 0) t := by
      simpa using ((hasDerivWithinAt_id t (Ici 0)).const_mul (v₀ + ω * y₀)).const_add y₀
    have hmul := (hasDerivWithinAt_id t (Ici 0)).mul (hI1_d t ht)
    refine (((hlin.add hmul).sub (hI2_d t ht)).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
    · dsimp [P]
    · dsimp [P]
    · simp only [id_eq]; ring
  have hy_eq : criticalDuhamel ω y₀ v₀ f = fun t ↦ exp (-ω * t) * P t := by
    ext t; dsimp only [criticalDuhamel, P, I1, I2]; ring
  let y' : ℝ → ℝ := fun t ↦ exp (-ω * t) * (v₀ + ω * y₀ + I1 t - ω * P t)
  have hy_d : ∀ t, 0 ≤ t → HasDerivWithinAt (criticalDuhamel ω y₀ v₀ f) (y' t) (Ici 0) t := by
    intro t ht
    rw [hy_eq]
    have hexp : HasDerivWithinAt (fun s ↦ exp (-ω * s)) (-ω * exp (-ω * t)) (Ici 0) t := by
      have := ((hasDerivWithinAt_id t (Ici 0)).const_mul (-ω)).exp
      convert this using 1
      · ext s; rfl
      · dsimp; ring
    have hmul := hexp.mul (hP_d t ht)
    convert hmul using 1; dsimp only [y']; ring
  have hd_eq : EqOn (derivWithin (criticalDuhamel ω y₀ v₀ f) (Ici 0)) y' (Ici 0) :=
    fun t ht ↦ (hy_d t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hy'_d : ∀ t, 0 ≤ t →
      HasDerivWithinAt y' (f t - 2 * ω * y' t - ω ^ 2 * criticalDuhamel ω y₀ v₀ f t) (Ici 0) t := by
    intro t ht
    have hexp : HasDerivWithinAt (fun s ↦ exp (-ω * s)) (-ω * exp (-ω * t)) (Ici 0) t := by
      have := ((hasDerivWithinAt_id t (Ici 0)).const_mul (-ω)).exp
      convert this using 1
      · ext s; rfl
      · dsimp; ring
    have hinner : HasDerivWithinAt (fun s ↦ v₀ + ω * y₀ + I1 s - ω * P s)
        (exp (ω * t) * f t - ω * (v₀ + ω * y₀ + I1 t)) (Ici 0) t := by
      have h1 := ((hI1_d t ht).const_add (v₀ + ω * y₀)).sub ((hP_d t ht).const_mul ω)
      exact h1
    have hmul := hexp.mul hinner
    convert hmul using 1
    rw [hy_eq]
    dsimp only [y']
    have hcancel : exp (-ω * t) * (exp (ω * t) * f t) = f t := by
      rw [← mul_assoc, ← exp_add]; simp
    have : exp (-ω * t) * (exp (ω * t) * f t - ω * (v₀ + ω * y₀ + I1 t)) =
        f t - ω * exp (-ω * t) * (v₀ + ω * y₀ + I1 t) := by
      rw [mul_sub, hcancel]; ring
    linarith
  refine ⟨isSecondOrderSol_def.mpr fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hd_eq ht]; exact hy_d t ht
  · rw [hd_eq ht]; exact (hy'_d t ht).congr hd_eq (hd_eq ht)
  · rw [hd_eq self_mem_Ici]
    simp [y', P, I1, I2]

/-- Any solution of `IsSecondOrderSol (2 * ω) ω f y` equals `criticalDuhamel`. -/
theorem criticalDuhamel_eq {ω : ℝ} {f y : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hy : IsSecondOrderSol (2 * ω) ω f y) {t : ℝ} (ht : 0 ≤ t) :
    y t = criticalDuhamel ω (y 0) (derivWithin y (Ici 0) 0) f t := by
  have hsol := criticalDuhamel_isSecondOrderSol (ω := ω) (y₀ := y 0)
    (v₀ := derivWithin y (Ici 0) 0) hf
  exact (secondOrderSol_unique hy hsol.1 (criticalDuhamel_zero _ _ _ _).symm hsol.2.symm t ht).1

/-- Underdamped variation-of-parameters solution formula (`0 ≤ α < 2ω`). -/
noncomputable def underdampedDuhamel (α ω y₀ v₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let τ := underdampedTau α ω
  exp (-(α / 2) * t) * (y₀ * cos (τ * t) + (v₀ + α / 2 * y₀) / τ * sin (τ * t)) +
    (1 / τ) * exp (-(α / 2) * t) *
      (sin (τ * t) * (∫ s in (0 : ℝ)..t, exp (α / 2 * s) * cos (τ * s) * f s) -
        cos (τ * t) * (∫ s in (0 : ℝ)..t, exp (α / 2 * s) * sin (τ * s) * f s))

/-- Integral kernel form of `underdampedDuhamel`. -/
theorem underdampedDuhamel_integral_eq {α ω y₀ v₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    underdampedDuhamel α ω y₀ v₀ f t =
      exp (-(α / 2) * t) * (y₀ * cos (underdampedTau α ω * t) +
        (v₀ + α / 2 * y₀) / underdampedTau α ω * sin (underdampedTau α ω * t)) +
        (1 / underdampedTau α ω) *
          ∫ s in (0 : ℝ)..t,
            exp (-(α / 2) * (t - s)) * sin (underdampedTau α ω * (t - s)) * f s := by
  set τ := underdampedTau α ω
  dsimp only [underdampedDuhamel]
  congr 1
  rw [mul_assoc]; congr 1
  have hc : IntervalIntegrable (fun s ↦ exp (α / 2 * s) * cos (τ * s) * f s) volume 0 t :=
    ((((continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn.mul hf).mono
      (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hs : IntervalIntegrable (fun s ↦ exp (α / 2 * s) * sin (τ * s) * f s) volume 0 t :=
    ((((continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn.mul hf).mono
      (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hc.const_mul _) (hs.const_mul _),
    ← intervalIntegral.integral_const_mul]
  refine integral_congr fun s _ ↦ ?_
  have hexp : exp (-(α / 2) * (t - s)) = exp (-(α / 2) * t) * exp (α / 2 * s) := by
    rw [← exp_add]; congr 1; ring
  have hsin : sin (τ * (t - s)) = sin (τ * t) * cos (τ * s) - cos (τ * t) * sin (τ * s) := by
    rw [show τ * (t - s) = τ * t - τ * s by ring, sin_sub]
  rw [hexp, hsin]; ring

/-- Value of `underdampedDuhamel` at `t = 0`. -/
theorem underdampedDuhamel_zero (α ω y₀ v₀ : ℝ) (f : ℝ → ℝ) :
    underdampedDuhamel α ω y₀ v₀ f 0 = y₀ := by
  simp [underdampedDuhamel]

/-- `underdampedDuhamel` satisfies the scalar second-order ODE for `0 ≤ α < 2ω`. -/
theorem underdampedDuhamel_isSecondOrderSol {α ω y₀ v₀ : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hf : ContinuousOn f (Ici 0)) :
    IsSecondOrderSol α ω f (underdampedDuhamel α ω y₀ v₀ f) ∧
      derivWithin (underdampedDuhamel α ω y₀ v₀ f) (Ici 0) 0 = v₀ := by
  set τ := underdampedTau α ω
  have hτ : τ ≠ 0 := (underdampedTau_pos hα0 hα).ne'
  have hτ2 : τ ^ 2 = ω ^ 2 - α ^ 2 / 4 := underdampedTau_sq hα0 hα
  let Ic : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, exp (α / 2 * s) * cos (τ * s) * f s
  let Is : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, exp (α / 2 * s) * sin (τ * s) * f s
  let A : ℝ → ℝ := fun t ↦ y₀ - (1 / τ) * Is t
  let B : ℝ → ℝ := fun t ↦ (v₀ + α / 2 * y₀) / τ + (1 / τ) * Ic t
  let Q : ℝ → ℝ := fun t ↦ A t * cos (τ * t) + B t * sin (τ * t)
  have hIc_d : ∀ t, 0 ≤ t →
      HasDerivWithinAt Ic (exp (α / 2 * t) * cos (τ * t) * f t) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_integral_Ici
      (((continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn.mul hf) ht
  have hIs_d : ∀ t, 0 ≤ t →
      HasDerivWithinAt Is (exp (α / 2 * t) * sin (τ * t) * f t) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_integral_Ici
      (((continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn.mul hf) ht
  have hA_d : ∀ t, 0 ≤ t →
      HasDerivWithinAt A (-(1 / τ) * (exp (α / 2 * t) * sin (τ * t) * f t)) (Ici 0) t := by
    intro t ht
    have := ((hIs_d t ht).const_mul (1 / τ)).const_sub y₀
    convert this using 1; ring
  have hB_d : ∀ t, 0 ≤ t →
      HasDerivWithinAt B ((1 / τ) * (exp (α / 2 * t) * cos (τ * t) * f t)) (Ici 0) t := by
    intro t ht
    exact ((hIc_d t ht).const_mul (1 / τ)).const_add ((v₀ + α / 2 * y₀) / τ)
  have hcos_d : ∀ t, HasDerivWithinAt (fun s ↦ cos (τ * s)) (-τ * sin (τ * t)) (Ici 0) t := by
    intro t
    have := ((hasDerivWithinAt_id t (Ici 0)).const_mul τ).cos
    convert this using 1
    · ext s; rfl
    · dsimp; ring
  have hsin_d : ∀ t, HasDerivWithinAt (fun s ↦ sin (τ * s)) (τ * cos (τ * t)) (Ici 0) t := by
    intro t
    have := ((hasDerivWithinAt_id t (Ici 0)).const_mul τ).sin
    convert this using 1
    · ext s; rfl
    · dsimp; ring
  let Q' : ℝ → ℝ := fun t ↦ -τ * A t * sin (τ * t) + τ * B t * cos (τ * t)
  have hQ_d : ∀ t, 0 ≤ t → HasDerivWithinAt Q (Q' t) (Ici 0) t := by
    intro t ht
    have h1 := (hA_d t ht).mul (hcos_d t)
    have h2 := (hB_d t ht).mul (hsin_d t)
    convert h1.add h2 using 1
    dsimp only [Q']; ring
  have hQ'_d : ∀ t, 0 ≤ t →
      HasDerivWithinAt Q' (exp (α / 2 * t) * f t - τ ^ 2 * Q t) (Ici 0) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s ↦ -τ * A s * sin (τ * s))
        (-τ * (-(1 / τ) * (exp (α / 2 * t) * sin (τ * t) * f t)) * sin (τ * t) +
          -τ * A t * (τ * cos (τ * t))) (Ici 0) t :=
      ((hA_d t ht).const_mul (-τ)).mul (hsin_d t)
    have h2 : HasDerivWithinAt (fun s ↦ τ * B s * cos (τ * s))
        (τ * (1 / τ * (exp (α / 2 * t) * cos (τ * t) * f t)) * cos (τ * t) +
          τ * B t * (-τ * sin (τ * t))) (Ici 0) t :=
      ((hB_d t ht).const_mul τ).mul (hcos_d t)
    convert h1.add h2 using 1
    dsimp only [Q]
    have htrig : sin (τ * t) ^ 2 + cos (τ * t) ^ 2 = 1 := sin_sq_add_cos_sq (τ * t)
    calc exp (α / 2 * t) * f t - τ ^ 2 * (A t * cos (τ * t) + B t * sin (τ * t))
        = exp (α / 2 * t) * f t * (sin (τ * t) ^ 2 + cos (τ * t) ^ 2) -
            τ ^ 2 * (A t * cos (τ * t) + B t * sin (τ * t)) := by rw [htrig, mul_one]
      _ = (-τ * (-(1 / τ) * (exp (α / 2 * t) * sin (τ * t) * f t)) * sin (τ * t) +
            -τ * A t * (τ * cos (τ * t))) +
          (τ * (1 / τ * (exp (α / 2 * t) * cos (τ * t) * f t)) * cos (τ * t) +
            τ * B t * (-τ * sin (τ * t))) := by
          field_simp [hτ]
          ring
  have hy_eq : underdampedDuhamel α ω y₀ v₀ f = fun t ↦ exp (-(α / 2) * t) * Q t := by
    ext t; dsimp only [underdampedDuhamel, Q, A, B, Ic, Is]; ring
  let y' : ℝ → ℝ := fun t ↦ exp (-(α / 2) * t) * (Q' t - (α / 2) * Q t)
  have hy_d : ∀ t, 0 ≤ t → HasDerivWithinAt (underdampedDuhamel α ω y₀ v₀ f) (y' t) (Ici 0) t := by
    intro t ht
    rw [hy_eq]
    have hexp : HasDerivWithinAt (fun s ↦ exp (-(α / 2) * s))
        (-(α / 2) * exp (-(α / 2) * t)) (Ici 0) t := by
      have := (((hasDerivWithinAt_id t (Ici 0)).const_mul (-(α / 2))).exp)
      simpa [mul_comm] using this
    convert hexp.mul (hQ_d t ht) using 1
    dsimp only [y']; ring
  have hd_eq : EqOn (derivWithin (underdampedDuhamel α ω y₀ v₀ f) (Ici 0)) y' (Ici 0) :=
    fun t ht ↦ (hy_d t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hy'_d : ∀ t, 0 ≤ t →
      HasDerivWithinAt y'
        (f t - α * y' t - ω ^ 2 * underdampedDuhamel α ω y₀ v₀ f t) (Ici 0) t := by
    intro t ht
    have hexp : HasDerivWithinAt (fun s ↦ exp (-(α / 2) * s))
        (-(α / 2) * exp (-(α / 2) * t)) (Ici 0) t := by
      have := (((hasDerivWithinAt_id t (Ici 0)).const_mul (-(α / 2))).exp)
      simpa [mul_comm] using this
    have hinner : HasDerivWithinAt (fun s ↦ Q' s - (α / 2) * Q s)
        (exp (α / 2 * t) * f t - τ ^ 2 * Q t - (α / 2) * Q' t) (Ici 0) t :=
      (hQ'_d t ht).sub ((hQ_d t ht).const_mul (α / 2))
    convert hexp.mul hinner using 1
    rw [hy_eq]
    dsimp only [y']
    have hcancel : exp (-(α / 2) * t) * (exp (α / 2 * t) * f t) = f t := by
      rw [← mul_assoc, ← exp_add]; simp
    have hre : exp (-(α / 2) * t) *
        (exp (α / 2 * t) * f t - τ ^ 2 * Q t - α / 2 * Q' t) =
        f t - τ ^ 2 * (exp (-(α / 2) * t) * Q t) -
          α / 2 * (exp (-(α / 2) * t) * Q' t) := by
      rw [mul_sub, mul_sub, hcancel]; ring
    rw [hre, hτ2]; ring
  refine ⟨isSecondOrderSol_def.mpr fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hd_eq ht]; exact hy_d t ht
  · rw [hd_eq ht]; exact (hy'_d t ht).congr hd_eq (hd_eq ht)
  · rw [hd_eq self_mem_Ici]
    dsimp only [y', Q', Q, A, B, Ic, Is]
    simp only [mul_zero, exp_zero, sin_zero, cos_zero, integral_same, mul_zero, sub_zero, add_zero,
      mul_one, one_mul]
    field_simp [hτ]; ring

/-- Any solution of `IsSecondOrderSol α ω f y` with `0 ≤ α < 2ω` equals `underdampedDuhamel`. -/
theorem underdampedDuhamel_eq {α ω : ℝ} {f y : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα : α < 2 * ω) (hf : ContinuousOn f (Ici 0))
    (hy : IsSecondOrderSol α ω f y) {t : ℝ} (ht : 0 ≤ t) :
    y t = underdampedDuhamel α ω (y 0) (derivWithin y (Ici 0) 0) f t := by
  have hsol := underdampedDuhamel_isSecondOrderSol (y₀ := y 0)
    (v₀ := derivWithin y (Ici 0) 0) hα0 hα hf
  exact (secondOrderSol_unique hy hsol.1
    (underdampedDuhamel_zero _ _ _ _ _).symm hsol.2.symm t ht).1

/-! ### Global existence and uniqueness for the traffic chain -/

/-- Global existence of a solution to the scalar forced second-order ODE for any `α ≥ 0, ω > 0`
and continuous forcing `f` on `[0, ∞)`. -/
theorem exists_isSecondOrderSol {α ω : ℝ} (hα0 : 0 ≤ α) (hω : 0 < ω)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (y₀ v₀ : ℝ) :
    ∃ y : ℝ → ℝ, IsSecondOrderSol α ω f y ∧ y 0 = y₀ ∧ derivWithin y (Ici 0) 0 = v₀ := by
  rcases lt_trichotomy α (2 * ω) with hlt | heq | hgt
  · exact ⟨underdampedDuhamel α ω y₀ v₀ f,
      (underdampedDuhamel_isSecondOrderSol hα0 hlt hf).1,
      underdampedDuhamel_zero α ω y₀ v₀ f,
      (underdampedDuhamel_isSecondOrderSol hα0 hlt hf).2⟩
  · subst heq
    exact ⟨criticalDuhamel ω y₀ v₀ f,
      (criticalDuhamel_isSecondOrderSol hf).1,
      criticalDuhamel_zero ω y₀ v₀ f,
      (criticalDuhamel_isSecondOrderSol hf).2⟩
  · exact ⟨overdampedDuhamel α ω y₀ v₀ f,
      (overdampedDuhamel_isSecondOrderSol hω hgt hf).1,
      overdampedDuhamel_zero hω hgt,
      (overdampedDuhamel_isSecondOrderSol hω hgt hf).2⟩

/-- Uniqueness of solutions to `IsAuxiliarySolution α ω x` on `[0, ∞)`. -/
theorem auxiliarySolution_unique {α ω : ℝ} {x₁ x₂ : ℕ → ℝ → ℝ}
    (h₁ : IsAuxiliarySolution α ω x₁) (h₂ : IsAuxiliarySolution α ω x₂)
    (h0 : ∀ t, 0 ≤ t → x₁ 0 t = x₂ 0 t)
    (hic : ∀ k, 1 ≤ k → x₁ k 0 = x₂ k 0 ∧
      derivWithin (x₁ k) (Ici 0) 0 = derivWithin (x₂ k) (Ici 0) 0) :
    ∀ k t, 0 ≤ t → x₁ k t = x₂ k t := by
  have h₁' := isAuxiliarySolution_def.mp h₁
  have h₂' := isAuxiliarySolution_def.mp h₂
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hsol2 : IsSecondOrderSol α ω (fun t ↦ ω ^ 2 * x₁ k t) (x₂ (k + 1)) := by
      refine isSecondOrderSol_def.mpr fun t ht ↦ ?_
      have h := isSecondOrderSol_def.mp (h₂' (k + 1) (Nat.succ_le_succ (Nat.zero_le k))) t ht
      rw [Nat.add_sub_cancel, ← ih t ht] at h
      exact h
    have hsol1 := h₁' (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    simp only [Nat.add_sub_cancel] at hsol1
    have hk := hic (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    intro t ht
    exact (secondOrderSol_unique hsol1 hsol2 hk.1 hk.2 t ht).1

/-- Global existence of a solution to `IsAuxiliarySolution α ω x` for any `α ≥ 0, ω > 0`,
continuous forcing `x₀`, and initial conditions `a_k, b_k`. -/
theorem exists_isAuxiliarySolution {α ω : ℝ} (hα0 : 0 ≤ α) (hω : 0 < ω)
    {x₀ : ℝ → ℝ} (hx₀ : ContinuousOn x₀ (Ici 0)) (a b : ℕ → ℝ) :
    ∃ x : ℕ → ℝ → ℝ,
      x 0 = x₀ ∧
      IsAuxiliarySolution α ω x ∧
      (∀ k, 1 ≤ k → x k 0 = a k ∧ derivWithin (x k) (Ici 0) 0 = b k) := by
  have hstep : ∀ (k : ℕ) (prev : ℝ → ℝ), ContinuousOn prev (Ici 0) →
      ∃ next : ℝ → ℝ, IsSecondOrderSol α ω (fun t ↦ ω ^ 2 * prev t) next ∧
        next 0 = a (k + 1) ∧ derivWithin next (Ici 0) 0 = b (k + 1) :=
    fun k prev hprev ↦
      exists_isSecondOrderSol hα0 hω (continuousOn_const.mul hprev) (a (k + 1)) (b (k + 1))
  let build : ℕ → { f : ℝ → ℝ // ContinuousOn f (Ici 0) } :=
    Nat.rec ⟨x₀, hx₀⟩ fun k prev ↦
      ⟨(hstep k prev.1 prev.2).choose, (hstep k prev.1 prev.2).choose_spec.1.continuousOn⟩
  refine ⟨fun k ↦ (build k).1, rfl, isAuxiliarySolution_def.mpr ?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (hstep m (build m).1 (build m).2).choose_spec.1
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (hstep m (build m).1 (build m).2).choose_spec.2

/-- Global existence of a solution to `IsTrafficSolution α ω d z` for any `α ≥ 0, ω > 0`,
continuous leader `z₀`, and initial positions and velocities. -/
theorem exists_isTrafficSolution {α ω d : ℝ} (hα0 : 0 ≤ α) (hω : 0 < ω)
    {z₀ : ℝ → ℝ} (hz₀ : ContinuousOn z₀ (Ici 0)) (zInit vInit : ℕ → ℝ) :
    ∃ z : ℕ → ℝ → ℝ,
      z 0 = z₀ ∧
      IsTrafficSolution α ω d z ∧
      (∀ k, 1 ≤ k → z k 0 = zInit k ∧ derivWithin (z k) (Ici 0) 0 = vInit k) := by
  have hstep : ∀ (k : ℕ) (prev : ℝ → ℝ), ContinuousOn prev (Ici 0) →
      ∃ next : ℝ → ℝ, IsSecondOrderSol α ω (fun t ↦ ω ^ 2 * (prev t - d)) next ∧
        next 0 = zInit (k + 1) ∧ derivWithin next (Ici 0) 0 = vInit (k + 1) :=
    fun k prev hprev ↦
      exists_isSecondOrderSol hα0 hω
        (continuousOn_const.mul (hprev.sub continuousOn_const)) (zInit (k + 1)) (vInit (k + 1))
  let build : ℕ → { f : ℝ → ℝ // ContinuousOn f (Ici 0) } :=
    Nat.rec ⟨z₀, hz₀⟩ fun k prev ↦
      ⟨(hstep k prev.1 prev.2).choose, (hstep k prev.1 prev.2).choose_spec.1.continuousOn⟩
  refine ⟨fun k ↦ (build k).1, rfl, isTrafficSolution_iff_isSecondOrderSol.mpr ?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (hstep m (build m).1 (build m).2).choose_spec.1
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (hstep m (build m).1 (build m).2).choose_spec.2

/-- Uniqueness of solutions to `IsTrafficSolution α ω d z` on `[0, ∞)`. -/
theorem trafficSolution_unique {α ω d : ℝ} {z₁ z₂ : ℕ → ℝ → ℝ}
    (h₁ : IsTrafficSolution α ω d z₁) (h₂ : IsTrafficSolution α ω d z₂)
    (h0 : ∀ t, 0 ≤ t → z₁ 0 t = z₂ 0 t)
    (hic : ∀ k, 1 ≤ k → z₁ k 0 = z₂ k 0 ∧
      derivWithin (z₁ k) (Ici 0) 0 = derivWithin (z₂ k) (Ici 0) 0) :
    ∀ k t, 0 ≤ t → z₁ k t = z₂ k t := by
  have h₁' := isTrafficSolution_iff_isSecondOrderSol.mp h₁
  have h₂' := isTrafficSolution_iff_isSecondOrderSol.mp h₂
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hsol2 : IsSecondOrderSol α ω (fun t ↦ ω ^ 2 * (z₁ k t - d)) (z₂ (k + 1)) := by
      refine isSecondOrderSol_def.mpr fun t ht ↦ ?_
      have h := isSecondOrderSol_def.mp (h₂' (k + 1) (Nat.succ_le_succ (Nat.zero_le k))) t ht
      rw [Nat.add_sub_cancel, ← ih t ht] at h
      exact h
    have hsol1 := h₁' (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    simp only [Nat.add_sub_cancel] at hsol1
    have hk := hic (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    intro t ht
    exact (secondOrderSol_unique hsol1 hsol2 hk.1 hk.2 t ht).1

/-! ### Exponential convolution decay and Remark `remark_finite_dim` -/

/-- If `g` is continuous on `[0, ∞)` and `g(t) → 0` as `t → ∞`, then for any `δ > 0`,
`∫_0^t e^{-δ(t - s)} |g(s)| ds → 0` as `t → ∞`. -/
private lemma tendsto_zero_exp_conv {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, exp (-δ * (t - s)) * |g s|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hg_lim
  obtain ⟨T₀, hT₀⟩ := hg_lim (ε * δ / 2) (by positivity)
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hsmall : ∀ s, T ≤ s → |g s| ≤ ε * δ / 2 := fun s hs ↦ by
    have := hT₀ s (le_trans (le_max_left _ _) hs)
    simpa [Real.dist_eq] using this.le
  let I₀ : ℝ := ∫ s in (0 : ℝ)..T, exp (δ * s) * |g s|
  have hI₀_nonneg : 0 ≤ I₀ :=
    integral_nonneg hT_nonneg (fun s _ ↦ mul_nonneg (exp_pos _).le (abs_nonneg _))
  have hexp_lim : Tendsto (fun t ↦ exp (-δ * t) * I₀) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ -δ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id
    simpa using (tendsto_exp_atBot.comp h1).mul_const I₀
  rw [Metric.tendsto_atTop] at hexp_lim
  obtain ⟨T₁, hT₁⟩ := hexp_lim (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := le_trans hT_nonneg htT
  have hInt1 : IntervalIntegrable (fun s ↦ exp (-δ * (t - s)) * |g s|) volume 0 T :=
    ((((continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id))).continuousOn).mul hg_cont.abs).mono
      (by rw [uIcc_of_le hT_nonneg]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hInt2 : IntervalIntegrable (fun s ↦ exp (-δ * (t - s)) * |g s|) volume T t :=
    ((((continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id))).continuousOn).mul hg_cont.abs).mono
      (by rw [uIcc_of_le htT]; exact fun s hs ↦ le_trans hT_nonneg hs.1)).intervalIntegrable
  have hsplit := (integral_add_adjacent_intervals hInt1 hInt2).symm
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, exp (-δ * (t - s)) * |g s| :=
    integral_nonneg ht0 (fun s _ ↦ mul_nonneg (exp_pos _).le (abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hsplit]
  have hpart1 : ∫ s in (0 : ℝ)..T, exp (-δ * (t - s)) * |g s| = exp (-δ * t) * I₀ := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ ↦ ?_
    have : exp (-δ * (t - s)) = exp (-δ * t) * exp (δ * s) := by
      rw [← exp_add]; congr 1; ring
    rw [this, mul_assoc]
  have hpart1_lt : exp (-δ * t) * I₀ < ε / 2 := by
    have := hT₁ t (le_trans (le_max_right _ _) ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (exp_pos _).le hI₀_nonneg)] at this
    exact this
  have hpart2 : ∫ s in T..t, exp (-δ * (t - s)) * |g s| ≤ ε / 2 := by
    have hdom : IntervalIntegrable (fun s ↦ exp (-δ * (t - s)) * (ε * δ / 2)) volume T t :=
      ((continuous_exp.comp (continuous_const.mul (continuous_const.sub
        continuous_id))).mul continuous_const).intervalIntegrable T t
    have hle := integral_mono_on htT hInt2 hdom (fun s hs ↦
      mul_le_mul_of_nonneg_left (hsmall s hs.1) (exp_pos _).le)
    have heval : ∫ s in T..t, exp (-δ * (t - s)) * (ε * δ / 2) =
        (ε / 2) * (1 - exp (-δ * (t - T))) := by
      have hderiv : ∀ x ∈ uIcc T t,
          HasDerivAt (fun s ↦ (ε / 2) * exp (-δ * (t - s)))
            (exp (-δ * (t - x)) * (ε * δ / 2)) x := by
        intro x _
        have h1 : HasDerivAt (fun s ↦ -δ * (t - s)) δ x := by
          simpa using ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul (-δ)
        have h2 := (h1.exp).const_mul (ε / 2)
        convert h2 using 1
        ring
      rw [integral_eq_sub_of_hasDerivAt hderiv hdom]
      simp only [sub_self, mul_zero, exp_zero]
      ring
    rw [heval] at hle
    have h1 : 1 - exp (-δ * (t - T)) ≤ 1 := by linarith [exp_pos (-δ * (t - T))]
    nlinarith
  linarith

/-- For any `α > 0, ω > 0`, every solution of `IsAuxiliarySolution α ω q` with `q_0 ≡ 0` on
`[0, ∞)` satisfies `q_k(t) → 0` as `t → ∞` for every `k : ℕ`. -/
theorem auxiliarySolution_tendsto_zero {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω)
    {q : ℕ → ℝ → ℝ} (hq : IsAuxiliarySolution α ω q) (hq0 : ∀ t, 0 ≤ t → q 0 t = 0) :
    ∀ k : ℕ, Tendsto (q k) atTop (𝓝 0) := by
  intro k
  induction k with
  | zero =>
    exact tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (hq0 t ht).symm⟩)
  | succ k ih =>
    have hq' := isAuxiliarySolution_def.mp hq
    have hk_cont : ContinuousOn (q k) (Ici 0) := by
      cases k with
      | zero => exact continuousOn_const.congr (fun t ht ↦ hq0 t ht)
      | succ m => exact (hq' (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).continuousOn
    have hsol := hq' (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    simp only [Nat.add_sub_cancel] at hsol
    have hf_cont : ContinuousOn (fun t ↦ ω ^ 2 * q k t) (Ici 0) :=
      continuousOn_const.mul hk_cont
    set y₀ := q (k + 1) 0
    set v₀ := derivWithin (q (k + 1)) (Ici 0) 0
    rcases lt_trichotomy α (2 * ω) with hlt | heq | hgt
    · -- Underdamped `0 < α < 2ω`
      set τ := underdampedTau α ω
      have hτ : 0 < τ := underdampedTau_pos hα.le hlt
      have hδ : 0 < α / 2 := half_pos hα
      have hconv := tendsto_zero_exp_conv hδ hk_cont ih
      have hhom : Tendsto (fun t ↦ exp (-(α / 2) * t) * (|y₀| + |v₀ + α / 2 * y₀| / τ))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun t ↦ -(α / 2) * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id
        simpa using (tendsto_exp_atBot.comp h1).mul_const _
      have hbound : Tendsto (fun t ↦ exp (-(α / 2) * t) * (|y₀| + |v₀ + α / 2 * y₀| / τ) +
          (ω ^ 2 / τ) * ∫ s in (0 : ℝ)..t, exp (-(α / 2) * (t - s)) * |q k s|) atTop (𝓝 0) := by
        simpa using hhom.add (hconv.const_mul (ω ^ 2 / τ))
      refine squeeze_zero_norm' ?_ hbound
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      rw [Real.norm_eq_abs, underdampedDuhamel_eq hα.le hlt hf_cont hsol ht,
        underdampedDuhamel_integral_eq hf_cont ht]
      have h1 : |exp (-(α / 2) * t) * (y₀ * cos (τ * t) + (v₀ + α / 2 * y₀) / τ * sin (τ * t))| ≤
          exp (-(α / 2) * t) * (|y₀| + |v₀ + α / 2 * y₀| / τ) := by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        calc |y₀ * cos (τ * t) + (v₀ + α / 2 * y₀) / τ * sin (τ * t)|
            ≤ |y₀ * cos (τ * t)| + |(v₀ + α / 2 * y₀) / τ * sin (τ * t)| := abs_add_le _ _
          _ = |y₀| * |cos (τ * t)| + (|v₀ + α / 2 * y₀| / τ) * |sin (τ * t)| := by
              rw [abs_mul, abs_mul, abs_div, abs_of_pos hτ]
          _ ≤ |y₀| * 1 + (|v₀ + α / 2 * y₀| / τ) * 1 := by
              gcongr
              · exact abs_cos_le_one _
              · exact abs_sin_le_one _
          _ = |y₀| + |v₀ + α / 2 * y₀| / τ := by ring
      have h2 : |(1 / τ) * ∫ s in (0 : ℝ)..t,
            exp (-(α / 2) * (t - s)) * sin (τ * (t - s)) * (ω ^ 2 * q k s)| ≤
          (ω ^ 2 / τ) * ∫ s in (0 : ℝ)..t, exp (-(α / 2) * (t - s)) * |q k s| := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hτ)]
        have hint_lhs : IntervalIntegrable
            (fun s ↦ |exp (-(α / 2) * (t - s)) * sin (τ * (t - s)) * (ω ^ 2 * q k s)|)
            volume 0 t :=
          ((((((continuous_exp.comp (continuous_const.mul (continuous_const.sub
            continuous_id))).mul (continuous_sin.comp (continuous_const.mul (continuous_const.sub
            continuous_id)))).continuousOn).mul hf_cont).abs).mono
            (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
        have hint_rhs : IntervalIntegrable
            (fun s ↦ ω ^ 2 * (exp (-(α / 2) * (t - s)) * |q k s|)) volume 0 t :=
          (((continuousOn_const.mul (((continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn).mul
            hk_cont.abs))).mono (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
        have hle1 : |∫ s in (0 : ℝ)..t,
            exp (-(α / 2) * (t - s)) * sin (τ * (t - s)) * (ω ^ 2 * q k s)| ≤
            ∫ s in (0 : ℝ)..t,
              |exp (-(α / 2) * (t - s)) * sin (τ * (t - s)) * (ω ^ 2 * q k s)| :=
          abs_integral_le_integral_abs ht
        have hle2 : ∫ s in (0 : ℝ)..t,
              |exp (-(α / 2) * (t - s)) * sin (τ * (t - s)) * (ω ^ 2 * q k s)| ≤
            ∫ s in (0 : ℝ)..t, ω ^ 2 * (exp (-(α / 2) * (t - s)) * |q k s|) := by
          refine integral_mono_on ht hint_lhs hint_rhs fun s _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (sq_nonneg ω)]
          have hsin := abs_sin_le_one (τ * (t - s))
          have hnn : 0 ≤ exp (-(α / 2) * (t - s)) * (ω ^ 2 * |q k s|) := by positivity
          nlinarith
        rw [intervalIntegral.integral_const_mul] at hle2
        have htot := le_trans hle1 hle2
        calc (1 / τ) * |∫ s in (0 : ℝ)..t,
                exp (-(α / 2) * (t - s)) * sin (τ * (t - s)) * (ω ^ 2 * q k s)|
            ≤ (1 / τ) * (ω ^ 2 * ∫ s in (0 : ℝ)..t, exp (-(α / 2) * (t - s)) * |q k s|) :=
              mul_le_mul_of_nonneg_left htot (one_div_pos.mpr hτ).le
          _ = (ω ^ 2 / τ) * ∫ s in (0 : ℝ)..t, exp (-(α / 2) * (t - s)) * |q k s| := by ring
      calc |exp (-(α / 2) * t) * (y₀ * cos (τ * t) + (v₀ + α / 2 * y₀) / τ * sin (τ * t)) +
              (1 / τ) * ∫ s in (0 : ℝ)..t,
                exp (-(α / 2) * (t - s)) * sin (τ * (t - s)) * (ω ^ 2 * q k s)|
          ≤ |exp (-(α / 2) * t) * (y₀ * cos (τ * t) + (v₀ + α / 2 * y₀) / τ * sin (τ * t))| +
              |(1 / τ) * ∫ s in (0 : ℝ)..t,
                exp (-(α / 2) * (t - s)) * sin (τ * (t - s)) * (ω ^ 2 * q k s)| := abs_add_le _ _
        _ ≤ _ := add_le_add h1 h2
    · -- Critically damped `α = 2ω`
      subst heq
      have hδ : 0 < ω / 2 := half_pos hω
      have hconv := tendsto_zero_exp_conv hδ hk_cont ih
      have hhom : Tendsto (fun t ↦ (|y₀| + |v₀ + ω * y₀| * t) * exp (-ω * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t ↦ |y₀| * exp (-ω * t)) atTop (𝓝 0) := by
          have ht : Tendsto (fun t ↦ -ω * t) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hω) tendsto_id
          simpa using (tendsto_exp_atBot.comp ht).const_mul |y₀|
        have h2 : Tendsto (fun t ↦ |v₀ + ω * y₀| * (t * exp (-ω * t))) atTop (𝓝 0) := by
          have hte : Tendsto (fun t ↦ t * exp (-ω * t)) atTop (𝓝 0) := by
            have := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
            have hcomp := this.comp (Tendsto.const_mul_atTop hω tendsto_id)
            have hdiv := hcomp.const_mul (1 / ω)
            simp only [mul_zero] at hdiv
            refine hdiv.congr fun t ↦ ?_
            simp only [Function.comp_apply, pow_one, id_eq]
            field_simp [hω.ne']
          simpa using hte.const_mul |v₀ + ω * y₀|
        simpa [add_mul, mul_assoc] using h1.add h2
      have hbound : Tendsto (fun t ↦ (|y₀| + |v₀ + ω * y₀| * t) * exp (-ω * t) +
          (2 * ω) * ∫ s in (0 : ℝ)..t, exp (-(ω / 2) * (t - s)) * |q k s|) atTop (𝓝 0) := by
        simpa using hhom.add (hconv.const_mul (2 * ω))
      refine squeeze_zero_norm' ?_ hbound
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      rw [Real.norm_eq_abs, criticalDuhamel_eq hf_cont hsol ht,
        criticalDuhamel_integral_eq hf_cont ht]
      have h1 : |(y₀ + (v₀ + ω * y₀) * t) * exp (-ω * t)| ≤
          (|y₀| + |v₀ + ω * y₀| * t) * exp (-ω * t) := by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        calc |y₀ + (v₀ + ω * y₀) * t| ≤ |y₀| + |(v₀ + ω * y₀) * t| := abs_add_le _ _
          _ = |y₀| + |v₀ + ω * y₀| * t := by rw [abs_mul, abs_of_nonneg ht]
      have h2 : |∫ s in (0 : ℝ)..t, (t - s) * exp (-ω * (t - s)) * (ω ^ 2 * q k s)| ≤
          (2 * ω) * ∫ s in (0 : ℝ)..t, exp (-(ω / 2) * (t - s)) * |q k s| := by
        have hint_lhs : IntervalIntegrable
            (fun s ↦ |(t - s) * exp (-ω * (t - s)) * (ω ^ 2 * q k s)|) volume 0 t :=
          ((((((continuous_const.sub continuous_id).mul (continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn).mul
            hf_cont).abs).mono (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
        have hint_rhs : IntervalIntegrable
            (fun s ↦ (2 * ω) * (exp (-(ω / 2) * (t - s)) * |q k s|)) volume 0 t :=
          (((continuousOn_const.mul (((continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn).mul
            hk_cont.abs))).mono (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
        have hle1 := abs_integral_le_integral_abs (μ := volume) ht (f := fun s ↦
          (t - s) * exp (-ω * (t - s)) * (ω ^ 2 * q k s))
        have hle2 : ∫ s in (0 : ℝ)..t, |(t - s) * exp (-ω * (t - s)) * (ω ^ 2 * q k s)| ≤
            ∫ s in (0 : ℝ)..t, (2 * ω) * (exp (-(ω / 2) * (t - s)) * |q k s|) := by
          refine integral_mono_on ht hint_lhs hint_rhs fun s hs ↦ ?_
          have hu : 0 ≤ t - s := sub_nonneg.mpr hs.2
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hu, abs_of_pos (exp_pos _),
            abs_of_nonneg (sq_nonneg ω)]
          have hexp_ineq : (ω / 2) * (t - s) ≤ exp ((ω / 2) * (t - s)) := by
            linarith [add_one_le_exp ((ω / 2) * (t - s))]
          have hexp_split : exp (-ω * (t - s)) * exp ((ω / 2) * (t - s)) =
              exp (-(ω / 2) * (t - s)) := by
            rw [← exp_add]; congr 1; ring
          have hcore : (t - s) * exp (-ω * (t - s)) * ω ^ 2 ≤
              2 * ω * exp (-(ω / 2) * (t - s)) := by
            have hmul := mul_le_mul_of_nonneg_right hexp_ineq (exp_pos (-ω * (t - s))).le
            rw [mul_comm (exp ((ω / 2) * (t - s))), hexp_split] at hmul
            nlinarith
          nlinarith [abs_nonneg (q k s)]
        rw [intervalIntegral.integral_const_mul] at hle2
        exact le_trans hle1 hle2
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    · -- Overdamped `α > 2ω`
      set γ := overdampedGamma α ω
      set lp := lambdaPlus α ω
      set lm := lambdaMinus α ω
      have hγ : 0 < γ := overdampedGamma_pos hω hgt
      have hlp : lp < 0 := lambdaPlus_lt_zero hω hgt
      have hlm_lt : lm < lp := lambdaMinus_lt_lambdaPlus hω hgt
      have hlm : lm < 0 := lt_trans hlm_lt hlp
      have hδ : 0 < -lp := neg_pos.mpr hlp
      have hconv := tendsto_zero_exp_conv hδ hk_cont ih
      set cp := ((α / 2 + γ) * y₀ + v₀) / (2 * γ)
      set cm := ((-(α / 2) + γ) * y₀ - v₀) / (2 * γ)
      have hhom : Tendsto (fun t ↦ |cp| * exp (lp * t) + |cm| * exp (lm * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t ↦ |cp| * exp (lp * t)) atTop (𝓝 0) := by
          have ht := Tendsto.const_mul_atTop_of_neg hlp tendsto_id
          simpa using (tendsto_exp_atBot.comp ht).const_mul |cp|
        have h2 : Tendsto (fun t ↦ |cm| * exp (lm * t)) atTop (𝓝 0) := by
          have ht := Tendsto.const_mul_atTop_of_neg hlm tendsto_id
          simpa using (tendsto_exp_atBot.comp ht).const_mul |cm|
        simpa using h1.add h2
      have hbound : Tendsto (fun t ↦ |cp| * exp (lp * t) + |cm| * exp (lm * t) +
          (ω ^ 2 / (2 * γ)) * ∫ s in (0 : ℝ)..t, exp (-(-lp) * (t - s)) * |q k s|)
          atTop (𝓝 0) := by
        simpa using hhom.add (hconv.const_mul (ω ^ 2 / (2 * γ)))
      refine squeeze_zero_norm' ?_ hbound
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      rw [Real.norm_eq_abs, overdampedDuhamel_eq hω hgt hf_cont hsol ht,
        overdampedDuhamel_integral_eq hf_cont ht]
      have h1 : |cp * exp (lp * t) + cm * exp (lm * t)| ≤
          |cp| * exp (lp * t) + |cm| * exp (lm * t) := by
        calc |cp * exp (lp * t) + cm * exp (lm * t)|
            ≤ |cp * exp (lp * t)| + |cm * exp (lm * t)| := abs_add_le _ _
          _ = |cp| * exp (lp * t) + |cm| * exp (lm * t) := by
              rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
      have h2 : |(1 / (2 * γ)) * ∫ s in (0 : ℝ)..t,
            (exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * q k s)| ≤
          (ω ^ 2 / (2 * γ)) * ∫ s in (0 : ℝ)..t, exp (-(-lp) * (t - s)) * |q k s| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * γ))]
        have hint_lhs : IntervalIntegrable
            (fun s ↦ |(exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * q k s)|)
            volume 0 t :=
          ((((((continuous_exp.comp (continuous_const.mul (continuous_const.sub
            continuous_id))).sub (continuous_exp.comp (continuous_const.mul (continuous_const.sub
            continuous_id)))).continuousOn).mul hf_cont).abs).mono
            (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
        have hint_rhs : IntervalIntegrable
            (fun s ↦ ω ^ 2 * (exp (-(-lp) * (t - s)) * |q k s|)) volume 0 t :=
          (((continuousOn_const.mul (((continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn).mul
            hk_cont.abs))).mono (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
        have hle1 := abs_integral_le_integral_abs (μ := volume) ht (f := fun s ↦
          (exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * q k s))
        have hle2 : ∫ s in (0 : ℝ)..t,
              |(exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * q k s)| ≤
            ∫ s in (0 : ℝ)..t, ω ^ 2 * (exp (-(-lp) * (t - s)) * |q k s|) := by
          refine integral_mono_on ht hint_lhs hint_rhs fun s hs ↦ ?_
          have hu : 0 ≤ t - s := sub_nonneg.mpr hs.2
          have hexp_le : exp (lm * (t - s)) ≤ exp (lp * (t - s)) :=
            exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlm_lt.le hu)
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hexp_le),
            abs_of_nonneg (sq_nonneg ω), neg_neg]
          have hle_diff : exp (lp * (t - s)) - exp (lm * (t - s)) ≤ exp (lp * (t - s)) := by
            linarith [exp_pos (lm * (t - s))]
          calc (exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * |q k s|)
              ≤ exp (lp * (t - s)) * (ω ^ 2 * |q k s|) :=
                mul_le_mul_of_nonneg_right hle_diff (by positivity)
            _ = ω ^ 2 * (exp (lp * (t - s)) * |q k s|) := by ring
        rw [intervalIntegral.integral_const_mul] at hle2
        calc (1 / (2 * γ)) * |∫ s in (0 : ℝ)..t,
                (exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * q k s)|
            ≤ (1 / (2 * γ)) * (ω ^ 2 * ∫ s in (0 : ℝ)..t, exp (-(-lp) * (t - s)) * |q k s|) :=
              mul_le_mul_of_nonneg_left (le_trans hle1 hle2) (by positivity)
          _ = (ω ^ 2 / (2 * γ)) * ∫ s in (0 : ℝ)..t, exp (-(-lp) * (t - s)) * |q k s| := by ring
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

/-- Asymptotic stationarity for constant-velocity leader motion: for any `α > 0, ω > 0`, if
the leader moves as `z_0(t) = v t`, then every particle trajectory `z_k(t)` converges to the
stationary motion `v t - k a` as `t → ∞` regardless of initial conditions. -/
theorem remark_finite_dim_asymptotic_stationary {α ω d v : ℝ} (hα : 0 < α) (hω : 0 < ω)
    {z : ℕ → ℝ → ℝ} (hz : IsTrafficSolution α ω d z) (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t) :
    ∀ k : ℕ, Tendsto (fun t ↦ z k t - (v * t - (k : ℝ) * eqSpacing α ω d v)) atTop (𝓝 0) := by
  have hq := isAuxiliarySolution_deviation (v := v) hω.ne' hz
  refine auxiliarySolution_tendsto_zero hα hω hq ?_
  intro t ht
  simp [hz₀ t ht]

end Papers.arxiv_1512_08185
