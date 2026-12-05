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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_1512_08185.ODE
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Resonance Instability in the Undamped Regime (`α = 0`)

This module formalizes the undamped (`α = 0`) harmonic-leader resonance instability for the
deterministic one-way road traffic flow system under standard Lean axioms. Even under stationary
initial positions `z_k(0) = -k a` and stationary initial follower velocities `z_k'(0) = v`
(`k ≥ 1`), any nonzero harmonic oscillation `z_0(t) = t v + sin(ω_0 t)` (`ω_0 ≠ 0`) of the leader
excites oscillations at the chain's natural frequency `ω` in the first follower, driving secular
polynomial-in-time resonant growth in every subsequent spacing `r_k(t)` (`k ≥ 2`) and forcing
`inf_{t ≥ 0} r_k(t) = -∞`.

## Main declarations

- `Papers.arxiv_1512_08185.undamped_first_deviation_nonresonant`: exact trajectory and spacing
  deviation formulas for the first follower when `α = 0` and `ω_0^2 ≠ ω^2`.
- `Papers.arxiv_1512_08185.undamped_first_deviation_resonant`: exact secular trajectory and
  spacing deviation formulas, unboundedness `sup_{t ≥ 0} |r_1(t) - d| = ∞`, and
  `particleInfSpacing z 1 = ⊥` when `α = 0` and `ω_0 = ±ω`.
- `Papers.arxiv_1512_08185.th_instab_1`: for `α = 0`, `ω > 0`, `ω_0 ≠ 0`, stationary initial
  data, and `z_0(t) = t v + sin(ω_0 t)`, every particle `k ≥ 2` satisfies
  `particleInfSpacing z k = ⊥` (`inf_{t ≥ 0} r_k(t) = -∞`).
- `Papers.arxiv_1512_08185.th_instab_1_infSpacing`: global spacing infimum corollary
  `infSpacing z = ⊥`.
- `Papers.arxiv_1512_08185.exists_undamped_resonant_trafficSolution`: non-vacuity witness
  constructing a genuine `IsTrafficSolution 0 ω d z` satisfying all hypotheses of `th_instab_1`.
- `Papers.arxiv_1512_08185.initial_simplest_zero_velocity_ne`: genuine-carrier disproof showing
  that `z_0(t) = t v + sin(ω_0 t)` (`ω_0 ≠ 0`) has `z_0'(0) = v + ω_0 ≠ v`.

## Source correspondence

Corresponds to Section 2.2 (Theorem 7 and Equation (19) on lines 518–531) and Section 4.1
(Equations (40)–(41) and lines 994–1017) of `arXiv:1512.08185v1` (`main.tex`). Note that
Equation (40) (`main.tex:1002`) prints right-hand side `-(1 / (ω_0 ω)^2) z_0''(t) = (1 / ω^2)
sin(ω_0 t)` with zero initial data, and Equation (41) (`main.tex:1012`) prints `q_1(t) / ω^2`
(writing `x_1` with zero initial velocity in place of `q_1(t) = z_1(t) - (v t - d)`), whereas
`q_1'' + ω^2 q_1 = ω^2 sin(ω_0 t)` with `q_1(0) = q_1'(0) = 0` and `x_1(t) = r_1(t) - d =
sin(ω_0 t) - q_1(t)` satisfies `x_1'' + ω^2 x_1 = z_0''(t) = -ω_0^2 sin(ω_0 t)` with
`x_1'(0) = ω_0`. Both exact expressions are proved in `undamped_first_deviation_nonresonant` and
`undamped_first_deviation_resonant`, and the qualitative resonance mechanism is unaffected.
Moreover, `th_instab_1` holds for all real `v : ℝ` (generalizing `v > 0`), since the constant
drift `v t` cancels identically when `α = 0`.

## Formalization Notes

- Equation (19) (`main.tex:522–525`) writes `z_k(0) = -k a, dz_k/dt(0) = v` for `k ≥ 0` together
  with `z_0(t) = t v + sin(ω_0 t), ω_0 ≠ 0`. At `k = 0`, `z_0(0) = 0 = -0 a` holds, but
  `dz_0/dt(0) = v + ω_0 ≠ v` (`initial_simplest_zero_velocity_ne`). In `th_instab_1` and
  `th_instab_1_infSpacing`, `z_k(0) = -k a` is kept for all `k ≥ 0` and `dz_k/dt(0) = v` is
  restricted to followers `k ≥ 1`.
-/

public section

namespace Papers.arxiv_1512_08185

open Set Real

/-! ### Undamped second-order ODE and secular polynomial-trigonometric helpers -/

/-- Derivative of `s ↦ cos (c * s)`. -/
private lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ cos (c * s)) (-c * sin (c * t)) t := by
  have h : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
  convert h.cos using 1
  ring

/-- Derivative of `s ↦ sin (c * s)`. -/
private lemma hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ sin (c * s)) (c * cos (c * t)) t := by
  have h : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
  convert h.sin using 1
  ring

/-- Global `HasDerivAt` criterion for solutions of the undamped oscillator `y'' + ω^2 y = f` on
`[0, ∞)`. -/
private lemma isSecondOrderSol_zero_of_hasDerivAt {ω : ℝ} {f y y' y'' : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (y'' t) t)
    (heq : ∀ t, 0 ≤ t → y'' t + ω ^ 2 * y t = f t) :
    IsSecondOrderSol 0 ω f y ∧ derivWithin y (Ici 0) 0 = y' 0 := by
  have hd_eq : EqOn (derivWithin y (Ici 0)) y' (Ici 0) :=
    fun t ht ↦ (hy t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  refine ⟨isSecondOrderSol_def.mpr fun t ht ↦ ⟨?_, ?_⟩, hd_eq self_mem_Ici⟩
  · rw [hd_eq ht]
    exact (hy t).hasDerivWithinAt
  · rw [hd_eq ht]
    have h2 : HasDerivWithinAt (derivWithin y (Ici 0)) (y'' t) (Ici 0) t :=
      (hy' t).hasDerivWithinAt.congr hd_eq (hd_eq ht)
    convert h2 using 1
    linarith [heq t ht]

/-- Congruence in the forcing function on `[0, ∞)` for `IsSecondOrderSol`. -/
private lemma isSecondOrderSol_congr_forcing {α ω : ℝ} {f₁ f₂ y : ℝ → ℝ}
    (hy : IsSecondOrderSol α ω f₁ y) (hf : ∀ t, 0 ≤ t → f₁ t = f₂ t) :
    IsSecondOrderSol α ω f₂ y := by
  refine isSecondOrderSol_def.mpr fun t ht ↦ ?_
  have h := isSecondOrderSol_def.mp hy t ht
  refine ⟨h.1, ?_⟩
  rw [← hf t ht]
  exact h.2

/-- Sum of two solutions of `IsSecondOrderSol 0 ω` with zero initial conditions. -/
private lemma isSecondOrderSol_zero_add {ω : ℝ} {f₁ f₂ y₁ y₂ : ℝ → ℝ}
    (h₁ : IsSecondOrderSol 0 ω f₁ y₁) (hy₁0 : y₁ 0 = 0) (hv₁0 : derivWithin y₁ (Ici 0) 0 = 0)
    (h₂ : IsSecondOrderSol 0 ω f₂ y₂) (hy₂0 : y₂ 0 = 0) (hv₂0 : derivWithin y₂ (Ici 0) 0 = 0) :
    IsSecondOrderSol 0 ω (fun t ↦ f₁ t + f₂ t) (fun t ↦ y₁ t + y₂ t) ∧
      (y₁ 0 + y₂ 0) = 0 ∧
      derivWithin (fun t ↦ y₁ t + y₂ t) (Ici 0) 0 = 0 := by
  have h₁' := isSecondOrderSol_def.mp h₁
  have h₂' := isSecondOrderSol_def.mp h₂
  have hfn : (fun s ↦ y₁ s + y₂ s) = y₁ + y₂ := by ext s; simp
  have hd_eq : EqOn (derivWithin (fun s ↦ y₁ s + y₂ s) (Ici 0))
      (fun s ↦ derivWithin y₁ (Ici 0) s + derivWithin y₂ (Ici 0) s) (Ici 0) := by
    intro s hs
    rw [hfn]
    exact ((h₁' s hs).1.add (h₂' s hs).1).derivWithin (uniqueDiffOn_Ici 0 s hs)
  refine ⟨isSecondOrderSol_def.mpr fun t ht ↦ ⟨?_, ?_⟩, by simp [hy₁0, hy₂0], ?_⟩
  · rw [hd_eq ht, hfn]
    exact (h₁' t ht).1.add (h₂' t ht).1
  · have hsum : HasDerivWithinAt (derivWithin (fun s ↦ y₁ s + y₂ s) (Ici 0))
        ((f₁ t - 0 * derivWithin y₁ (Ici 0) t - ω ^ 2 * y₁ t) +
          (f₂ t - 0 * derivWithin y₂ (Ici 0) t - ω ^ 2 * y₂ t)) (Ici 0) t :=
      ((h₁' t ht).2.add (h₂' t ht).2).congr (fun s hs ↦ hd_eq hs) (hd_eq ht)
    convert hsum using 1
    rw [hd_eq ht]
    ring
  · have h0 := hd_eq self_mem_Ici
    dsimp only at h0
    rw [h0, hv₁0, hv₂0, add_zero]

/-- Finite sum of solutions of `IsSecondOrderSol 0 ω` with zero initial conditions. -/
private lemma isSecondOrderSol_zero_sum {ω : ℝ} (n : ℕ) (F Y : ℕ → ℝ → ℝ)
    (hsol : ∀ j ∈ Finset.range n,
      IsSecondOrderSol 0 ω (F j) (Y j) ∧ Y j 0 = 0 ∧ derivWithin (Y j) (Ici 0) 0 = 0) :
    IsSecondOrderSol 0 ω (fun t ↦ ∑ j ∈ Finset.range n, F j t)
      (fun t ↦ ∑ j ∈ Finset.range n, Y j t) ∧
      (∑ j ∈ Finset.range n, Y j 0) = 0 ∧
      derivWithin (fun t ↦ ∑ j ∈ Finset.range n, Y j t) (Ici 0) 0 = 0 := by
  induction n with
  | zero =>
    have h0 := isSecondOrderSol_zero_of_hasDerivAt (ω := ω) (f := fun _ ↦ 0)
      (fun t ↦ hasDerivAt_const t (0 : ℝ)) (fun t ↦ hasDerivAt_const t (0 : ℝ))
      (fun _ _ ↦ by ring)
    simpa only [Finset.range_zero, Finset.sum_empty] using
      (⟨h0.1, rfl, h0.2⟩ : IsSecondOrderSol 0 ω (fun _ ↦ 0) (fun _ ↦ 0) ∧
        (0 : ℝ) = 0 ∧ derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) 0 = 0)
  | succ n ih =>
    have hprev := ih (fun j hj ↦ hsol j (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hj)
      (Nat.lt_succ_self n))))
    have hlast := hsol n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hcomb := isSecondOrderSol_zero_add hprev.1 hprev.2.1 hprev.2.2 hlast.1 hlast.2.1 hlast.2.2
    have hF_eq : (fun t ↦ ∑ j ∈ Finset.range (n + 1), F j t) =
        (fun t ↦ (∑ j ∈ Finset.range n, F j t) + F n t) := by
      ext t; exact Finset.sum_range_succ (fun j ↦ F j t) n
    have hY_eq : (fun t ↦ ∑ j ∈ Finset.range (n + 1), Y j t) =
        (fun t ↦ (∑ j ∈ Finset.range n, Y j t) + Y n t) := by
      ext t; exact Finset.sum_range_succ (fun j ↦ Y j t) n
    rw [hF_eq, hY_eq, Finset.sum_range_succ]
    exact hcomb

/-- Derivative of `t ↦ P t * cos (ω * t) + Q t * sin (ω * t)`. -/
private lemma hasDerivAt_sincos_pair {ω : ℝ} {P P' Q Q' : ℝ → ℝ} {t : ℝ}
    (hP : HasDerivAt P (P' t) t) (hQ : HasDerivAt Q (Q' t) t) :
    HasDerivAt (fun s ↦ P s * cos (ω * s) + Q s * sin (ω * s))
      ((P' t + ω * Q t) * cos (ω * t) + (Q' t - ω * P t) * sin (ω * t)) t := by
  have h1 := hP.mul (hasDerivAt_cos_mul ω t)
  have h2 := hQ.mul (hasDerivAt_sin_mul ω t)
  have hfn : (fun s ↦ P s * cos (ω * s) + Q s * sin (ω * s)) =
      (fun s ↦ P s * cos (ω * s)) + (fun s ↦ Q s * sin (ω * s)) := by ext s; simp
  rw [hfn]
  convert h1.add h2 using 1
  ring

/-- Action of `(d²/dt² + ω²)` on `t ↦ P t * cos (ω * t) + Q t * sin (ω * t)`. -/
private lemma isSecondOrderSol_sincos_pair {ω : ℝ} {P P' P'' Q Q' Q'' : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (P' t) t) (hP' : ∀ t, HasDerivAt P' (P'' t) t)
    (hQ : ∀ t, HasDerivAt Q (Q' t) t) (hQ' : ∀ t, HasDerivAt Q' (Q'' t) t) :
    IsSecondOrderSol 0 ω
      (fun t ↦ (P'' t + 2 * ω * Q' t) * cos (ω * t) + (Q'' t - 2 * ω * P' t) * sin (ω * t))
      (fun t ↦ P t * cos (ω * t) + Q t * sin (ω * t)) ∧
      derivWithin (fun t ↦ P t * cos (ω * t) + Q t * sin (ω * t)) (Ici 0) 0 =
        P' 0 + ω * Q 0 := by
  have hy1 : ∀ t, HasDerivAt (fun s ↦ P s * cos (ω * s) + Q s * sin (ω * s))
      ((P' t + ω * Q t) * cos (ω * t) + (Q' t - ω * P t) * sin (ω * t)) t :=
    fun t ↦ hasDerivAt_sincos_pair (hP t) (hQ t)
  have hP1_d : ∀ t, HasDerivAt (fun s ↦ P' s + ω * Q s) (P'' t + ω * Q' t) t := fun t ↦ by
    have hfn : (fun s ↦ P' s + ω * Q s) = P' + (fun s ↦ ω * Q s) := by ext s; simp
    rw [hfn]
    exact (hP' t).add ((hQ t).const_mul ω)
  have hQ1_d : ∀ t, HasDerivAt (fun s ↦ Q' s - ω * P s) (Q'' t - ω * P' t) t := fun t ↦ by
    have hfn : (fun s ↦ Q' s - ω * P s) = Q' - (fun s ↦ ω * P s) := by ext s; simp
    rw [hfn]
    exact (hQ' t).sub ((hP t).const_mul ω)
  have hy2 : ∀ t, HasDerivAt
      (fun s ↦ (P' s + ω * Q s) * cos (ω * s) + (Q' s - ω * P s) * sin (ω * s))
      (((P'' t + ω * Q' t) + ω * (Q' t - ω * P t)) * cos (ω * t) +
        ((Q'' t - ω * P' t) - ω * (P' t + ω * Q t)) * sin (ω * t)) t :=
    fun t ↦ hasDerivAt_sincos_pair (ω := ω) (P := fun s ↦ P' s + ω * Q s)
      (P' := fun s ↦ P'' s + ω * Q' s) (Q := fun s ↦ Q' s - ω * P s)
      (Q' := fun s ↦ Q'' s - ω * P' s) (hP1_d t) (hQ1_d t)
  have hsol := isSecondOrderSol_zero_of_hasDerivAt (ω := ω) hy1 hy2
    (f := fun t ↦ (P'' t + 2 * ω * Q' t) * cos (ω * t) + (Q'' t - 2 * ω * P' t) * sin (ω * t))
    (fun t _ ↦ by ring)
  refine ⟨hsol.1, ?_⟩
  rw [hsol.2]
  simp

/-- Zero-IC solution of `y'' + ω^2 y = c * ω^2 * sin(ω_0 t)` when `ω_0^2 ≠ ω^2`. -/
private lemma isSecondOrderSol_nonresonant_sin {ω ω₀ : ℝ} (hω : ω ≠ 0) (hω₀ : ω₀ ^ 2 ≠ ω ^ 2)
    (c : ℝ) :
    IsSecondOrderSol 0 ω (fun t ↦ ω ^ 2 * (c * sin (ω₀ * t)))
      (fun t ↦ (c * ω ^ 2 / (ω ^ 2 - ω₀ ^ 2)) * (sin (ω₀ * t) - (ω₀ / ω) * sin (ω * t))) ∧
      (c * ω ^ 2 / (ω ^ 2 - ω₀ ^ 2)) * (sin (ω₀ * 0) - (ω₀ / ω) * sin (ω * 0)) = 0 ∧
      derivWithin
        (fun t ↦ (c * ω ^ 2 / (ω ^ 2 - ω₀ ^ 2)) * (sin (ω₀ * t) - (ω₀ / ω) * sin (ω * t)))
        (Ici 0) 0 = 0 := by
  let c₁ := c * ω ^ 2 / (ω ^ 2 - ω₀ ^ 2)
  have hdiff : ω ^ 2 - ω₀ ^ 2 ≠ 0 := sub_ne_zero.mpr hω₀.symm
  have hsin0_2 : ∀ t, HasDerivAt (fun s ↦ ω₀ * cos (ω₀ * s)) (-(ω₀ ^ 2) * sin (ω₀ * t)) t :=
    fun t ↦ by
      convert (hasDerivAt_cos_mul ω₀ t).const_mul ω₀ using 1; ring
  have hsin_2 : ∀ t, HasDerivAt (fun s ↦ ω * cos (ω * s)) (-(ω ^ 2) * sin (ω * t)) t :=
    fun t ↦ by
      convert (hasDerivAt_cos_mul ω t).const_mul ω using 1; ring
  have hy1 : ∀ t, HasDerivAt (fun s ↦ c₁ * (sin (ω₀ * s) - (ω₀ / ω) * sin (ω * s)))
      (c₁ * (ω₀ * cos (ω₀ * t) - (ω₀ / ω) * (ω * cos (ω * t)))) t := fun t ↦ by
    have hsub : (fun s ↦ sin (ω₀ * s) - (ω₀ / ω) * sin (ω * s)) =
        (fun s ↦ sin (ω₀ * s)) - (fun s ↦ (ω₀ / ω) * sin (ω * s)) := by ext s; simp
    have h1 := (hasDerivAt_sin_mul ω₀ t).sub ((hasDerivAt_sin_mul ω t).const_mul (ω₀ / ω))
    rw [← hsub] at h1
    exact h1.const_mul c₁
  have hy2 : ∀ t, HasDerivAt (fun s ↦ c₁ * (ω₀ * cos (ω₀ * s) - (ω₀ / ω) * (ω * cos (ω * s))))
      (c₁ * (-(ω₀ ^ 2) * sin (ω₀ * t) - (ω₀ / ω) * (-(ω ^ 2) * sin (ω * t)))) t := fun t ↦ by
    have hsub : (fun s ↦ ω₀ * cos (ω₀ * s) - (ω₀ / ω) * (ω * cos (ω * s))) =
        (fun s ↦ ω₀ * cos (ω₀ * s)) - (fun s ↦ (ω₀ / ω) * (ω * cos (ω * s))) := by ext s; simp
    have h1 := (hsin0_2 t).sub ((hsin_2 t).const_mul (ω₀ / ω))
    rw [← hsub] at h1
    exact h1.const_mul c₁
  have hsol := isSecondOrderSol_zero_of_hasDerivAt (ω := ω) hy1 hy2
    (f := fun t ↦ ω ^ 2 * (c * sin (ω₀ * t))) fun t _ ↦ by
      dsimp only [c₁]
      field_simp [hω, hdiff]
      ring
  refine ⟨hsol.1, by simp, ?_⟩
  rw [hsol.2]
  simp only [mul_zero, cos_zero, mul_one]
  field_simp [hω]
  ring

/-- Polynomial-trigonometric zero-IC solution of
`y'' + ω^2 y = ω^2 * t^j * (a cos(ω t) + b sin(ω t))` with exact leading `(j + 1)`-degree
coefficients. -/
private lemma exists_resonant_monomial_sol {ω : ℝ} (hω : 0 < ω) (j : ℕ) (a b : ℝ) :
    ∃ A B : ℕ → ℝ,
      A (j + 1) = -ω * b / (2 * ((j : ℝ) + 1)) ∧
      B (j + 1) = ω * a / (2 * ((j : ℝ) + 1)) ∧
      IsSecondOrderSol 0 ω
        (fun t ↦ ω ^ 2 * (t ^ j * (a * cos (ω * t) + b * sin (ω * t))))
        (fun t ↦ ∑ i ∈ Finset.range (j + 2), t ^ i * (A i * cos (ω * t) + B i * sin (ω * t))) ∧
      (∑ i ∈ Finset.range (j + 2), (0 : ℝ) ^ i * (A i * cos (ω * 0) + B i * sin (ω * 0))) = 0 ∧
      derivWithin
        (fun t ↦ ∑ i ∈ Finset.range (j + 2), t ^ i * (A i * cos (ω * t) + B i * sin (ω * t)))
        (Ici 0) 0 = 0 := by
  induction j generalizing a b with
  | zero =>
    let A : ℕ → ℝ := fun i ↦ if i = 1 then -ω * b / 2 else 0
    let B : ℕ → ℝ := fun i ↦ if i = 1 then ω * a / 2 else b / 2
    refine ⟨A, B, by simp [A], by simp [B], ?_⟩
    let P : ℝ → ℝ := fun t ↦ (-ω * b / 2) * t
    let Q : ℝ → ℝ := fun t ↦ b / 2 + (ω * a / 2) * t
    have hP1 : ∀ t, HasDerivAt P (-ω * b / 2) t := fun t ↦ by
      simpa [P] using (hasDerivAt_id' t).const_mul (-ω * b / 2)
    have hQ1 : ∀ t, HasDerivAt Q (ω * a / 2) t := fun t ↦ by
      have h := ((hasDerivAt_id' t).const_mul (ω * a / 2)).const_add (b / 2)
      simpa [Q] using h
    have hpair := isSecondOrderSol_sincos_pair (ω := ω)
      hP1 (fun t ↦ hasDerivAt_const t _) hQ1 (fun t ↦ hasDerivAt_const t _)
    have hfun : (fun t ↦ ∑ i ∈ Finset.range 2,
        t ^ i * (A i * cos (ω * t) + B i * sin (ω * t))) =
        (fun t ↦ P t * cos (ω * t) + Q t * sin (ω * t)) := by
      ext t
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h01 : (0 : ℕ) ≠ 1 := by decide
      simp only [A, B, P, Q, pow_zero, pow_one, h01, ↓reduceIte]
      ring
    have h0_val := congr_fun hfun 0
    rw [hfun, h0_val]
    refine ⟨isSecondOrderSol_congr_forcing hpair.1 (fun t _ ↦ by ring), by simp [P], ?_⟩
    rw [hpair.2]
    dsimp only [Q]
    ring
  | succ j ih =>
    let α : ℝ := -ω * b / (2 * ((j : ℝ) + 2))
    let β : ℝ := ω * a / (2 * ((j : ℝ) + 2))
    let a' : ℝ := ((j : ℝ) + 2) * ((j : ℝ) + 1) * α / ω ^ 2
    let b' : ℝ := ((j : ℝ) + 2) * ((j : ℝ) + 1) * β / ω ^ 2
    obtain ⟨A₀, B₀, _, _, hY₀_sol, hY₀_0, hY₀_v⟩ := ih a' b'
    let A : ℕ → ℝ := fun i ↦ if i = j + 2 then α else -A₀ i
    let B : ℕ → ℝ := fun i ↦ if i = j + 2 then β else -B₀ i
    refine ⟨A, B, ?_, ?_, ?_⟩
    · simp only [A, ↓reduceIte, α]; push_cast; ring_nf
    · simp only [B, ↓reduceIte, β]; push_cast; ring_nf
    · let P : ℝ → ℝ := fun t ↦ α * t ^ (j + 2)
      let P' : ℝ → ℝ := fun t ↦ α * (((j + 2 : ℕ) : ℝ) * t ^ (j + 1))
      let P'' : ℝ → ℝ := fun t ↦ α * ((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * t ^ j)
      let Q : ℝ → ℝ := fun t ↦ β * t ^ (j + 2)
      let Q' : ℝ → ℝ := fun t ↦ β * (((j + 2 : ℕ) : ℝ) * t ^ (j + 1))
      let Q'' : ℝ → ℝ := fun t ↦ β * ((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * t ^ j)
      have hP1 : ∀ t, HasDerivAt P (P' t) t := fun t ↦ (hasDerivAt_pow (j + 2) t).const_mul α
      have hP2 : ∀ t, HasDerivAt P' (P'' t) t := fun t ↦ by
        have h := ((hasDerivAt_pow (j + 1) t).const_mul ((j + 2 : ℕ) : ℝ)).const_mul α
        convert h using 1
        dsimp only [P'']
        simp only [Nat.add_sub_cancel]
        ring
      have hQ1 : ∀ t, HasDerivAt Q (Q' t) t := fun t ↦ (hasDerivAt_pow (j + 2) t).const_mul β
      have hQ2 : ∀ t, HasDerivAt Q' (Q'' t) t := fun t ↦ by
        have h := ((hasDerivAt_pow (j + 1) t).const_mul ((j + 2 : ℕ) : ℝ)).const_mul β
        convert h using 1
        dsimp only [Q'']
        simp only [Nat.add_sub_cancel]
        ring
      have hpair := isSecondOrderSol_sincos_pair (ω := ω) hP1 hP2 hQ1 hQ2
      let Y₀ : ℝ → ℝ := fun t ↦
        ∑ i ∈ Finset.range (j + 2), t ^ i * (A₀ i * cos (ω * t) + B₀ i * sin (ω * t))
      have hfun : (fun t ↦ ∑ i ∈ Finset.range (j + 3),
          t ^ i * (A i * cos (ω * t) + B i * sin (ω * t))) =
          (fun t ↦ (P t * cos (ω * t) + Q t * sin (ω * t)) - Y₀ t) := by
        ext t
        rw [Finset.sum_range_succ]
        have hsum_neg : ∑ i ∈ Finset.range (j + 2),
            t ^ i * (A i * cos (ω * t) + B i * sin (ω * t)) = -Y₀ t := by
          dsimp only [Y₀]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ j + 2 := ne_of_lt (Finset.mem_range.mp hi)
          simp only [A, B, hne, ↓reduceIte]
          ring
        rw [hsum_neg]
        simp only [A, B, ↓reduceIte, P, Q]
        ring
      have h0_val := congr_fun hfun 0
      rw [hfun, h0_val]
      have hsub := hpair.1.sub hY₀_sol
      have hforce : ∀ t, 0 ≤ t →
          ((P'' t + 2 * ω * Q' t) * cos (ω * t) + (Q'' t - 2 * ω * P' t) * sin (ω * t)) -
            ω ^ 2 * (t ^ j * (a' * cos (ω * t) + b' * sin (ω * t))) =
            ω ^ 2 * (t ^ (j + 1) * (a * cos (ω * t) + b * sin (ω * t))) := by
        intro t _
        have hj2 : ((j : ℝ) + 2) ≠ 0 := by positivity
        dsimp only [P', P'', Q', Q'', a', b', α, β]
        push_cast
        field_simp [hω.ne', hj2]
        ring
      have hg_d0 : HasDerivWithinAt (fun t ↦ P t * cos (ω * t) + Q t * sin (ω * t)) 0 (Ici 0) 0 :=
        by
          have hd := ((isSecondOrderSol_def.mp hpair.1) 0 le_rfl).1
          rw [hpair.2] at hd
          convert hd using 1
          simp [P', Q]
      have hY₀_d0 : HasDerivWithinAt Y₀ 0 (Ici 0) 0 := by
        have hd := ((isSecondOrderSol_def.mp hY₀_sol) 0 le_rfl).1
        rw [hY₀_v] at hd
        exact hd
      refine ⟨isSecondOrderSol_congr_forcing hsub hforce, ?_, ?_⟩
      · dsimp only [Y₀]
        rw [hY₀_0]
        simp [P]
      · have hfn_sub : (fun t ↦ P t * cos (ω * t) + Q t * sin (ω * t) - Y₀ t) =
            (fun t ↦ P t * cos (ω * t) + Q t * sin (ω * t)) - Y₀ := by ext t; simp
        rw [hfn_sub]
        have hd := (hg_d0.sub hY₀_d0).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
        simpa using hd

/-- Exact resonant finite-sum expansion of degree `m` on `[0, ∞)`. -/
private def HasResonantExpansion (ω ω₀ : ℝ) (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ (c₀ : ℝ) (A B : ℕ → ℝ),
    (c₀ = 0 ∨ ω₀ ^ 2 ≠ ω ^ 2) ∧
    (A m) ^ 2 + (B m) ^ 2 ≠ 0 ∧
    ∀ t, 0 ≤ t →
      f t = c₀ * sin (ω₀ * t) +
        ∑ j ∈ Finset.range (m + 1), t ^ j * (A j * cos (ω * t) + B j * sin (ω * t))

/-- Inductive step: driving an undamped oscillator of frequency `ω` by a degree-`m` resonant
expansion produces a degree-`(m + 1)` resonant expansion. -/
private lemma hasResonantExpansion_step {ω ω₀ : ℝ} (hω : 0 < ω) {m : ℕ} {f y : ℝ → ℝ}
    (hf : HasResonantExpansion ω ω₀ m f)
    (hy : IsSecondOrderSol 0 ω (fun t ↦ ω ^ 2 * f t) y)
    (hy0 : y 0 = 0) (hv0 : derivWithin y (Ici 0) 0 = 0) :
    HasResonantExpansion ω ω₀ (m + 1) y := by
  obtain ⟨c₀, A, B, hc₀, hAB, hf_eq⟩ := hf
  have hZ₀_ex : ∃ (c₀' b₀' : ℝ), (c₀' = 0 ∨ ω₀ ^ 2 ≠ ω ^ 2) ∧
      IsSecondOrderSol 0 ω (fun t ↦ ω ^ 2 * (c₀ * sin (ω₀ * t)))
        (fun t ↦ c₀' * sin (ω₀ * t) + b₀' * sin (ω * t)) ∧
      (c₀' * sin (ω₀ * 0) + b₀' * sin (ω * 0)) = 0 ∧
      derivWithin (fun t ↦ c₀' * sin (ω₀ * t) + b₀' * sin (ω * t)) (Ici 0) 0 = 0 := by
    rcases hc₀ with rfl | hne
    · refine ⟨0, 0, Or.inl rfl, ?_, by simp, by simp⟩
      have h0 := (isSecondOrderSol_zero_of_hasDerivAt (ω := ω) (f := fun _ ↦ 0)
        (fun t ↦ hasDerivAt_const t (0 : ℝ)) (fun t ↦ hasDerivAt_const t (0 : ℝ))
        (fun _ _ ↦ by ring)).1
      simpa using h0
    · have hnr := isSecondOrderSol_nonresonant_sin hω.ne' hne c₀
      let c₁ := c₀ * ω ^ 2 / (ω ^ 2 - ω₀ ^ 2)
      have heq_fn : (fun t ↦ c₁ * sin (ω₀ * t) + (-c₁ * (ω₀ / ω)) * sin (ω * t)) =
          (fun t ↦ c₁ * (sin (ω₀ * t) - (ω₀ / ω) * sin (ω * t))) := by
        ext t; ring
      refine ⟨c₁, -c₁ * (ω₀ / ω), Or.inr hne, ?_, by simp, ?_⟩
      · rw [heq_fn]; exact hnr.1
      · rw [heq_fn]; exact hnr.2.2
  obtain ⟨c₀', b₀', hc₀', hZ₀_sol, hZ₀_0, hZ₀_v⟩ := hZ₀_ex
  let Z₀ : ℝ → ℝ := fun t ↦ c₀' * sin (ω₀ * t) + b₀' * sin (ω * t)
  have hmon := fun j ↦ exists_resonant_monomial_sol hω j (A j) (B j)
  let Asol : ℕ → ℕ → ℝ := fun j ↦ (hmon j).choose
  let Bsol : ℕ → ℕ → ℝ := fun j ↦ (hmon j).choose_spec.choose
  have hAsol_spec := fun j ↦ (hmon j).choose_spec.choose_spec
  let Aext : ℕ → ℕ → ℝ := fun j i ↦ if i < j + 2 then Asol j i else 0
  let Bext : ℕ → ℕ → ℝ := fun j i ↦ if i < j + 2 then Bsol j i else 0
  let Y : ℕ → ℝ → ℝ := fun j t ↦
    ∑ i ∈ Finset.range (j + 2), t ^ i * (Asol j i * cos (ω * t) + Bsol j i * sin (ω * t))
  let F : ℕ → ℝ → ℝ := fun j t ↦ ω ^ 2 * (t ^ j * (A j * cos (ω * t) + B j * sin (ω * t)))
  have hsum_sol := isSecondOrderSol_zero_sum (m + 1) F Y fun j _ ↦ (hAsol_spec j).2.2
  have htot := isSecondOrderSol_zero_add hZ₀_sol hZ₀_0 hZ₀_v hsum_sol.1 hsum_sol.2.1 hsum_sol.2.2
  have hy_congr : IsSecondOrderSol 0 ω
      (fun t ↦ ω ^ 2 * (c₀ * sin (ω₀ * t)) + ∑ j ∈ Finset.range (m + 1), F j t) y := by
    refine isSecondOrderSol_congr_forcing hy fun t ht ↦ ?_
    rw [hf_eq t ht, mul_add, Finset.mul_sum]
  have hy_eq_Z : ∀ t, 0 ≤ t → y t = Z₀ t + ∑ j ∈ Finset.range (m + 1), Y j t := fun t ht ↦
    (secondOrderSol_unique hy_congr htot.1 (by rw [hy0, htot.2.1])
      (by rw [hv0, htot.2.2]) t ht).1
  let A' : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (m + 1), Aext j i
  let B' : ℕ → ℝ := fun i ↦ (if i = 0 then b₀' else 0) + ∑ j ∈ Finset.range (m + 1), Bext j i
  refine ⟨c₀', A', B', hc₀', ?_, ?_⟩
  · have hA'_top : A' (m + 1) = -ω * B m / (2 * ((m : ℝ) + 1)) := by
      dsimp only [A']
      rw [Finset.sum_range_succ]
      have hzero : ∑ j ∈ Finset.range m, Aext j (m + 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt := Finset.mem_range.mp hj
        have hnot : ¬ (m + 1 < j + 2) := by omega
        simp [Aext, hnot]
      rw [hzero, zero_add]
      have hlt : m + 1 < m + 2 := by omega
      simp only [Aext, hlt, ↓reduceIte]
      exact (hAsol_spec m).1
    have hB'_top : B' (m + 1) = ω * A m / (2 * ((m : ℝ) + 1)) := by
      dsimp only [B']
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      rw [Finset.sum_range_succ]
      have hzero : ∑ j ∈ Finset.range m, Bext j (m + 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt := Finset.mem_range.mp hj
        have hnot : ¬ (m + 1 < j + 2) := by omega
        simp [Bext, hnot]
      rw [hzero, zero_add]
      have hlt : m + 1 < m + 2 := by omega
      simp only [Bext, hlt, ↓reduceIte]
      exact (hAsol_spec m).2.1
    rw [hA'_top, hB'_top]
    have hden : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
    have hsq : (-ω * B m / (2 * ((m : ℝ) + 1))) ^ 2 + (ω * A m / (2 * ((m : ℝ) + 1))) ^ 2 =
        (ω / (2 * ((m : ℝ) + 1))) ^ 2 * ((A m) ^ 2 + (B m) ^ 2) := by
      field_simp [hden]
      ring
    rw [hsq]
    exact mul_ne_zero (pow_ne_zero 2 (div_ne_zero hω.ne' hden)) hAB
  · intro t ht
    rw [hy_eq_Z t ht]
    have hY_ext : ∀ j ∈ Finset.range (m + 1), Y j t =
        ∑ i ∈ Finset.range (m + 2), t ^ i * (Aext j i * cos (ω * t) + Bext j i * sin (ω * t)) := by
      intro j hj
      have hj_le : j + 2 ≤ m + 2 := by
        have := Finset.mem_range.mp hj
        omega
      dsimp only [Y]
      have hcongr : ∑ i ∈ Finset.range (j + 2),
          t ^ i * (Asol j i * cos (ω * t) + Bsol j i * sin (ω * t)) =
          ∑ i ∈ Finset.range (j + 2),
          t ^ i * (Aext j i * cos (ω * t) + Bext j i * sin (ω * t)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i < j + 2 := Finset.mem_range.mp hi
        simp [Aext, Bext, hlt]
      rw [hcongr]
      refine Finset.sum_subset (Finset.range_mono hj_le) fun i _ hi_not ↦ ?_
      have hnot : ¬ (i < j + 2) := fun h ↦ hi_not (Finset.mem_range.mpr h)
      simp [Aext, Bext, hnot]
    rw [Finset.sum_congr rfl hY_ext, Finset.sum_comm]
    dsimp only [Z₀, A', B']
    have hb0_sum : b₀' * sin (ω * t) =
        ∑ i ∈ Finset.range (m + 2), t ^ i * ((if i = 0 then b₀' else 0) * sin (ω * t)) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        simp [hi0]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos (m + 1))) h0
    rw [add_assoc, hb0_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_add]
    congr 1
    rw [Finset.sum_mul, add_mul, Finset.sum_mul]
    have hsplit : ∑ j ∈ Finset.range (m + 1), (Aext j i * cos (ω * t) + Bext j i * sin (ω * t)) =
        (∑ j ∈ Finset.range (m + 1), Aext j i * cos (ω * t)) +
          ∑ j ∈ Finset.range (m + 1), Bext j i * sin (ω * t) :=
      Finset.sum_add_distrib
    rw [hsplit]
    ring

/-- Any resonant expansion of degree `m ≥ 1` takes arbitrarily large negative values on `[0, ∞)`. -/
private lemma hasResonantExpansion_unbounded_below {ω ω₀ : ℝ} (hω : 0 < ω) {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : HasResonantExpansion ω ω₀ m f) :
    ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ f t < M := by
  obtain ⟨c₀, A, B, _, hAB, hf_eq⟩ := hf
  intro M
  let δ : ℝ := max |A m| |B m|
  have hδ : 0 < δ := by
    by_contra hle
    push Not at hle
    have hA0 : A m = 0 := abs_nonpos_iff.mp (le_trans (le_max_left _ _) hle)
    have hB0 : B m = 0 := abs_nonpos_iff.mp (le_trans (le_max_right _ _) hle)
    exact hAB (by simp [hA0, hB0])
  have hθ_ex : ∃ θ₀ : ℝ, 0 ≤ θ₀ ∧ A m * cos θ₀ + B m * sin θ₀ = -δ := by
    rcases le_or_gt |B m| |A m| with hBA | hAB_lt
    · have hδ_eq : δ = |A m| := max_eq_left hBA
      rcases le_or_gt 0 (A m) with hA_nn | hA_neg
      · refine ⟨π, pi_pos.le, ?_⟩
        rw [hδ_eq, abs_of_nonneg hA_nn]
        simp
      · refine ⟨0, le_rfl, ?_⟩
        rw [hδ_eq, abs_of_neg hA_neg]
        simp
    · have hδ_eq : δ = |B m| := max_eq_right hAB_lt.le
      rcases le_or_gt 0 (B m) with hB_nn | hB_neg
      · refine ⟨π + π / 2, by positivity, ?_⟩
        rw [hδ_eq, abs_of_nonneg hB_nn, cos_add, sin_add]
        simp
      · refine ⟨π / 2, by positivity, ?_⟩
        rw [hδ_eq, abs_of_neg hB_neg]
        simp
  obtain ⟨θ₀, hθ₀_nn, hθ₀_val⟩ := hθ_ex
  let K : ℝ := |c₀| + ∑ j ∈ Finset.range m, (|A j| + |B j|)
  let T : ℝ := max 1 ((K - min M (-1) + 1) / δ)
  obtain ⟨n, hn⟩ := exists_nat_gt (T * ω / (2 * π))
  let t : ℝ := (θ₀ + 2 * π * (n : ℝ)) / ω
  have h2pi : 0 < 2 * π := by positivity
  have ht_ge_T : T ≤ t := by
    have hmul : T * ω < 2 * π * (n : ℝ) := by
      have h := (div_lt_iff₀ h2pi).mp hn
      linarith
    rw [le_div_iff₀ hω]
    linarith
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht_ge_T
  have ht0 : 0 ≤ t := le_trans zero_le_one ht1
  refine ⟨t, ht0, ?_⟩
  rw [hf_eq t ht0, Finset.sum_range_succ]
  have hωt : ω * t = θ₀ + (n : ℝ) * (2 * π) := by
    dsimp only [t]
    field_simp [hω.ne']
  have hcos_t : cos (ω * t) = cos θ₀ := by rw [hωt, cos_add_nat_mul_two_pi]
  have hsin_t : sin (ω * t) = sin θ₀ := by rw [hωt, sin_add_nat_mul_two_pi]
  have htop_eq : t ^ m * (A m * cos (ω * t) + B m * sin (ω * t)) = t ^ m * (-δ) := by
    rw [hcos_t, hsin_t, hθ₀_val]
  rw [htop_eq]
  have hc₀_le : c₀ * sin (ω₀ * t) ≤ |c₀| * t ^ (m - 1) := by
    have h1 : c₀ * sin (ω₀ * t) ≤ |c₀ * sin (ω₀ * t)| := le_abs_self _
    rw [abs_mul] at h1
    have h2 : |c₀| * |sin (ω₀ * t)| ≤ |c₀| * 1 :=
      mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg c₀)
    have h3 : (1 : ℝ) ≤ t ^ (m - 1) := one_le_pow₀ ht1
    exact le_trans (le_trans h1 h2) (by nlinarith [abs_nonneg c₀])
  have hsum_le : ∑ j ∈ Finset.range m, t ^ j * (A j * cos (ω * t) + B j * sin (ω * t)) ≤
      (∑ j ∈ Finset.range m, (|A j| + |B j|)) * t ^ (m - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ m - 1 := by
      have := Finset.mem_range.mp hj
      omega
    have hpow : t ^ j ≤ t ^ (m - 1) := pow_le_pow_right₀ ht1 hj_le
    have htrig : A j * cos (ω * t) + B j * sin (ω * t) ≤ |A j| + |B j| := by
      have ha : A j * cos (ω * t) ≤ |A j| * 1 := by
        calc A j * cos (ω * t) ≤ |A j * cos (ω * t)| := le_abs_self _
          _ = |A j| * |cos (ω * t)| := abs_mul _ _
          _ ≤ |A j| * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
      have hb : B j * sin (ω * t) ≤ |B j| * 1 := by
        calc B j * sin (ω * t) ≤ |B j * sin (ω * t)| := le_abs_self _
          _ = |B j| * |sin (ω * t)| := abs_mul _ _
          _ ≤ |B j| * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)
      linarith
    calc t ^ j * (A j * cos (ω * t) + B j * sin (ω * t))
        ≤ t ^ j * (|A j| + |B j|) :=
          mul_le_mul_of_nonneg_left htrig (pow_nonneg ht0 j)
      _ ≤ t ^ (m - 1) * (|A j| + |B j|) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (|A j| + |B j|) * t ^ (m - 1) := mul_comm _ _
  have hpow_m : t ^ m = t ^ (m - 1) * t := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hK_lt : K - δ * t < min M (-1) := by
    have hT_bound : (K - min M (-1) + 1) / δ ≤ t := le_trans (le_max_right _ _) ht_ge_T
    have hmul := (div_le_iff₀ hδ).mp hT_bound
    linarith
  have hneg : K - δ * t < 0 := by linarith [min_le_right M (-1)]
  have hlt_M : K - δ * t < M := lt_of_lt_of_le hK_lt (min_le_left M (-1))
  have hpow1 : (1 : ℝ) ≤ t ^ (m - 1) := one_le_pow₀ ht1
  have hprod_le : t ^ (m - 1) * (K - δ * t) ≤ K - δ * t := by
    nlinarith
  calc c₀ * sin (ω₀ * t) +
        ((∑ j ∈ Finset.range m, t ^ j * (A j * cos (ω * t) + B j * sin (ω * t))) + t ^ m * -δ)
      ≤ |c₀| * t ^ (m - 1) + ((∑ j ∈ Finset.range m, (|A j| + |B j|)) * t ^ (m - 1) +
          (t ^ (m - 1) * t) * -δ) := by
        rw [← hpow_m]
        linarith
    _ = t ^ (m - 1) * (K - δ * t) := by
        dsimp only [K]
        ring
    _ ≤ K - δ * t := hprod_le
    _ < M := hlt_M

/-- Initial conditions of the stationary deviation `q_k(t) = z_k(t) - (v t - k a)` at `t = 0`. -/
private lemma stationary_deviation_init {ω d v : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution 0 ω d z) {k : ℕ} (hk : 1 ≤ k)
    (hzk : z k 0 = -(k : ℝ) * eqSpacing 0 ω d v)
    (hvk : derivWithin (z k) (Ici 0) 0 = v) :
    (z k 0 - (v * 0 - (k : ℝ) * eqSpacing 0 ω d v)) = 0 ∧
      derivWithin (fun t ↦ z k t - (v * t - (k : ℝ) * eqSpacing 0 ω d v)) (Ici 0) 0 = 0 := by
  have hz_d : HasDerivWithinAt (z k) v (Ici 0) 0 := by
    have hd := (isTrafficSolution_def.mp hz k hk 0 le_rfl).1
    rwa [hvk] at hd
  have hlin_d : HasDerivWithinAt (fun t ↦ v * t - (k : ℝ) * eqSpacing 0 ω d v) v (Ici 0) 0 := by
    simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_mul v).sub_const
      ((k : ℝ) * eqSpacing 0 ω d v)
  refine ⟨by simp [hzk], ?_⟩
  have hfn : (fun t ↦ z k t - (v * t - (k : ℝ) * eqSpacing 0 ω d v)) =
      z k - (fun t ↦ v * t - (k : ℝ) * eqSpacing 0 ω d v) := by ext t; simp
  rw [hfn]
  have hsub := (hz_d.sub hlin_d).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  simpa using hsub

/-! ### First-particle response and main resonance theorems -/

/-- Exact trajectory and spacing deviation formulas for the first follower in the undamped
non-resonant regime (`α = 0`, `ω_0^2 ≠ ω^2`). -/
theorem undamped_first_deviation_nonresonant {ω d v ω₀ : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hω₀ : ω₀ ^ 2 ≠ ω ^ 2)
    (hz : IsTrafficSolution 0 ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = t * v + sin (ω₀ * t))
    (hz1_0 : z 1 0 = -eqSpacing 0 ω d v)
    (hv1_0 : derivWithin (z 1) (Ici 0) 0 = v) :
    ∀ t, 0 ≤ t →
      z 1 t - (v * t - eqSpacing 0 ω d v) =
        (ω ^ 2 / (ω ^ 2 - ω₀ ^ 2)) * (sin (ω₀ * t) - (ω₀ / ω) * sin (ω * t)) ∧
      spacing z 1 t - d =
        (-ω₀ ^ 2 / (ω ^ 2 - ω₀ ^ 2)) * sin (ω₀ * t) +
          (ω * ω₀ / (ω ^ 2 - ω₀ ^ 2)) * sin (ω * t) := by
  let q : ℕ → ℝ → ℝ := fun k t ↦ z k t - (v * t - (k : ℝ) * eqSpacing 0 ω d v)
  have haux := isAuxiliarySolution_def.mp (isAuxiliarySolution_deviation (v := v) hω.ne' hz) 1
    le_rfl
  have hq1_sol : IsSecondOrderSol 0 ω (fun t ↦ ω ^ 2 * (1 * sin (ω₀ * t))) (q 1) := by
    refine isSecondOrderSol_congr_forcing haux fun t ht ↦ ?_
    rw [Nat.sub_self, hz₀ t ht]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    ring
  have hq1_init := stationary_deviation_init hz le_rfl (by simpa using hz1_0) hv1_0
  have hcand := isSecondOrderSol_nonresonant_sin hω.ne' hω₀ 1
  intro t ht
  have huniq := (secondOrderSol_unique hq1_sol hcand.1
    (by simpa [q] using hq1_init.1.trans hcand.2.1.symm)
    (by simpa [q] using hq1_init.2.trans hcand.2.2.symm) t ht).1
  have hq1_eq : z 1 t - (v * t - eqSpacing 0 ω d v) =
      (ω ^ 2 / (ω ^ 2 - ω₀ ^ 2)) * (sin (ω₀ * t) - (ω₀ / ω) * sin (ω * t)) := by
    simpa [q] using huniq
  refine ⟨hq1_eq, ?_⟩
  have hdiff : ω ^ 2 - ω₀ ^ 2 ≠ 0 := sub_ne_zero.mpr hω₀.symm
  have hsp : spacing z 1 t - d = sin (ω₀ * t) - (z 1 t - (v * t - eqSpacing 0 ω d v)) := by
    simp only [spacing_apply, Nat.sub_self, eqSpacing_apply, zero_div, zero_mul, add_zero]
    rw [hz₀ t ht]
    ring
  rw [hsp, hq1_eq]
  field_simp [hω.ne', hdiff]
  ring

/-- Exact secular trajectory and spacing deviation formulas, unbounded amplitude
`sup_{t ≥ 0} |r_1(t) - d| = ∞`, and `particleInfSpacing z 1 = ⊥` in the undamped resonant case
(`α = 0`, `ω_0 = ±ω`). -/
theorem undamped_first_deviation_resonant {ω d v ω₀ : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hω₀ : ω₀ = ω ∨ ω₀ = -ω)
    (hz : IsTrafficSolution 0 ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = t * v + sin (ω₀ * t))
    (hz1_0 : z 1 0 = -eqSpacing 0 ω d v)
    (hv1_0 : derivWithin (z 1) (Ici 0) 0 = v) :
    let s : ℝ := if ω₀ = ω then 1 else -1
    (∀ t, 0 ≤ t →
      z 1 t - (v * t - eqSpacing 0 ω d v) =
        (s / 2) * (sin (ω * t) - ω * t * cos (ω * t)) ∧
      spacing z 1 t - d =
        (s / 2) * sin (ω * t) + (s * ω / 2) * t * cos (ω * t)) ∧
    (⨆ (t : ℝ) (_ : 0 ≤ t), ((|spacing z 1 t - d| : ℝ) : EReal)) = ⊤ ∧
    particleInfSpacing z 1 = ⊥ := by
  let s : ℝ := if ω₀ = ω then 1 else -1
  change (∀ t, 0 ≤ t →
      z 1 t - (v * t - eqSpacing 0 ω d v) =
        (s / 2) * (sin (ω * t) - ω * t * cos (ω * t)) ∧
      spacing z 1 t - d =
        (s / 2) * sin (ω * t) + (s * ω / 2) * t * cos (ω * t)) ∧
    (⨆ (t : ℝ) (_ : 0 ≤ t), ((|spacing z 1 t - d| : ℝ) : EReal)) = ⊤ ∧
    particleInfSpacing z 1 = ⊥
  have hs_sin : ∀ t : ℝ, sin (ω₀ * t) = s * sin (ω * t) := by
    intro t
    rcases hω₀ with rfl | rfl
    · simp [s]
    · have hne : -ω ≠ ω := by linarith
      simp [s, hne, neg_mul, sin_neg]
  have hs_ne : s ≠ 0 := by
    dsimp only [s]
    split_ifs <;> norm_num
  let q : ℕ → ℝ → ℝ := fun k t ↦ z k t - (v * t - (k : ℝ) * eqSpacing 0 ω d v)
  have haux := isAuxiliarySolution_def.mp (isAuxiliarySolution_deviation (v := v) hω.ne' hz) 1
    le_rfl
  have hq1_sol : IsSecondOrderSol 0 ω (fun t ↦ ω ^ 2 * (s * sin (ω * t))) (q 1) := by
    refine isSecondOrderSol_congr_forcing haux fun t ht ↦ ?_
    rw [Nat.sub_self, hz₀ t ht, hs_sin t]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    ring
  have hq1_init := stationary_deviation_init hz le_rfl (by simpa using hz1_0) hv1_0
  let P : ℝ → ℝ := fun t ↦ -(s * ω / 2) * t
  let Q : ℝ → ℝ := fun _ ↦ s / 2
  have hP1 : ∀ t, HasDerivAt P (-(s * ω / 2)) t := fun t ↦ by
    simpa [P] using (hasDerivAt_id' t).const_mul (-(s * ω / 2))
  have hpair := isSecondOrderSol_sincos_pair (ω := ω) (P := P) (Q := Q) hP1
    (fun t ↦ hasDerivAt_const t (-(s * ω / 2)))
    (fun t ↦ hasDerivAt_const t (s / 2))
    (fun t ↦ hasDerivAt_const t (0 : ℝ))
  have hcand_sol : IsSecondOrderSol 0 ω (fun t ↦ ω ^ 2 * (s * sin (ω * t)))
      (fun t ↦ P t * cos (ω * t) + Q t * sin (ω * t)) :=
    isSecondOrderSol_congr_forcing hpair.1 (fun t _ ↦ by ring)
  have hcand_v0 : derivWithin (fun t ↦ P t * cos (ω * t) + Q t * sin (ω * t)) (Ici 0) 0 = 0 := by
    rw [hpair.2]; dsimp only [Q]; ring
  have hformulas : ∀ t, 0 ≤ t →
      z 1 t - (v * t - eqSpacing 0 ω d v) =
        (s / 2) * (sin (ω * t) - ω * t * cos (ω * t)) ∧
      spacing z 1 t - d =
        (s / 2) * sin (ω * t) + (s * ω / 2) * t * cos (ω * t) := by
    intro t ht
    have huniq := (secondOrderSol_unique hq1_sol hcand_sol
      (by simpa [q, P, Q] using hq1_init.1)
      (by simpa [q] using hq1_init.2.trans hcand_v0.symm) t ht).1
    have hq1_eq : z 1 t - (v * t - eqSpacing 0 ω d v) =
        (s / 2) * (sin (ω * t) - ω * t * cos (ω * t)) := by
      have : q 1 t = z 1 t - (v * t - eqSpacing 0 ω d v) := by simp [q]
      rw [← this, huniq]
      dsimp only [P, Q]; ring
    refine ⟨hq1_eq, ?_⟩
    have hsp : spacing z 1 t - d =
        s * sin (ω * t) - (z 1 t - (v * t - eqSpacing 0 ω d v)) := by
      simp only [spacing_apply, Nat.sub_self, eqSpacing_apply, zero_div, zero_mul, add_zero]
      rw [hz₀ t ht, hs_sin t]
      ring
    rw [hsp, hq1_eq]
    ring
  have hexp : HasResonantExpansion ω ω₀ 1 (fun t ↦ spacing z 1 t - d) := by
    let A : ℕ → ℝ := fun j ↦ if j = 1 then s * ω / 2 else 0
    let B : ℕ → ℝ := fun j ↦ if j = 1 then 0 else s / 2
    refine ⟨0, A, B, Or.inl rfl, ?_, fun t ht ↦ ?_⟩
    · simp only [A, B, ↓reduceIte]
      have htop : s * ω / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs_ne hω.ne') two_ne_zero
      simp [htop]
    · dsimp only
      rw [(hformulas t ht).2, Finset.sum_range_succ, Finset.sum_range_one]
      have h01 : (0 : ℕ) ≠ 1 := by decide
      simp only [A, B, h01, ↓reduceIte, pow_zero, pow_one]
      ring
  have hunb := hasResonantExpansion_unbounded_below hω le_rfl hexp
  refine ⟨hformulas, ?_, ?_⟩
  · refine eq_top_iff.mpr ?_
    cases hval : (⨆ (t : ℝ) (_ : 0 ≤ t), ((|spacing z 1 t - d| : ℝ) : EReal)) with
    | top => exact le_rfl
    | coe x =>
      obtain ⟨t, ht, hlt⟩ := hunb (-(max x 0 + 1))
      have habs : x < |spacing z 1 t - d| := by
        have hneg : spacing z 1 t - d < 0 := by linarith [le_max_right x 0]
        rw [abs_of_neg hneg]
        linarith [le_max_left x 0]
      have hle : ((|spacing z 1 t - d| : ℝ) : EReal) ≤
          ⨆ (s : ℝ) (_ : 0 ≤ s), ((|spacing z 1 s - d| : ℝ) : EReal) :=
        le_iSup_of_le t (le_iSup_of_le ht le_rfl)
      rw [hval, EReal.coe_le_coe_iff] at hle
      linarith
    | bot =>
      have hle : ((|spacing z 1 0 - d| : ℝ) : EReal) ≤
          ⨆ (s : ℝ) (_ : 0 ≤ s), ((|spacing z 1 s - d| : ℝ) : EReal) :=
        le_iSup_of_le 0 (le_iSup_of_le le_rfl le_rfl)
      rw [hval] at hle
      exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
  · refine particleInfSpacing_eq_bot_iff.mpr fun M ↦ ?_
    obtain ⟨t, ht, hlt⟩ := hunb (M - d)
    exact ⟨t, ht, by linarith⟩

/-- Resonance instability in the undamped regime (`α = 0`): under stationary initial positions
`z_k(0) = -k a`, stationary follower initial velocities `z_k'(0) = v` (`k ≥ 1`), and nonzero
harmonic leader perturbation `z_0(t) = t v + sin(ω_0 t)` (`ω_0 ≠ 0`), every inter-particle spacing
for `k ≥ 2` satisfies `inf_{t ≥ 0} r_k(t) = -∞`. Holds for all real `v`. -/
theorem th_instab_1 {ω d v ω₀ : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hω₀ : ω₀ ≠ 0)
    (hz : IsTrafficSolution 0 ω d z)
    (hz_init : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing 0 ω d v)
    (hv_init : ∀ k, 1 ≤ k → derivWithin (z k) (Ici 0) 0 = v)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = t * v + sin (ω₀ * t)) :
    ∀ k, 2 ≤ k → particleInfSpacing z k = ⊥ := by
  let q : ℕ → ℝ → ℝ := fun k t ↦ z k t - (v * t - (k : ℝ) * eqSpacing 0 ω d v)
  let Δ : ℕ → ℝ → ℝ := fun k t ↦ spacing z k t - d
  have haux := isAuxiliarySolution_def.mp (isAuxiliarySolution_deviation (v := v) hω.ne' hz)
  have hΔ_eq_q : ∀ k, 1 ≤ k → ∀ t, Δ k t = q (k - 1) t - q k t := by
    intro k hk t
    dsimp only [Δ, q]
    simp only [spacing_apply, eqSpacing_apply, zero_div, zero_mul, add_zero]
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  have hΔ_ode : ∀ n : ℕ, 1 ≤ n →
      IsSecondOrderSol 0 ω (fun t ↦ ω ^ 2 * Δ n t) (Δ (n + 1)) ∧
        Δ (n + 1) 0 = 0 ∧ derivWithin (Δ (n + 1)) (Ici 0) 0 = 0 := by
    intro n hn
    have hsol_prev := haux n hn
    have hsol_curr := haux (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hsol_curr
    have hsub := hsol_prev.sub hsol_curr
    have hΔ_fn : Δ (n + 1) = fun t ↦ q n t - q (n + 1) t := by
      ext t; simpa using hΔ_eq_q (n + 1) (by omega) t
    rw [hΔ_fn]
    have hforce : ∀ t, 0 ≤ t →
        ω ^ 2 * q (n - 1) t - ω ^ 2 * q n t = ω ^ 2 * Δ n t := by
      intro t _
      rw [hΔ_eq_q n hn t]
      ring
    have hi_prev := stationary_deviation_init hz hn (hz_init n) (hv_init n hn)
    have hi_curr := stationary_deviation_init hz (by omega : 1 ≤ n + 1)
      (hz_init (n + 1)) (hv_init (n + 1) (by omega))
    have hd_prev : HasDerivWithinAt (q n) 0 (Ici 0) 0 := by
      have hd := (isSecondOrderSol_def.mp hsol_prev 0 le_rfl).1
      rwa [hi_prev.2] at hd
    have hd_curr : HasDerivWithinAt (q (n + 1)) 0 (Ici 0) 0 := by
      have hd := (isSecondOrderSol_def.mp hsol_curr 0 le_rfl).1
      rwa [hi_curr.2] at hd
    refine ⟨isSecondOrderSol_congr_forcing hsub hforce, ?_, ?_⟩
    · dsimp only [q]
      rw [hi_prev.1, hi_curr.1, sub_zero]
    · have hfn_sub : (fun t ↦ q n t - q (n + 1) t) = q n - q (n + 1) := by ext t; simp
      rw [hfn_sub]
      have hd := (hd_prev.sub hd_curr).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
      simpa using hd
  have h_all : ∀ j : ℕ, ∃ m : ℕ, j ≤ m ∧ HasResonantExpansion ω ω₀ m (Δ (j + 1)) := by
    intro j
    induction j with
    | zero =>
      by_cases hres : ω₀ ^ 2 = ω ^ 2
      · have h_or : ω₀ = ω ∨ ω₀ = -ω := sq_eq_sq_iff_eq_or_eq_neg.mp hres
        have h1 := undamped_first_deviation_resonant hω h_or hz hz₀
          (by simpa using hz_init 1) (hv_init 1 le_rfl)
        let s : ℝ := if ω₀ = ω then 1 else -1
        have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
        let A : ℕ → ℝ := fun i ↦ if i = 1 then s * ω / 2 else 0
        let B : ℕ → ℝ := fun i ↦ if i = 1 then 0 else s / 2
        refine ⟨1, Nat.zero_le 1, 0, A, B, Or.inl rfl, ?_, fun t ht ↦ ?_⟩
        · simp only [A, B, ↓reduceIte]
          have htop : s * ω / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs_ne hω.ne') two_ne_zero
          simp [htop]
        · dsimp only [Δ]
          have h1_sp : spacing z 1 t - d =
              (s / 2) * sin (ω * t) + (s * ω / 2) * t * cos (ω * t) := (h1.1 t ht).2
          rw [h1_sp, Finset.sum_range_succ, Finset.sum_range_one]
          have h01 : (0 : ℕ) ≠ 1 := by decide
          simp only [A, B, h01, ↓reduceIte, pow_zero, pow_one]
          ring
      · have h1 := undamped_first_deviation_nonresonant hω hres hz hz₀
          (by simpa using hz_init 1) (hv_init 1 le_rfl)
        have hdiff : ω ^ 2 - ω₀ ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hres)
        refine ⟨0, le_rfl, -ω₀ ^ 2 / (ω ^ 2 - ω₀ ^ 2), fun _ ↦ 0,
          fun _ ↦ ω * ω₀ / (ω ^ 2 - ω₀ ^ 2), Or.inr hres, ?_, fun t ht ↦ ?_⟩
        · have hb_ne : ω * ω₀ / (ω ^ 2 - ω₀ ^ 2) ≠ 0 :=
            div_ne_zero (mul_ne_zero hω.ne' hω₀) hdiff
          simp [hb_ne]
        · dsimp only [Δ]
          rw [(h1 t ht).2, Finset.sum_range_one]
          simp only [pow_zero, zero_mul, zero_add, one_mul]
    | succ j ih =>
      obtain ⟨m, hjm, hexp⟩ := ih
      have hode := hΔ_ode (j + 1) (Nat.succ_pos j)
      exact ⟨m + 1, Nat.succ_le_succ hjm,
        hasResonantExpansion_step hω hexp hode.1 hode.2.1 hode.2.2⟩
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨m, hjm, hexp⟩ := h_all (j + 1)
  have hm1 : 1 ≤ m := le_trans (Nat.succ_pos j) hjm
  have hunb := hasResonantExpansion_unbounded_below hω hm1 hexp
  refine particleInfSpacing_eq_bot_iff.mpr fun M ↦ ?_
  obtain ⟨t, ht, hlt⟩ := hunb (M - d)
  exact ⟨t, ht, by dsimp only [Δ] at hlt; linarith⟩

/-- Global spacing infimum corollary: under the hypotheses of `th_instab_1`, `infSpacing z = ⊥`. -/
theorem th_instab_1_infSpacing {ω d v ω₀ : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hω₀ : ω₀ ≠ 0)
    (hz : IsTrafficSolution 0 ω d z)
    (hz_init : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing 0 ω d v)
    (hv_init : ∀ k, 1 ≤ k → derivWithin (z k) (Ici 0) 0 = v)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = t * v + sin (ω₀ * t)) :
    infSpacing z = ⊥ := by
  have h2 := particleInfSpacing_eq_bot_iff.mp
    (th_instab_1 hω hω₀ hz hz_init hv_init hz₀ 2 le_rfl)
  refine infSpacing_eq_bot_iff.mpr fun M ↦ ?_
  obtain ⟨t, ht, hlt⟩ := h2 M
  exact ⟨2, by omega, t, ht, hlt⟩

/-! ### Non-vacuity witness and statement discrepancy counterexample -/

/-- Joint non-vacuity of `th_instab_1`: for any `ω > 0`, `ω_0 ≠ 0`, and arbitrary `d, v : ℝ`,
there exists a global solution `z` of the undamped traffic system satisfying all hypotheses of
`th_instab_1` and consequently exhibiting `particleInfSpacing z k = ⊥` for all `k ≥ 2` and
`infSpacing z = ⊥`. -/
theorem exists_undamped_resonant_trafficSolution {ω d v ω₀ : ℝ} (hω : 0 < ω) (hω₀ : ω₀ ≠ 0) :
    ∃ z : ℕ → ℝ → ℝ,
      IsTrafficSolution 0 ω d z ∧
      (∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing 0 ω d v) ∧
      (∀ k, 1 ≤ k → derivWithin (z k) (Ici 0) 0 = v) ∧
      (∀ t, 0 ≤ t → z 0 t = t * v + sin (ω₀ * t)) ∧
      (∀ k, 2 ≤ k → particleInfSpacing z k = ⊥) ∧
      infSpacing z = ⊥ := by
  have hz₀_cont : ContinuousOn (fun t ↦ t * v + sin (ω₀ * t)) (Ici 0) :=
    ((continuous_id.mul continuous_const).add
      (continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (d := d) le_rfl hω hz₀_cont
    (fun k ↦ -(k : ℝ) * eqSpacing 0 ω d v) (fun _ ↦ v)
  have hz_init : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing 0 ω d v := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hz0_eq]; simp
    · exact (hz_ic k (Nat.pos_of_ne_zero hk)).1
  have hv_init : ∀ k, 1 ≤ k → derivWithin (z k) (Ici 0) 0 = v :=
    fun k hk ↦ (hz_ic k hk).2
  have hz₀ : ∀ t, 0 ≤ t → z 0 t = t * v + sin (ω₀ * t) := by
    intro t _; rw [hz0_eq]
  exact ⟨z, hz_sol, hz_init, hv_init, hz₀,
    th_instab_1 hω hω₀ hz_sol hz_init hv_init hz₀,
    th_instab_1_infSpacing hω hω₀ hz_sol hz_init hv_init hz₀⟩

/-- Genuine-carrier disproof of the `k = 0` initial velocity equality in the unedited display:
whenever `z_0(t) = t v + sin(ω_0 t)` on `[0, ∞)` with `ω_0 ≠ 0`, `derivWithin (z 0) (Ici 0) 0 =
v + ω_0 ≠ v`, so `∀ k : ℕ, derivWithin (z k) (Ici 0) 0 = v` cannot hold. -/
theorem initial_simplest_zero_velocity_ne {v ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {z : ℕ → ℝ → ℝ}
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = t * v + sin (ω₀ * t)) :
    derivWithin (z 0) (Ici 0) 0 = v + ω₀ ∧
      derivWithin (z 0) (Ici 0) 0 ≠ v ∧
      ¬ (∀ k : ℕ, derivWithin (z k) (Ici 0) 0 = v) := by
  have hd_rhs : HasDerivWithinAt (fun t ↦ t * v + sin (ω₀ * t)) (v + ω₀) (Ici 0) 0 := by
    have h1 : HasDerivAt (fun t ↦ t * v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const v
    have h2 : HasDerivAt (fun t ↦ sin (ω₀ * t)) ω₀ 0 := by
      simpa using hasDerivAt_sin_mul ω₀ 0
    have hfn : (fun t ↦ t * v + sin (ω₀ * t)) =
        (fun t ↦ t * v) + (fun t ↦ sin (ω₀ * t)) := by ext t; simp
    rw [hfn]
    exact (h1.add h2).hasDerivWithinAt
  have hd_z0 : HasDerivWithinAt (z 0) (v + ω₀) (Ici 0) 0 :=
    hd_rhs.congr (fun t ht ↦ hz₀ t ht) (hz₀ 0 le_rfl)
  have hval : derivWithin (z 0) (Ici 0) 0 = v + ω₀ :=
    hd_z0.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  have hne : derivWithin (z 0) (Ici 0) 0 ≠ v := by
    rw [hval]
    intro heq
    exact hω₀ (by linarith)
  exact ⟨hval, hne, fun hall ↦ hne (hall 0)⟩

end Papers.arxiv_1512_08185
