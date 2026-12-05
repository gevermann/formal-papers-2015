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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Notation
import Papers.arxiv_1512_08185.ODE
import Papers.arxiv_1512_08185.Spectrum
import Papers.arxiv_1512_08185.ResolventContour
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flow Density, Uniform Finite-Time Bounds, and Random Leader Mean Velocity

This module formalizes the evolution of the asymptotic inverse flow density (mean car spacing)
for the deterministic one-way road traffic system across all positive damping and stiffness
parameters `α > 0, ω > 0`, the smooth uniform-in-particle finite-time bound for the auxiliary
chain obtained via contour integration of the operator resolvent, the asymptotic convergence to
the stationary flow current, and the convergence of mean particle velocities under a random
leader trajectory with constant mean velocity. Everything in this module relies solely on
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1512_08185.lemma_uniform_bound`: existence of a smooth (`C^∞`) majorant `c(t)`
  uniformly bounding `|x_k(t)| ≤ c(t)` for all `k ≥ 1` and `t ≥ 0` when initial data are
  uniformly bounded and `x_0` is continuous on `[0, ∞)`.
- `Papers.arxiv_1512_08185.meanLength_eq_sum_spacingDeviation`,
  `Papers.arxiv_1512_08185.meanLength_ode`,
  `Papers.arxiv_1512_08185.meanLength_duhamel`: finite-chain spacing representation, exact
  second-order linear ODE, and iterated-integral Duhamel representation for `L_N(t)`.
- `Papers.arxiv_1512_08185.th_dens`: existence and explicit relaxation formula
  `L(t) = L(0) + (1 / α) (1 - e^{-α t}) L'(0)` for the asymptotic mean length
  `lim_{N → ∞} L_N(t)`.
- `Papers.arxiv_1512_08185.th_dens_const_of_bounded_vel`: time-invariance `L(t) = L(0)` and
  vanishing initial derivative `lim_{N → ∞} L_N'(0) = 0` when initial particle velocities are
  uniformly bounded.
- `Papers.arxiv_1512_08185.stationary_flow_current`,
  `Papers.arxiv_1512_08185.tendsto_stationary_flow_current`: explicit stationary flow current
  `v a⁻¹ = ω^2 v / (ω^2 d + α v)` and per-particle convergence to it under constant-velocity
  leader motion.
- `Papers.arxiv_1512_08185.remark_finite_dim_random_leader`: convergence of the expected
  velocity of every particle to the leader's constant mean velocity under a random leader
  process with bounded smooth trajectories.

## Source correspondence

Corresponds to Section 2.1 (the random-leader observation in Remark 1 on lines 295–300, Theorem 4
on lines 420–435, and the bounded-velocity and stationary-current observations on lines 437–446)
and Section 3.5 (Equations (38)–(39) and Lemma 4 on lines 934–988) of `arXiv:1512.08185v1`
(`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ProbabilityTheory

/-! ### Smooth majorant and 1D calculus helpers on `[0, ∞)` -/

/-- Any real function continuous on `[0, ∞)` is dominated on `[0, ∞)` by a globally smooth
(`C^∞`) function on `ℝ`. -/
private lemma exists_contDiff_top_ge_of_continuousOn {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) :
    ∃ c : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) c ∧ ∀ t, 0 ≤ t → h t ≤ c t := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let M : ℕ → ℝ := fun n ↦ max 0 (sSup (h '' Icc 0 ((n : ℝ) + 1)))
  let c : ℝ → ℝ := fun t ↦ ∑' n : ℕ, M n * φ (t - (n : ℝ))
  have hM_nonneg : ∀ n : ℕ, 0 ≤ M n := fun n ↦ le_max_left _ _
  have hM_ge : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) ((n : ℝ) + 1) → h t ≤ M n := by
    intro n t ht
    have hcomp : IsCompact (h '' Icc (0 : ℝ) ((n : ℝ) + 1)) :=
      isCompact_Icc.image_of_continuousOn (hh.mono Icc_subset_Ici_self)
    exact le_trans (le_csSup hcomp.bddAbove (mem_image_of_mem h ht)) (le_max_right _ _)
  have hc_eq_sum : ∀ {x t : ℝ}, t ∈ Ioo (x - 1) (x + 1) →
      c t = ∑ n ∈ Finset.range (Nat.ceil (|x| + 3) + 1), M n * φ (t - (n : ℝ)) := by
    intro x t ht
    refine tsum_eq_sum fun n hn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hn
    have hcast : (Nat.ceil (|x| + 3) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hceil : |x| + 3 ≤ (Nat.ceil (|x| + 3) : ℝ) := Nat.le_ceil _
    have htx : t < |x| + 1 := by linarith [ht.2, le_abs_self x]
    have hdist : (2 : ℝ) ≤ dist (t - (n : ℝ)) 0 := by
      rw [Real.dist_eq, sub_zero, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hφ0 : φ (t - (n : ℝ)) = 0 := φ.zero_of_le_dist hdist
    rw [hφ0, mul_zero]
  refine ⟨c, contDiff_iff_contDiffAt.mpr fun x ↦ ?_, fun t ht ↦ ?_⟩
  · let K := Nat.ceil (|x| + 3) + 1
    have hfin : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ ∑ n ∈ Finset.range K, M n * φ (t - (n : ℝ))) :=
      ContDiff.sum fun n _ ↦ contDiff_const.mul
        (φ.contDiff.comp (contDiff_id.sub contDiff_const))
    have hev : c =ᶠ[𝓝 x] (fun t ↦ ∑ n ∈ Finset.range K, M n * φ (t - (n : ℝ))) := by
      filter_upwards [Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)]
        with t ht using hc_eq_sum ht
    exact hfin.contDiffAt.congr_of_eventuallyEq hev
  · let n := Nat.floor t
    let K := Nat.ceil (|t| + 3) + 1
    have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
    have htn : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hn_mem : n ∈ Finset.range K := by
      rw [Finset.mem_range]
      have h1 : (n : ℝ) < (K : ℝ) := by
        have hceil : |t| + 3 ≤ (Nat.ceil (|t| + 3) : ℝ) := Nat.le_ceil _
        dsimp only [K]
        push_cast
        linarith [le_abs_self t]
      exact_mod_cast h1
    have hφ1 : φ (t - (n : ℝ)) = 1 := by
      refine φ.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hnt)]
      dsimp only [φ]
      linarith
    have hct : c t = ∑ k ∈ Finset.range K, M k * φ (t - (k : ℝ)) :=
      hc_eq_sum (x := t) ⟨by linarith, by linarith⟩
    rw [hct]
    calc h t ≤ M n := hM_ge n ⟨ht, htn.le⟩
      _ = M n * φ (t - (n : ℝ)) := by rw [hφ1, mul_one]
      _ ≤ ∑ k ∈ Finset.range K, M k * φ (t - (k : ℝ)) :=
          Finset.single_le_sum (f := fun k ↦ M k * φ (t - (k : ℝ)))
            (fun k _ ↦ mul_nonneg (hM_nonneg k) (φ.nonneg' _)) hn_mem

private lemma sum_half_pow_le_two (k : ℕ) :
    ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq k]
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
  linarith

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Ici 0) := by
  let gExt : ℝ → ℝ := fun s ↦ g (max 0 s)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left 0 s
  have hprim : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, gExt s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hgExt.intervalIntegrable a b) 0
  refine hprim.continuousOn.congr fun t ht ↦ ?_
  refine integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  simp [gExt, max_eq_right hs.1]

private lemma integral_eq_sub_of_hasDerivWithinAt_Ici {g g' : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ x → HasDerivWithinAt g (g' x) (Ici 0) x)
    (hg' : ContinuousOn g' (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, g' s = g t - g 0 := by
  have hcont : ContinuousOn g (Icc 0 t) :=
    fun x hx ↦ (hg x hx.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hint : IntervalIntegrable g' volume 0 t :=
    (hg'.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  exact integral_eq_sub_of_hasDeriv_right_of_le ht hcont
    (fun x hx ↦ (hg x hx.1.le).mono fun y hy ↦ (lt_trans hx.1 hy).le) hint

private lemma integral_exp_mul_Ici {α : ℝ} (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (α * s) = (Real.exp (α * t) - 1) / α := by
  have hderiv : ∀ x, 0 ≤ x →
      HasDerivWithinAt (fun s ↦ Real.exp (α * s) / α) (Real.exp (α * x)) (Ici 0) x := by
    intro x _
    have h1 : HasDerivAt (fun s ↦ α * s) α x := by
      simpa using (hasDerivAt_id x).const_mul α
    have h2 := h1.exp.div_const α
    have hval : Real.exp (α * x) * α / α = Real.exp (α * x) := mul_div_cancel_right₀ _ hα
    exact (h2.congr_deriv hval).hasDerivWithinAt
  have hcont : ContinuousOn (fun s ↦ Real.exp (α * s)) (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  rw [integral_eq_sub_of_hasDerivWithinAt_Ici hderiv hcont ht]
  simp [sub_div]

private lemma damped_first_order_duhamel {α : ℝ} (hα : 0 < α) {u f : ℝ → ℝ}
    (hu1 : ∀ s, 0 ≤ s → HasDerivWithinAt u (derivWithin u (Ici 0) s) (Ici 0) s)
    (hu2 : ∀ s, 0 ≤ s → HasDerivWithinAt (derivWithin u (Ici 0))
      (f s - α * derivWithin u (Ici 0) s) (Ici 0) s)
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    u t = u 0 + (1 / α) * (1 - Real.exp (-α * t)) * derivWithin u (Ici 0) 0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ∫ r in (0 : ℝ)..s, f r := by
  let w : ℝ → ℝ := fun s ↦ derivWithin u (Ici 0) s + α * u s
  have hw_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt w (f s) (Ici 0) s := by
    intro s hs
    have hd := (hu2 s hs).add ((hu1 s hs).const_mul α)
    exact hd.congr_deriv (by ring)
  have hw_eq : ∀ s, 0 ≤ s → w s = w 0 + ∫ r in (0 : ℝ)..s, f r := by
    intro s hs
    have hint := integral_eq_sub_of_hasDerivWithinAt_Ici hw_deriv hf hs
    linarith
  let h : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, f r
  have hh_cont : ContinuousOn h (Ici 0) := continuousOn_primitive_Ici hf
  let W : ℝ → ℝ := fun s ↦ Real.exp (α * s) * u s
  have hW_deriv : ∀ s, 0 ≤ s →
      HasDerivWithinAt W (Real.exp (α * s) * w 0 + Real.exp (α * s) * h s) (Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (α * r))
        (Real.exp (α * s) * α) (Ici 0) s := by
      have h1 : HasDerivAt (fun r ↦ α * r) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      exact h1.exp.hasDerivWithinAt
    have hmul := hexp.mul (hu1 s hs)
    have hval : (Real.exp (α * s) * α) * u s + Real.exp (α * s) * derivWithin u (Ici 0) s =
        Real.exp (α * s) * w s := by
      dsimp only [w]; ring
    have hd := hmul.congr_deriv hval
    rw [hw_eq s hs, mul_add] at hd
    exact hd
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (α * s)) (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hrhs_cont : ContinuousOn
      (fun s ↦ Real.exp (α * s) * w 0 + Real.exp (α * s) * h s) (Ici 0) :=
    (hexp_cont.mul continuousOn_const).add (hexp_cont.mul hh_cont)
  have hW_int := integral_eq_sub_of_hasDerivWithinAt_Ici hW_deriv hrhs_cont ht
  have hint1 : IntervalIntegrable (fun s ↦ Real.exp (α * s) * w 0) volume 0 t :=
    ((hexp_cont.mul continuousOn_const).mono
      (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ Real.exp (α * s) * h s) volume 0 t :=
    ((hexp_cont.mul hh_cont).mono
      (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    integral_exp_mul_Ici hα.ne' ht] at hW_int
  have hW0 : W 0 = u 0 := by simp [W]
  rw [hW0] at hW_int
  have hexp_cancel : Real.exp (-α * t) * W t = u t := by
    dsimp only [W]
    rw [← mul_assoc, ← Real.exp_add]
    have hz : -α * t + α * t = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  have hmul_eq := congrArg (Real.exp (-α * t) * ·) hW_int
  have hconv_eq : Real.exp (-α * t) * (∫ s in (0 : ℝ)..t, Real.exp (α * s) * h s) =
      ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * h s := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 1
    ring
  have hhom_eq : Real.exp (-α * t) * (u 0 + (Real.exp (α * t) - 1) / α * w 0) =
      u 0 + (1 / α) * (1 - Real.exp (-α * t)) * derivWithin u (Ici 0) 0 := by
    dsimp only [w]
    have hexp_prod : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add]
      have hz : -α * t + α * t = 0 := by ring
      rw [hz, Real.exp_zero]
    rw [neg_mul] at hexp_prod ⊢
    field_simp [hα.ne']
    linear_combination (α * u 0 + derivWithin u (Ici 0) 0) * hexp_prod
  linarith [hmul_eq, hexp_cancel, hconv_eq, hhom_eq]

/-! ### Uniform finite-time bound for the auxiliary chain -/

/-- Uniform-in-particle smooth finite-time majorant for any solution of the auxiliary system
`IsAuxiliarySolution α ω x` with continuous leader forcing `x_0` and uniformly bounded initial
values and initial velocities across `k ≥ 1`. -/
theorem lemma_uniform_bound {α ω A C : ℝ} {x : ℕ → ℝ → ℝ}
    (hx : IsAuxiliarySolution α ω x) (hx₀ : ContinuousOn (x 0) (Ici 0))
    (hA : ∀ k, 1 ≤ k → |x k 0| ≤ A)
    (hC : ∀ k, 1 ≤ k → |derivWithin (x k) (Ici 0) 0| ≤ C) :
    ∃ c : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) c ∧ ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → |x k t| ≤ c t := by
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 1 le_rfl)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 1 le_rfl)
  let R : ℝ := |α| + 2 * |ω| + 2
  have hR_ge2 : 2 ≤ R := by dsimp [R]; linarith [abs_nonneg α, abs_nonneg ω]
  have hR_pos : 0 < R := by linarith
  have hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R := by
    intro z hz
    refine roots_lt_radius ?_ hz
    dsimp [R]
    linarith [abs_nonneg ω]
  have hP_ge : ∀ {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) R →
      2 * ω ^ 2 + 4 ≤ ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖ := by
    intro z hz
    have hnorm : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have htri : ‖z ^ 2‖ ≤
        ‖z ^ 2 + ((α : ℂ) * z + (ω ^ 2 : ℂ))‖ + ‖(α : ℂ) * z + (ω ^ 2 : ℂ)‖ := by
      have heq : z ^ 2 = (z ^ 2 + ((α : ℂ) * z + (ω ^ 2 : ℂ))) -
          ((α : ℂ) * z + (ω ^ 2 : ℂ)) := by ring
      exact (congrArg norm heq).trans_le (norm_sub_le _ _)
    rw [← add_assoc] at htri
    have h1 : ‖z ^ 2‖ = R ^ 2 := by rw [norm_pow, hnorm]
    have h2 : ‖(α : ℂ) * z + (ω ^ 2 : ℂ)‖ ≤ |α| * R + ω ^ 2 := by
      calc ‖(α : ℂ) * z + (ω ^ 2 : ℂ)‖
          ≤ ‖(α : ℂ) * z‖ + ‖(ω ^ 2 : ℂ)‖ := norm_add_le _ _
        _ = |α| * R + ω ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm, norm_pow,
              Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h3 : 2 * ω ^ 2 + 4 ≤ R ^ 2 - (|α| * R + ω ^ 2) := by
      dsimp only [R]
      have hsq : |ω| ^ 2 = ω ^ 2 := sq_abs ω
      nlinarith [abs_nonneg α, abs_nonneg ω]
    linarith
  have hphi_le : ∀ {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) R → ‖resolventPhi α ω z‖ ≤ 1 / 2 := by
    intro z hz
    have hP := hP_ge hz
    rw [resolventPhi_def, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc ω ^ 2 / ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖
        ≤ ω ^ 2 / (2 * ω ^ 2 + 4) :=
          div_le_div_of_nonneg_left (sq_nonneg ω) (by positivity) hP
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  let M_init : ℝ := (|α| + R) * A + C
  have hM_nn : 0 ≤ M_init := by dsimp [M_init]; positivity
  let h : ℝ → ℝ := fun t ↦
    2 * R * M_init * Real.exp (R * t) +
      ω ^ 2 * R * Real.exp (R * t) * ∫ s in (0 : ℝ)..t, |x 0 s|
  have hh_cont : ContinuousOn h (Ici 0) := by
    have hexp : ContinuousOn (fun t ↦ Real.exp (R * t)) (Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact (continuousOn_const.mul hexp).add
      ((continuousOn_const.mul hexp).mul (continuousOn_primitive_Ici hx₀.abs))
  obtain ⟨c, hc_smooth, hc_ge⟩ := exists_contDiff_top_ge_of_continuousOn hh_cont
  refine ⟨c, hc_smooth, fun k hk t ht ↦ le_trans ?_ (hc_ge t ht)⟩
  have hrep := isAuxiliarySolution_eq_contour hR_pos hroots hx hx₀ hk ht
  have hx_norm : |x k t| = ‖((x k t : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hx_norm, hrep]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [auxContourLinear_apply, neg_mul, norm_neg, Finset.mul_sum]
    have hterm_le : ∀ j ∈ Finset.range k,
        ‖(1 / (2 * Real.pi * Complex.I)) *
          ∮ z in C((0 : ℂ), R),
            resolventPhi α ω z ^ j *
              resolventTermInit α ω z (x (k - j) 0) (derivWithin (x (k - j)) (Ici 0) 0) *
              Complex.exp ((t : ℂ) * z)‖ ≤
          ((1 / 2 : ℝ) ^ j) * (R * M_init * Real.exp (R * t)) := by
      intro j hj
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hkj : 1 ≤ k - j := by omega
      have hsmul : (1 / (2 * Real.pi * Complex.I)) *
          (∮ z in C((0 : ℂ), R),
            resolventPhi α ω z ^ j *
              resolventTermInit α ω z (x (k - j) 0) (derivWithin (x (k - j)) (Ici 0) 0) *
              Complex.exp ((t : ℂ) * z)) =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          (∮ z in C((0 : ℂ), R),
            resolventPhi α ω z ^ j *
              resolventTermInit α ω z (x (k - j) 0) (derivWithin (x (k - j)) (Ici 0) 0) *
              Complex.exp ((t : ℂ) * z)) := by simp [one_div]
      rw [hsmul]
      refine le_trans (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
        (C := ((1 / 2 : ℝ) ^ j) * M_init * Real.exp (R * t)) hR_pos.le fun z hz ↦ ?_) ?_
      · have hnorm : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have hP1 : 1 ≤ ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖ := by
          linarith [hP_ge hz, sq_nonneg ω]
        have hphi_pow : ‖resolventPhi α ω z ^ j‖ ≤ (1 / 2 : ℝ) ^ j := by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hphi_le hz) j
        have hinit_le : ‖resolventTermInit α ω z (x (k - j) 0)
            (derivWithin (x (k - j)) (Ici 0) 0)‖ ≤ M_init := by
          set q_kj : ℝ := x (k - j) 0
          set v_kj : ℝ := derivWithin (x (k - j)) (Ici 0) 0
          rw [resolventTermInit_apply, norm_div, norm_neg]
          have hnum : ‖((α : ℂ) + z) * (q_kj : ℂ) + (v_kj : ℂ)‖ ≤ M_init := by
            calc ‖((α : ℂ) + z) * (q_kj : ℂ) + (v_kj : ℂ)‖
                ≤ ‖((α : ℂ) + z) * (q_kj : ℂ)‖ + ‖(v_kj : ℂ)‖ := norm_add_le _ _
              _ ≤ (‖(α : ℂ)‖ + ‖z‖) * ‖(q_kj : ℂ)‖ + ‖(v_kj : ℂ)‖ := by
                  rw [norm_mul]
                  gcongr
                  exact norm_add_le _ _
              _ = (|α| + R) * |q_kj| + |v_kj| := by
                  simp [Complex.norm_real, Real.norm_eq_abs, hnorm]
              _ ≤ (|α| + R) * A + C := by
                  gcongr
                  · exact hA (k - j) hkj
                  · exact hC (k - j) hkj
          calc ‖((α : ℂ) + z) * (q_kj : ℂ) + (v_kj : ℂ)‖ /
                ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖
              ≤ M_init / 1 := div_le_div₀ hM_nn hnum zero_lt_one hP1
            _ = M_init := div_one _
        have hexp_le : ‖Complex.exp ((t : ℂ) * z)‖ ≤ Real.exp (R * t) := by
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            mul_comm]
          exact mul_le_mul_of_nonneg_right (( Complex.re_le_norm z).trans_eq hnorm) ht
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hphi_pow hinit_le (norm_nonneg _) (by positivity))
          hexp_le (norm_nonneg _) (by positivity)
      · exact le_of_eq (by ring)
    calc ‖∑ j ∈ Finset.range k, (1 / (2 * Real.pi * Complex.I)) *
            ∮ z in C((0 : ℂ), R),
              resolventPhi α ω z ^ j *
                resolventTermInit α ω z (x (k - j) 0) (derivWithin (x (k - j)) (Ici 0) 0) *
                Complex.exp ((t : ℂ) * z)‖
        ≤ ∑ j ∈ Finset.range k,
            ‖(1 / (2 * Real.pi * Complex.I)) *
              ∮ z in C((0 : ℂ), R),
                resolventPhi α ω z ^ j *
                  resolventTermInit α ω z (x (k - j) 0) (derivWithin (x (k - j)) (Ici 0) 0) *
                  Complex.exp ((t : ℂ) * z)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ j) * (R * M_init * Real.exp (R * t)) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ j)) * (R * M_init * Real.exp (R * t)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (R * M_init * Real.exp (R * t)) :=
          mul_le_mul_of_nonneg_right (sum_half_pow_le_two k) (by positivity)
      _ = 2 * R * M_init * Real.exp (R * t) := by ring
  · have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, |x 0 s| :=
      integral_nonneg ht fun s _ ↦ abs_nonneg _
    have hsmul : auxContourForcing α ω R (x 0) k t =
        (ω ^ 2 : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C((0 : ℂ), R),
            (resolventPhi α ω z ^ (k - 1) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))) *
              laplaceForcing (x 0) t z) := by
      rw [auxContourForcing_apply, div_eq_mul_inv, mul_assoc]
      simp
    rw [hsmul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcirc : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C((0 : ℂ), R),
          (resolventPhi α ω z ^ (k - 1) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))) *
            laplaceForcing (x 0) t z‖ ≤
        R * (Real.exp (R * t) * ∫ s in (0 : ℝ)..t, |x 0 s|) := by
      refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le
        fun z hz ↦ ?_
      have hnorm : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
      have hP1 : 1 ≤ ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖ := by
        linarith [hP_ge hz, sq_nonneg ω]
      have hphi_pow1 : ‖resolventPhi α ω z ^ (k - 1)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (le_trans (hphi_le hz) (by norm_num))
      have hquot_le :
          ‖resolventPhi α ω z ^ (k - 1) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))‖ ≤ 1 := by
        rw [norm_div]
        simpa using div_le_div₀ zero_le_one hphi_pow1 zero_lt_one hP1
      have hmax_le : max 0 z.re ≤ R :=
        max_le hR_pos.le ((Complex.re_le_norm z).trans_eq hnorm)
      have hlap_le : ‖laplaceForcing (x 0) t z‖ ≤
          Real.exp (R * t) * ∫ s in (0 : ℝ)..t, |x 0 s| := by
        refine le_trans (norm_laplaceForcing_le ht hx₀ z) ?_
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmax_le ht)) hint_nn
      rw [norm_mul]
      simpa using mul_le_mul hquot_le hlap_le (norm_nonneg _) zero_le_one
    calc ω ^ 2 * ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ •
            ∮ z in C((0 : ℂ), R),
              (resolventPhi α ω z ^ (k - 1) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))) *
                laplaceForcing (x 0) t z‖
        ≤ ω ^ 2 * (R * (Real.exp (R * t) * ∫ s in (0 : ℝ)..t, |x 0 s|)) :=
          mul_le_mul_of_nonneg_left hcirc (sq_nonneg ω)
      _ = ω ^ 2 * R * Real.exp (R * t) * ∫ s in (0 : ℝ)..t, |x 0 s| := by ring

/-! ### Finite-chain mean length ODE and asymptotic inverse density -/

/-- Finite-chain mean length `L_N(t) = (z_0(t) - z_N(t)) / N` expressed as the average of the
first `N` spacing deviations plus `d`. -/
theorem meanLength_eq_sum_spacingDeviation (z : ℕ → ℝ → ℝ) (d : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (t : ℝ) :
    meanLength z N t = (∑ k ∈ Finset.Icc 1 N, (spacing z k t - d)) / (N : ℝ) + d := by
  have htel : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 m, (spacing z k t - d) = z 0 t - z m t - (m : ℝ) * d := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih, spacing_apply]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanLength_apply, htel N]
  field_simp [hN_ne]
  ring

private lemma hasDerivWithinAt_meanLength_at {α ω d : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t)
    (hz₀ : HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) t) (Ici 0) t) :
    HasDerivWithinAt (meanLength z N)
      ((derivWithin (z 0) (Ici 0) t - derivWithin (z N) (Ici 0) t) / (N : ℝ)) (Ici 0) t := by
  have hd := (hz₀.sub (isTrafficSolution_def.mp hz N hN t ht).1).div_const (N : ℝ)
  exact hd.congr (fun s _ ↦ meanLength_apply z N s) (meanLength_apply z N t)

private lemma derivWithin_meanLength_at {α ω d : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t)
    (hz₀ : HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) t) (Ici 0) t) :
    derivWithin (meanLength z N) (Ici 0) t =
      (derivWithin (z 0) (Ici 0) t - derivWithin (z N) (Ici 0) t) / (N : ℝ) :=
  (hasDerivWithinAt_meanLength_at hz hN ht hz₀).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma hasDerivWithinAt_second_meanLength {α ω d : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) (hz₀ : IsC2OnIci (z 0)) (hω : ω ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (derivWithin (meanLength z N) (Ici 0))
      (ω ^ 2 *
          (((derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
              α * derivWithin (z 0) (Ici 0) t) / ω ^ 2) -
            (spacing z N t - d)) / (N : ℝ) -
        α * derivWithin (meanLength z N) (Ici 0) t) (Ici 0) t := by
  have hz₀' := isC2OnIci_def.mp hz₀
  have hd_eq : EqOn (derivWithin (meanLength z N) (Ici 0))
      (fun s ↦ (derivWithin (z 0) (Ici 0) s - derivWithin (z N) (Ici 0) s) / (N : ℝ))
      (Ici 0) :=
    fun s hs ↦ derivWithin_meanLength_at hz hN hs (hz₀'.1 s hs)
  have hd_raw :=
    ((hz₀'.2.1 t ht).sub (isTrafficSolution_def.mp hz N hN t ht).2).div_const (N : ℝ)
  have hd_congr := hd_raw.congr hd_eq (hd_eq ht)
  refine hd_congr.congr_deriv ?_
  rw [hd_eq ht, spacing_apply]
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hω2, hN_ne]
  ring

/-- Second-order linear differential equation satisfied by the finite-chain mean length
`L_N(t)` on `[0, ∞)` when `z_0` is twice continuously differentiable on `[0, ∞)`. -/
theorem meanLength_ode {α ω d : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) (hz₀ : IsC2OnIci (z 0)) (hω : ω ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (derivWithin (meanLength z N) (Ici 0)) (Ici 0) t +
        α * derivWithin (meanLength z N) (Ici 0) t =
      ω ^ 2 *
        (((derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
            α * derivWithin (z 0) (Ici 0) t) / ω ^ 2) -
          (spacing z N t - d)) / (N : ℝ) := by
  have hd := (hasDerivWithinAt_second_meanLength hz hz₀ hω hN ht).derivWithin
    (uniqueDiffOn_Ici 0 t ht)
  linarith

/-- Iterated-integral Duhamel representation for the finite-chain mean length `L_N(t)` when
`α > 0`, `ω ≠ 0`, and `z_0` is twice continuously differentiable on `[0, ∞)`. -/
theorem meanLength_duhamel {α ω d : ℝ} (hα : 0 < α) (hω : ω ≠ 0) {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) (hz₀ : IsC2OnIci (z 0))
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    meanLength z N t =
      meanLength z N 0 +
        (1 / α) * (1 - Real.exp (-α * t)) * derivWithin (meanLength z N) (Ici 0) 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
          ∫ r in (0 : ℝ)..s,
            ω ^ 2 *
              (((derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) r +
                  α * derivWithin (z 0) (Ici 0) r) / ω ^ 2) -
                (spacing z N r - d)) / (N : ℝ) := by
  have hz₀' := isC2OnIci_def.mp hz₀
  have hz_sol := isTrafficSolution_iff_isSecondOrderSol.mp hz
  have hz_cont : ∀ k : ℕ, ContinuousOn (z k) (Ici 0) := fun k ↦ by
    cases k with
    | zero => exact hz₀.continuousOn
    | succ m => exact (hz_sol (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).continuousOn
  have hsp_cont : ContinuousOn (fun r ↦ spacing z N r - d) (Ici 0) := by
    have hfun : (fun r ↦ spacing z N r - d) = fun r ↦ z (N - 1) r - z N r - d := by
      ext r; simp [spacing_apply]
    rw [hfun]
    exact ((hz_cont (N - 1)).sub (hz_cont N)).sub continuousOn_const
  have hf_cont : ContinuousOn
      (fun r ↦ ω ^ 2 *
        (((derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) r +
            α * derivWithin (z 0) (Ici 0) r) / ω ^ 2) -
          (spacing z N r - d)) / (N : ℝ)) (Ici 0) :=
    ((continuousOn_const.mul
      (((hz₀'.2.2.add (continuousOn_const.mul hz₀.continuousOn_derivWithin)).div_const
        (ω ^ 2)).sub hsp_cont)).div_const (N : ℝ))
  refine damped_first_order_duhamel hα
    (fun s hs ↦ ?_) (fun s hs ↦ hasDerivWithinAt_second_meanLength hz hz₀ hω hN hs) hf_cont ht
  rw [derivWithin_meanLength_at hz hN hs (hz₀'.1 s hs)]
  exact hasDerivWithinAt_meanLength_at hz hN hs (hz₀'.1 s hs)

private lemma isAuxiliarySolution_shiftedSpacing {α ω d : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) :
    IsAuxiliarySolution α ω (fun m t ↦ spacing z (m + 1) t - d) := by
  refine isAuxiliarySolution_def.mpr fun m hm ↦ isSecondOrderSol_def.mpr fun t ht ↦ ?_
  have hz' := isTrafficSolution_def.mp hz
  have hm1 : 1 ≤ m + 1 := by omega
  have hfun : (fun s ↦ spacing z (m + 1) s - d) = fun s ↦ z m s - z (m + 1) s - d := by
    ext s; simp [spacing_apply]
  rw [hfun]
  have hd_eq : EqOn (derivWithin (fun s ↦ z m s - z (m + 1) s - d) (Ici 0))
      (fun s ↦ derivWithin (z m) (Ici 0) s - derivWithin (z (m + 1)) (Ici 0) s) (Ici 0) := by
    intro s hs
    exact (((hz' m hm s hs).1.sub (hz' (m + 1) hm1 s hs).1).sub_const d).derivWithin
      (uniqueDiffOn_Ici 0 s hs)
  refine ⟨?_, ?_⟩
  · rw [hd_eq ht]
    exact ((hz' m hm t ht).1.sub (hz' (m + 1) hm1 t ht).1).sub_const d
  · have h2 := ((hz' m hm t ht).2.sub (hz' (m + 1) hm1 t ht).2).congr hd_eq (hd_eq ht)
    refine h2.congr_deriv ?_
    rw [hd_eq ht]
    have hsub : m - 1 + 1 = m := by omega
    simp only [spacing_apply, hsub, Nat.add_sub_cancel]
    ring

/-- Asymptotic inverse flow density theorem: for any `α > 0` and `ω > 0`, if initial spacings
and initial relative velocities are uniformly bounded across `k ≥ 1` and the initial mean
length `L_N(0)` and its initial derivative `L_N'(0)` converge to `L₀` and `dL₀` as `N → ∞`,
then for every `t ≥ 0` the limit `lim_{N → ∞} L_N(t)` exists and equals
`L₀ + (1 / α) (1 - e^{-α t}) dL₀`. -/
theorem th_dens {α ω d θ β L₀ dL₀ : ℝ} {z : ℕ → ℝ → ℝ}
    (hα : 0 < α) (hω : 0 < ω)
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : ContinuousOn (z 0) (Ici 0))
    (hz₀_deriv : HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) 0) (Ici 0) 0)
    (hr_init : ∀ k, 1 ≤ k → (1 - θ) * d ≤ spacing z k 0 ∧ spacing z k 0 ≤ (1 + θ) * d)
    (hv_init : ∀ k, 1 ≤ k →
      |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ β)
    (hL0 : Tendsto (fun N : ℕ ↦ meanLength z N 0) atTop (𝓝 L₀))
    (hdL0 : Tendsto (fun N : ℕ ↦ derivWithin (meanLength z N) (Ici 0) 0) atTop (𝓝 dL₀))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ meanLength z N t) atTop
      (𝓝 (L₀ + (1 / α) * (1 - Real.exp (-α * t)) * dL₀)) := by
  have hz' := isTrafficSolution_def.mp hz
  have hz_sol := isTrafficSolution_iff_isSecondOrderSol.mp hz
  have hz_cont : ∀ k : ℕ, ContinuousOn (z k) (Ici 0) := fun k ↦ by
    cases k with
    | zero => exact hz₀
    | succ m => exact (hz_sol (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).continuousOn
  let y : ℕ → ℝ → ℝ := fun m s ↦ spacing z (m + 1) s - d
  have hy : IsAuxiliarySolution α ω y := isAuxiliarySolution_shiftedSpacing hz
  have hy0_cont : ContinuousOn (y 0) (Ici 0) := by
    have hfun : y 0 = fun s ↦ z 0 s - z 1 s - d := by ext s; simp [y, spacing_apply]
    rw [hfun]
    exact (hz₀.sub (hz_cont 1)).sub continuousOn_const
  have hyA : ∀ m, 1 ≤ m → |y m 0| ≤ θ * d := by
    intro m _
    dsimp only [y]
    have hr := hr_init (m + 1) (by omega)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hyC : ∀ m, 1 ≤ m → |derivWithin (y m) (Ici 0) 0| ≤ β := by
    intro m hm
    have hfun : y m = fun s ↦ z m s - z (m + 1) s - d := by ext s; simp [y, spacing_apply]
    have hd : HasDerivWithinAt (y m)
        (derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0) (Ici 0) 0 := by
      rw [hfun]
      exact (((hz' m hm 0 le_rfl).1.sub (hz' (m + 1) (by omega) 0 le_rfl).1).sub_const d)
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
    simpa using hv_init (m + 1) (by omega)
  obtain ⟨c, hc_smooth, hc_bound⟩ := lemma_uniform_bound hy hy0_cont hyA hyC
  have hc_cont : ContinuousOn c (Ici 0) := hc_smooth.continuous.continuousOn
  let K_int : ℝ :=
    ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ∫ r in (0 : ℝ)..s, ω ^ 2 * |c r|
  let C0 : ℝ := z 0 t - z 0 0 - (1 / α) * (1 - Real.exp (-α * t)) * derivWithin (z 0) (Ici 0) 0
  let rem : ℕ → ℝ := fun N ↦
    meanLength z N t -
      (meanLength z N 0 + (1 / α) * (1 - Real.exp (-α * t)) *
        derivWithin (meanLength z N) (Ici 0) 0)
  have hrem_tendsto : Tendsto rem atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (|C0| + K_int) / (N : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hinv
    refine eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hfN_cont : ContinuousOn (fun r ↦ ω ^ 2 * (spacing z N r - d)) (Ici 0) := by
      have hfun : (fun r ↦ ω ^ 2 * (spacing z N r - d)) =
          fun r ↦ ω ^ 2 * (z (N - 1) r - z N r - d) := by
        ext r; simp [spacing_apply]
      rw [hfun]
      exact continuousOn_const.mul (((hz_cont (N - 1)).sub (hz_cont N)).sub continuousOn_const)
    have hzN_eq : z N t =
        z N 0 + (1 / α) * (1 - Real.exp (-α * t)) * derivWithin (z N) (Ici 0) 0 +
          ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
            ∫ r in (0 : ℝ)..s, ω ^ 2 * (spacing z N r - d) := by
      refine damped_first_order_duhamel hα (fun s hs ↦ (hz' N hN1 s hs).1) (fun s hs ↦ ?_)
        hfN_cont ht
      simpa [spacing_apply] using (hz' N hN1 s hs).2
    have hrem_eq : rem N =
        (C0 - ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
          ∫ r in (0 : ℝ)..s, ω ^ 2 * (spacing z N r - d)) / (N : ℝ) := by
      dsimp only [rem, C0]
      rw [meanLength_apply, meanLength_apply, derivWithin_meanLength_at hz hN1 le_rfl hz₀_deriv,
        hzN_eq]
      field_simp [hN_pos.ne']
      ring
    have hint_le : |∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
          ∫ r in (0 : ℝ)..s, ω ^ 2 * (spacing z N r - d)| ≤ K_int := by
      have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-α * (t - s))) (Ici 0) :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      have hprim1_cont : ContinuousOn
          (fun s ↦ ∫ r in (0 : ℝ)..s, ω ^ 2 * (spacing z N r - d)) (Ici 0) :=
        continuousOn_primitive_Ici hfN_cont
      have hprim2_cont : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, ω ^ 2 * |c r|) (Ici 0) :=
        continuousOn_primitive_Ici (continuousOn_const.mul hc_cont.abs)
      have hint_lhs : IntervalIntegrable
          (fun s ↦ |Real.exp (-α * (t - s)) *
            ∫ r in (0 : ℝ)..s, ω ^ 2 * (spacing z N r - d)|) volume 0 t :=
        (((hexp_cont.mul hprim1_cont).abs).mono
          (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hint_rhs : IntervalIntegrable
          (fun s ↦ Real.exp (-α * (t - s)) * ∫ r in (0 : ℝ)..s, ω ^ 2 * |c r|) volume 0 t :=
        ((hexp_cont.mul hprim2_cont).mono
          (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
      refine le_trans (abs_integral_le_integral_abs ht)
        (integral_mono_on ht hint_lhs hint_rhs fun s hs ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hinner_lhs : IntervalIntegrable
          (fun r ↦ |ω ^ 2 * (spacing z N r - d)|) volume 0 s :=
        ((hfN_cont.abs).mono
          (by rw [uIcc_of_le hs.1]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hinner_rhs : IntervalIntegrable (fun r ↦ ω ^ 2 * |c r|) volume 0 s :=
        (((continuousOn_const.mul hc_cont.abs)).mono
          (by rw [uIcc_of_le hs.1]; exact Icc_subset_Ici_self)).intervalIntegrable
      refine le_trans (abs_integral_le_integral_abs hs.1)
        (integral_mono_on hs.1 hinner_lhs hinner_rhs fun r hr ↦ ?_)
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hω)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ω)
      have hy_le := hc_bound (N - 1) (by omega) r hr.1
      have hsubN : N - 1 + 1 = N := by omega
      dsimp only [y] at hy_le
      rw [hsubN] at hy_le
      exact le_trans hy_le (le_abs_self _)
    rw [Real.norm_eq_abs, hrem_eq, abs_div, abs_of_pos hN_pos]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    exact le_trans (abs_sub _ _) (add_le_add le_rfl hint_le)
  have hmain := (hL0.add (hdL0.const_mul ((1 / α) * (1 - Real.exp (-α * t))))).add hrem_tendsto
  rw [add_zero] at hmain
  exact hmain.congr fun N ↦ by dsimp [rem]; ring

/-- Time-invariance of the asymptotic mean length when initial particle velocities are
uniformly bounded: `lim_{N → ∞} L_N'(0) = 0` and `lim_{N → ∞} L_N(t) = L₀` for all `t ≥ 0`. -/
theorem th_dens_const_of_bounded_vel {α ω d θ M L₀ : ℝ} {z : ℕ → ℝ → ℝ}
    (hα : 0 < α) (hω : 0 < ω)
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : ContinuousOn (z 0) (Ici 0))
    (hz₀_deriv : HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) 0) (Ici 0) 0)
    (hr_init : ∀ k, 1 ≤ k → (1 - θ) * d ≤ spacing z k 0 ∧ spacing z k 0 ≤ (1 + θ) * d)
    (hv_bound : ∀ k : ℕ, |derivWithin (z k) (Ici 0) 0| ≤ M)
    (hL0 : Tendsto (fun N : ℕ ↦ meanLength z N 0) atTop (𝓝 L₀)) :
    Tendsto (fun N : ℕ ↦ derivWithin (meanLength z N) (Ici 0) 0) atTop (𝓝 0) ∧
      ∀ t, 0 ≤ t → Tendsto (fun N : ℕ ↦ meanLength z N t) atTop (𝓝 L₀) := by
  have hdL0 : Tendsto (fun N : ℕ ↦ derivWithin (meanLength z N) (Ici 0) 0) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (2 * |M|) / (N : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hinv
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [Real.norm_eq_abs, derivWithin_meanLength_at hz hN le_rfl hz₀_deriv, abs_div,
      abs_of_pos hN_pos]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have h0 := le_trans (hv_bound 0) (le_abs_self M)
    have h1 := le_trans (hv_bound N) (le_abs_self M)
    calc |derivWithin (z 0) (Ici 0) 0 - derivWithin (z N) (Ici 0) 0|
        ≤ |derivWithin (z 0) (Ici 0) 0| + |derivWithin (z N) (Ici 0) 0| := abs_sub _ _
      _ ≤ 2 * |M| := by linarith
  refine ⟨hdL0, fun t ht ↦ ?_⟩
  have hv_init : ∀ k, 1 ≤ k →
      |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ 2 * M := by
    intro k _
    calc |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0|
        ≤ |derivWithin (z (k - 1)) (Ici 0) 0| + |derivWithin (z k) (Ici 0) 0| := abs_sub _ _
      _ ≤ 2 * M := by linarith [hv_bound (k - 1), hv_bound k]
  have hd := th_dens hα hω hz hz₀ hz₀_deriv hr_init hv_init hL0 hdL0 ht
  simpa using hd

/-! ### Stationary flow current -/

/-- Explicit identity for the stationary flow current `v a⁻¹ = ω^2 v / (ω^2 d + α v)`. -/
theorem stationary_flow_current {α ω d v : ℝ} (hω : ω ≠ 0)
    (hden : ω ^ 2 * d + α * v ≠ 0) :
    v * (eqSpacing α ω d v)⁻¹ = ω ^ 2 * v / (ω ^ 2 * d + α * v) := by
  rw [eqSpacing_apply, eq_div_iff hden]
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have ha_ne : d + α / ω ^ 2 * v ≠ 0 := by
    intro h0
    apply hden
    have hmul := congrArg (ω ^ 2 * ·) h0
    field_simp [hω2] at hmul
    linarith
  have hden' : d * ω ^ 2 + v * α ≠ 0 := by
    intro h0
    apply hden
    linarith
  field_simp [hω2, ha_ne, hden']

/-- Convergence of the local flow current `z_k'(t) / r_k(t)` at every particle `k ≥ 1` to the
stationary flow current `ω^2 v / (ω^2 d + α v)` as `t → ∞` when `z_0(t) = v t`. -/
theorem tendsto_stationary_flow_current {α ω d v : ℝ}
    (hα : 0 < α) (hω : 0 < ω) (hd : 0 < d) (hv : 0 ≤ v)
    {z : ℕ → ℝ → ℝ} (hz : IsTrafficSolution α ω d z)
    (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun t ↦ derivWithin (z k) (Ici 0) t / spacing z k t) atTop
      (𝓝 (ω ^ 2 * v / (ω ^ 2 * d + α * v))) := by
  have hden_pos : 0 < ω ^ 2 * d + α * v :=
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hω) hd) (mul_nonneg hα.le hv)
  have ha_pos : 0 < eqSpacing α ω d v := by
    rw [eqSpacing_apply]
    exact add_pos_of_pos_of_nonneg hd (mul_nonneg (div_nonneg hα.le (sq_nonneg ω)) hv)
  have hz₀_deriv_eq : ∀ t, 0 ≤ t →
      HasDerivWithinAt (z 0) v (Ici 0) t ∧ derivWithin (z 0) (Ici 0) t = v := by
    intro t ht
    have hlin : HasDerivWithinAt (fun s ↦ v * s) v (Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul v).hasDerivWithinAt
    have hd_z0 : HasDerivWithinAt (z 0) v (Ici 0) t :=
      hlin.congr (fun s hs ↦ hz₀ s hs) (hz₀ t ht)
    exact ⟨hd_z0, hd_z0.derivWithin (uniqueDiffOn_Ici 0 t ht)⟩
  have hu : IsAuxiliarySolution α ω (fun m t ↦ derivWithin (z m) (Ici 0) t - v) :=
    isAuxiliarySolution_velocityDeviation hz fun t ht ↦ by
      rw [(hz₀_deriv_eq t ht).2]
      exact (hz₀_deriv_eq t ht).1
  have hu_lim := auxiliarySolution_tendsto_zero hα hω hu
    (fun t ht ↦ by simp [(hz₀_deriv_eq t ht).2]) k
  have hvel_lim : Tendsto (fun t ↦ derivWithin (z k) (Ici 0) t) atTop (𝓝 v) := by
    have h := hu_lim.add_const v
    simpa using h
  have hstat := remark_finite_dim_asymptotic_stationary (v := v) hα hω hz hz₀
  have hsp_lim : Tendsto (spacing z k) atTop (𝓝 (eqSpacing α ω d v)) := by
    have hsub := ((hstat (k - 1)).sub (hstat k)).add_const (eqSpacing α ω d v)
    simp only [sub_zero, zero_add] at hsub
    refine hsub.congr fun t ↦ ?_
    rw [spacing_apply, Nat.cast_sub hk, Nat.cast_one]
    ring
  have hdiv := hvel_lim.div hsp_lim ha_pos.ne'
  have hcur : v / eqSpacing α ω d v = ω ^ 2 * v / (ω ^ 2 * d + α * v) := by
    rw [div_eq_mul_inv, stationary_flow_current hω.ne' hden_pos.ne']
  rw [hcur] at hdiv
  exact hdiv

/-! ### Random leader process and convergence of mean particle velocities -/

private lemma secondOrderSol_finite_horizon_bound {α ω M T : ℝ} {f y : ℝ → ℝ}
    (hy : IsSecondOrderSol α ω f y) (hT : 0 ≤ T) (hM0 : 0 ≤ M)
    (hf : ∀ s ∈ Icc 0 T, |f s| ≤ M) :
    let K := |1 - ω ^ 2| + |α| + 1
    ∀ s ∈ Icc 0 T,
      |y s| ≤ Real.exp (K * T) * (|y 0| + |derivWithin y (Ici 0) 0| + 1 + M) ∧
        |derivWithin y (Ici 0) s| ≤
          Real.exp (K * T) * (|y 0| + |derivWithin y (Ici 0) 0| + 1 + M) := by
  intro K
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg (1 - ω ^ 2), abs_nonneg α]
  have hy' := isSecondOrderSol_def.mp hy
  let v : ℝ → ℝ := derivWithin y (Ici 0)
  let g : ℝ → ℝ := fun s ↦ √(y s ^ 2 + v s ^ 2 + 1)
  have hg_ge1 : ∀ s, 1 ≤ g s := fun s ↦ by
    dsimp only [g]
    rw [Real.le_sqrt zero_le_one (by positivity)]
    nlinarith [sq_nonneg (y s), sq_nonneg (v s)]
  have hg_pos : ∀ s, 0 < g s := fun s ↦ lt_of_lt_of_le zero_lt_one (hg_ge1 s)
  have hy_le_g : ∀ s, |y s| ≤ g s := fun s ↦ by
    dsimp only [g]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v s)])
  have hv_le_g : ∀ s, |v s| ≤ g s := fun s ↦ by
    dsimp only [g]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y s)])
  let g' : ℝ → ℝ := fun s ↦ ((1 - ω ^ 2) * y s * v s - α * v s ^ 2 + v s * f s) / g s
  have hg_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt g (g' s) (Ici 0) s := by
    intro s hs
    have hsum : HasDerivWithinAt (fun r ↦ y r ^ 2 + v r ^ 2 + 1)
        (2 * y s * v s + 2 * v s * (f s - α * v s - ω ^ 2 * y s)) (Ici 0) s := by
      have h1 := (((hy' s hs).1.pow 2).add ((hy' s hs).2.pow 2)).add_const 1
      refine h1.congr_deriv ?_
      dsimp only [v]
      ring
    have hne : y s ^ 2 + v s ^ 2 + 1 ≠ 0 := by positivity
    refine (hsum.sqrt hne).congr_deriv ?_
    dsimp only [g, g']
    have hg_ne : √(y s ^ 2 + v s ^ 2 + 1) ≠ 0 := (hg_pos s).ne'
    field_simp [hg_ne]
    ring
  let G : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * (g s + M)
  let G' : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * (g' s - K * (g s + M))
  have hG_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt G (G' s) (Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-K * r))
        (Real.exp (-K * s) * (-K)) (Ici 0) s := by
      have h1 : HasDerivAt (fun r ↦ -K * r) (-K) s := by
        simpa using (hasDerivAt_id s).const_mul (-K)
      exact h1.exp.hasDerivWithinAt
    have hmul := hexp.mul ((hg_deriv s hs).add_const M)
    exact hmul.congr_deriv (by dsimp only [G']; ring)
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    fun s hs ↦ (hG_deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hG'_nonpos : ∀ s ∈ Icc 0 T, G' s ≤ 0 := by
    intro s hs
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hg_sq : (g s) ^ 2 = y s ^ 2 + v s ^ 2 + 1 :=
      Real.sq_sqrt (by positivity)
    have hterm1 : (1 - ω ^ 2) * y s * v s ≤ |1 - ω ^ 2| * g s ^ 2 := by
      have hab : |((1 - ω ^ 2) * y s * v s)| = |1 - ω ^ 2| * |y s| * |v s| := by
        rw [abs_mul, abs_mul]
      have hprod : |y s| * |v s| ≤ g s ^ 2 := by
        have hy1 := hy_le_g s
        have hv1 := hv_le_g s
        nlinarith [abs_nonneg (y s), abs_nonneg (v s)]
      calc (1 - ω ^ 2) * y s * v s
          ≤ |((1 - ω ^ 2) * y s * v s)| := le_abs_self _
        _ = |1 - ω ^ 2| * (|y s| * |v s|) := by rw [hab, mul_assoc]
        _ ≤ |1 - ω ^ 2| * g s ^ 2 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    have hterm2 : -α * v s ^ 2 ≤ |α| * g s ^ 2 := by
      have hv_sq : v s ^ 2 ≤ g s ^ 2 := by nlinarith [hg_sq, sq_nonneg (y s)]
      calc -α * v s ^ 2 ≤ |α| * v s ^ 2 := by nlinarith [neg_abs_le α, sq_nonneg (v s)]
        _ ≤ |α| * g s ^ 2 := mul_le_mul_of_nonneg_left hv_sq (abs_nonneg _)
    have hterm3 : v s * f s ≤ g s * M := by
      calc v s * f s ≤ |v s * f s| := le_abs_self _
        _ = |v s| * |f s| := abs_mul _ _
        _ ≤ g s * M := mul_le_mul (hv_le_g s) (hf s hs) (abs_nonneg _) (hg_pos s).le
    have hg'_le : g' s ≤ K * (g s + M) := by
      dsimp only [g']
      rw [div_le_iff₀ (hg_pos s)]
      have hKM : M ≤ K * M := le_mul_of_one_le_left hM0 hK_ge1
      have hsub : (|1 - ω ^ 2| + |α|) * g s ^ 2 + g s * M ≤ K * (g s + M) * g s := by
        dsimp only [K]
        nlinarith [hg_pos s, hKM]
      linarith
    linarith
  have hanti : AntitoneOn G (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hG_cont
      (fun x hx ↦ (hG_deriv x (interior_subset hx).1).mono
        (interior_subset.trans Icc_subset_Ici_self))
      (fun x hx ↦ hG'_nonpos x (interior_subset hx))
  have hg0_le : g 0 ≤ |y 0| + |v 0| + 1 := by
    dsimp only [g]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : y 0 ^ 2 = |y 0| ^ 2 := (sq_abs _).symm
    have h2 : v 0 ^ 2 = |v 0| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (y 0), abs_nonneg (v 0)]
  intro s hs
  have hGs : G s ≤ G 0 := hanti ⟨le_rfl, hT⟩ hs hs.1
  dsimp only [G] at hGs
  simp only [mul_zero, Real.exp_zero, one_mul] at hGs
  have hexp_mul : g s + M ≤ Real.exp (K * s) * (g 0 + M) := by
    have hm := mul_le_mul_of_nonneg_left hGs (Real.exp_pos (K * s)).le
    have hprod : Real.exp (K * s) * (Real.exp (-K * s) * (g s + M)) = g s + M := by
      rw [← mul_assoc, ← Real.exp_add]
      have hz : K * s + -K * s = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    linarith
  have hexp_T : Real.exp (K * s) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK_pos.le)
  have hgm_nn : 0 ≤ g 0 + M := by linarith [hg_pos 0]
  have hgs_bound : g s ≤ Real.exp (K * T) * (|y 0| + |v 0| + 1 + M) := by
    calc g s ≤ g s + M := le_add_of_nonneg_right hM0
      _ ≤ Real.exp (K * s) * (g 0 + M) := hexp_mul
      _ ≤ Real.exp (K * T) * (g 0 + M) := mul_le_mul_of_nonneg_right hexp_T hgm_nn
      _ ≤ Real.exp (K * T) * (|y 0| + |v 0| + 1 + M) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  exact ⟨le_trans (hy_le_g s) hgs_bound, le_trans (hv_le_g s) hgs_bound⟩

private lemma traffic_random_majorant {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {α ω d vMax aMax : ℝ} {z : Ω → ℕ → ℝ → ℝ}
    (hz : ∀ᵐ ω₀ ∂ℙ, IsTrafficSolution α ω d (z ω₀) ∧ LeaderBounds (z ω₀ 0) vMax aMax)
    (hint_pos : ∀ k : ℕ, Integrable (fun ω₀ ↦ z ω₀ k 0) ℙ)
    (hint_vel : ∀ k : ℕ, Integrable (fun ω₀ ↦ derivWithin (z ω₀ k) (Ici 0) 0) ℙ)
    (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ B : Ω → ℝ, Integrable B ℙ ∧ (∀ ω₀, 0 ≤ B ω₀) ∧
      ∀ᵐ ω₀ ∂ℙ, ∀ s ∈ Icc 0 T,
        |z ω₀ k s| ≤ B ω₀ ∧ |derivWithin (z ω₀ k) (Ici 0) s| ≤ B ω₀ := by
  induction k with
  | zero =>
    let C_v : ℝ := max 0 vMax
    let B : Ω → ℝ := fun ω₀ ↦ |z ω₀ 0 0| + (T + 1) * C_v
    have hB_int : Integrable B ℙ :=
      (hint_pos 0).norm.add (integrable_const ((T + 1) * C_v))
    have hB_nn : ∀ ω₀, 0 ≤ B ω₀ := fun ω₀ ↦ by
      dsimp only [B, C_v]; positivity
    refine ⟨B, hB_int, hB_nn, hz.mono fun ω₀ hω₀ s hs ↦ ?_⟩
    have hlb := leaderBounds_def.mp hω₀.2
    have hz0_c2 := isC2OnIci_def.mp hlb.1
    have hv_le : ∀ r, 0 ≤ r → |derivWithin (z ω₀ 0) (Ici 0) r| ≤ C_v :=
      fun r hr ↦ le_trans (hlb.2.1 r hr) (le_max_right 0 vMax)
    have hint_eq := integral_eq_sub_of_hasDerivWithinAt_Ici hz0_c2.1
      hlb.1.continuousOn_derivWithin hs.1
    have hint_bound : |∫ r in (0 : ℝ)..s, derivWithin (z ω₀ 0) (Ici 0) r| ≤ s * C_v := by
      have hint_l : IntervalIntegrable
          (fun r ↦ |derivWithin (z ω₀ 0) (Ici 0) r|) volume 0 s :=
        ((hlb.1.continuousOn_derivWithin.abs).mono
          (by rw [uIcc_of_le hs.1]; exact Icc_subset_Ici_self)).intervalIntegrable
      refine le_trans (abs_integral_le_integral_abs hs.1) ?_
      have hle := integral_mono_on hs.1 hint_l (intervalIntegrable_const)
        fun r hr ↦ hv_le r hr.1
      simpa using hle
    have hpos_le : |z ω₀ 0 s| ≤ B ω₀ := by
      have heq : z ω₀ 0 s = z ω₀ 0 0 + ∫ r in (0 : ℝ)..s, derivWithin (z ω₀ 0) (Ici 0) r := by
        linarith
      rw [heq]
      have hsT : s * C_v ≤ (T + 1) * C_v :=
        mul_le_mul_of_nonneg_right (by linarith [hs.2]) (le_max_left 0 vMax)
      exact le_trans (abs_add_le _ _) (by dsimp [B]; linarith)
    have hvel_le : |derivWithin (z ω₀ 0) (Ici 0) s| ≤ B ω₀ := by
      have h1 := hv_le s hs.1
      have h2 : C_v ≤ (T + 1) * C_v :=
        le_mul_of_one_le_left (le_max_left 0 vMax) (by linarith)
      dsimp [B]
      linarith [abs_nonneg (z ω₀ 0 0)]
    exact ⟨hpos_le, hvel_le⟩
  | succ k ih =>
    obtain ⟨B_prev, hB_prev_int, hB_prev_nn, hB_prev_ae⟩ := ih
    let K : ℝ := |1 - ω ^ 2| + |α| + 1
    let M_fn : Ω → ℝ := fun ω₀ ↦ ω ^ 2 * (B_prev ω₀ + |d|)
    let B : Ω → ℝ := fun ω₀ ↦
      Real.exp (K * T) *
        (|z ω₀ (k + 1) 0| + |derivWithin (z ω₀ (k + 1)) (Ici 0) 0| + 1 + M_fn ω₀)
    have hM_int : Integrable M_fn ℙ :=
      (hB_prev_int.add (integrable_const |d|)).const_mul (ω ^ 2)
    have hB_int : Integrable B ℙ :=
      ((((hint_pos (k + 1)).norm.add (hint_vel (k + 1)).norm).add
        (integrable_const 1)).add hM_int).const_mul (Real.exp (K * T))
    have hB_nn : ∀ ω₀, 0 ≤ B ω₀ := fun ω₀ ↦ by
      dsimp only [B, M_fn]
      have := hB_prev_nn ω₀
      positivity
    refine ⟨B, hB_int, hB_nn, (hz.and hB_prev_ae).mono fun ω₀ ⟨hω₀, hprev⟩ ↦ ?_⟩
    have hsol := isTrafficSolution_iff_isSecondOrderSol.mp hω₀.1 (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k))
    simp only [Nat.add_sub_cancel] at hsol
    have hM0 : 0 ≤ M_fn ω₀ := by
      dsimp only [M_fn]; have := hB_prev_nn ω₀; positivity
    have hf_le : ∀ s ∈ Icc 0 T, |ω ^ 2 * (z ω₀ k s - d)| ≤ M_fn ω₀ := by
      intro s hs
      rw [abs_mul, abs_of_nonneg (sq_nonneg ω)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ω)
      exact le_trans (abs_sub _ _) (add_le_add_left (hprev s hs).1 |d|)
    exact secondOrderSol_finite_horizon_bound hsol hT hM0 hf_le

private lemma hasDerivWithinAt_integral_Ici {Ω : Type*} [MeasureSpace Ω]
    {f g : ℝ → Ω → ℝ} {bound : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf_meas : ∀ s ∈ Icc 0 (t + 1), AEStronglyMeasurable (f s) ℙ)
    (hg0_meas : AEStronglyMeasurable (g 0) ℙ)
    (hgt_meas : AEStronglyMeasurable (g t) ℙ)
    (hft_int : Integrable (f t) ℙ)
    (hbound_int : Integrable bound ℙ)
    (hg_bound : ∀ᵐ ω₀ ∂ℙ, ∀ s ∈ Icc 0 (t + 1), |g s ω₀| ≤ bound ω₀)
    (hf_deriv : ∀ᵐ ω₀ ∂ℙ, ∀ s ∈ Icc 0 (t + 1),
      HasDerivWithinAt (fun x ↦ f x ω₀) (g s ω₀) (Ici 0) s) :
    HasDerivWithinAt (fun x ↦ ∫ ω₀, f x ω₀ ∂ℙ) (∫ ω₀, g t ω₀ ∂ℙ) (Ici 0) t := by
  let fExt : ℝ → Ω → ℝ := fun x ω₀ ↦ if 0 ≤ x then f x ω₀ else f 0 ω₀ + x * g 0 ω₀
  let gExt : ℝ → Ω → ℝ := fun x ω₀ ↦ if 0 ≤ x then g x ω₀ else g 0 ω₀
  have hs_nhds : Ioo (-1 : ℝ) (t + 1) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (fExt x) ℙ := by
    refine Filter.Eventually.mono hs_nhds fun x hx ↦ ?_
    by_cases hx0 : 0 ≤ x
    · have hfun : fExt x = f x := by ext ω₀; simp [fExt, hx0]
      rw [hfun]
      exact hf_meas x ⟨hx0, hx.2.le⟩
    · have hfun : fExt x = fun ω₀ ↦ f 0 ω₀ + x * g 0 ω₀ := by ext ω₀; simp [fExt, hx0]
      rw [hfun]
      exact (hf_meas 0 ⟨le_rfl, by linarith⟩).add (hg0_meas.const_mul x)
  have hft_eq : fExt t = f t := by ext ω₀; simp [fExt, ht]
  have hgt_eq : gExt t = g t := by ext ω₀; simp [gExt, ht]
  have hF_int : Integrable (fExt t) ℙ := hft_eq ▸ hft_int
  have hF'_meas : AEStronglyMeasurable (gExt t) ℙ := hgt_eq ▸ hgt_meas
  have h_bound : ∀ᵐ ω₀ ∂ℙ, ∀ x ∈ Ioo (-1 : ℝ) (t + 1), ‖gExt x ω₀‖ ≤ bound ω₀ := by
    refine hg_bound.mono fun ω₀ hω₀ x hx ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hx0 : 0 ≤ x
    · simp only [gExt, hx0, ↓reduceIte]
      exact hω₀ x ⟨hx0, hx.2.le⟩
    · simp only [gExt, hx0, ↓reduceIte]
      exact hω₀ 0 ⟨le_rfl, by linarith⟩
  have h_diff : ∀ᵐ ω₀ ∂ℙ, ∀ x ∈ Ioo (-1 : ℝ) (t + 1),
      HasDerivAt (fun y ↦ fExt y ω₀) (gExt x ω₀) x := by
    refine hf_deriv.mono fun ω₀ hω₀ x hx ↦ ?_
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have hx_not : ¬ 0 ≤ x := not_le.mpr hneg
      simp only [gExt, hx_not, ↓reduceIte]
      have hlin : HasDerivAt (fun y ↦ f 0 ω₀ + y * g 0 ω₀) (g 0 ω₀) x := by
        simpa using ((hasDerivAt_id x).mul_const (g 0 ω₀)).const_add (f 0 ω₀)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hneg] with y hy
      have hy_not : ¬ 0 ≤ y := not_le.mpr hy
      simp [fExt, hy_not]
    · simp only [gExt, le_rfl, ↓reduceIte]
      have hd_right : HasDerivWithinAt (fun y ↦ fExt y ω₀) (g 0 ω₀) (Ici 0) 0 := by
        refine (hω₀ 0 ⟨le_rfl, by linarith⟩).congr (fun y hy ↦ ?_) (by simp [fExt])
        simp [fExt, mem_Ici.mp hy]
      have hd_left : HasDerivWithinAt (fun y ↦ fExt y ω₀) (g 0 ω₀) (Iic 0) 0 := by
        have hlin : HasDerivWithinAt (fun y ↦ f 0 ω₀ + y * g 0 ω₀) (g 0 ω₀) (Iic 0) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (g 0 ω₀)).const_add
            (f 0 ω₀)).hasDerivWithinAt
        refine hlin.congr (fun y hy ↦ ?_) (by simp [fExt])
        rcases eq_or_lt_of_le (mem_Iic.mp hy) with rfl | hlt
        · simp [fExt]
        · simp [fExt, not_le.mpr hlt]
      have hd_univ := hd_left.union hd_right
      rw [Iic_union_Ici] at hd_univ
      exact hasDerivWithinAt_univ.mp hd_univ
    · simp only [gExt, hpos.le, ↓reduceIte]
      have hd_in := (hω₀ x ⟨hpos.le, hx.2.le⟩).hasDerivAt (Ici_mem_nhds hpos)
      refine hd_in.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      have hy0 : 0 ≤ y := le_of_lt hy
      simp [fExt, hy0]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2.hasDerivWithinAt (s := Ici 0)
  rw [hgt_eq] at hmain
  refine hmain.congr (fun s hs ↦ ?_) (by simp [fExt, ht])
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  simp [fExt, hs0]

/-- Convergence of mean particle velocities under a random leader trajectory: if almost every
realization solves `IsTrafficSolution α ω d (z ω₀)` with `LeaderBounds (z ω₀ 0) vMax aMax`,
initial positions and velocities are integrable, and the leader has constant mean velocity
`vMean` on `[0, ∞)`, then the expected velocity of every particle `k` converges to `vMean` as
`t → ∞`. -/
theorem remark_finite_dim_random_leader {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {α ω d vMax aMax vMean : ℝ} (hα : 0 < α) (hω : 0 < ω)
    {z : Ω → ℕ → ℝ → ℝ}
    (hz : ∀ᵐ ω₀ ∂ℙ, IsTrafficSolution α ω d (z ω₀) ∧ LeaderBounds (z ω₀ 0) vMax aMax)
    (hmeas_pos : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t → AEStronglyMeasurable (fun ω₀ ↦ z ω₀ k t) ℙ)
    (hmeas_vel : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t →
      AEStronglyMeasurable (fun ω₀ ↦ derivWithin (z ω₀ k) (Ici 0) t) ℙ)
    (hint_pos : ∀ k : ℕ, Integrable (fun ω₀ ↦ z ω₀ k 0) ℙ)
    (hint_vel : ∀ k : ℕ, Integrable (fun ω₀ ↦ derivWithin (z ω₀ k) (Ici 0) 0) ℙ)
    (hmean0 : ∀ t, 0 ≤ t → ∫ ω₀, derivWithin (z ω₀ 0) (Ici 0) t ∂ℙ = vMean) :
    ∀ k : ℕ, Tendsto (fun t ↦ ∫ ω₀, derivWithin (z ω₀ k) (Ici 0) t ∂ℙ) atTop (𝓝 vMean) := by
  have hint_at : ∀ (m : ℕ) {s : ℝ}, 0 ≤ s →
      Integrable (fun ω₀ ↦ z ω₀ m s) ℙ ∧
        Integrable (fun ω₀ ↦ derivWithin (z ω₀ m) (Ici 0) s) ℙ := by
    intro m s hs
    obtain ⟨B, hB_int, _, hB_ae⟩ := traffic_random_majorant hz hint_pos hint_vel m hs
    have hs_mem : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
    refine ⟨hB_int.mono' (hmeas_pos m hs) (hB_ae.mono fun ω₀ hω₀ ↦ (hω₀ s hs_mem).1),
      hB_int.mono' (hmeas_vel m hs) (hB_ae.mono fun ω₀ hω₀ ↦ (hω₀ s hs_mem).2)⟩
  let U : ℕ → ℝ → ℝ := fun m t ↦ ∫ ω₀, derivWithin (z ω₀ m) (Ici 0) t ∂ℙ - vMean
  have hU0 : ∀ t, 0 ≤ t → U 0 t = 0 := fun t ht ↦ by
    dsimp only [U]
    rw [hmean0 t ht, sub_self]
  let f₀ : ℕ → ℝ → Ω → ℝ := fun m s ω₀ ↦ derivWithin (z ω₀ m) (Ici 0) s
  let f₁ : ℕ → ℝ → Ω → ℝ := fun m s ω₀ ↦
    ω ^ 2 * (z ω₀ (m - 1) s - z ω₀ m s - d) - α * derivWithin (z ω₀ m) (Ici 0) s
  let f₂ : ℕ → ℝ → Ω → ℝ := fun m s ω₀ ↦
    ω ^ 2 * (derivWithin (z ω₀ (m - 1)) (Ici 0) s - derivWithin (z ω₀ m) (Ici 0) s) -
      α * f₁ m s ω₀
  have hf₁_meas : ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → AEStronglyMeasurable (f₁ m s) ℙ := by
    intro m s hs
    exact ((((hmeas_pos (m - 1) hs).sub (hmeas_pos m hs)).sub
      aestronglyMeasurable_const).const_mul (ω ^ 2)).sub ((hmeas_vel m hs).const_mul α)
  have hf₂_meas : ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → AEStronglyMeasurable (f₂ m s) ℙ := by
    intro m s hs
    exact (((hmeas_vel (m - 1) hs).sub (hmeas_vel m hs)).const_mul (ω ^ 2)).sub
      ((hf₁_meas m hs).const_mul α)
  have hU_deriv1 : ∀ {m : ℕ}, 1 ≤ m → ∀ {s : ℝ}, 0 ≤ s →
      HasDerivWithinAt (U m) (∫ ω₀, f₁ m s ω₀ ∂ℙ) (Ici 0) s := by
    intro m hm s hs
    have hT : 0 ≤ s + 1 := by linarith
    obtain ⟨B_prev, hBp_int, _, hBp_ae⟩ := traffic_random_majorant hz hint_pos hint_vel (m - 1) hT
    obtain ⟨B_cur, hBc_int, _, hBc_ae⟩ := traffic_random_majorant hz hint_pos hint_vel m hT
    let bound₁ : Ω → ℝ := fun ω₀ ↦
      ω ^ 2 * (B_prev ω₀ + B_cur ω₀ + |d|) + α * B_cur ω₀
    have hbound₁_int : Integrable bound₁ ℙ :=
      (((hBp_int.add hBc_int).add (integrable_const |d|)).const_mul (ω ^ 2)).add
        (hBc_int.const_mul α)
    have hf₁_bound : ∀ᵐ ω₀ ∂ℙ, ∀ r ∈ Icc 0 (s + 1), |f₁ m r ω₀| ≤ bound₁ ω₀ := by
      refine (hBp_ae.and hBc_ae).mono fun ω₀ ⟨hp, hc⟩ r hr ↦ ?_
      dsimp only [f₁, bound₁]
      have h1 : |z ω₀ (m - 1) r - z ω₀ m r - d| ≤ B_prev ω₀ + B_cur ω₀ + |d| := by
        calc |z ω₀ (m - 1) r - z ω₀ m r - d|
            ≤ |z ω₀ (m - 1) r - z ω₀ m r| + |d| := abs_sub _ _
          _ ≤ |z ω₀ (m - 1) r| + |z ω₀ m r| + |d| := add_le_add (abs_sub _ _) le_rfl
          _ ≤ B_prev ω₀ + B_cur ω₀ + |d| := by linarith [(hp r hr).1, (hc r hr).1]
      calc |ω ^ 2 * (z ω₀ (m - 1) r - z ω₀ m r - d) - α * derivWithin (z ω₀ m) (Ici 0) r|
          ≤ |ω ^ 2 * (z ω₀ (m - 1) r - z ω₀ m r - d)| +
              |α * derivWithin (z ω₀ m) (Ici 0) r| := abs_sub _ _
        _ = ω ^ 2 * |z ω₀ (m - 1) r - z ω₀ m r - d| +
              α * |derivWithin (z ω₀ m) (Ici 0) r| := by
            rw [abs_mul, abs_of_pos (sq_pos_of_pos hω), abs_mul, abs_of_pos hα]
        _ ≤ ω ^ 2 * (B_prev ω₀ + B_cur ω₀ + |d|) + α * B_cur ω₀ :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg ω))
              (mul_le_mul_of_nonneg_left (hc r hr).2 hα.le)
    have hf₀_deriv : ∀ᵐ ω₀ ∂ℙ, ∀ r ∈ Icc 0 (s + 1),
        HasDerivWithinAt (fun x ↦ f₀ m x ω₀) (f₁ m r ω₀) (Ici 0) r :=
      hz.mono fun ω₀ hω₀ r hr ↦ (isTrafficSolution_def.mp hω₀.1 m hm r hr.1).2
    have hd_int := hasDerivWithinAt_integral_Ici hs
      (fun r hr ↦ hmeas_vel m hr.1) (hf₁_meas m le_rfl) (hf₁_meas m hs)
      (hint_at m hs).2 hbound₁_int hf₁_bound hf₀_deriv
    exact hd_int.sub_const vMean
  have hU : IsAuxiliarySolution α ω U := by
    refine isAuxiliarySolution_def.mpr fun m hm ↦ isSecondOrderSol_def.mpr fun t ht ↦ ?_
    have hd_eq : EqOn (derivWithin (U m) (Ici 0)) (fun s ↦ ∫ ω₀, f₁ m s ω₀ ∂ℙ) (Ici 0) :=
      fun s hs ↦ (hU_deriv1 hm hs).derivWithin (uniqueDiffOn_Ici 0 s hs)
    refine ⟨?_, ?_⟩
    · rw [hd_eq ht]
      exact hU_deriv1 hm ht
    · have hT : 0 ≤ t + 1 := by linarith
      obtain ⟨B_prev, hBp_int, _, hBp_ae⟩ :=
        traffic_random_majorant hz hint_pos hint_vel (m - 1) hT
      obtain ⟨B_cur, hBc_int, _, hBc_ae⟩ := traffic_random_majorant hz hint_pos hint_vel m hT
      let bound₁ : Ω → ℝ := fun ω₀ ↦
        ω ^ 2 * (B_prev ω₀ + B_cur ω₀ + |d|) + α * B_cur ω₀
      let bound₂ : Ω → ℝ := fun ω₀ ↦
        ω ^ 2 * (B_prev ω₀ + B_cur ω₀) + α * bound₁ ω₀
      have hbound₁_int : Integrable bound₁ ℙ :=
        (((hBp_int.add hBc_int).add (integrable_const |d|)).const_mul (ω ^ 2)).add
          (hBc_int.const_mul α)
      have hbound₂_int : Integrable bound₂ ℙ :=
        ((hBp_int.add hBc_int).const_mul (ω ^ 2)).add (hbound₁_int.const_mul α)
      have hf₂_bound : ∀ᵐ ω₀ ∂ℙ, ∀ r ∈ Icc 0 (t + 1), |f₂ m r ω₀| ≤ bound₂ ω₀ := by
        refine (hBp_ae.and hBc_ae).mono fun ω₀ ⟨hp, hc⟩ r hr ↦ ?_
        dsimp only [f₂, bound₂, bound₁]
        have h1 : |f₁ m r ω₀| ≤ ω ^ 2 * (B_prev ω₀ + B_cur ω₀ + |d|) + α * B_cur ω₀ := by
          dsimp only [f₁]
          have hsub : |z ω₀ (m - 1) r - z ω₀ m r - d| ≤ B_prev ω₀ + B_cur ω₀ + |d| := by
            calc |z ω₀ (m - 1) r - z ω₀ m r - d|
                ≤ |z ω₀ (m - 1) r - z ω₀ m r| + |d| := abs_sub _ _
              _ ≤ |z ω₀ (m - 1) r| + |z ω₀ m r| + |d| := add_le_add (abs_sub _ _) le_rfl
              _ ≤ B_prev ω₀ + B_cur ω₀ + |d| := by linarith [(hp r hr).1, (hc r hr).1]
          calc |ω ^ 2 * (z ω₀ (m - 1) r - z ω₀ m r - d) - α * derivWithin (z ω₀ m) (Ici 0) r|
              ≤ |ω ^ 2 * (z ω₀ (m - 1) r - z ω₀ m r - d)| +
                  |α * derivWithin (z ω₀ m) (Ici 0) r| := abs_sub _ _
            _ = ω ^ 2 * |z ω₀ (m - 1) r - z ω₀ m r - d| +
                  α * |derivWithin (z ω₀ m) (Ici 0) r| := by
                rw [abs_mul, abs_of_pos (sq_pos_of_pos hω), abs_mul, abs_of_pos hα]
            _ ≤ ω ^ 2 * (B_prev ω₀ + B_cur ω₀ + |d|) + α * B_cur ω₀ :=
                add_le_add (mul_le_mul_of_nonneg_left hsub (sq_nonneg ω))
                  (mul_le_mul_of_nonneg_left (hc r hr).2 hα.le)
        have h2 : |derivWithin (z ω₀ (m - 1)) (Ici 0) r - derivWithin (z ω₀ m) (Ici 0) r| ≤
            B_prev ω₀ + B_cur ω₀ :=
          le_trans (abs_sub _ _) (add_le_add (hp r hr).2 (hc r hr).2)
        calc |ω ^ 2 * (derivWithin (z ω₀ (m - 1)) (Ici 0) r - derivWithin (z ω₀ m) (Ici 0) r) -
                α * f₁ m r ω₀|
            ≤ |ω ^ 2 * (derivWithin (z ω₀ (m - 1)) (Ici 0) r - derivWithin (z ω₀ m) (Ici 0) r)| +
                |α * f₁ m r ω₀| := abs_sub _ _
          _ = ω ^ 2 * |derivWithin (z ω₀ (m - 1)) (Ici 0) r - derivWithin (z ω₀ m) (Ici 0) r| +
                α * |f₁ m r ω₀| := by
              rw [abs_mul, abs_of_pos (sq_pos_of_pos hω), abs_mul, abs_of_pos hα]
          _ ≤ ω ^ 2 * (B_prev ω₀ + B_cur ω₀) +
                α * (ω ^ 2 * (B_prev ω₀ + B_cur ω₀ + |d|) + α * B_cur ω₀) :=
              add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg ω))
                (mul_le_mul_of_nonneg_left h1 hα.le)
      have hf₁_int_t : Integrable (f₁ m t) ℙ :=
        (((((hint_at (m - 1) ht).1.sub (hint_at m ht).1).sub
          (integrable_const d)).const_mul (ω ^ 2)).sub ((hint_at m ht).2.const_mul α))
      have hf₁_deriv : ∀ᵐ ω₀ ∂ℙ, ∀ r ∈ Icc 0 (t + 1),
          HasDerivWithinAt (fun x ↦ f₁ m x ω₀) (f₂ m r ω₀) (Ici 0) r := by
        refine hz.mono fun ω₀ hω₀ r hr ↦ ?_
        have htr := isTrafficSolution_def.mp hω₀.1
        have hprev_d : HasDerivWithinAt (z ω₀ (m - 1))
            (derivWithin (z ω₀ (m - 1)) (Ici 0) r) (Ici 0) r := by
          by_cases hm1 : m = 1
          · subst hm1; exact (isC2OnIci_def.mp (leaderBounds_def.mp hω₀.2).1).1 r hr.1
          · exact (htr (m - 1) (by omega) r hr.1).1
        have ha := (((hprev_d.sub (htr m hm r hr.1).1).sub_const d).const_mul (ω ^ 2))
        have hb := (htr m hm r hr.1).2.const_mul α
        exact ha.sub hb
      have hd2 := (hasDerivWithinAt_integral_Ici ht
        (fun r hr ↦ hf₁_meas m hr.1) (hf₂_meas m le_rfl) (hf₂_meas m ht)
        hf₁_int_t hbound₂_int hf₂_bound hf₁_deriv).congr hd_eq (hd_eq ht)
      refine hd2.congr_deriv ?_
      have hi_prev := (hint_at (m - 1) ht).2
      have hi_cur := (hint_at m ht).2
      have hlin1 : ∫ ω₀, f₂ m t ω₀ ∂ℙ =
          ω ^ 2 * ((∫ ω₀, derivWithin (z ω₀ (m - 1)) (Ici 0) t ∂ℙ) -
            ∫ ω₀, derivWithin (z ω₀ m) (Ici 0) t ∂ℙ) -
          α * ∫ ω₀, f₁ m t ω₀ ∂ℙ := by
        dsimp only [f₂]
        have hsub1 := integral_sub ((hi_prev.sub hi_cur).const_mul (ω ^ 2))
          (hf₁_int_t.const_mul α)
        have hsub2 := integral_sub hi_prev hi_cur
        dsimp only [Pi.sub_apply] at hsub1 hsub2
        rw [hsub1, MeasureTheory.integral_const_mul, hsub2, MeasureTheory.integral_const_mul]
      rw [hlin1, hd_eq ht]
      dsimp only [U]
      ring
  intro k
  have hlim := (auxiliarySolution_tendsto_zero hα hω hU hU0 k).add_const vMean
  simp only [zero_add] at hlim
  exact hlim.congr fun t ↦ by dsimp [U]; ring

end Papers.arxiv_1512_08185
