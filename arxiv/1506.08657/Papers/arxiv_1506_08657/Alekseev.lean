module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gugan Thoppe, Vivek S. Borkar, "A
   Concentration Bound for Stochastic Approximation via Alekseev's Formula",
   arXiv:1506.08657v6 (2019-03-30), https://arxiv.org/abs/1506.08657. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1506_08657.Defs
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Dynamics.Flow.Variational

/-!
# Alekseev's Formula and Alternative Representation for Stochastic Approximation Iterates

Formalization of Section 4 of Thoppe and Borkar (`arXiv:1506.08657v6`):
1. **Alekseev's formula** (Theorem 4.1, Eq. (4.1)):
   - `hasDerivAt_flow_snd` and `alekseev_formula` for a general local `C¹` flow `u(t, s, u₀)` on an
     open domain `U ⊆ ℝ × E`.
   - `alekseev_formula_of_lipschitz` and `fderiv_timeDependentFlow_solves_variational` for a
     globally Lipschitz time-dependent suspension `TauCeti.timeDependentFlow`.
2. **Cutoff ODE flow regularity**: `contDiff_localODEFlow`, `hasDerivAt_localODEFlow_snd`, and
   `localODEFlow_sub_eq_integral`.
3. **Perturbed ODE and Alekseev representation for SA iterates** (Eq. (4.2)–(4.10)):
   - Discretization and martingale noises `saDiscretizationNoise` (`ζ₁`), `saMartingaleNoise`
     (`ζ₂`), and integral representations `perturbedODE_interpolatedPath` (Eq. (4.4)) and
     `alekseev_saIterates` (Eq. (4.5)).
   - Error and martingale-difference sums `saErrorWn` (`W_n`), `saTildeSn` (`S̃_n`), `saSn`
     (`S_n`), and previsible matrix weights `saCoeffAlpha` (`α_{k+1, n}`).
   - `alternativeExp_xnViaAlekseev_cutoff` and `alternativeExp_xnViaAlekseev`
     (Theorem 4.2, Eq. (4.7)), plus continuity and `ℱ k`-measurability of `α_{k+1, n}`
     (`continuous_saCoeffAlpha`, `stronglyMeasurable_saCoeffAlpha`).

## Main declarations

* `Papers.arxiv_1506_08657.hasDerivAt_flow_snd`, `alekseev_formula`,
  `alekseev_formula_of_lipschitz`
* `Papers.arxiv_1506_08657.contDiff_localODEFlow`, `hasDerivAt_localODEFlow_snd`
* `Papers.arxiv_1506_08657.saDiscretizationNoise`, `saMartingaleNoise`,
  `saErrorWn`, `saTildeSn`, `saSn`, `saCoeffAlpha`
* `Papers.arxiv_1506_08657.alternativeExp_xnViaAlekseev_cutoff`,
  `alternativeExp_xnViaAlekseev`, `stronglyMeasurable_saCoeffAlpha`
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_1506_08657

/-! ### 1. Alekseev's Formula (Theorem 4.1) -/

section AlekseevFormula

/-- **Initial-time derivative of a `C¹` flow** in target-first convention `u(t, s, x)`:
`∂_s u(t, s, x) = -D_x u(t, s)(x)(f s x)`. -/
theorem hasDerivAt_flow_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E → E} {f : ℝ → E → E} {t s : ℝ} {x : E}
    (hu_diff : DifferentiableAt ℝ (fun q : ℝ × E ↦ u t q.1 q.2) (s, x))
    (hu_self : u s s x = x)
    (hu_deriv : HasDerivAt (fun r ↦ u r s x) (f s x) s)
    (hu_trans : (fun r ↦ u t r (u r s x)) =ᶠ[𝓝 s] fun _ ↦ u t s x) :
    HasDerivAt (fun r ↦ u t r x) (-(fderiv ℝ (u t s) x (f s x))) s := by
  let G : ℝ × E → E := fun q ↦ u t q.1 q.2
  have hG_at : HasFDerivAt G (fderiv ℝ G (s, x)) (s, x) := hu_diff.hasFDerivAt
  have hfst : HasDerivAt (fun r ↦ u t r x) (fderiv ℝ G (s, x) (1, 0)) s := by
    change HasDerivAt (fun r ↦ G (r, x)) (fderiv ℝ G (s, x) (1, 0)) s
    exact hG_at.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hsnd : HasFDerivAt (u t s)
      ((fderiv ℝ G (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    hG_at.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
  have hcurve : HasDerivAt (fun r ↦ (r, u r s x)) (1, f s x) s :=
    (hasDerivAt_id s).prodMk hu_deriv
  have hcomp : HasDerivAt (fun r ↦ G (r, u r s x)) (fderiv ℝ G (s, x) (1, f s x)) s := by
    have hG_at' : HasFDerivAt G (fderiv ℝ G (s, x)) (s, u s s x) := by
      simpa [hu_self] using hG_at
    exact hG_at'.comp_hasDerivAt s hcurve
  have hconst : HasDerivAt (fun r ↦ G (r, u r s x)) 0 s :=
    (hasDerivAt_const s (u t s x)).congr_of_eventuallyEq hu_trans
  have hzero : fderiv ℝ G (s, x) (1, f s x) = 0 := hcomp.unique hconst
  have hsplit : (1, f s x) = ((1 : ℝ), (0 : E)) + (0, f s x) := by ext <;> simp
  rw [hsplit, map_add] at hzero
  have hsnd_apply : fderiv ℝ (u t s) x (f s x) = fderiv ℝ G (s, x) (0, f s x) := by
    rw [hsnd.fderiv]; rfl
  have hderiv_eq : fderiv ℝ G (s, x) (1, 0) = -(fderiv ℝ (u t s) x (f s x)) := by
    rw [hsnd_apply]
    exact eq_neg_of_add_eq_zero_left hzero
  exact hderiv_eq ▸ hfst

private lemma flow_sub_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : ℝ → ℝ → E → E} {f : ℝ → E → E} {p p' : ℝ → E} {U : Set (ℝ × E)}
    (hU : IsOpen U) {a b t : ℝ} (hpU : ∀ s ∈ Set.uIcc a b, (s, p s) ∈ U)
    (hu_cd : ContDiffOn ℝ 1 (fun q : ℝ × E ↦ u t q.1 q.2) U)
    (hu_self : ∀ s ∈ Set.uIcc a b, u s s (p s) = p s)
    (hu_deriv : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun r ↦ u r s (p s)) (f s (p s)) s)
    (hu_trans : ∀ s ∈ Set.uIcc a b,
      (fun r ↦ u t r (u r s (p s))) =ᶠ[𝓝 s] fun _ ↦ u t s (p s))
    (hp : ∀ s ∈ Set.uIcc a b, HasDerivAt p (p' s) s)
    (hdiff_cont : ContinuousOn (fun s ↦ p' s - f s (p s)) (Set.uIcc a b)) :
    u t b (p b) - u t a (p a) =
      ∫ s in a..b, fderiv ℝ (u t s) (p s) (p' s - f s (p s)) := by
  let G : ℝ × E → E := fun q ↦ u t q.1 q.2
  have hG_diff : ∀ s ∈ Set.uIcc a b, DifferentiableAt ℝ G (s, p s) := fun s hs ↦
    (hu_cd.differentiableOn one_ne_zero (s, p s) (hpU s hs)).differentiableAt
      (hU.mem_nhds (hpU s hs))
  have hw_deriv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun r ↦ G (r, p r))
        (fderiv ℝ (u t s) (p s) (p' s - f s (p s))) s := fun s hs ↦ by
    have hG_at : HasFDerivAt G (fderiv ℝ G (s, p s)) (s, p s) := (hG_diff s hs).hasFDerivAt
    have hsnd : HasFDerivAt (u t s)
        ((fderiv ℝ G (s, p s)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (p s) :=
      hG_at.comp (p s) ((hasFDerivAt_const s (p s)).prodMk (hasFDerivAt_id (p s)))
    have hfst : HasDerivAt (fun r ↦ u t r (p s)) (fderiv ℝ G (s, p s) (1, 0)) s := by
      change HasDerivAt (fun r ↦ G (r, p s)) (fderiv ℝ G (s, p s) (1, 0)) s
      exact hG_at.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (p s)))
    have hfst_val : fderiv ℝ G (s, p s) (1, 0) = -(fderiv ℝ (u t s) (p s) (f s (p s))) :=
      hfst.unique (hasDerivAt_flow_snd (hG_diff s hs) (hu_self s hs) (hu_deriv s hs)
        (hu_trans s hs))
    have hsnd_val : ∀ v : E, fderiv ℝ (u t s) (p s) v = fderiv ℝ G (s, p s) (0, v) := fun v ↦ by
      rw [hsnd.fderiv]; rfl
    have hcomp := hG_at.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hp s hs))
    have hsplit : (1, p' s) = ((1 : ℝ), (0 : E)) + (0, p' s) := by ext <;> simp
    refine hcomp.congr_deriv ?_
    rw [hsplit, map_add, hfst_val, ← hsnd_val, map_sub]
    abel
  have hcont_int : ContinuousOn
      (fun s ↦ fderiv ℝ (u t s) (p s) (p' s - f s (p s))) (Set.uIcc a b) := by
    have hp_cont : ContinuousOn p (Set.uIcc a b) :=
      fun s hs ↦ (hp s hs).continuousAt.continuousWithinAt
    have hpair_cont : ContinuousOn (fun s ↦ (s, p s)) (Set.uIcc a b) :=
      continuousOn_id.prodMk hp_cont
    have hG_fderiv_cont : ContinuousOn (fderiv ℝ G) U :=
      hu_cd.continuousOn_fderiv_of_isOpen hU le_rfl
    have hclm_cont : ContinuousOn
        (fun s ↦ (fderiv ℝ G (s, p s)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (Set.uIcc a b) :=
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
        (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn
        (hG_fderiv_cont.comp hpair_cont hpU)
    have hcongr : EqOn (fun s ↦ fderiv ℝ (u t s) (p s) (p' s - f s (p s)))
        (fun s ↦ ((fderiv ℝ G (s, p s)).comp (ContinuousLinearMap.inr ℝ ℝ E))
          (p' s - f s (p s))) (Set.uIcc a b) := fun s hs ↦ by
      have hG_at : HasFDerivAt G (fderiv ℝ G (s, p s)) (s, p s) := (hG_diff s hs).hasFDerivAt
      have hsnd : HasFDerivAt (u t s)
          ((fderiv ℝ G (s, p s)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (p s) :=
        hG_at.comp (p s) ((hasFDerivAt_const s (p s)).prodMk (hasFDerivAt_id (p s)))
      dsimp only
      rw [hsnd.fderiv]
    exact (hclm_cont.clm_apply hdiff_cont).congr hcongr
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hw_deriv
    hcont_int.intervalIntegrable).symm

/-- **Alekseev's formula** (Theorem 4.1) for a general local `C¹` flow `u(t, s, u₀)`
defined on an open domain `U ⊆ ℝ × E` enclosing the graph of a `C¹` perturbed solution `p` on
`Set.uIcc t₀ t`. -/
theorem alekseev_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℝ → ℝ → E → E} {f g : ℝ → E → E} {p : ℝ → E} {U : Set (ℝ × E)} (hU : IsOpen U)
    {t₀ t : ℝ} (hpU : ∀ s ∈ Set.uIcc t₀ t, (s, p s) ∈ U)
    (hu_cd : ContDiffOn ℝ 1 (fun q : ℝ × E ↦ u t q.1 q.2) U)
    (hu_self : ∀ s ∈ Set.uIcc t₀ t, u s s (p s) = p s)
    (hu_deriv : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt (fun r ↦ u r s (p s)) (f s (p s)) s)
    (hu_trans : ∀ s ∈ Set.uIcc t₀ t,
      (fun r ↦ u t r (u r s (p s))) =ᶠ[𝓝 s] fun _ ↦ u t s (p s))
    (hp : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt p (f s (p s) + g s (p s)) s)
    (hg_cont : ContinuousOn (fun s ↦ g s (p s)) (Set.uIcc t₀ t)) :
    p t = u t t₀ (p t₀) + ∫ s in t₀..t, fderiv ℝ (u t s) (p s) (g s (p s)) := by
  have hsub := flow_sub_eq_integral hU hpU hu_cd hu_self hu_deriv hu_trans hp
    (by simpa only [add_sub_cancel_left] using hg_cont)
  simp_rw [add_sub_cancel_left] at hsub
  rw [hu_self t Set.right_mem_uIcc] at hsub
  exact eq_add_of_sub_eq' hsub

/-- **Alekseev's formula** (Theorem 4.1) for a `C¹` vector field `f` whose suspension
is globally Lipschitz, instantiated on `TauCeti.timeDependentFlow`. -/
theorem alekseev_formula_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension f))
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hg : Continuous (Function.uncurry g))
    {p : ℝ → E} (hp : ∀ s : ℝ, HasDerivAt p (f s (p s) + g s (p s)) s) (t₀ t : ℝ) :
    p t = TauCeti.timeDependentFlow f hv t₀ t (p t₀) +
      ∫ s in t₀..t, fderiv ℝ (TauCeti.timeDependentFlow f hv s t) (p s) (g s (p s)) := by
  let u : ℝ → ℝ → E → E := fun τ s x ↦ TauCeti.timeDependentFlow f hv s τ x
  have hu_cd : ContDiffOn ℝ 1 (fun q : ℝ × E ↦ u t q.1 q.2) Set.univ :=
    ((TauCeti.contDiff_timeDependentFlow hv 0 hf).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).contDiffOn
  have hu_self : ∀ s ∈ Set.uIcc t₀ t, u s s (p s) = p s := fun s _ ↦
    TauCeti.timeDependentFlow_self f hv s (p s)
  have hu_deriv : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt (fun r ↦ u r s (p s)) (f s (p s)) s :=
    fun s _ ↦ by
      simpa [u, TauCeti.timeDependentFlow_self] using
        TauCeti.hasDerivAt_timeDependentFlow f hv s s (p s)
  have hu_trans : ∀ s ∈ Set.uIcc t₀ t,
      (fun r ↦ u t r (u r s (p s))) =ᶠ[𝓝 s] fun _ ↦ u t s (p s) := fun s _ ↦
    Eventually.of_forall fun r ↦ TauCeti.timeDependentFlow_trans f hv s r t (p s)
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun s ↦ (hp s).continuousAt
  have hg_cont : ContinuousOn (fun s ↦ g s (p s)) (Set.uIcc t₀ t) :=
    (hg.comp (continuous_id.prodMk hp_cont)).continuousOn
  exact alekseev_formula isOpen_univ (fun _ _ ↦ Set.mem_univ _) hu_cd hu_self hu_deriv hu_trans
    (fun s _ ↦ hp s) hg_cont

/-- The Fréchet derivative `Φ(t, s, u₀) = D_{u₀} u(t, s, u₀)` of `TauCeti.timeDependentFlow`
solves the linearized variational system Eq. (4.1) with
`Φ(s, s, u₀) = id`. -/
theorem fderiv_timeDependentFlow_solves_variational {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension f))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (s : ℝ) (u₀ : E) :
    fderiv ℝ (TauCeti.timeDependentFlow f hv s s) u₀ = ContinuousLinearMap.id ℝ E ∧
      ∀ t : ℝ, HasDerivAt (fun τ ↦ fderiv ℝ (TauCeti.timeDependentFlow f hv s τ) u₀)
        ((fderiv ℝ (f t) (TauCeti.timeDependentFlow f hv s t u₀)).comp
          (fderiv ℝ (TauCeti.timeDependentFlow f hv s t) u₀)) t := by
  refine ⟨?_, fun t ↦ TauCeti.hasDerivAt_fderiv_timeDependentFlow hv hf s t u₀⟩
  have hfun : TauCeti.timeDependentFlow f hv s s = id :=
    funext fun x ↦ TauCeti.timeDependentFlow_self f hv s x
  rw [hfun]
  exact fderiv_id

end AlekseevFormula

/-! ### 2. Cutoff Flow Regularity and Initial-Time Derivative -/

section LocalODEFlowAlekseev

private lemma localODEFlow_eq_flowOfLipschitz_of_lipschitz {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) {K : ℝ≥0} (hlip : LipschitzWith K (cutoffDrift h R))
    (t s : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    localODEFlow h R t s u₀ =
      TauCeti.flowOfLipschitz (cutoffDrift h R) hlip (t - s) u₀ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ localODEFlow h R (τ + s) s u₀
  have hγ : ∀ τ : ℝ, HasDerivAt γ (cutoffDrift h R (γ τ)) τ := fun τ ↦
    (hasDerivAt_localODEFlow hh hR s (τ + s) u₀).comp_add_const τ s
  have heq := TauCeti.eq_flowOfLipschitz hlip hγ (t - s)
  simpa [γ, sub_add_cancel, zero_add, localODEFlow_self] using heq

/-- Joint `C²` regularity of the cutoff ODE flow `(t, s, u₀) ↦ localODEFlow h R t s u₀`. -/
theorem contDiff_localODEFlow {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 2 fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      localODEFlow h R p.1.1 p.1.2 p.2 := by
  obtain ⟨K, hlip⟩ := lipschitzWith_cutoffDrift (hh.of_le (by norm_num)) hR
  have hφ := TauCeti.contDiff_flowOfLipschitz 1 (cutoffDrift h R) hlip (contDiff_cutoffDrift hh hR)
  have hfun : (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦ localODEFlow h R p.1.1 p.1.2 p.2) =
      (Function.uncurry (TauCeti.flowOfLipschitz (cutoffDrift h R) hlip)) ∘
        fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦ (p.1.1 - p.1.2, p.2) := by
    funext ⟨⟨t, s⟩, u₀⟩
    exact localODEFlow_eq_flowOfLipschitz_of_lipschitz hh hR hlip t s u₀
  rw [hfun]
  have hmap : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦ (p.1.1 - p.1.2, p.2)) :=
    ((contDiff_fst.comp contDiff_fst).sub (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  exact (hφ.of_le (by norm_num)).comp hmap

/-- Initial-time derivative of `localODEFlow h R`:
`∂_s x(t, s, u₀) = -Φ(t, s, u₀) (cutoffDrift h R u₀)`. -/
theorem hasDerivAt_localODEFlow_snd {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) (t s : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ localODEFlow h R t r u₀)
      (-(variationalMatrix h R t s u₀ (cutoffDrift h R u₀))) s := by
  have hcd : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ localODEFlow h R t q.1 q.2) :=
    ((contDiff_localODEFlow hh hR).of_le (by norm_num)).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hdiff : DifferentiableAt ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ localODEFlow h R t q.1 q.2) (s, u₀) :=
    hcd.differentiable one_ne_zero (s, u₀)
  have hderiv : HasDerivAt (fun r ↦ localODEFlow h R r s u₀) (cutoffDrift h R u₀) s := by
    simpa [localODEFlow_self] using hasDerivAt_localODEFlow hh hR s s u₀
  have htrans : (fun r ↦ localODEFlow h R t r (localODEFlow h R r s u₀)) =ᶠ[𝓝 s]
      fun _ ↦ localODEFlow h R t s u₀ :=
    Eventually.of_forall fun r ↦ localODEFlow_trans hh hR t r s u₀
  rw [variationalMatrix_def]
  exact hasDerivAt_flow_snd (f := fun _ ↦ cutoffDrift h R) hdiff (localODEFlow_self h R s u₀)
    hderiv htrans

/-- Fundamental-theorem step for `localODEFlow` along any `C¹` curve `p` on `Set.uIcc a b` with
arbitrary fixed target time `t`. -/
theorem localODEFlow_sub_eq_integral {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) {p p' : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hp : ∀ s ∈ Set.uIcc a b, HasDerivAt p (p' s) s)
    (hp' : ContinuousOn p' (Set.uIcc a b)) (t : ℝ) :
    localODEFlow h R t b (p b) - localODEFlow h R t a (p a) =
      ∫ s in a..b, variationalMatrix h R t s (p s) (p' s - cutoffDrift h R (p s)) := by
  have hu_cd : ContDiffOn ℝ 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ localODEFlow h R t q.1 q.2) Set.univ :=
    (((contDiff_localODEFlow hh hR).of_le (by norm_num)).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).contDiffOn
  have hp_cont : ContinuousOn p (Set.uIcc a b) :=
    fun s hs ↦ (hp s hs).continuousAt.continuousWithinAt
  have hdiff_cont : ContinuousOn (fun s ↦ p' s - cutoffDrift h R (p s)) (Set.uIcc a b) :=
    hp'.sub ((contDiff_cutoffDrift hh hR).continuous.comp_continuousOn hp_cont)
  have hsub := flow_sub_eq_integral (u := localODEFlow h R) (f := fun _ ↦ cutoffDrift h R)
    isOpen_univ (fun _ _ ↦ Set.mem_univ _) hu_cd (fun s _ ↦ localODEFlow_self h R s (p s))
    (fun s _ ↦ by simpa [localODEFlow_self] using hasDerivAt_localODEFlow hh hR s s (p s))
    (fun s _ ↦ Eventually.of_forall fun r ↦ localODEFlow_trans hh hR t r s (p s))
    hp hdiff_cont
  simpa only [variationalMatrix_def] using hsub

end LocalODEFlowAlekseev

/-! ### 3. SA Noises, Alekseev Error Terms, and Alternative Representation -/

section SAAlekseev

/-- Piecewise-continuous discretization error `ζ₁(s) = h(x_k) - h(x̄(s))` for `s ∈ [t_k, t_{k+1})`
(Eq. (4.2)). -/
noncomputable def saDiscretizationNoise {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  h (x (ProbabilityTheory.stepClockIndex a s)) - h (ProbabilityTheory.interpolatedPath a x s)

/-- Definitional expansion of `saDiscretizationNoise`. -/
theorem saDiscretizationNoise_def {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    saDiscretizationNoise h a x s =
      h (x (ProbabilityTheory.stepClockIndex a s)) -
        h (ProbabilityTheory.interpolatedPath a x s) := by rfl

/-- Piecewise-constant martingale noise `ζ₂(s) = M_{k+1}` for `s ∈ [t_k, t_{k+1})`
(Eq. (4.3)). -/
noncomputable def saMartingaleNoise {d : ℕ}
    (a : ℕ → ℝ) (M : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  M (ProbabilityTheory.stepClockIndex a s + 1)

/-- Definitional expansion of `saMartingaleNoise`. -/
theorem saMartingaleNoise_def {d : ℕ}
    (a : ℕ → ℝ) (M : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    saMartingaleNoise a M s = M (ProbabilityTheory.stepClockIndex a s + 1) := by rfl

/-- Discretization error term `W_n` in Theorem 4.2 (Eq. (4.8)). -/
noncomputable def saErrorWn {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.Ico n₀ n,
    ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
      variationalMatrix h R (ProbabilityTheory.stepClock a n) s
        (ProbabilityTheory.interpolatedPath a x s)
        (h (x k) - h (ProbabilityTheory.interpolatedPath a x s))

/-- Definitional expansion of `saErrorWn`. -/
theorem saErrorWn_def {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) :
    saErrorWn h R a x n₀ n =
      ∑ k ∈ Finset.Ico n₀ n,
        ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
          variationalMatrix h R (ProbabilityTheory.stepClock a n) s
            (ProbabilityTheory.interpolatedPath a x s)
            (h (x k) - h (ProbabilityTheory.interpolatedPath a x s)) := by rfl

/-- Non-previsible stochastic error term `S̃_n` in Theorem 4.2 (Eq. (4.9)). -/
noncomputable def saTildeSn {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (a : ℕ → ℝ) (x M : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.Ico n₀ n,
    (∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
      variationalMatrix h R (ProbabilityTheory.stepClock a n) s
        (ProbabilityTheory.interpolatedPath a x s)) (M (k + 1))

/-- Definitional expansion of `saTildeSn`. -/
theorem saTildeSn_def {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (a : ℕ → ℝ) (x M : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) :
    saTildeSn h R a x M n₀ n =
      ∑ k ∈ Finset.Ico n₀ n,
        (∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
          variationalMatrix h R (ProbabilityTheory.stepClock a n) s
            (ProbabilityTheory.interpolatedPath a x s)) (M (k + 1)) := by rfl

/-- Previsible matrix coefficient `α_{k+1, n}(u) := ∫_{t_k}^{t_{k+1}} Φ(t_n, s, u) ds`
used in `S_n = ∑_{k = n₀}^{n - 1} α_{k+1, n}(x_k) M_{k+1}`. -/
noncomputable def saCoeffAlpha {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (a : ℕ → ℝ) (u : EuclideanSpace ℝ (Fin d)) (k n : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
    variationalMatrix h R (ProbabilityTheory.stepClock a n) s u

/-- Definitional expansion of `saCoeffAlpha`. -/
theorem saCoeffAlpha_def {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (a : ℕ → ℝ) (u : EuclideanSpace ℝ (Fin d)) (k n : ℕ) :
    saCoeffAlpha h R a u k n =
      ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
        variationalMatrix h R (ProbabilityTheory.stepClock a n) s u := by rfl

/-- Martingale-difference sum `S_n` in Theorem 4.2 (Eq. (4.10)). -/
noncomputable def saSn {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (a : ℕ → ℝ) (x M : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.Ico n₀ n,
    (∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
      variationalMatrix h R (ProbabilityTheory.stepClock a n) s (x k)) (M (k + 1))

/-- Definitional expansion of `saSn`. -/
theorem saSn_def {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (a : ℕ → ℝ) (x M : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) :
    saSn h R a x M n₀ n =
      ∑ k ∈ Finset.Ico n₀ n,
        (∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
          variationalMatrix h R (ProbabilityTheory.stepClock a n) s (x k)) (M (k + 1)) := by rfl

/-- Decomposition of `S_n` in terms of the previsible matrix weights `saCoeffAlpha`:
`S_n = ∑_{k = n₀}^{n - 1} α_{k+1, n}(x_k) M_{k+1}`. -/
theorem saSn_eq_sum_saCoeffAlpha {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (a : ℕ → ℝ) (x M : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) :
    saSn h R a x M n₀ n =
      ∑ k ∈ Finset.Ico n₀ n, saCoeffAlpha h R a (x k) k n (M (k + 1)) := by
  rw [saSn_def]
  simp_rw [saCoeffAlpha_def]

private lemma intervalIntegral_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : ℝ → E →L[ℝ] F} {a b : ℝ} (hL : IntervalIntegrable L volume a b) (v : E) :
    (∫ s in a..b, L s) v = ∫ s in a..b, L s v := by
  exact ((ContinuousLinearMap.apply ℝ F v).intervalIntegral_comp_comm hL).symm

private lemma continuousOn_interpolatedPath_Icc {d : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ContinuousOn (ProbabilityTheory.interpolatedPath a x)
      (Set.Icc (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1))) := by
  have haff : Continuous (fun s : ℝ ↦
      x k + ((s - ProbabilityTheory.stepClock a k) / a k) • (x (k + 1) - x k)) := by fun_prop
  exact haff.continuousOn.congr fun s hs ↦ ProbabilityTheory.interpolatedPath_eq_on_Icc ha x hs

private lemma uIcc_stepClock_succ {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (k : ℕ) :
    Set.uIcc (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) =
      Set.Icc (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) :=
  Set.uIcc_of_le (by rw [ProbabilityTheory.stepClock_succ]; linarith [ha k])

private lemma affineCell_eq_interpolatedPath {d : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x M : ℕ → EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hstep : x (k + 1) = x k + a k • (h (x k) + M (k + 1))) {s : ℝ}
    (hs : s ∈ Set.Icc (ProbabilityTheory.stepClock a k)
      (ProbabilityTheory.stepClock a (k + 1))) :
    x k + (s - ProbabilityTheory.stepClock a k) • (h (x k) + M (k + 1)) =
      ProbabilityTheory.interpolatedPath a x s := by
  rw [ProbabilityTheory.interpolatedPath_eq_on_Icc ha x hs, hstep, add_sub_cancel_left,
    smul_smul, div_mul_cancel₀ _ (ha k).ne']

private lemma hasDerivAt_affineCell {d : ℕ} (x₀ v : EuclideanSpace ℝ (Fin d)) (t₀ s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ x₀ + (r - t₀) • v) v s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
  have h2 : HasDerivAt (fun r : ℝ ↦ (r - t₀) • v) ((1 : ℝ) • v) s := h1.smul_const v
  simpa [one_smul] using h2.const_add x₀

private lemma localODEFlow_stepClock_cell {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x M : ℕ → EuclideanSpace ℝ (Fin d)} {k n : ℕ}
    (hstep : x (k + 1) = x k + a k • (h (x k) + M (k + 1))) :
    localODEFlow h R (ProbabilityTheory.stepClock a n)
        (ProbabilityTheory.stepClock a (k + 1)) (x (k + 1)) -
      localODEFlow h R (ProbabilityTheory.stepClock a n)
        (ProbabilityTheory.stepClock a k) (x k) =
      (∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
        variationalMatrix h R (ProbabilityTheory.stepClock a n) s
          (ProbabilityTheory.interpolatedPath a x s)
          (h (x k) - cutoffDrift h R (ProbabilityTheory.interpolatedPath a x s))) +
      (∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
        variationalMatrix h R (ProbabilityTheory.stepClock a n) s
          (ProbabilityTheory.interpolatedPath a x s)) (M (k + 1)) := by
  let t_k := ProbabilityTheory.stepClock a k
  let t_k1 := ProbabilityTheory.stepClock a (k + 1)
  let t_n := ProbabilityTheory.stepClock a n
  let ℓ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x k + (s - t_k) • (h (x k) + M (k + 1))
  have hℓ_left : ℓ t_k = x k := by simp [ℓ]
  have hℓ_right : ℓ t_k1 = x (k + 1) := by
    simp only [ℓ, t_k1, t_k, ProbabilityTheory.stepClock_succ, add_sub_cancel_left]
    exact hstep.symm
  have hftc := localODEFlow_sub_eq_integral hh hR (p := ℓ) (a := t_k) (b := t_k1)
    (fun s _ ↦ hasDerivAt_affineCell (x k) (h (x k) + M (k + 1)) t_k s)
    continuousOn_const t_n
  rw [hℓ_left, hℓ_right] at hftc
  have huIcc : Set.uIcc t_k t_k1 = Set.Icc t_k t_k1 := uIcc_stepClock_succ ha k
  have hℓ_eq : EqOn ℓ (ProbabilityTheory.interpolatedPath a x) (Set.uIcc t_k t_k1) := by
    rw [huIcc]
    exact fun s hs ↦ affineCell_eq_interpolatedPath ha hstep hs
  have hcongr :
      ∫ s in t_k..t_k1,
        variationalMatrix h R t_n s (ℓ s) (h (x k) + M (k + 1) - cutoffDrift h R (ℓ s)) =
      ∫ s in t_k..t_k1,
        (variationalMatrix h R t_n s (ProbabilityTheory.interpolatedPath a x s)
          (h (x k) - cutoffDrift h R (ProbabilityTheory.interpolatedPath a x s)) +
        variationalMatrix h R t_n s (ProbabilityTheory.interpolatedPath a x s) (M (k + 1))) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [hℓ_eq hs]
    have hsplit : h (x k) + M (k + 1) -
        cutoffDrift h R (ProbabilityTheory.interpolatedPath a x s) =
        (h (x k) - cutoffDrift h R (ProbabilityTheory.interpolatedPath a x s)) + M (k + 1) := by
      abel
    rw [hsplit, map_add]
  have hΦ_cont : ContinuousOn
      (fun s ↦ variationalMatrix h R t_n s (ProbabilityTheory.interpolatedPath a x s))
      (Set.uIcc t_k t_k1) := by
    rw [huIcc]
    exact (continuous_variationalMatrix hh hR).comp_continuousOn
      ((continuousOn_const.prodMk continuousOn_id).prodMk
        (continuousOn_interpolatedPath_Icc ha x k))
  have hc_cont : ContinuousOn
      (fun s ↦ h (x k) - cutoffDrift h R (ProbabilityTheory.interpolatedPath a x s))
      (Set.uIcc t_k t_k1) := by
    rw [huIcc]
    exact continuousOn_const.sub
      ((contDiff_cutoffDrift hh hR).continuous.comp_continuousOn
        (continuousOn_interpolatedPath_Icc ha x k))
  have hint1 : IntervalIntegrable
      (fun s ↦ variationalMatrix h R t_n s (ProbabilityTheory.interpolatedPath a x s)
        (h (x k) - cutoffDrift h R (ProbabilityTheory.interpolatedPath a x s)))
      volume t_k t_k1 := (hΦ_cont.clm_apply hc_cont).intervalIntegrable
  have hintΦ : IntervalIntegrable
      (fun s ↦ variationalMatrix h R t_n s (ProbabilityTheory.interpolatedPath a x s))
      volume t_k t_k1 := hΦ_cont.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun s ↦ variationalMatrix h R t_n s (ProbabilityTheory.interpolatedPath a x s) (M (k + 1)))
      volume t_k t_k1 := (hΦ_cont.clm_apply continuousOn_const).intervalIntegrable
  rw [hftc, hcongr, intervalIntegral.integral_add hint1 hint2,
    ← intervalIntegral_clm_apply hintΦ (M (k + 1))]

/-- Unconditional cutoff-drift version of Theorem 4.2 (Eq. (4.7)):
valid for every SA sample path without requiring the path to stay in `Metric.closedBall 0 R`. -/
theorem alternativeExp_xnViaAlekseev_cutoff {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x M : ℕ → EuclideanSpace ℝ (Fin d)} {n₀ n : ℕ} (hn : n₀ ≤ n)
    (hrec : ∀ k ∈ Finset.Ico n₀ n, x (k + 1) = x k + a k • (h (x k) + M (k + 1))) :
    x n = localODEFlow h R (ProbabilityTheory.stepClock a n)
        (ProbabilityTheory.stepClock a n₀) (x n₀) +
      (∑ k ∈ Finset.Ico n₀ n,
        ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
          variationalMatrix h R (ProbabilityTheory.stepClock a n) s
            (ProbabilityTheory.interpolatedPath a x s)
            (h (x k) - cutoffDrift h R (ProbabilityTheory.interpolatedPath a x s))) +
      saSn h R a x M n₀ n + (saTildeSn h R a x M n₀ n - saSn h R a x M n₀ n) := by
  let F : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    localODEFlow h R (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a k) (x k)
  have htele : ∑ k ∈ Finset.Ico n₀ n, (F (k + 1) - F k) = F n - F n₀ := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub := Finset.sum_range_sub (fun j ↦ F (n₀ + j)) (n - n₀)
    have hadd : n₀ + (n - n₀) = n := Nat.add_sub_of_le hn
    simpa [Nat.add_assoc, hadd] using hsub
  have hFn : F n = x n := localODEFlow_self h R (ProbabilityTheory.stepClock a n) (x n)
  have hsum : ∑ k ∈ Finset.Ico n₀ n, (F (k + 1) - F k) =
      (∑ k ∈ Finset.Ico n₀ n,
        ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
          variationalMatrix h R (ProbabilityTheory.stepClock a n) s
            (ProbabilityTheory.interpolatedPath a x s)
            (h (x k) - cutoffDrift h R (ProbabilityTheory.interpolatedPath a x s))) +
      saTildeSn h R a x M n₀ n := by
    rw [saTildeSn_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact localODEFlow_stepClock_cell hh hR ha (hrec k hk)
  rw [htele, hFn] at hsum
  have hx : x n = F n₀ +
      (∑ k ∈ Finset.Ico n₀ n,
        ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
          variationalMatrix h R (ProbabilityTheory.stepClock a n) s
            (ProbabilityTheory.interpolatedPath a x s)
            (h (x k) - cutoffDrift h R (ProbabilityTheory.interpolatedPath a x s))) +
      saTildeSn h R a x M n₀ n := by
    have h1 := eq_add_of_sub_eq' hsum
    rw [h1]; abel
  rw [hx]; abel

/-- Deterministic form of Theorem 4.2 (Eq. (4.7)) whenever the
interpolated trajectory `x̄` stays inside `Metric.closedBall 0 R` on `[t_{n₀}, t_n]`. -/
theorem alternativeExp_xnViaAlekseev_of_closedBall {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x M : ℕ → EuclideanSpace ℝ (Fin d)} {n₀ n : ℕ} (hn : n₀ ≤ n)
    (hrec : ∀ k ∈ Finset.Ico n₀ n, x (k + 1) = x k + a k • (h (x k) + M (k + 1)))
    (hball : ∀ s ∈ Set.Icc (ProbabilityTheory.stepClock a n₀) (ProbabilityTheory.stepClock a n),
      ProbabilityTheory.interpolatedPath a x s ∈ Metric.closedBall 0 R) :
    x n = localODEFlow h R (ProbabilityTheory.stepClock a n)
        (ProbabilityTheory.stepClock a n₀) (x n₀) +
      saErrorWn h R a x n₀ n + saSn h R a x M n₀ n +
      (saTildeSn h R a x M n₀ n - saSn h R a x M n₀ n) := by
  have hcut := alternativeExp_xnViaAlekseev_cutoff hh hR ha hn hrec
  have hWn : (∑ k ∈ Finset.Ico n₀ n,
        ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
          variationalMatrix h R (ProbabilityTheory.stepClock a n) s
            (ProbabilityTheory.interpolatedPath a x s)
            (h (x k) - cutoffDrift h R (ProbabilityTheory.interpolatedPath a x s))) =
      saErrorWn h R a x n₀ n := by
    rw [saErrorWn_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_stepClock_succ ha k] at hs
    have hmono := (ProbabilityTheory.stepClock_strictMono ha).monotone
    have hs_all : s ∈ Set.Icc (ProbabilityTheory.stepClock a n₀)
        (ProbabilityTheory.stepClock a n) :=
      ⟨(hmono hk.1).trans hs.1, hs.2.trans (hmono hk.2)⟩
    rw [cutoffDrift_eq_on_closedBall h hR (hball s hs_all)]
  rwa [hWn] at hcut

/-- **Theorem 4.2** (Eq. (4.7)) on the event
`saEventG a x (Metric.ball 0 R) n₀ n`. -/
theorem alternativeExp_xnViaAlekseev {d : ℕ} {Ω : Type*}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hrec : IsSARecursion h a x M)
    {n₀ n : ℕ} (hn : n₀ ≤ n) {ω : Ω} (hω : ω ∈ saEventG a x (Metric.ball 0 R) n₀ n) :
    x n ω = localODEFlow h R (ProbabilityTheory.stepClock a n)
        (ProbabilityTheory.stepClock a n₀) (x n₀ ω) +
      saErrorWn h R a (fun k ↦ x k ω) n₀ n +
      saSn h R a (fun k ↦ x k ω) (fun k ↦ M k ω) n₀ n +
      (saTildeSn h R a (fun k ↦ x k ω) (fun k ↦ M k ω) n₀ n -
        saSn h R a (fun k ↦ x k ω) (fun k ↦ M k ω) n₀ n) := by
  refine alternativeExp_xnViaAlekseev_of_closedBall hh hR ha (x := fun k ↦ x k ω)
    (M := fun k ↦ M k ω) hn (fun k _ ↦ (isSARecursion_iff.mp hrec) k ω) ?_
  intro s hs
  exact Metric.ball_subset_closedBall ((mem_saEventG_iff.mp hω) s hs)

/-- Corollary of `alternativeExp_xnViaAlekseev` on the Lyapunov sublevel event
`saEventG a x (lyapunovSublevel V domV r) n₀ n` whenever `V^r ⊆ Metric.ball 0 R`. -/
theorem alternativeExp_xnViaAlekseev_of_mem_sublevel {d : ℕ} {Ω : Type*}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {domV : Set (EuclideanSpace ℝ (Fin d))} {r R : ℝ}
    (hR : 0 < R) (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 R)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hrec : IsSARecursion h a x M)
    {n₀ n : ℕ} (hn : n₀ ≤ n) {ω : Ω}
    (hω : ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n) :
    x n ω = localODEFlow h R (ProbabilityTheory.stepClock a n)
        (ProbabilityTheory.stepClock a n₀) (x n₀ ω) +
      saErrorWn h R a (fun k ↦ x k ω) n₀ n +
      saSn h R a (fun k ↦ x k ω) (fun k ↦ M k ω) n₀ n +
      (saTildeSn h R a (fun k ↦ x k ω) (fun k ↦ M k ω) n₀ n -
        saSn h R a (fun k ↦ x k ω) (fun k ↦ M k ω) n₀ n) :=
  alternativeExp_xnViaAlekseev hh hR ha hrec hn
    (mem_saEventG_iff.mpr fun s hs ↦ hball ((mem_saEventG_iff.mp hω) s hs))

private lemma ae_stepClockIndex_eq {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (k : ℕ) :
    ∀ᵐ s ∂volume,
      s ∈ Set.uIoc (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) →
      ProbabilityTheory.stepClockIndex a s = k := by
  have hle : ProbabilityTheory.stepClock a k ≤ ProbabilityTheory.stepClock a (k + 1) := by
    rw [ProbabilityTheory.stepClock_succ]; linarith [ha k]
  have hne : ∀ᵐ s ∂volume, s ≠ ProbabilityTheory.stepClock a (k + 1) := by
    rw [ae_iff]; simp
  filter_upwards [hne] with s hs_ne hs_mem
  rw [Set.uIoc_of_le hle] at hs_mem
  exact ProbabilityTheory.stepClockIndex_eq_of_mem_Ico ha
    ⟨hs_mem.1.le, lt_of_le_of_ne hs_mem.2 hs_ne⟩

private lemma ae_restrict_stepClockIndex_eq {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (k : ℕ) :
    ∀ᵐ s ∂volume.restrict
      (Set.uIoc (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1))),
      ProbabilityTheory.stepClockIndex a s = k :=
  (ae_restrict_iff' measurableSet_uIoc).mpr (ae_stepClockIndex_eq ha k)

private lemma sum_Ico_intervalIntegral_stepClock {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℕ → ℝ} {f : ℝ → E} {n₀ n : ℕ} (hn : n₀ ≤ n)
    (hf : ∀ k, IntervalIntegrable f volume
      (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1))) :
    ∑ k ∈ Finset.Ico n₀ n,
      ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1), f s =
    ∫ s in ProbabilityTheory.stepClock a n₀..ProbabilityTheory.stepClock a n, f s := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun j ↦
    ProbabilityTheory.stepClock a (n₀ + j)) (f := f) (n := n - n₀)
    (fun j _ ↦ by simpa [Nat.add_assoc] using hf (n₀ + j))
  have hadd : n₀ + (n - n₀) = n := Nat.add_sub_of_le hn
  simpa [Nat.add_assoc, hadd] using hsum

/-- Integral perturbed-ODE form Eq. (4.4) for `x̄(t_n)`. -/
theorem perturbedODE_interpolatedPath {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : Continuous h)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x M : ℕ → EuclideanSpace ℝ (Fin d)} {n₀ n : ℕ} (hn : n₀ ≤ n)
    (hrec : ∀ k ∈ Finset.Ico n₀ n, x (k + 1) = x k + a k • (h (x k) + M (k + 1))) :
    ProbabilityTheory.interpolatedPath a x (ProbabilityTheory.stepClock a n) =
      ProbabilityTheory.interpolatedPath a x (ProbabilityTheory.stepClock a n₀) +
        (∫ s in ProbabilityTheory.stepClock a n₀..ProbabilityTheory.stepClock a n,
          h (ProbabilityTheory.interpolatedPath a x s)) +
        (∫ s in ProbabilityTheory.stepClock a n₀..ProbabilityTheory.stepClock a n,
          saDiscretizationNoise h a x s) +
        (∫ s in ProbabilityTheory.stepClock a n₀..ProbabilityTheory.stepClock a n,
          saMartingaleNoise a M s) := by
  have hcell_int_h : ∀ k : ℕ, IntervalIntegrable
      (fun s ↦ h (ProbabilityTheory.interpolatedPath a x s)) volume
      (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) := fun k ↦ by
    have hcont : ContinuousOn (fun s ↦ h (ProbabilityTheory.interpolatedPath a x s))
        (Set.uIcc (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1))) := by
      rw [uIcc_stepClock_succ ha k]
      exact hh.comp_continuousOn (continuousOn_interpolatedPath_Icc ha x k)
    exact hcont.intervalIntegrable
  have hcell_int_ζ1 : ∀ k : ℕ, IntervalIntegrable (saDiscretizationNoise h a x) volume
      (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) := fun k ↦ by
    have hbase : IntervalIntegrable
        (fun s ↦ h (x k) - h (ProbabilityTheory.interpolatedPath a x s)) volume
        (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) :=
      intervalIntegrable_const.sub (hcell_int_h k)
    refine hbase.congr_ae ?_
    filter_upwards [ae_restrict_stepClockIndex_eq ha k] with s hs
    simp [saDiscretizationNoise_def, hs]
  have hcell_int_ζ2 : ∀ k : ℕ, IntervalIntegrable (saMartingaleNoise a M) volume
      (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) := fun k ↦ by
    have hbase : IntervalIntegrable (fun _ : ℝ ↦ M (k + 1)) volume
        (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) :=
      intervalIntegrable_const
    refine hbase.congr_ae ?_
    filter_upwards [ae_restrict_stepClockIndex_eq ha k] with s hs
    simp [saMartingaleNoise_def, hs]
  rw [ProbabilityTheory.interpolatedPath_stepClock ha,
    ProbabilityTheory.interpolatedPath_stepClock ha,
    ← sum_Ico_intervalIntegral_stepClock hn hcell_int_h,
    ← sum_Ico_intervalIntegral_stepClock hn hcell_int_ζ1,
    ← sum_Ico_intervalIntegral_stepClock hn hcell_int_ζ2]
  have htele : ∑ k ∈ Finset.Ico n₀ n, (x (k + 1) - x k) = x n - x n₀ := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub := Finset.sum_range_sub (fun j ↦ x (n₀ + j)) (n - n₀)
    have hadd : n₀ + (n - n₀) = n := Nat.add_sub_of_le hn
    simpa [Nat.add_assoc, hadd] using hsub
  have hstep_sum : ∑ k ∈ Finset.Ico n₀ n, (x (k + 1) - x k) =
      (∑ k ∈ Finset.Ico n₀ n,
        ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
          h (ProbabilityTheory.interpolatedPath a x s)) +
      (∑ k ∈ Finset.Ico n₀ n,
        ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
          saDiscretizationNoise h a x s) +
      (∑ k ∈ Finset.Ico n₀ n,
        ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
          saMartingaleNoise a M s) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hζ1 : ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
        saDiscretizationNoise h a x s =
      ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
        (h (x k) - h (ProbabilityTheory.interpolatedPath a x s)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_stepClockIndex_eq ha k] with s hs hmem
      simp [saDiscretizationNoise_def, hs hmem]
    have hζ2 : ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
        saMartingaleNoise a M s =
      ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1), M (k + 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_stepClockIndex_eq ha k] with s hs hmem
      simp [saMartingaleNoise_def, hs hmem]
    rw [hζ1, hζ2, intervalIntegral.integral_sub intervalIntegrable_const (hcell_int_h k),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      ProbabilityTheory.stepClock_succ, add_sub_cancel_left, hrec k hk,
      add_sub_cancel_left, smul_add]
    abel
  rw [htele] at hstep_sum
  have hx := eq_add_of_sub_eq' hstep_sum
  rw [hx]; abel

/-- Integral Alekseev representation Eq. (4.5) for `x̄(t_n)` when the
interpolated trajectory remains in `Metric.closedBall 0 R`. -/
theorem alekseev_saIterates {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x M : ℕ → EuclideanSpace ℝ (Fin d)} {n₀ n : ℕ} (hn : n₀ ≤ n)
    (hrec : ∀ k ∈ Finset.Ico n₀ n, x (k + 1) = x k + a k • (h (x k) + M (k + 1)))
    (hball : ∀ s ∈ Set.Icc (ProbabilityTheory.stepClock a n₀) (ProbabilityTheory.stepClock a n),
      ProbabilityTheory.interpolatedPath a x s ∈ Metric.closedBall 0 R) :
    ProbabilityTheory.interpolatedPath a x (ProbabilityTheory.stepClock a n) =
      localODEFlow h R (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a n₀)
        (ProbabilityTheory.interpolatedPath a x (ProbabilityTheory.stepClock a n₀)) +
      (∫ s in ProbabilityTheory.stepClock a n₀..ProbabilityTheory.stepClock a n,
        variationalMatrix h R (ProbabilityTheory.stepClock a n) s
          (ProbabilityTheory.interpolatedPath a x s) (saDiscretizationNoise h a x s)) +
      (∫ s in ProbabilityTheory.stepClock a n₀..ProbabilityTheory.stepClock a n,
        variationalMatrix h R (ProbabilityTheory.stepClock a n) s
          (ProbabilityTheory.interpolatedPath a x s) (saMartingaleNoise a M s)) := by
  have hΦ_cont : ∀ k : ℕ, ContinuousOn
      (fun s ↦ variationalMatrix h R (ProbabilityTheory.stepClock a n) s
        (ProbabilityTheory.interpolatedPath a x s))
      (Set.uIcc (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1))) :=
    fun k ↦ by
      rw [uIcc_stepClock_succ ha k]
      exact (continuous_variationalMatrix hh hR).comp_continuousOn
        ((continuousOn_const.prodMk continuousOn_id).prodMk
          (continuousOn_interpolatedPath_Icc ha x k))
  have hint1 : ∀ k : ℕ, IntervalIntegrable
      (fun s ↦ variationalMatrix h R (ProbabilityTheory.stepClock a n) s
        (ProbabilityTheory.interpolatedPath a x s) (saDiscretizationNoise h a x s)) volume
      (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) := fun k ↦ by
    have hbase : IntervalIntegrable
        (fun s ↦ variationalMatrix h R (ProbabilityTheory.stepClock a n) s
          (ProbabilityTheory.interpolatedPath a x s)
          (h (x k) - h (ProbabilityTheory.interpolatedPath a x s))) volume
        (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) := by
      have hdiff_cont : ContinuousOn
          (fun s ↦ h (x k) - h (ProbabilityTheory.interpolatedPath a x s))
          (Set.uIcc (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1))) := by
        rw [uIcc_stepClock_succ ha k]
        exact continuousOn_const.sub
          (hh.continuous.comp_continuousOn (continuousOn_interpolatedPath_Icc ha x k))
      exact ((hΦ_cont k).clm_apply hdiff_cont).intervalIntegrable
    refine hbase.congr_ae ?_
    filter_upwards [ae_restrict_stepClockIndex_eq ha k] with s hs
    simp [saDiscretizationNoise_def, hs]
  have hint2 : ∀ k : ℕ, IntervalIntegrable
      (fun s ↦ variationalMatrix h R (ProbabilityTheory.stepClock a n) s
        (ProbabilityTheory.interpolatedPath a x s) (saMartingaleNoise a M s)) volume
      (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) := fun k ↦ by
    have hbase : IntervalIntegrable
        (fun s ↦ variationalMatrix h R (ProbabilityTheory.stepClock a n) s
          (ProbabilityTheory.interpolatedPath a x s) (M (k + 1))) volume
        (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) :=
      ((hΦ_cont k).clm_apply continuousOn_const).intervalIntegrable
    refine hbase.congr_ae ?_
    filter_upwards [ae_restrict_stepClockIndex_eq ha k] with s hs
    simp [saMartingaleNoise_def, hs]
  have h1 : (∫ s in ProbabilityTheory.stepClock a n₀..ProbabilityTheory.stepClock a n,
      variationalMatrix h R (ProbabilityTheory.stepClock a n) s
        (ProbabilityTheory.interpolatedPath a x s) (saDiscretizationNoise h a x s)) =
      saErrorWn h R a x n₀ n := by
    rw [← sum_Ico_intervalIntegral_stepClock hn hint1, saErrorWn_def]
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_stepClockIndex_eq ha k] with s hs hmem
    simp [saDiscretizationNoise_def, hs hmem]
  have h2 : (∫ s in ProbabilityTheory.stepClock a n₀..ProbabilityTheory.stepClock a n,
      variationalMatrix h R (ProbabilityTheory.stepClock a n) s
        (ProbabilityTheory.interpolatedPath a x s) (saMartingaleNoise a M s)) =
      saTildeSn h R a x M n₀ n := by
    rw [← sum_Ico_intervalIntegral_stepClock hn hint2, saTildeSn_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral_clm_apply (hΦ_cont k).intervalIntegrable]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_stepClockIndex_eq ha k] with s hs hmem
    simp [saMartingaleNoise_def, hs hmem]
  rw [ProbabilityTheory.interpolatedPath_stepClock ha,
    ProbabilityTheory.interpolatedPath_stepClock ha, h1, h2]
  have halt := alternativeExp_xnViaAlekseev_of_closedBall hh hR ha hn hrec hball
  rw [halt]; abel

/-! ### 4. Continuity and Previsibility (`ℱ k`-Measurability) of `α_{k+1, n}` -/

/-- The integrated variational matrix `u ↦ α_{k+1, n}(u)` is continuous. -/
theorem continuous_saCoeffAlpha {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) (a : ℕ → ℝ) (k n : ℕ) :
    Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ saCoeffAlpha h R a u k n := by
  have hfun : (fun u : EuclideanSpace ℝ (Fin d) ↦ saCoeffAlpha h R a u k n) =
      fun u ↦ ∫ s in ProbabilityTheory.stepClock a k..ProbabilityTheory.stepClock a (k + 1),
        variationalMatrix h R (ProbabilityTheory.stepClock a n) s u :=
    funext fun u ↦ saCoeffAlpha_def h R a u k n
  rw [hfun]
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      variationalMatrix h R (ProbabilityTheory.stepClock a n) p.2 p.1) :=
    (continuous_variationalMatrix hh hR).comp
      ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont _ _

/-- Previsibility of `α_{k+1, n}`: for any `ℱ`-adapted iterate sequence `x`, the random matrix
`ω ↦ α_{k+1, n}(x_k(ω))` is strongly `ℱ k`-measurable. -/
theorem stronglyMeasurable_saCoeffAlpha {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) (a : ℕ → ℝ)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx : StronglyAdapted ℱ x) (k n : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ saCoeffAlpha h R a (x k ω) k n) :=
  (continuous_saCoeffAlpha hh hR a k n).comp_stronglyMeasurable (hx k)

/-- `ω ↦ S_n(ω)` is strongly `ℱ n`-measurable whenever `x` is `ℱ`-adapted and `M (k + 1)` is
`ℱ (k + 1)`-measurable for all `k`. -/
theorem stronglyMeasurable_saSn {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) (a : ℕ → ℝ)
    {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx : StronglyAdapted ℱ x)
    (hM : ∀ k, StronglyMeasurable[ℱ (k + 1)] (M (k + 1))) (n₀ n : ℕ) :
    StronglyMeasurable[ℱ n]
      (fun ω ↦ saSn h R a (fun k ↦ x k ω) (fun k ↦ M k ω) n₀ n) := by
  have hfun : (fun ω ↦ saSn h R a (fun k ↦ x k ω) (fun k ↦ M k ω) n₀ n) =
      fun ω ↦ ∑ k ∈ Finset.Ico n₀ n, saCoeffAlpha h R a (x k ω) k n (M (k + 1) ω) :=
    funext fun ω ↦ saSn_eq_sum_saCoeffAlpha h R a (fun k ↦ x k ω) (fun k ↦ M k ω) n₀ n
  rw [hfun]
  refine Finset.stronglyMeasurable_fun_sum (Finset.Ico n₀ n) fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hα : StronglyMeasurable[ℱ n] (fun ω ↦ saCoeffAlpha h R a (x k ω) k n) :=
    (stronglyMeasurable_saCoeffAlpha hh hR a hx k n).mono (ℱ.mono hk.2.le)
  have hMk : StronglyMeasurable[ℱ n] (M (k + 1)) :=
    (hM k).mono (ℱ.mono hk.2)
  have heval : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact heval.comp_stronglyMeasurable (hα.prodMk hMk)

end SAAlekseev

end Papers.arxiv_1506_08657
