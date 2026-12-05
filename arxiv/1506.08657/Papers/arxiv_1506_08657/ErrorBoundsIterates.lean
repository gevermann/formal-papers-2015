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

public import Papers.arxiv_1506_08657.Alekseev
public import Papers.arxiv_1506_08657.Defs
public import Papers.arxiv_1506_08657.ErrorBoundsFlow

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5 Discrete-Time Iterate and Error Bounds

Formalization of Section 5 (Lemmas 5.5–5.11 and Theorem 5.1, lines 927–1161) of Thoppe and
Borkar (`arXiv:1506.08657v6`): `saSupIco`, Lemma 5.5, `sum_exp_neg_stepClock_mul_le`,
Lemmas 5.6–5.11 (including Lemma 5.9 on `G_n` only), and Theorem 5.1 (`K > 0`). All constants
depend only on `(h, xStar, V, domV, r, lam', κ, Ktilde, Rcut)`.

## Main declarations

* `Papers.arxiv_1506_08657.saSupIco`, `integral_exp_neg_mul_norm_interpolatedPath_sub_le`,
  `sum_exp_neg_stepClock_mul_le`, `norm_saErrorWn_le`, `norm_saTildeSn_sub_saSn_le`
* `Papers.arxiv_1506_08657.norm_iterate_sub_localODEFlow_le`,
  `norm_iterate_succ_sub_localODEFlow_le`, `saApproxErr_le_of_mem_saEventG`,
  `saEqErr_le_of_mem_saEventG`, `bound_saApproxErr_and_saEqErr`,
  `bound_saApproxErr_and_saEqErr_of_isLyapunovAssump`

## Source correspondence

* Lemma 5.5: `integral_exp_neg_mul_norm_interpolatedPath_sub_le`
* Lemma 5.6: `norm_saErrorWn_le`
* Lemma 5.7: `norm_saTildeSn_sub_saSn_le`
* Lemma 5.8: `norm_iterate_sub_localODEFlow_le`
* Lemma 5.9: `norm_iterate_succ_sub_localODEFlow_le`
* Lemma 5.10: `saApproxErr_le_of_mem_saEventG`
* Lemma 5.11: `saEqErr_le_of_mem_saEventG`
* Theorem 5.1: `bound_saApproxErr_and_saEqErr`
-/

public section

open Filter MeasureTheory Set
open ProbabilityTheory (interpolatedPath stepClock)
open scoped NNReal Topology

namespace Papers.arxiv_1506_08657

universe u

/-! ### 1. Finite-Interval Supremum API `saSupIco` -/

section SupIco

/-- Supremum `sup_{n₀ ≤ k < n} f k`, defaulting to `0` when `n ≤ n₀`. -/
noncomputable def saSupIco (f : ℕ → ℝ) (n₀ n : ℕ) : ℝ :=
  if h : n₀ < n then (Finset.Ico n₀ n).sup' (Finset.nonempty_Ico.mpr h) f else 0

/-- Definitional expansion of `saSupIco`. -/
theorem saSupIco_def (f : ℕ → ℝ) (n₀ n : ℕ) :
    saSupIco f n₀ n =
      if h : n₀ < n then (Finset.Ico n₀ n).sup' (Finset.nonempty_Ico.mpr h) f else 0 := by rfl

@[simp] theorem saSupIco_of_le {f : ℕ → ℝ} {n₀ n : ℕ} (h : n ≤ n₀) : saSupIco f n₀ n = 0 := by
  rw [saSupIco_def, dite_eq_right]; exact fun hk ↦ (not_lt_of_ge h hk).elim

theorem saSupIco_eq_sup' {f : ℕ → ℝ} {n₀ n : ℕ} (h : n₀ < n) :
    saSupIco f n₀ n = (Finset.Ico n₀ n).sup' (Finset.nonempty_Ico.mpr h) f := by
  rw [saSupIco_def, dite_eq_left h]

theorem le_saSupIco {f : ℕ → ℝ} {n₀ k n : ℕ} (hk : k ∈ Finset.Ico n₀ n) :
    f k ≤ saSupIco f n₀ n := by
  rw [saSupIco_eq_sup' ((Finset.mem_Ico.mp hk).1.trans_lt (Finset.mem_Ico.mp hk).2)]
  exact Finset.le_sup' f hk

theorem saSupIco_le {f : ℕ → ℝ} {n₀ n : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k ∈ Finset.Ico n₀ n, f k ≤ B) : saSupIco f n₀ n ≤ B := by
  by_cases hn : n₀ < n
  · rw [saSupIco_eq_sup' hn]; exact Finset.sup'_le _ _ hB
  · rw [saSupIco_of_le (not_lt.mp hn)]; exact hB0

theorem saSupIco_nonneg {f : ℕ → ℝ} {n₀ n : ℕ} (hf : ∀ k ∈ Finset.Ico n₀ n, 0 ≤ f k) :
    0 ≤ saSupIco f n₀ n := by
  by_cases hn : n₀ < n
  · exact (hf n₀ (Finset.mem_Ico.mpr ⟨le_rfl, hn⟩)).trans
      (le_saSupIco (Finset.mem_Ico.mpr ⟨le_rfl, hn⟩))
  · rw [saSupIco_of_le (not_lt.mp hn)]

theorem saSupIco_mono {f : ℕ → ℝ} {n₀ m n : ℕ}
    (hf : ∀ k ∈ Finset.Ico n₀ n, 0 ≤ f k) (hmn : m ≤ n) :
    saSupIco f n₀ m ≤ saSupIco f n₀ n :=
  saSupIco_le (saSupIco_nonneg hf) fun _ hk ↦ le_saSupIco
    (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.trans_le hmn⟩)

theorem saSupIco_le_saSupIco {f g : ℕ → ℝ} {n₀ n : ℕ}
    (hfg : ∀ k ∈ Finset.Ico n₀ n, f k ≤ g k) : saSupIco f n₀ n ≤ saSupIco g n₀ n := by
  by_cases hn : n₀ < n
  · rw [saSupIco_eq_sup' hn]; exact Finset.sup'_le _ _ fun k hk ↦ (hfg k hk).trans (le_saSupIco hk)
  · rw [saSupIco_of_le (not_lt.mp hn), saSupIco_of_le (not_lt.mp hn)]

theorem saSupIco_succ_eq_sup' {f : ℕ → ℝ} {n₀ n : ℕ} (hn : n₀ ≤ n) :
    saSupIco f n₀ (n + 1) = (Finset.Icc n₀ n).sup' (Finset.nonempty_Icc.mpr hn) f := by
  have hlt := Nat.lt_succ_of_le hn
  rw [saSupIco_eq_sup' hlt]
  exact Finset.sup'_congr (Finset.nonempty_Ico.mpr hlt) (by ext k; simp) fun _ _ ↦ rfl

theorem le_saSupIco_succ {f : ℕ → ℝ} {n₀ k n : ℕ} (hk₁ : n₀ ≤ k) (hk₂ : k ≤ n) :
    f k ≤ saSupIco f n₀ (n + 1) :=
  le_saSupIco (Finset.mem_Ico.mpr ⟨hk₁, Nat.lt_succ_of_le hk₂⟩)

theorem saSupIco_succ_le {f : ℕ → ℝ} {n₀ n : ℕ} {B : ℝ} (hn : n₀ ≤ n)
    (hB : ∀ k ∈ Finset.Icc n₀ n, f k ≤ B) : saSupIco f n₀ (n + 1) ≤ B := by
  rw [saSupIco_succ_eq_sup' hn]; exact Finset.sup'_le _ _ hB

end SupIco

/-! ### 2. Auxiliary Analytic and Forward-Invariance Lemmas -/

section AuxHelpers

private lemma norm_le_one_add_sq {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1 / 2)]

private lemma saErrRHS_nonneg {d : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (M : ℕ → EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) (n₀ n : ℕ) :
    0 ≤ s + saSupIco a n₀ n + saSupIco (fun k ↦ a k * ‖M (k + 1)‖ ^ 2) n₀ n :=
  add_nonneg (add_nonneg hs (saSupIco_nonneg fun k _ ↦ ha k))
    (saSupIco_nonneg fun k _ ↦ mul_nonneg (ha k) (sq_nonneg _))

private lemma errRHS_le_succ {d : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (M : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (n₀ n : ℕ) :
    s + saSupIco a n₀ n + saSupIco (fun k ↦ a k * ‖M (k + 1)‖ ^ 2) n₀ n ≤
      s + saSupIco a n₀ (n + 1) + saSupIco (fun k ↦ a k * ‖M (k + 1)‖ ^ 2) n₀ (n + 1) :=
  add_le_add (add_le_add_right (saSupIco_mono (fun k _ ↦ ha k) (Nat.le_succ n)) s)
    (saSupIco_mono (fun k _ ↦ mul_nonneg (ha k) (sq_nonneg _)) (Nat.le_succ n))

private lemma exists_lipschitz_on_closedBall {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {Rcut : ℝ} (hR : 0 < Rcut) :
    ∃ L_h ≥ (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rcut,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rcut,
        ‖h x - h y‖ ≤ L_h * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := lipschitzWith_cutoffDrift (hh.of_le (by norm_num)) hR
  refine ⟨(K : ℝ), K.coe_nonneg, fun x hx y hy ↦ ?_⟩
  rw [← cutoffDrift_eq_on_closedBall h hR hx, ← cutoffDrift_eq_on_closedBall h hR hy]
  simpa only [dist_eq_norm] using hK.norm_sub_le x y

private lemma norm_h_le_of_mem_sublevel {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {domV : Set (EuclideanSpace ℝ (Fin d))} {r Rcut L_h : ℝ}
    (hx0 : h xStar = 0) (hxStar_sub : xStar ∈ lyapunovSublevel V domV r)
    (hK : IsCompact (lyapunovSublevel V domV r))
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) (hLh0 : 0 ≤ L_h)
    (hLh : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rcut,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rcut,
        ‖h x - h y‖ ≤ L_h * ‖x - y‖)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ lyapunovSublevel V domV r) :
    ‖h u‖ ≤ L_h * lyapunovRadius xStar V domV r :=
  calc ‖h u‖ = ‖h u - h xStar‖ := by rw [hx0, sub_zero]
    _ ≤ L_h * ‖u - xStar‖ := hLh _ (Metric.ball_subset_closedBall (hball hu))
        xStar (Metric.ball_subset_closedBall (hball hxStar_sub))
    _ ≤ L_h * lyapunovRadius xStar V domV r :=
        mul_le_mul_of_nonneg_left (norm_sub_le_lyapunovRadius hK hu) hLh0

private lemma stepClock_sub_succ (a : ℕ → ℝ) (k : ℕ) :
    stepClock a (k + 1) - stepClock a k = a k := by
  rw [ProbabilityTheory.stepClock_succ, add_sub_cancel_left]

private lemma uIcc_stepClock_succ {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (k : ℕ) :
    Set.uIcc (stepClock a k) (stepClock a (k + 1)) =
      Set.Icc (stepClock a k) (stepClock a (k + 1)) :=
  Set.uIcc_of_le (by rw [ProbabilityTheory.stepClock_succ]; linarith [ha k])

private lemma continuousOn_interpolatedPath_Icc {d : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ContinuousOn (interpolatedPath a x) (Set.Icc (stepClock a k) (stepClock a (k + 1))) :=
  (by fun_prop : Continuous fun s : ℝ ↦
      x k + ((s - stepClock a k) / a k) • (x (k + 1) - x k)).continuousOn.congr
    fun _ hs ↦ ProbabilityTheory.interpolatedPath_eq_on_Icc ha x hs

private lemma intervalIntegrable_exp_mul_norm_interp {d : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (c lam t_n : ℝ) (k : ℕ) :
    IntervalIntegrable (fun s ↦ c * (Real.exp (-lam * (t_n - s)) *
        ‖interpolatedPath a x s - interpolatedPath a x (stepClock a k)‖))
      volume (stepClock a k) (stepClock a (k + 1)) :=
  ContinuousOn.intervalIntegrable <| by
    rw [uIcc_stepClock_succ (fun j ↦ (ha j).le) k]
    exact continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul
      (((continuousOn_interpolatedPath_Icc ha x k).sub continuousOn_const).norm))

private lemma norm_integral_stepClock_le_of_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {F : ℝ → E} {k : ℕ}
    (hF_int : IntervalIntegrable F volume (stepClock a k) (stepClock a (k + 1))) {c lam t_n : ℝ}
    (hpt : ∀ s ∈ Set.Icc (stepClock a k) (stepClock a (k + 1)),
      ‖F s‖ ≤ c * (Real.exp (-lam * (t_n - s)) *
        ‖interpolatedPath a x s - interpolatedPath a x (stepClock a k)‖)) :
    ‖∫ s in stepClock a k..stepClock a (k + 1), F s‖ ≤
      c * ∫ s in stepClock a k..stepClock a (k + 1), Real.exp (-lam * (t_n - s)) *
        ‖interpolatedPath a x s - interpolatedPath a x (stepClock a k)‖ := by
  have hle : stepClock a k ≤ stepClock a (k + 1) := by
    rw [ProbabilityTheory.stepClock_succ]; linarith [ha k]
  exact (intervalIntegral.norm_integral_le_integral_norm hle).trans
    ((intervalIntegral.integral_mono_on hle hF_int.norm
      (intervalIntegrable_exp_mul_norm_interp ha x c lam t_n k) hpt).trans_eq
        (intervalIntegral.integral_const_mul _ _))

private lemma continuousOn_variationalMatrix_interp {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {Rcut : ℝ} (hR : 0 < Rcut) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t_n : ℝ) (k : ℕ) :
    ContinuousOn (fun s ↦ variationalMatrix h Rcut t_n s (interpolatedPath a x s))
      (Set.uIcc (stepClock a k) (stepClock a (k + 1))) := by
  rw [uIcc_stepClock_succ (fun j ↦ (ha j).le) k]
  exact (continuous_variationalMatrix hh hR).comp_continuousOn
    ((continuousOn_const.prodMk continuousOn_id).prodMk
      (continuousOn_interpolatedPath_Icc ha x k))

private lemma interpolatedPath_mem_of_mem_saEventG {d : ℕ} {Ω : Type*} {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} {n₀ k n : ℕ} (hk1 : n₀ ≤ k) (hk2 : k + 1 ≤ n)
    {ω : Ω} (hω : ω ∈ saEventG a x S n₀ n) {s : ℝ}
    (hs : s ∈ Set.Icc (stepClock a k) (stepClock a (k + 1))) :
    interpolatedPath a (fun j ↦ x j ω) s ∈ S := by
  have hmono := (ProbabilityTheory.stepClock_strictMono ha).monotone
  exact (mem_saEventG_iff.mp hω) s ⟨(hmono hk1).trans hs.1, hs.2.trans (hmono hk2)⟩

private lemma continuous_drift_localODEFlow {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {Rcut : ℝ} (hR : 0 < Rcut) (s₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous fun τ ↦ h (localODEFlow h Rcut τ s₀ u₀) :=
  hh.continuous.comp (continuous_iff_continuousAt.mpr fun τ ↦
    (hasDerivAt_localODEFlow hh hR s₀ τ u₀).continuousAt)

section FlowSublevelHelpers

variable {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)} (hA1 : IsDriftAssump h xStar)
  {V : EuclideanSpace ℝ (Fin d) → ℝ} {domV : Set (EuclideanSpace ℝ (Fin d))} {r Rcut : ℝ}
  (hdomV : IsOpen domV) (hV : ContDiffOn ℝ 1 V domV)
  (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
  (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
  (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)

include hA1 hdomV hV hVpos hK hR hball

private lemma localODEFlow_mem_sublevel_of_lyapunov {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu₀ : u₀ ∈ lyapunovSublevel V domV r) {s : ℝ} :
    ∀ t ≥ s, localODEFlow h Rcut t s u₀ ∈ lyapunovSublevel V domV r ∧
      HasDerivAt (fun τ ↦ localODEFlow h Rcut τ s u₀) (h (localODEFlow h Rcut t s u₀)) t := by
  have hV_diff : ∀ x ∈ domV, HasFDerivAt V (fderiv ℝ V x) x := fun x hx ↦
    ((hV.differentiableOn one_ne_zero x hx).differentiableAt (hdomV.mem_nhds hx)).hasFDerivAt
  have hV_neg : ∀ x ∈ domV, fderiv ℝ V x (h x) ≤ 0 := fun x hx ↦ by
    by_cases hxeq : x = xStar
    · subst hxeq; rw [hA1.eq_zero, map_zero]
    · exact (hVpos x hx hxeq).2.le
  have hVu₀_le : V u₀ ≤ r := (mem_lyapunovSublevel_iff.mp hu₀).2
  have hK_sub : IsCompact {x ∈ domV | (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x =
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) u₀ ∧ V x ≤ V u₀} := by
    convert isCompact_lyapunovSublevel_of_le hK hV.continuousOn hVu₀_le using 1
    ext x; simp [lyapunovSublevel_def]
  obtain ⟨γ, hγ0, hγ, _⟩ := ODE.existsUnique_globalForward_of_lyapunov_compactSublevel
    hdomV (hA1.contDiff.contDiffOn.of_le (by norm_num)) hV_diff hV_neg 0
    (fun _ _ ↦ rfl) (mem_lyapunovSublevel_iff.mp hu₀).1 hK_sub
  intro t ht
  have hγ_ball : ∀ σ ∈ Set.Icc s t, γ (σ - s) ∈ Metric.closedBall 0 Rcut := fun σ hσ ↦
    Metric.ball_subset_closedBall (hball (mem_lyapunovSublevel_iff.mpr
      ⟨(hγ _ (sub_nonneg.mpr hσ.1)).1, (hγ _ (sub_nonneg.mpr hσ.1)).2.2.1.trans hVu₀_le⟩))
  have hγ_deriv : ∀ σ ∈ Set.Icc s t,
      HasDerivWithinAt (fun u ↦ γ (u - s)) (h (γ (σ - s))) (Set.Icc s t) σ := fun σ hσ ↦
    ((hγ (σ - s) (sub_nonneg.mpr hσ.1)).2.2.2.comp_sub_const σ s).hasDerivWithinAt
  have heqt : localODEFlow h Rcut t s u₀ = γ (t - s) := by
    simpa [sub_self, hγ0] using (localODEFlow_eq_of_hasDerivWithinAt_Icc hA1.contDiff hR ht
      hγ_ball hγ_deriv t ⟨ht, le_rfl⟩).symm
  have hmemr : localODEFlow h Rcut t s u₀ ∈ lyapunovSublevel V domV r := by
    rw [heqt]; exact mem_lyapunovSublevel_iff.mpr
      ⟨(hγ _ (sub_nonneg.mpr ht)).1, (hγ _ (sub_nonneg.mpr ht)).2.2.1.trans hVu₀_le⟩
  exact ⟨hmemr, (hasDerivAt_localODEFlow hA1.contDiff hR s t u₀).congr_deriv
    (cutoffDrift_eq_on_closedBall h hR (Metric.ball_subset_closedBall (hball hmemr)))⟩

private lemma localODEFlow_sub_eq_integral_of_mem_sublevel {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu₀ : u₀ ∈ lyapunovSublevel V domV r) {s₀ t₁ t₂ : ℝ} (hs₁ : s₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    localODEFlow h Rcut t₂ s₀ u₀ - localODEFlow h Rcut t₁ s₀ u₀ =
      ∫ τ in t₁..t₂, h (localODEFlow h Rcut τ s₀ u₀) := by
  have hflow := localODEFlow_mem_sublevel_of_lyapunov hA1 hdomV hV hVpos hK hR hball hu₀ (s := s₀)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ ↦ localODEFlow h Rcut τ s₀ u₀)
    (fun τ hτ ↦ by rw [Set.uIcc_of_le ht₁₂] at hτ; exact (hflow τ (hs₁.trans hτ.1)).2)
    ((continuous_drift_localODEFlow hA1.contDiff hR s₀ u₀).intervalIntegrable t₁ t₂)).symm

private lemma norm_localODEFlow_sub_le_of_mem_sublevel {L_h : ℝ}
    (hxStar_sub : xStar ∈ lyapunovSublevel V domV r) (hLh0 : 0 ≤ L_h)
    (hLh : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rcut,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rcut,
        ‖h x - h y‖ ≤ L_h * ‖x - y‖)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ lyapunovSublevel V domV r)
    {s₀ t₁ t₂ : ℝ} (hs₁ : s₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    ‖localODEFlow h Rcut t₂ s₀ u₀ - localODEFlow h Rcut t₁ s₀ u₀‖ ≤
      (t₂ - t₁) * (L_h * lyapunovRadius xStar V domV r) := by
  rw [localODEFlow_sub_eq_integral_of_mem_sublevel hA1 hdomV hV hVpos hK hR hball hu₀ hs₁ ht₁₂]
  refine (intervalIntegral.norm_integral_le_integral_norm ht₁₂).trans
    ((intervalIntegral.integral_mono_on ht₁₂
      ((continuous_drift_localODEFlow hA1.contDiff hR s₀ u₀).norm.intervalIntegrable t₁ t₂)
      intervalIntegrable_const fun τ hτ ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]))
  exact norm_h_le_of_mem_sublevel hA1.eq_zero hxStar_sub hK hball hLh0 hLh
    (localODEFlow_mem_sublevel_of_lyapunov hA1 hdomV hV hVpos hK hR hball hu₀ τ
      (hs₁.trans hτ.1)).1

end FlowSublevelHelpers

private lemma sum_Ico_intervalIntegral_stepClock {a : ℕ → ℝ} {f : ℝ → ℝ} {n₀ n : ℕ}
    (hn : n₀ ≤ n)
    (hf : ∀ k, IntervalIntegrable f volume (stepClock a k) (stepClock a (k + 1))) :
    ∑ k ∈ Finset.Ico n₀ n, ∫ s in stepClock a k..stepClock a (k + 1), f s =
      ∫ s in stepClock a n₀..stepClock a n, f s := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j ↦ stepClock a (n₀ + j)) (f := f) (n := n - n₀)
    (fun j _ ↦ by simpa [Nat.add_assoc] using hf (n₀ + j))
  simpa [Nat.add_assoc, Nat.add_sub_of_le hn] using hsum

private lemma saSupIco_mul_norm_le_add_sq {d : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (M : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) :
    saSupIco (fun k ↦ a k * ‖M (k + 1)‖) n₀ n ≤
      saSupIco a n₀ n + saSupIco (fun k ↦ a k * ‖M (k + 1)‖ ^ 2) n₀ n := by
  refine saSupIco_le (add_nonneg (saSupIco_nonneg fun k _ ↦ ha k)
    (saSupIco_nonneg fun k _ ↦ mul_nonneg (ha k) (sq_nonneg _))) fun k hk ↦ ?_
  exact ((mul_le_mul_of_nonneg_left (norm_le_one_add_sq (M (k + 1))) (ha k)).trans_eq
    (by ring)).trans (add_le_add (le_saSupIco (f := a) hk)
      (le_saSupIco (f := fun j ↦ a j * ‖M (j + 1)‖ ^ 2) hk))

end AuxHelpers

/-! ### 3. Lemma 5.5 and Exponential Sum Helper -/

section CellEstimates

/-- **Lemma 5.5** (`arXiv:1506.08657v6`): cell integral bound on `G_n`. -/
theorem integral_exp_neg_mul_norm_interpolatedPath_sub_le {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {domV : Set (EuclideanSpace ℝ (Fin d))} {r Rcut : ℝ}
    (hh : ContDiff ℝ 2 h) (hx0 : h xStar = 0)
    (hxStar_sub : xStar ∈ lyapunovSublevel V domV r)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) :
    ∃ K₅ ≥ (0 : ℝ), ∀ {Ω : Type u} {lam : ℝ}, 0 ≤ lam →
      ∀ (a : ℕ → ℝ), (∀ j, 0 < a j) →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ k n : ℕ}, n₀ ≤ k → k + 1 ≤ n →
      ∀ {ω : Ω}, ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
        ∫ s in stepClock a k..stepClock a (k + 1),
          Real.exp (-lam * (stepClock a n - s)) *
            ‖interpolatedPath a (fun j ↦ x j ω) s -
              interpolatedPath a (fun j ↦ x j ω) (stepClock a k)‖ ≤
          K₅ * (1 + ‖M (k + 1) ω‖) *
            Real.exp (-lam * (stepClock a n - stepClock a (k + 1))) * a k ^ 2 := by
  obtain ⟨L_h, hLh0, hLh⟩ := exists_lipschitz_on_closedBall hh hR
  let R_V := lyapunovRadius xStar V domV r
  have hRV0 : 0 ≤ R_V := lyapunovRadius_nonneg
  let K₅ := max (L_h * R_V) 1
  refine ⟨K₅, by positivity, fun {Ω lam} hlam a ha x M hrec {n₀ k n} hk₁ hk₂ {ω} hω ↦ ?_⟩
  set xω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ x j ω
  let t_k := stepClock a k; let t_k1 := stepClock a (k + 1); let t_n := stepClock a n
  have htk_le : t_k ≤ t_k1 := by
    rw [show t_k1 = t_k + a k from ProbabilityTheory.stepClock_succ a k]; linarith [ha k]
  have hhxk := norm_h_le_of_mem_sublevel hx0 hxStar_sub hK hball hLh0 hLh
    (saEventG_mem_iterate ha hk₁ (hk₂.trans' (Nat.le_succ k)) hω)
  have hint_lhs : IntervalIntegrable (fun s ↦ Real.exp (-lam * (t_n - s)) *
      ‖interpolatedPath a xω s - interpolatedPath a xω t_k‖) volume t_k t_k1 := by
    simpa only [one_mul] using intervalIntegrable_exp_mul_norm_interp ha xω 1 lam t_n k
  let B := K₅ * (1 + ‖M (k + 1) ω‖) * Real.exp (-lam * (t_n - t_k1)) * a k
  have hpt : ∀ s ∈ Set.Icc t_k t_k1, Real.exp (-lam * (t_n - s)) *
      ‖interpolatedPath a xω s - interpolatedPath a xω t_k‖ ≤ B := fun s hs ↦ by
    have hexp_le : Real.exp (-lam * (t_n - s)) ≤ Real.exp (-lam * (t_n - t_k1)) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2])
    have hnorm_diff : ‖interpolatedPath a xω s - interpolatedPath a xω t_k‖ ≤
        K₅ * (1 + ‖M (k + 1) ω‖) * a k := by
      have hrec_k : xω (k + 1) = xω k + a k • (h (xω k) + M (k + 1) ω) :=
        (isSARecursion_iff.mp hrec) k ω
      rw [ProbabilityTheory.interpolatedPath_eq_on_Icc ha _ hs,
        ProbabilityTheory.interpolatedPath_stepClock ha, add_sub_cancel_left,
        hrec_k, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (ha k).ne',
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.1)]
      have hvec : ‖h (xω k) + M (k + 1) ω‖ ≤ K₅ * (1 + ‖M (k + 1) ω‖) := by
        have h1 : ‖h (xω k) + M (k + 1) ω‖ ≤ L_h * R_V + ‖M (k + 1) ω‖ :=
          (norm_add_le (h (xω k)) (M (k + 1) ω)).trans (add_le_add_left hhxk _)
        nlinarith [le_max_left (L_h * R_V) 1, le_max_right (L_h * R_V) 1,
          norm_nonneg (M (k + 1) ω)]
      exact (mul_le_mul (by linarith [hs.2, stepClock_sub_succ a k]) hvec (norm_nonneg _)
        (ha k).le).trans_eq (by ring)
    exact (mul_le_mul hexp_le hnorm_diff (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (by dsimp only [B]; ring)
  exact (intervalIntegral.integral_mono_on htk_le hint_lhs intervalIntegrable_const hpt).trans_eq
    (by simp only [intervalIntegral.integral_const, smul_eq_mul, B, t_k1, t_k,
      stepClock_sub_succ]; ring)

/-- Exponential step-size sum bound
`∑ k ∈ [n₀, n), exp (-lam * (t_n - t_{k+1})) * a_k ≤ exp lam / lam`. -/
theorem sum_exp_neg_stepClock_mul_le {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha1 : ∀ k, a k ≤ 1) {lam : ℝ} (hlam : 0 < lam) {n₀ n : ℕ} (hn : n₀ ≤ n) :
    ∑ k ∈ Finset.Ico n₀ n, Real.exp (-lam * (stepClock a n - stepClock a (k + 1))) * a k ≤
      Real.exp lam / lam := by
  let t_n := stepClock a n
  have hcell : ∀ k ∈ Finset.Ico n₀ n,
      Real.exp (-lam * (t_n - stepClock a (k + 1))) * a k ≤
        Real.exp lam * ∫ s in stepClock a k..stepClock a (k + 1), Real.exp (-lam * (t_n - s)) :=
    fun k _ ↦ by
      let t_k := stepClock a k; let t_k1 := stepClock a (k + 1)
      have htk_le : t_k ≤ t_k1 := by
        rw [show t_k1 = t_k + a k from ProbabilityTheory.stepClock_succ a k]; linarith [ha0 k]
      have hpt : ∀ s ∈ Set.Icc t_k t_k1,
          Real.exp (-lam * (t_n - t_k1)) ≤ Real.exp lam * Real.exp (-lam * (t_n - s)) :=
        fun s hs ↦ by
          rw [← Real.exp_add, Real.exp_le_exp]
          have := (sub_le_sub_left hs.1 t_k1).trans_eq (stepClock_sub_succ a k) |>.trans (ha1 k)
          nlinarith
      have hint := intervalIntegral.integral_mono_on htk_le intervalIntegrable_const
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) t_k t_k1) hpt
      rwa [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
        stepClock_sub_succ, mul_comm (a k)] at hint
  have hsum_le : ∑ k ∈ Finset.Ico n₀ n, Real.exp (-lam * (t_n - stepClock a (k + 1))) * a k ≤
      Real.exp lam * ∫ s in stepClock a n₀..t_n, Real.exp (-lam * (t_n - s)) :=
    (Finset.sum_le_sum hcell).trans <| by
      rw [← Finset.mul_sum, sum_Ico_intervalIntegral_stepClock hn
        (fun k ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hF : ∀ s ∈ Set.uIcc (stepClock a n₀) t_n,
      HasDerivAt (fun u ↦ (1 / lam) * Real.exp (-lam * (t_n - u)))
        (Real.exp (-lam * (t_n - s))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -lam * (t_n - u)) lam s := by
      simpa using ((hasDerivAt_id s).const_sub t_n).const_mul (-lam)
    refine ((h1.exp).const_mul (1 / lam)).congr_deriv ?_; field_simp [hlam.ne']
  have hint_val : ∫ s in stepClock a n₀..t_n, Real.exp (-lam * (t_n - s)) ≤ 1 / lam := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) _ _), sub_self, mul_zero, Real.exp_zero,
      mul_one]
    linarith [show 0 ≤ (1 / lam) * Real.exp (-lam * (t_n - stepClock a n₀)) by positivity]
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left hint_val (Real.exp_pos _).le).trans_eq (by ring))

private lemma sum_Ico_le_of_cell_exp_bound {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) {n₀ n : ℕ} (hn : n₀ ≤ n) {C : ℝ} (hC : 0 ≤ C) {g : ℕ → ℝ}
    (hg : ∀ k ∈ Finset.Ico n₀ n,
      g k ≤ C * (Real.exp (-lam * (stepClock a n - stepClock a (k + 1))) * a k)) :
    ∑ k ∈ Finset.Ico n₀ n, g k ≤ C * (Real.exp lam / lam) :=
  (Finset.sum_le_sum hg).trans <| by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp_neg_stepClock_mul_le ha0 ha1 hlam hn) hC

end CellEstimates

/-! ### 4. Lemmas 5.6–5.11 and Theorem 5.1 -/

section ErrorBoundsSection

variable {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
  {domV : Set (EuclideanSpace ℝ (Fin d))} {r Rcut lam' κ Ktilde : ℝ}

/-- **Lemma 5.6** (`arXiv:1506.08657v6`): uniform bound on `‖W_n‖` on `G_n`. -/
theorem norm_saErrorWn_le (hA1 : IsDriftAssump h xStar) (hr : 0 < r) (hdomV : IsOpen domV)
    (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) (hlam' : 0 < lam')
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₆ ≥ (0 : ℝ), ∀ {Ω : Type u} (a : ℕ → ℝ), (∀ k, 0 < a k ∧ a k ≤ 1) →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ n : ℕ}, n₀ ≤ n →
      ∀ {ω : Ω}, ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
        ‖saErrorWn h Rcut a (fun j ↦ x j ω) n₀ n‖ ≤
          K₆ * (saSupIco a n₀ n + saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖) n₀ n) := by
  have hxStar_sub : xStar ∈ lyapunovSublevel V domV r :=
    mem_lyapunovSublevel_iff.mpr ⟨hxStar, by rw [hV0]; exact hr.le⟩
  obtain ⟨L_h, hLh0, hLh⟩ := exists_lipschitz_on_closedBall hA1.contDiff hR
  obtain ⟨K₃, hK₃0, hPhi⟩ := norm_variationalMatrix_le hA1 hr hdomV hxStar hV hV0 hVpos hK
    hR hball hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₅, hK₅0, hcell5⟩ := integral_exp_neg_mul_norm_interpolatedPath_sub_le
    hA1.contDiff hA1.eq_zero hxStar_sub hK hR hball
  let lam := decayRateLambda Ktilde lam' κ
  have hlam_pos : 0 < lam := decayRateLambda_pos hKtilde hlam' hκ1
  refine ⟨K₃ * L_h * K₅ * (Real.exp lam / lam), by positivity,
    fun {Ω} a ha x M hrec {n₀ n} hn {ω} hω ↦ ?_⟩
  set xω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ x j ω
  let t_n := stepClock a n
  have ha_pos : ∀ k, 0 < a k := fun k ↦ (ha k).1
  have hmono := (ProbabilityTheory.stepClock_strictMono ha_pos).monotone
  let S_sup := saSupIco a n₀ n + saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖) n₀ n
  have hS_nn : 0 ≤ S_sup := add_nonneg (saSupIco_nonneg fun k _ ↦ (ha_pos k).le)
    (saSupIco_nonneg fun k _ ↦ mul_nonneg (ha_pos k).le (norm_nonneg _))
  have hcell_bound : ∀ k ∈ Finset.Ico n₀ n,
      ‖∫ s in stepClock a k..stepClock a (k + 1),
        variationalMatrix h Rcut t_n s (interpolatedPath a xω s)
          (h (xω k) - h (interpolatedPath a xω s))‖ ≤
        (K₃ * L_h * K₅ * S_sup) * (Real.exp (-lam * (t_n - stepClock a (k + 1))) * a k) := by
    intro k hk; rw [Finset.mem_Ico] at hk
    let t_k := stepClock a k; let t_k1 := stepClock a (k + 1)
    have hcont : ContinuousOn (fun s ↦ variationalMatrix h Rcut t_n s (interpolatedPath a xω s)
        (h (xω k) - h (interpolatedPath a xω s))) (Set.uIcc t_k t_k1) := by
      refine (continuousOn_variationalMatrix_interp hA1.contDiff hR ha_pos xω t_n k).clm_apply ?_
      rw [uIcc_stepClock_succ (fun j ↦ (ha_pos j).le) k]
      exact continuousOn_const.sub (hA1.contDiff.continuous.comp_continuousOn
        (continuousOn_interpolatedPath_Icc ha_pos xω k))
    have hxk_sub := saEventG_mem_iterate ha_pos hk.1 hk.2.le hω
    have hpt : ∀ s ∈ Set.Icc t_k t_k1,
        ‖variationalMatrix h Rcut t_n s (interpolatedPath a xω s)
            (h (xω k) - h (interpolatedPath a xω s))‖ ≤
          (K₃ * L_h) * (Real.exp (-lam * (t_n - s)) *
            ‖interpolatedPath a xω s - interpolatedPath a xω t_k‖) := fun s hs ↦ by
      have hxs := interpolatedPath_mem_of_mem_saEventG ha_pos hk.1 hk.2 hω hs
      have hh_b : ‖h (xω k) - h (interpolatedPath a xω s)‖ ≤
          L_h * ‖interpolatedPath a xω s - interpolatedPath a xω t_k‖ := by
        rw [ProbabilityTheory.interpolatedPath_stepClock ha_pos,
          norm_sub_rev (interpolatedPath a xω s) (xω k)]
        exact hLh _ (Metric.ball_subset_closedBall (hball hxk_sub)) _
          (Metric.ball_subset_closedBall (hball hxs))
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (hPhi _ hxs s t_n (hs.2.trans (hmono hk.2))) hh_b (norm_nonneg _)
        (mul_nonneg hK₃0 (Real.exp_pos _).le))).trans_eq (by ring)
    have hak_le : (1 + ‖M (k + 1) ω‖) * a k ≤ S_sup := by
      have := le_saSupIco (f := a) (Finset.mem_Ico.mpr hk)
      have := le_saSupIco (f := fun j ↦ a j * ‖M (j + 1) ω‖) (Finset.mem_Ico.mpr hk)
      dsimp only [S_sup]
      linarith [show (1 + ‖M (k + 1) ω‖) * a k = a k + a k * ‖M (k + 1) ω‖ by ring]
    have hint := (norm_integral_stepClock_le_of_bound ha_pos xω hcont.intervalIntegrable hpt).trans
      (mul_le_mul_of_nonneg_left (hcell5 hlam_pos.le a ha_pos x M hrec hk.1 hk.2 hω)
        (mul_nonneg hK₃0 hLh0))
    refine hint.trans ?_
    rw [show K₃ * L_h * (K₅ * (1 + ‖M (k + 1) ω‖) * Real.exp (-lam * (t_n - t_k1)) * a k ^ 2) =
      (K₃ * L_h * K₅) * ((1 + ‖M (k + 1) ω‖) * a k) *
        (Real.exp (-lam * (t_n - t_k1)) * a k) by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hak_le (by positivity))
      (mul_nonneg (Real.exp_pos _).le (ha_pos k).le)).trans_eq (by ring)
  rw [saErrorWn_def]
  exact (norm_sum_le _ _).trans ((sum_Ico_le_of_cell_exp_bound (fun k ↦ (ha_pos k).le)
    (fun k ↦ (ha k).2) hlam_pos hn (by positivity) hcell_bound).trans_eq (by ring))

/-- **Lemma 5.7** (`arXiv:1506.08657v6`): uniform bound on
`‖S̃_n - S_n‖` on `G_n`. -/
theorem norm_saTildeSn_sub_saSn_le (hA1 : IsDriftAssump h xStar) (hr : 0 < r) (hdomV : IsOpen domV)
    (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) (hlam' : 0 < lam')
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₇ ≥ (0 : ℝ), ∀ {Ω : Type u} (a : ℕ → ℝ), (∀ k, 0 < a k ∧ a k ≤ 1) →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ n : ℕ}, n₀ ≤ n →
      ∀ {ω : Ω}, ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
        ‖saTildeSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n -
            saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ ≤
          K₇ * (saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖) n₀ n +
            saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ n) := by
  have hxStar_sub : xStar ∈ lyapunovSublevel V domV r :=
    mem_lyapunovSublevel_iff.mpr ⟨hxStar, by rw [hV0]; exact hr.le⟩
  obtain ⟨K₄, hK₄0, hPhiDiff⟩ := norm_variationalMatrix_sub_le hA1 hr hdomV hxStar hV hV0 hVpos
    hK hR hball hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₅, hK₅0, hcell5⟩ := integral_exp_neg_mul_norm_interpolatedPath_sub_le
    hA1.contDiff hA1.eq_zero hxStar_sub hK hR hball
  let lam := decayRateLambda Ktilde lam' κ
  have hlam_pos : 0 < lam := decayRateLambda_pos hKtilde hlam' hκ1
  refine ⟨K₄ * K₅ * (Real.exp lam / lam), by positivity,
    fun {Ω} a ha x M hrec {n₀ n} hn {ω} hω ↦ ?_⟩
  set xω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ x j ω
  set Mω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ M j ω
  let t_n := stepClock a n
  have ha_pos : ∀ k, 0 < a k := fun k ↦ (ha k).1
  have hmono := (ProbabilityTheory.stepClock_strictMono ha_pos).monotone
  let S_sup := saSupIco (fun k ↦ a k * ‖Mω (k + 1)‖) n₀ n +
    saSupIco (fun k ↦ a k * ‖Mω (k + 1)‖ ^ 2) n₀ n
  have hS_nn : 0 ≤ S_sup := add_nonneg
    (saSupIco_nonneg fun k _ ↦ mul_nonneg (ha_pos k).le (norm_nonneg _))
    (saSupIco_nonneg fun k _ ↦ mul_nonneg (ha_pos k).le (sq_nonneg _))
  have hdiff_eq : saTildeSn h Rcut a xω Mω n₀ n - saSn h Rcut a xω Mω n₀ n =
      ∑ k ∈ Finset.Ico n₀ n, ((∫ s in stepClock a k..stepClock a (k + 1),
          variationalMatrix h Rcut t_n s (interpolatedPath a xω s)) -
        (∫ s in stepClock a k..stepClock a (k + 1),
          variationalMatrix h Rcut t_n s (xω k))) (Mω (k + 1)) := by
    rw [saTildeSn_def, saSn_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (sub_apply _ _ _).symm
  have hcell_bound : ∀ k ∈ Finset.Ico n₀ n,
      ‖((∫ s in stepClock a k..stepClock a (k + 1),
          variationalMatrix h Rcut t_n s (interpolatedPath a xω s)) -
        (∫ s in stepClock a k..stepClock a (k + 1),
          variationalMatrix h Rcut t_n s (xω k))) (Mω (k + 1))‖ ≤
        (K₄ * K₅ * S_sup) * (Real.exp (-lam * (t_n - stepClock a (k + 1))) * a k) := by
    intro k hk; rw [Finset.mem_Ico] at hk
    let t_k := stepClock a k; let t_k1 := stepClock a (k + 1)
    have hint1 : IntervalIntegrable
        (fun s ↦ variationalMatrix h Rcut t_n s (interpolatedPath a xω s)) volume t_k t_k1 :=
      (continuousOn_variationalMatrix_interp hA1.contDiff hR ha_pos xω t_n k).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ variationalMatrix h Rcut t_n s (xω k))
        volume t_k t_k1 :=
      ((continuous_variationalMatrix hA1.contDiff hR).comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)).intervalIntegrable _ _
    have hxk_sub := saEventG_mem_iterate ha_pos hk.1 hk.2.le hω
    have hpt : ∀ s ∈ Set.Icc t_k t_k1,
        ‖variationalMatrix h Rcut t_n s (interpolatedPath a xω s) -
            variationalMatrix h Rcut t_n s (xω k)‖ ≤
          K₄ * (Real.exp (-lam * (t_n - s)) *
            ‖interpolatedPath a xω s - interpolatedPath a xω t_k‖) := fun s hs ↦ by
      have hxs := interpolatedPath_mem_of_mem_saEventG ha_pos hk.1 hk.2 hω hs
      have := hPhiDiff _ hxs _ hxk_sub s t_n (hs.2.trans (hmono hk.2))
      rw [ProbabilityTheory.interpolatedPath_stepClock ha_pos]; linarith
    have hMk_le : (1 + ‖Mω (k + 1)‖) * ‖Mω (k + 1)‖ * a k ≤ S_sup := by
      have := le_saSupIco (f := fun j ↦ a j * ‖Mω (j + 1)‖) (Finset.mem_Ico.mpr hk)
      have := le_saSupIco (f := fun j ↦ a j * ‖Mω (j + 1)‖ ^ 2) (Finset.mem_Ico.mpr hk)
      dsimp only [S_sup]
      linarith [show (1 + ‖Mω (k + 1)‖) * ‖Mω (k + 1)‖ * a k =
        a k * ‖Mω (k + 1)‖ + a k * ‖Mω (k + 1)‖ ^ 2 by ring]
    have hint_diff := (norm_integral_stepClock_le_of_bound ha_pos xω (hint1.sub hint2) hpt).trans
      (mul_le_mul_of_nonneg_left (hcell5 hlam_pos.le a ha_pos x M hrec hk.1 hk.2 hω) hK₄0)
    have hmul : ‖((∫ s in t_k..t_k1, variationalMatrix h Rcut t_n s (interpolatedPath a xω s)) -
          (∫ s in t_k..t_k1, variationalMatrix h Rcut t_n s (xω k))) (Mω (k + 1))‖ ≤
        (K₄ * (K₅ * (1 + ‖Mω (k + 1)‖) * Real.exp (-lam * (t_n - t_k1)) * a k ^ 2)) *
          ‖Mω (k + 1)‖ := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hint_diff (norm_nonneg _))
    refine hmul.trans ?_
    rw [show K₄ * (K₅ * (1 + ‖Mω (k + 1)‖) * Real.exp (-lam * (t_n - t_k1)) * a k ^ 2) *
      ‖Mω (k + 1)‖ = (K₄ * K₅) * ((1 + ‖Mω (k + 1)‖) * ‖Mω (k + 1)‖ * a k) *
        (Real.exp (-lam * (t_n - t_k1)) * a k) by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMk_le (by positivity))
      (mul_nonneg (Real.exp_pos _).le (ha_pos k).le)).trans_eq (by ring)
  rw [hdiff_eq]
  exact (norm_sum_le _ _).trans ((sum_Ico_le_of_cell_exp_bound (fun k ↦ (ha_pos k).le)
    (fun k ↦ (ha k).2) hlam_pos hn (by positivity) hcell_bound).trans_eq (by ring))

/-- **Lemma 5.8** (`arXiv:1506.08657v6`): uniform bound on
`‖x_n - x(t_n, t_{n₀}, x_{n₀})‖` on `G_n`. -/
theorem norm_iterate_sub_localODEFlow_le (hA1 : IsDriftAssump h xStar) (hr : 0 < r)
    (hdomV : IsOpen domV) (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) (hlam' : 0 < lam')
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₈ ≥ (0 : ℝ), ∀ {Ω : Type u} (a : ℕ → ℝ), (∀ k, 0 < a k ∧ a k ≤ 1) →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ n : ℕ}, n₀ ≤ n →
      ∀ {ω : Ω}, ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
        ‖x n ω - localODEFlow h Rcut (stepClock a n) (stepClock a n₀) (x n₀ ω)‖ ≤
          K₈ * (‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ +
            saSupIco a n₀ n + saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ n) := by
  obtain ⟨K₆, hK₆0, hW⟩ := norm_saErrorWn_le hA1 hr hdomV hxStar hV hV0 hVpos hK hR hball
    hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₇, hK₇0, hS⟩ := norm_saTildeSn_sub_saSn_le hA1 hr hdomV hxStar hV hV0 hVpos hK hR hball
    hlam' hκ0 hκ1 hKtilde hexp
  refine ⟨1 + 2 * K₆ + 2 * K₇, by linarith, fun {Ω} a ha x M hrec {n₀ n} hn {ω} hω ↦ ?_⟩
  set xω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ x j ω
  set Mω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ M j ω
  have ha_pos : ∀ k, 0 < a k := fun k ↦ (ha k).1
  have halt : xω n = localODEFlow h Rcut (stepClock a n) (stepClock a n₀) (xω n₀) +
      saErrorWn h Rcut a xω n₀ n + saSn h Rcut a xω Mω n₀ n +
      (saTildeSn h Rcut a xω Mω n₀ n - saSn h Rcut a xω Mω n₀ n) :=
    alternativeExp_xnViaAlekseev_of_mem_sublevel hA1.contDiff hR hball ha_pos hrec hn hω
  have hsup_lin := saSupIco_mul_norm_le_add_sq (fun k ↦ (ha_pos k).le) Mω n₀ n
  have hW_b : ‖saErrorWn h Rcut a xω n₀ n‖ ≤
      K₆ * (2 * saSupIco a n₀ n + saSupIco (fun k ↦ a k * ‖Mω (k + 1)‖ ^ 2) n₀ n) :=
    (hW a ha x M hrec hn hω).trans (mul_le_mul_of_nonneg_left (by linarith) hK₆0)
  have hS_b : ‖saTildeSn h Rcut a xω Mω n₀ n - saSn h Rcut a xω Mω n₀ n‖ ≤
      K₇ * (saSupIco a n₀ n + 2 * saSupIco (fun k ↦ a k * ‖Mω (k + 1)‖ ^ 2) n₀ n) :=
    (hS a ha x M hrec hn hω).trans (mul_le_mul_of_nonneg_left (by linarith) hK₇0)
  have htri : ‖xω n - localODEFlow h Rcut (stepClock a n) (stepClock a n₀) (xω n₀)‖ ≤
      ‖saErrorWn h Rcut a xω n₀ n‖ + ‖saSn h Rcut a xω Mω n₀ n‖ +
        ‖saTildeSn h Rcut a xω Mω n₀ n - saSn h Rcut a xω Mω n₀ n‖ := by
    rw [show xω n - localODEFlow h Rcut (stepClock a n) (stepClock a n₀) (xω n₀) =
      saErrorWn h Rcut a xω n₀ n + saSn h Rcut a xω Mω n₀ n +
        (saTildeSn h Rcut a xω Mω n₀ n - saSn h Rcut a xω Mω n₀ n) by rw [halt]; abel]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have := saSupIco_nonneg (f := a) (n₀ := n₀) (n := n) fun k _ ↦ (ha_pos k).le
  have := saSupIco_nonneg (f := fun k ↦ a k * ‖Mω (k + 1)‖ ^ 2) (n₀ := n₀) (n := n)
    fun k _ ↦ mul_nonneg (ha_pos k).le (sq_nonneg _)
  nlinarith [norm_nonneg (saSn h Rcut a xω Mω n₀ n)]

/-- **Lemma 5.9** (`arXiv:1506.08657v6`): uniform bound on
`‖x_{n+1} - x(t_{n+1}, t_{n₀}, x_{n₀})‖` on `G_n` (without assuming `x_{n+1} ∈ V^r`). -/
theorem norm_iterate_succ_sub_localODEFlow_le (hA1 : IsDriftAssump h xStar) (hr : 0 < r)
    (hdomV : IsOpen domV) (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) (hlam' : 0 < lam')
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₉ ≥ (0 : ℝ), ∀ {Ω : Type u} (a : ℕ → ℝ), (∀ k, 0 < a k ∧ a k ≤ 1) →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ n : ℕ}, n₀ ≤ n →
      ∀ {ω : Ω}, ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
        ‖x (n + 1) ω - localODEFlow h Rcut (stepClock a (n + 1)) (stepClock a n₀) (x n₀ ω)‖ ≤
          K₉ * (‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ +
            saSupIco a n₀ (n + 1) +
            saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1)) := by
  have hxStar_sub : xStar ∈ lyapunovSublevel V domV r :=
    mem_lyapunovSublevel_iff.mpr ⟨hxStar, by rw [hV0]; exact hr.le⟩
  obtain ⟨L_h, hLh0, hLh⟩ := exists_lipschitz_on_closedBall hA1.contDiff hR
  obtain ⟨K₈, hK₈0, hbound_tn⟩ := norm_iterate_sub_localODEFlow_le hA1 hr hdomV hxStar hV hV0 hVpos
    hK hR hball hlam' hκ0 hκ1 hKtilde hexp
  let R_V := lyapunovRadius xStar V domV r
  have hRV0 : 0 ≤ R_V := lyapunovRadius_nonneg
  refine ⟨K₈ + 1 + 2 * L_h * R_V, by positivity, fun {Ω} a ha x M hrec {n₀ n} hn {ω} hω ↦ ?_⟩
  set xω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ x j ω
  set Mω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ M j ω
  have ha_pos : ∀ k, 0 < a k := fun k ↦ (ha k).1
  let t_n₀ := stepClock a n₀; let t_n := stepClock a n; let t_n1 := stepClock a (n + 1)
  have htn₀_le : t_n₀ ≤ t_n := (ProbabilityTheory.stepClock_strictMono ha_pos).monotone hn
  have htn_le : t_n ≤ t_n1 := by
    rw [show t_n1 = t_n + a n from ProbabilityTheory.stepClock_succ a n]; linarith [ha_pos n]
  have hx_n₀ := saEventG_mem_iterate ha_pos le_rfl hn hω
  have hx_n := saEventG_mem_iterate ha_pos hn le_rfl hω
  have hcont_ode := continuous_drift_localODEFlow hA1.contDiff hR t_n₀ (xω n₀)
  have hsplit : xω (n + 1) - localODEFlow h Rcut t_n1 t_n₀ (xω n₀) =
      (xω n - localODEFlow h Rcut t_n t_n₀ (xω n₀)) + a n • Mω (n + 1) +
        ∫ s in t_n..t_n1, (h (xω n) - h (localODEFlow h Rcut s t_n₀ (xω n₀))) := by
    have hrec_n : xω (n + 1) = xω n + a n • (h (xω n) + Mω (n + 1)) :=
      (isSARecursion_iff.mp hrec) n ω
    have hode_int : localODEFlow h Rcut t_n1 t_n₀ (xω n₀) -
        localODEFlow h Rcut t_n t_n₀ (xω n₀) =
        ∫ τ in t_n..t_n1, h (localODEFlow h Rcut τ t_n₀ (xω n₀)) :=
      localODEFlow_sub_eq_integral_of_mem_sublevel hA1 hdomV hV hVpos hK hR hball
        hx_n₀ htn₀_le htn_le
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hcont_ode.intervalIntegrable t_n t_n1),
      intervalIntegral.integral_const, stepClock_sub_succ, ← hode_int, hrec_n, smul_add]; abel
  have hint_bound : ‖∫ s in t_n..t_n1,
      (h (xω n) - h (localODEFlow h Rcut s t_n₀ (xω n₀)))‖ ≤ 2 * L_h * R_V * a n := by
    have hpt : ∀ s ∈ Set.Icc t_n t_n1,
        ‖h (xω n) - h (localODEFlow h Rcut s t_n₀ (xω n₀))‖ ≤ 2 * L_h * R_V := fun s hs ↦ by
      have hxs := (localODEFlow_mem_sublevel_of_lyapunov hA1 hdomV hV hVpos hK hR hball
        hx_n₀ (s := t_n₀) s (htn₀_le.trans hs.1)).1
      have := norm_h_le_of_mem_sublevel hA1.eq_zero hxStar_sub hK hball hLh0 hLh hx_n
      have := norm_h_le_of_mem_sublevel hA1.eq_zero hxStar_sub hK hball hLh0 hLh hxs
      exact (norm_sub_le _ _).trans (by linarith)
    exact (intervalIntegral.norm_integral_le_integral_norm htn_le).trans
      ((intervalIntegral.integral_mono_on htn_le
        ((continuous_const.sub hcont_ode).norm.intervalIntegrable t_n t_n1)
        intervalIntegrable_const hpt).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul, stepClock_sub_succ]; ring))
  have htn_b := hbound_tn a ha x M hrec hn hω
  have han_le : a n ≤ saSupIco a n₀ (n + 1) := le_saSupIco_succ hn le_rfl
  have haMn_le : ‖a n • Mω (n + 1)‖ ≤
      saSupIco a n₀ (n + 1) + saSupIco (fun k ↦ a k * ‖Mω (k + 1)‖ ^ 2) n₀ (n + 1) := by
    rw [norm_smul, Real.norm_of_nonneg (ha_pos n).le]
    exact ((mul_le_mul_of_nonneg_left (norm_le_one_add_sq (Mω (n + 1))) (ha_pos n).le).trans_eq
      (by ring)).trans (add_le_add han_le
        (le_saSupIco_succ (f := fun k ↦ a k * ‖Mω (k + 1)‖ ^ 2) hn le_rfl))
  have htri : ‖xω (n + 1) - localODEFlow h Rcut t_n1 t_n₀ (xω n₀)‖ ≤
      ‖xω n - localODEFlow h Rcut t_n t_n₀ (xω n₀)‖ + ‖a n • Mω (n + 1)‖ +
        ‖∫ s in t_n..t_n1, (h (xω n) - h (localODEFlow h Rcut s t_n₀ (xω n₀)))‖ := by
    rw [hsplit]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have := norm_nonneg (saSn h Rcut a xω Mω n₀ n)
  have := saSupIco_nonneg (f := fun k ↦ a k * ‖Mω (k + 1)‖ ^ 2) (n₀ := n₀) (n := n + 1)
    fun k _ ↦ mul_nonneg (ha_pos k).le (sq_nonneg _)
  have hK₈_b := mul_le_mul_of_nonneg_left
    (errRHS_le_succ (fun k ↦ (ha_pos k).le) Mω ‖saSn h Rcut a xω Mω n₀ n‖ n₀ n) hK₈0
  nlinarith [mul_nonneg hLh0 hRV0]

/-- **Lemma 5.10** (`arXiv:1506.08657v6`): uniform bound on `ρ_{n+1}`
on `G_n`. -/
theorem saApproxErr_le_of_mem_saEventG (hA1 : IsDriftAssump h xStar) (hr : 0 < r)
    (hdomV : IsOpen domV) (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) (hlam' : 0 < lam')
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₁₀ ≥ (0 : ℝ), ∀ {Ω : Type u} (a : ℕ → ℝ), (∀ k, 0 < a k ∧ a k ≤ 1) →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ n : ℕ}, n₀ ≤ n →
      ∀ {ω : Ω}, ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
        saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n ≤
          K₁₀ * (‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ +
            saSupIco a n₀ (n + 1) +
            saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1)) := by
  have hxStar_sub : xStar ∈ lyapunovSublevel V domV r :=
    mem_lyapunovSublevel_iff.mpr ⟨hxStar, by rw [hV0]; exact hr.le⟩
  obtain ⟨L_h, hLh0, hLh⟩ := exists_lipschitz_on_closedBall hA1.contDiff hR
  obtain ⟨K₈, hK₈0, hbound_tn⟩ := norm_iterate_sub_localODEFlow_le hA1 hr hdomV hxStar hV hV0 hVpos
    hK hR hball hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₉, _, hbound_tn1⟩ := norm_iterate_succ_sub_localODEFlow_le hA1 hr hdomV hxStar hV hV0
    hVpos hK hR hball hlam' hκ0 hκ1 hKtilde hexp
  let R_V := lyapunovRadius xStar V domV r
  have hRV0 : 0 ≤ R_V := lyapunovRadius_nonneg
  refine ⟨max K₈ K₉ + L_h * R_V, by positivity, fun {Ω} a ha x M hrec {n₀ n} hn {ω} hω ↦ ?_⟩
  set xω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ x j ω
  set Mω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ M j ω
  have ha_pos : ∀ k, 0 < a k := fun k ↦ (ha k).1
  let t_n₀ := stepClock a n₀; let t_n := stepClock a n; let t_n1 := stepClock a (n + 1)
  have htn₀_le : t_n₀ ≤ t_n := (ProbabilityTheory.stepClock_strictMono ha_pos).monotone hn
  have hx_n₀ := saEventG_mem_iterate ha_pos le_rfl hn hω
  let E_rhs := ‖saSn h Rcut a xω Mω n₀ n‖ +
    saSupIco a n₀ (n + 1) + saSupIco (fun k ↦ a k * ‖Mω (k + 1)‖ ^ 2) n₀ (n + 1)
  have hE_nn : 0 ≤ E_rhs :=
    saErrRHS_nonneg (fun k ↦ (ha_pos k).le) Mω (norm_nonneg _) n₀ (n + 1)
  have htn_b : ‖xω n - localODEFlow h Rcut t_n t_n₀ (xω n₀)‖ ≤ max K₈ K₉ * E_rhs :=
    (hbound_tn a ha x M hrec hn hω).trans
      ((mul_le_mul_of_nonneg_left (errRHS_le_succ (fun k ↦ (ha_pos k).le) Mω _ n₀ n) hK₈0).trans
        (mul_le_mul_of_nonneg_right (le_max_left K₈ K₉) hE_nn))
  have htn1_b : ‖xω (n + 1) - localODEFlow h Rcut t_n1 t_n₀ (xω n₀)‖ ≤ max K₈ K₉ * E_rhs :=
    (hbound_tn1 a ha x M hrec hn hω).trans (mul_le_mul_of_nonneg_right (le_max_right K₈ K₉) hE_nn)
  refine saApproxErr_le (fun k ↦ (ha_pos k).le) xω n₀ n fun t ht ↦ ?_
  let π : ℝ := (t - t_n) / a n
  have hπ0 : 0 ≤ π := div_nonneg (sub_nonneg.mpr ht.1) (ha_pos n).le
  have h1π : 0 ≤ 1 - π := sub_nonneg.mpr
    ((div_le_one (ha_pos n)).mpr (by linarith [ht.2, stepClock_sub_succ a n]))
  have hdiff_comb : interpolatedPath a xω t - localODEFlow h Rcut t t_n₀ (xω n₀) =
      (1 - π) • (xω n - localODEFlow h Rcut t t_n₀ (xω n₀)) +
        π • (xω (n + 1) - localODEFlow h Rcut t t_n₀ (xω n₀)) := by
    rw [ProbabilityTheory.interpolatedPath_eq_on_Icc ha_pos _ ht]
    change xω n + π • (xω (n + 1) - xω n) - localODEFlow h Rcut t t_n₀ (xω n₀) = _
    simp only [sub_smul, smul_sub, one_smul]; abel
  have hode_left : ‖localODEFlow h Rcut t t_n₀ (xω n₀) -
      localODEFlow h Rcut t_n t_n₀ (xω n₀)‖ ≤ a n * (L_h * R_V) :=
    (norm_localODEFlow_sub_le_of_mem_sublevel hA1 hdomV hV hVpos hK hR hball
      hxStar_sub hLh0 hLh hx_n₀ htn₀_le ht.1).trans
      (mul_le_mul_of_nonneg_right (by linarith [ht.2, stepClock_sub_succ a n])
        (mul_nonneg hLh0 hRV0))
  have hode_right : ‖localODEFlow h Rcut t_n1 t_n₀ (xω n₀) -
      localODEFlow h Rcut t t_n₀ (xω n₀)‖ ≤ a n * (L_h * R_V) :=
    (norm_localODEFlow_sub_le_of_mem_sublevel hA1 hdomV hV hVpos hK hR hball
      hxStar_sub hLh0 hLh hx_n₀ (htn₀_le.trans ht.1) ht.2).trans
      (mul_le_mul_of_nonneg_right (by linarith [ht.1, stepClock_sub_succ a n])
        (mul_nonneg hLh0 hRV0))
  have hx_left : ‖xω n - localODEFlow h Rcut t t_n₀ (xω n₀)‖ ≤
      max K₈ K₉ * E_rhs + a n * (L_h * R_V) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (localODEFlow h Rcut t_n t_n₀ (xω n₀)) _).trans
      (add_le_add htn_b (by rw [norm_sub_rev]; exact hode_left))
  have hx_right : ‖xω (n + 1) - localODEFlow h Rcut t t_n₀ (xω n₀)‖ ≤
      max K₈ K₉ * E_rhs + a n * (L_h * R_V) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (localODEFlow h Rcut t_n1 t_n₀ (xω n₀)) _).trans
      (add_le_add htn1_b hode_right)
  have han_le : a n ≤ E_rhs := by
    have := norm_nonneg (saSn h Rcut a xω Mω n₀ n)
    have := le_saSupIco_succ (f := a) hn le_rfl
    have := saSupIco_nonneg (f := fun k ↦ a k * ‖Mω (k + 1)‖ ^ 2) (n₀ := n₀) (n := n + 1)
      fun k _ ↦ mul_nonneg (ha_pos k).le (sq_nonneg _)
    dsimp only [E_rhs]; linarith
  calc ‖interpolatedPath a xω t - localODEFlow h Rcut t t_n₀ (xω n₀)‖
      ≤ (1 - π) * ‖xω n - localODEFlow h Rcut t t_n₀ (xω n₀)‖ +
          π * ‖xω (n + 1) - localODEFlow h Rcut t t_n₀ (xω n₀)‖ := by
          rw [hdiff_comb]; exact (norm_add_le _ _).trans_eq (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1π, Real.norm_of_nonneg hπ0])
    _ ≤ (1 - π) * (max K₈ K₉ * E_rhs + a n * (L_h * R_V)) +
          π * (max K₈ K₉ * E_rhs + a n * (L_h * R_V)) := by gcongr
    _ = max K₈ K₉ * E_rhs + (L_h * R_V) * a n := by ring
    _ ≤ (max K₈ K₉ + L_h * R_V) * E_rhs := by
          have := mul_le_mul_of_nonneg_left han_le (mul_nonneg hLh0 hRV0); linarith

/-- **Lemma 5.11** (`arXiv:1506.08657v6`): uniform bound on `ρ_{n+1}^*`
on `G_n`. -/
theorem saEqErr_le_of_mem_saEventG (hA1 : IsDriftAssump h xStar) (hr : 0 < r) (hdomV : IsOpen domV)
    (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) (hlam' : 0 < lam')
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₁₁ ≥ (0 : ℝ), ∀ {Ω : Type u} (a : ℕ → ℝ), (∀ k, 0 < a k ∧ a k ≤ 1) →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ n : ℕ}, n₀ ≤ n →
      ∀ {ω : Ω}, ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
        saEqErr a (fun j ↦ x j ω) xStar n ≤
          K₁₁ * (‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ +
            saSupIco a n₀ (n + 1) +
            saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1) +
            Real.exp (-decayRateLambda Ktilde lam' κ * (stepClock a n - stepClock a n₀))) := by
  have hxStar_sub : xStar ∈ lyapunovSublevel V domV r :=
    mem_lyapunovSublevel_iff.mpr ⟨hxStar, by rw [hV0]; exact hr.le⟩
  obtain ⟨K₁, hK₁0, hclose⟩ := exists_close_solutions_exp_decay hA1 hr hdomV hV hV0 hVpos hK hR
    hball hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₁₀, hK₁₀0, hrho⟩ := saApproxErr_le_of_mem_saEventG hA1 hr hdomV hxStar hV hV0 hVpos
    hK hR hball hlam' hκ0 hκ1 hKtilde hexp
  let lam := decayRateLambda Ktilde lam' κ
  have hlam_pos : 0 < lam := decayRateLambda_pos hKtilde hlam' hκ1
  let R_V := lyapunovRadius xStar V domV r
  refine ⟨max K₁₀ (K₁ * R_V), le_trans hK₁₀0 (le_max_left _ _),
    fun {Ω} a ha x M hrec {n₀ n} hn {ω} hω ↦ ?_⟩
  set xω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ x j ω
  set Mω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ M j ω
  have ha_pos : ∀ k, 0 < a k := fun k ↦ (ha k).1
  let t_n₀ := stepClock a n₀; let t_n := stepClock a n
  have htn₀_le : t_n₀ ≤ t_n := (ProbabilityTheory.stepClock_strictMono ha_pos).monotone hn
  have hx_n₀ := saEventG_mem_iterate ha_pos le_rfl hn hω
  let E_base := ‖saSn h Rcut a xω Mω n₀ n‖ +
    saSupIco a n₀ (n + 1) + saSupIco (fun k ↦ a k * ‖Mω (k + 1)‖ ^ 2) n₀ (n + 1)
  have hE_base_nn : 0 ≤ E_base :=
    saErrRHS_nonneg (fun k ↦ (ha_pos k).le) Mω (norm_nonneg _) n₀ (n + 1)
  have hrho_b := hrho a ha x M hrec hn hω
  refine saEqErr_le (fun k ↦ (ha_pos k).le) xω xStar n fun t ht ↦ ?_
  have hode_star : ‖localODEFlow h Rcut t t_n₀ (xω n₀) - xStar‖ ≤
      (K₁ * R_V) * Real.exp (-lam * (t_n - t_n₀)) := by
    have hcl := hclose (xω n₀) hx_n₀ xStar hxStar_sub t_n₀ t (htn₀_le.trans ht.1)
    rw [localODEFlow_eq_xStar hA1.contDiff hA1.eq_zero hR
      (Metric.ball_subset_closedBall (hball hxStar_sub)) (htn₀_le.trans ht.1)] at hcl
    exact hcl.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_sub_le_lyapunovRadius hK hx_n₀) hK₁0)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [ht.1])) (mul_nonneg hK₁0 lyapunovRadius_nonneg)))
  calc ‖interpolatedPath a xω t - xStar‖
      ≤ ‖interpolatedPath a xω t - localODEFlow h Rcut t t_n₀ (xω n₀)‖ +
          ‖localODEFlow h Rcut t t_n₀ (xω n₀) - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K₁₀ * E_base + (K₁ * R_V) * Real.exp (-lam * (t_n - t_n₀)) := add_le_add
          ((norm_sub_le_saApproxErr hA1.contDiff hR ha_pos xω n₀ n ht).trans hrho_b) hode_star
    _ ≤ max K₁₀ (K₁ * R_V) * (E_base + Real.exp (-lam * (t_n - t_n₀))) :=
          (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hE_base_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)).trans_eq
            (by ring)

/-- **Theorem 5.1** (`arXiv:1506.08657v6`): strictly positive uniform
constant `K > 0` bounding both `ρ_{n+1}` (`saApproxErr`) and `ρ_{n+1}^*` (`saEqErr`) on `G_n`. -/
theorem bound_saApproxErr_and_saEqErr (hA1 : IsDriftAssump h xStar) (hr : 0 < r)
    (hdomV : IsOpen domV) (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) (hlam' : 0 < lam')
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K > (0 : ℝ), ∀ {Ω : Type u} (a : ℕ → ℝ), (∀ k, 0 < a k ∧ a k ≤ 1) →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ n : ℕ}, n₀ ≤ n →
      ∀ {ω : Ω}, ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
        saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n ≤
          K * (‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ +
            saSupIco a n₀ (n + 1) +
            saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1)) ∧
        saEqErr a (fun j ↦ x j ω) xStar n ≤
          K * (‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ +
            saSupIco a n₀ (n + 1) +
            saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1) +
            Real.exp (-decayRateLambda Ktilde lam' κ * (stepClock a n - stepClock a n₀))) := by
  obtain ⟨K₁₀, _, hrho⟩ := saApproxErr_le_of_mem_saEventG hA1 hr hdomV hxStar hV hV0 hVpos
    hK hR hball hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₁₁, _, hrhoStar⟩ := saEqErr_le_of_mem_saEventG hA1 hr hdomV hxStar hV hV0 hVpos
    hK hR hball hlam' hκ0 hκ1 hKtilde hexp
  refine ⟨max 1 (max K₁₀ K₁₁), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {Ω} a ha x M hrec {n₀ n} hn {ω} hω ↦ ?_⟩
  have hbase_nn := saErrRHS_nonneg (fun k ↦ (ha k).1.le) (fun j ↦ M j ω)
    (norm_nonneg (saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n)) n₀ (n + 1)
  exact ⟨(hrho a ha x M hrec hn hω).trans
      (mul_le_mul_of_nonneg_right ((le_max_left K₁₀ K₁₁).trans (le_max_right 1 _)) hbase_nn),
    (hrhoStar a ha x M hrec hn hω).trans (mul_le_mul_of_nonneg_right
      ((le_max_right K₁₀ K₁₁).trans (le_max_right 1 _)) (add_nonneg hbase_nn (Real.exp_pos _).le))⟩

/-- Specialization of `bound_saApproxErr_and_saEqErr` to `IsLyapunovAssump`. -/
theorem bound_saApproxErr_and_saEqErr_of_isLyapunovAssump
    {B : Set (EuclideanSpace ℝ (Fin d))} {r₀ ε ε₀ : ℝ}
    (hA1 : IsDriftAssump h xStar) (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀)
    (hR : 0 < Rcut) (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) (hlam' : 0 < lam')
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K > (0 : ℝ), ∀ {Ω : Type u} (a : ℕ → ℝ), (∀ k, 0 < a k ∧ a k ≤ 1) →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ n : ℕ}, n₀ ≤ n →
      ∀ {ω : Ω}, ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
        saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n ≤
          K * (‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ +
            saSupIco a n₀ (n + 1) +
            saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1)) ∧
        saEqErr a (fun j ↦ x j ω) xStar n ≤
          K * (‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ +
            saSupIco a n₀ (n + 1) +
            saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1) +
            Real.exp (-decayRateLambda Ktilde lam' κ * (stepClock a n - stepClock a n₀))) :=
  bound_saApproxErr_and_saEqErr hA1 (hA4.r₀_pos.trans hA4.r₀_lt_r) hA4.isOpen_domV
    hA4.xStar_mem_domV hA4.contDiffOn_V hA4.V_xStar
    (fun _ hx hne ↦ hA4.V_pos_and_deriv_neg hx hne) hA4.isCompact_sublevel
    hR hball hlam' hκ0 hκ1 hKtilde hexp

end ErrorBoundsSection

end Papers.arxiv_1506_08657
