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

public import Papers.arxiv_1511_01662.Defs
public import Papers.arxiv_1511_01662.RemovableSingularity
public import Papers.arxiv_1511_01662.Uniqueness
public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion
public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.Capacity

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Wiener Boundary Regularity, Robin Pairs, and Subdomain Comparison

This module provides a 2D planar-disk capacity criterion for Wiener's condition in $\mathbb{R}^3$,
constructs full-Dirichlet weak Robin functions and admissible pairs from Wiener solvability, and
establishes nonnegativity and subdomain comparison bounds for full-Dirichlet Robin functions and
regular constants in $\mathbb{R}^n$ ($n \ge 3$), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1511_01662.hasWienerConditionAt_of_exists_plane_closedBall`: Wiener condition in
  $\mathbb{R}^3$ from uniform-scale planar closed disks in $\Omega^c$.
* `Papers.arxiv_1511_01662.exists_isRobinFunction_frontier_of_forall_wiener`,
  `Papers.arxiv_1511_01662.isRobinFunction_frontier_of_forall_wiener`,
  `Papers.arxiv_1511_01662.isWeakRobinPair_frontier_of_forall_wiener`,
  `Papers.arxiv_1511_01662.isAdmissiblePair_frontier_of_forall_wiener`: existence and
  admissibility of full-Dirichlet weak Robin pairs from Wiener boundary regularity.
* `Papers.arxiv_1511_01662.IsRobinFunction.nonneg_of_frontier`,
  `Papers.arxiv_1511_01662.robinFunction_nonneg_of_frontier`: nonnegativity of full-Dirichlet
  Robin functions on $\overline{D} \setminus \{z_0\}$.
* `Papers.arxiv_1511_01662.le_add_of_harmonicOnNhd_sub_fundamental_le_frontier`,
  `Papers.arxiv_1511_01662.isRobinFunction_le_add_of_frontier_le`,
  `Papers.arxiv_1511_01662.isRobinFunction_sub_le_of_frontier_le`,
  `Papers.arxiv_1511_01662.robinFunction_le_add_of_frontier_le`,
  `Papers.arxiv_1511_01662.robinFunction_sub_le_of_frontier_le`,
  `Papers.arxiv_1511_01662.robinFunction_mono_of_subset_frontier`,
  `Papers.arxiv_1511_01662.harmonicRadius_mono_of_subset_frontier`: boundary-comparison bounds
  and domain monotonicity for Robin functions, regular constants, and harmonic radii.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

/-! ### 1. Planar-disk Wiener criterion in 3D -/

section PlanarWiener

private lemma exists_const_dirichletCapacity_closedBall_le_fin3 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ}, 0 < r →
      dirichletCapacity MeasureTheory.volume (closedBall x₀ r)
        ⟨ball x₀ (2 * r), isOpen_ball⟩ ≤ ENNReal.ofReal (C₀ * r) := by
  let φ₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩
  have hgrad_cont :
      Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖fderiv ℝ (φ₀ : _ → ℝ) y‖ ^ 2) :=
    ((φ₀.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.pow 2
  have hgrad_cpt :
      HasCompactSupport (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖fderiv ℝ (φ₀ : _ → ℝ) y‖ ^ 2) :=
    (φ₀.hasCompactSupport.fderiv ℝ).norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  let C₀ : ℝ := ∫ y, ‖fderiv ℝ (φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ) y‖ ^ 2
  have hC₀_bound : ∀ (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ}, 0 < r →
      dirichletCapacity MeasureTheory.volume (closedBall x₀ r)
        ⟨ball x₀ (2 * r), isOpen_ball⟩ ≤ ENNReal.ofReal (C₀ * r) := by
    intro x₀ r hr
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ φ₀ (r⁻¹ • (x - x₀))
    have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      φ₀.contDiff.comp (ContDiff.const_smul r⁻¹ (contDiff_id.sub contDiff_const))
    let T : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
      (Homeomorph.subRight x₀).trans (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
    have hg_cpt : HasCompactSupport g := φ₀.hasCompactSupport.comp_homeomorph T
    have hg_supp : tsupport g ⊆ ball x₀ (2 * r) := by
      have hsub : Function.support g ⊆ ball x₀ (3 / 2 * r) := by
        intro x hx
        rw [Function.mem_support] at hx
        have hmem : r⁻¹ • (x - x₀) ∈ Function.support (φ₀ : _ → ℝ) := hx
        rw [φ₀.support_eq, mem_ball_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hmem
        rw [mem_ball, dist_eq_norm]
        exact (inv_mul_lt_iff₀ hr).mp hmem |>.trans_eq (mul_comm _ _)
      exact ((closure_mono hsub).trans closure_ball_subset_closedBall).trans
        (closedBall_subset_ball (by linarith))
    let φ : 𝓓(⟨ball x₀ (2 * r), isOpen_ball⟩, ℝ) := ⟨g, hg_smooth, hg_cpt, hg_supp⟩
    have hφ_ge : ∀ x ∈ closedBall x₀ r, 1 ≤ φ x := by
      intro x hx
      change 1 ≤ φ₀ (r⁻¹ • (x - x₀))
      have hmem : r⁻¹ • (x - x₀) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_le_iff₀ hr, mul_one]
        simpa [mem_closedBall, dist_eq_norm] using hx
      exact (φ₀.one_of_mem_closedBall hmem).ge
    refine (dirichletCapacity_le_of_testFunction φ hφ_ge).trans ?_
    have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖fderiv ℝ g x‖ = r⁻¹ * ‖fderiv ℝ (φ₀ : _ → ℝ) (r⁻¹ • (x - x₀))‖ := by
      intro x
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ r⁻¹ • (y - x₀))
          (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
        ((hasFDerivAt_id x).sub_const x₀).const_smul r⁻¹
      have h2 : HasFDerivAt (φ₀ : _ → ℝ) (fderiv ℝ (φ₀ : _ → ℝ) (r⁻¹ • (x - x₀)))
          (r⁻¹ • (x - x₀)) :=
        (φ₀.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasFDerivAt
      have hcomp := h2.comp x h1
      change ‖fderiv ℝ ((φ₀ : _ → ℝ) ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ r⁻¹ • (y - x₀)) x‖ = _
      rw [hcomp.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hlint_le : ∫⁻ x in ball x₀ (2 * r), ‖fderiv ℝ (φ : _ → ℝ) x‖ₑ ^ 2 ≤
        ∫⁻ x, ENNReal.ofReal ((r⁻¹) ^ 2 * ‖fderiv ℝ (φ₀ : _ → ℝ) (r⁻¹ • (x - x₀))‖ ^ 2) := by
      refine (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun x ↦ ?_)
      change ‖fderiv ℝ g x‖ₑ ^ 2 = _
      rw [← ofReal_norm, hfderiv x, ← ENNReal.ofReal_pow (by positivity), mul_pow]
    refine hlint_le.trans_eq ?_
    have hscale : ∫ x, (r⁻¹) ^ 2 * ‖fderiv ℝ (φ₀ : _ → ℝ) (r⁻¹ • (x - x₀))‖ ^ 2 = C₀ * r := by
      rw [integral_const_mul, integral_sub_right_eq_self
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖fderiv ℝ (φ₀ : _ → ℝ) (r⁻¹ • x)‖ ^ 2) x₀,
        Measure.integral_comp_smul MeasureTheory.volume
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖fderiv ℝ (φ₀ : _ → ℝ) y‖ ^ 2) r⁻¹,
        smul_eq_mul, finrank_euclideanSpace_fin, inv_pow, inv_pow, inv_inv,
        abs_of_pos (pow_pos hr 3)]
      dsimp only [C₀]
      field_simp [hr.ne']
    have hint_sc : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (r⁻¹) ^ 2 * ‖fderiv ℝ (φ₀ : _ → ℝ) (r⁻¹ • (x - x₀))‖ ^ 2) := by
      have hcont_sc : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (r⁻¹) ^ 2 * ‖fderiv ℝ (φ₀ : _ → ℝ) (r⁻¹ • (x - x₀))‖ ^ 2) :=
        continuous_const.mul
          (hgrad_cont.comp ((continuous_const_smul r⁻¹).comp (continuous_id.sub continuous_const)))
      have hcpt_sc : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (r⁻¹) ^ 2 * ‖fderiv ℝ (φ₀ : _ → ℝ) (r⁻¹ • (x - x₀))‖ ^ 2) :=
        (hgrad_cpt.comp_homeomorph T).mul_left
      exact hcont_sc.integrable_of_hasCompactSupport hcpt_sc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sc (.of_forall fun _ ↦ by positivity), hscale]
  have hC₀_pos : 0 < C₀ := by
    have hpos := dirichletCapacity_closedBall_pos MeasureTheory.volume
      (0 : EuclideanSpace ℝ (Fin 3)) one_pos
    have hlt : (0 : ℝ≥0∞) < ENNReal.ofReal C₀ := by
      simpa using hpos.trans_le (hC₀_bound 0 one_pos)
    exact ENNReal.ofReal_pos.mp hlt
  exact ⟨C₀, hC₀_pos, hC₀_bound⟩

private lemma capacity_plane_closedBall_lower_bound
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ c : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ 2 = 0) (hc : c 2 = 0) {r : ℝ} (hr : 0 < r)
    (hdisk : {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0 ∧ dist y c ≤ r / 4} ⊆
      Ωᶜ ∩ closedBall x₀ r) :
    let v₂ : ℝ := MeasureTheory.volume.real (ball (0 : Fin 2 → ℝ) 1)
    ENNReal.ofReal (v₂ / 128 * r) ≤
      dirichletCapacity MeasureTheory.volume (Ωᶜ ∩ closedBall x₀ r)
        ⟨ball x₀ (2 * r), isOpen_ball⟩ := by
  intro v₂
  let coordEquiv : ℝ × (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hmp : MeasureTheory.MeasurePreserving coordEquiv :=
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm _).trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  let coord : ℝ → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun t w ↦ coordEquiv (t, w)
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
  have hcoord_two : ∀ (t : ℝ) (w : Fin 2 → ℝ), coord t w 2 = t := fun t w ↦ by
    simp [coord, coordEquiv]
  have hcoord_zero : ∀ (t : ℝ) (w : Fin 2 → ℝ), coord t w 0 = w 0 ∧ coord t w 1 = w 1 :=
    fun t w ↦ by
    simp only [coord, coordEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
      WithLp.ofLp_toLp, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have h := Fin.insertNth_apply_succAbove (n := 2) (α := fun _ : Fin 3 ↦ ℝ) 2 t w
    exact ⟨h 0, h 1⟩
  have hcoord_line : ∀ (t : ℝ) (w : Fin 2 → ℝ), coord t w = coord 0 w + t • e₂ := fun t w ↦ by
    ext j
    fin_cases j
    · simp [(hcoord_zero t w).1, (hcoord_zero 0 w).1, e₂]
    · simp [(hcoord_zero t w).2, (hcoord_zero 0 w).2, e₂]
    · simp [hcoord_two, e₂]
  let c2 : Fin 2 → ℝ := fun k ↦ c (Fin.succAbove 2 k)
  have hc2_0 : c2 0 = c 0 := rfl
  have hc2_1 : c2 1 = c 1 := rfl
  refine le_sInf ?_
  rintro C ⟨φ, hφ_ge, rfl⟩
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := (φ : _ → ℝ)
  have hsupp_f : Function.support (fun x ↦ ‖fderiv ℝ f x‖ₑ ^ 2) ⊆ ball x₀ (2 * r) := by
    intro x hx
    rw [Function.mem_support] at hx
    refine φ.tsupport_subset ?_
    by_contra hnot
    rw [fderiv_of_notMem_tsupport ℝ hnot] at hx
    simp at hx
  have hslice_ge : ∀ w ∈ closedBall c2 (r / 8),
      ENNReal.ofReal (1 / (2 * r)) ≤ ∫⁻ t : ℝ, ‖fderiv ℝ f (coord t w)‖ₑ ^ 2 := by
    intro w hw
    have hw_norm : dist (coord 0 w) c ≤ r / 4 := by
      have h0 : |w 0 - c 0| ≤ r / 8 := by
        rw [← Real.dist_eq, ← hc2_0]
        exact (dist_le_pi_dist w c2 0).trans (mem_closedBall.mp hw)
      have h1 : |w 1 - c 1| ≤ r / 8 := by
        rw [← Real.dist_eq, ← hc2_1]
        exact (dist_le_pi_dist w c2 1).trans (mem_closedBall.mp hw)
      have hsq0 : (w 0 - c 0) ^ 2 ≤ (r / 8) ^ 2 := by
        nlinarith [sq_abs (w 0 - c 0), abs_nonneg (w 0 - c 0)]
      have hsq1 : (w 1 - c 1) ^ 2 ≤ (r / 8) ^ 2 := by
        nlinarith [sq_abs (w 1 - c 1), abs_nonneg (w 1 - c 1)]
      have hsq_sum : (r / 8) ^ 2 + (r / 8) ^ 2 ≤ (r / 4) ^ 2 := by nlinarith
      have hdist_sq : dist (coord 0 w) c ^ 2 ≤ (r / 4) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, (hcoord_zero 0 w).1,
          (hcoord_zero 0 w).2, hcoord_two 0 w, hc, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        linarith
      nlinarith [dist_nonneg (x := coord 0 w) (y := c)]
    have h0_mem : coord 0 w ∈ Ωᶜ ∩ closedBall x₀ r := hdisk ⟨hcoord_two 0 w, hw_norm⟩
    have hf0 : 1 ≤ f (coord 0 w) := hφ_ge _ h0_mem
    have h2r_nmem : coord (2 * r) w ∉ ball x₀ (2 * r) := by
      rw [mem_ball, dist_eq_norm, not_lt]
      have hc2 := PiLp.norm_apply_le (coord (2 * r) w - x₀) 2
      simp only [PiLp.sub_apply, hcoord_two, hx₀, sub_zero, Real.norm_eq_abs] at hc2
      rwa [abs_of_pos (by positivity : 0 < 2 * r)] at hc2
    have hf2r : f (coord (2 * r) w) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ h2r_nmem (φ.tsupport_subset h)
    let d : ℝ → ℝ := fun t ↦ fderiv ℝ f (coord t w) e₂
    let a : ℝ → ℝ := fun t ↦ ‖fderiv ℝ f (coord t w)‖
    have hf_diff : Differentiable ℝ f := φ.contDiff.differentiable (by simp)
    have hderiv : ∀ t, HasDerivAt (fun s ↦ f (coord s w)) (d t) t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ coord 0 w + s • e₂) e₂ t := by
        simpa [one_smul] using ((hasDerivAt_id t).smul_const e₂).const_add (coord 0 w)
      have hline' : HasDerivAt (fun s : ℝ ↦ coord s w) e₂ t :=
        hline.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hcoord_line s w)
      exact (hf_diff (coord t w)).hasFDerivAt.comp_hasDerivAt t hline'
    have hfderiv_cont : Continuous (fderiv ℝ f) := by
      change Continuous (fderiv ℝ (φ : _ → ℝ))
      exact (φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero
    have hcoord_cont : Continuous (fun t : ℝ ↦ coord t w) :=
      (continuous_const.add (continuous_id.smul continuous_const)).congr
        fun t ↦ (hcoord_line t w).symm
    have hd_cont : Continuous d :=
      (ContinuousLinearMap.apply ℝ ℝ e₂).continuous.comp (hfderiv_cont.comp hcoord_cont)
    have ha_cont : Continuous a := (hfderiv_cont.comp hcoord_cont).norm
    have hftc : ∫ t in (0 : ℝ)..(2 * r), d t = f (coord (2 * r) w) - f (coord 0 w) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hd_cont.intervalIntegrable _ _)
    have hneg_le : 1 ≤ ∫ t in (0 : ℝ)..(2 * r), -d t := by
      rw [intervalIntegral.integral_neg, hftc, hf2r, zero_sub, neg_neg]
      exact hf0
    have hle_norm : ∀ t, -d t ≤ a t := fun t ↦ by
      have h1 : |d t| ≤ a t * ‖e₂‖ :=
        Real.norm_eq_abs (d t) ▸ ContinuousLinearMap.le_opNorm (fderiv ℝ f (coord t w)) e₂
      rw [he₂_norm, mul_one] at h1
      exact (neg_le_abs _).trans h1
    have hint_norm : 1 ≤ ∫ t in (0 : ℝ)..(2 * r), a t :=
      hneg_le.trans (intervalIntegral.integral_mono_on (by positivity)
        (hd_cont.neg.intervalIntegrable _ _) (ha_cont.intervalIntegrable _ _) fun t _ ↦ hle_norm t)
    have hpt_amgm : ∀ t, a t ≤ 1 / (4 * r) + r * a t ^ 2 := fun t ↦ by
      have hsq : 0 ≤ (2 * r * a t - 1) ^ 2 := sq_nonneg _
      have h4r : 0 < 4 * r := by positivity
      rw [div_add' _ _ _ h4r.ne', le_div_iff₀ h4r]; nlinarith
    have hint_amgm : ∫ t in (0 : ℝ)..(2 * r), a t ≤
        ∫ t in (0 : ℝ)..(2 * r), (1 / (4 * r) + r * a t ^ 2) :=
      intervalIntegral.integral_mono_on (by positivity) (ha_cont.intervalIntegrable _ _)
        ((continuous_const.add (continuous_const.mul (ha_cont.pow 2))).intervalIntegrable _ _)
        fun t _ ↦ hpt_amgm t
    have hsplit : ∫ t in (0 : ℝ)..(2 * r), (1 / (4 * r) + r * a t ^ 2) =
        1 / 2 + r * ∫ t in (0 : ℝ)..(2 * r), a t ^ 2 := by
      rw [intervalIntegral.integral_add (f := fun _ ↦ 1 / (4 * r)) (g := fun t ↦ r * a t ^ 2)
        (continuous_const.intervalIntegrable _ _)
        ((continuous_const.mul ((continuous_pow 2).comp ha_cont)).intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul r (fun t ↦ a t ^ 2)]
      congr 1; field_simp [hr.ne']; norm_num
    have hsq_ge : 1 / (2 * r) ≤ ∫ t in (0 : ℝ)..(2 * r), a t ^ 2 := by
      have hhalf : 1 / 2 ≤ r * ∫ t in (0 : ℝ)..(2 * r), a t ^ 2 := by linarith
      rw [div_le_iff₀' (by positivity : 0 < 2 * r)]; linarith
    rw [intervalIntegral.integral_of_le (by positivity)] at hsq_ge
    refine (ENNReal.ofReal_le_ofReal hsq_ge).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun t ↦ a t ^ 2)
      ((continuous_pow 2).comp ha_cont).integrableOn_Ioc (.of_forall fun _ ↦ sq_nonneg _)]
    refine (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun t ↦ ?_)
    dsimp only [a]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hmeas_g : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖fderiv ℝ f x‖ₑ ^ 2) := by
    change Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖fderiv ℝ (φ : _ → ℝ) x‖ₑ ^ 2)
    exact ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).measurable.eNorm.pow_const 2
  have hset_eq : ∫⁻ x in ball x₀ (2 * r), ‖fderiv ℝ f x‖ₑ ^ 2 =
      ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 := setLIntegral_eq_of_support_subset hsupp_f
  change ENNReal.ofReal (v₂ / 128 * r) ≤ ∫⁻ x in ball x₀ (2 * r), ‖fderiv ℝ f x‖ₑ ^ 2
  rw [hset_eq, ← hmp.lintegral_comp hmeas_g, Measure.volume_eq_prod,
    lintegral_prod_symm (fun p : ℝ × (Fin 2 → ℝ) ↦ ‖fderiv ℝ f (coordEquiv p)‖ₑ ^ 2)
      (hmeas_g.comp coordEquiv.measurable).aemeasurable]
  have hball_ge : ENNReal.ofReal (1 / (2 * r)) * MeasureTheory.volume (closedBall c2 (r / 8)) ≤
      ∫⁻ w : Fin 2 → ℝ, ∫⁻ t : ℝ, ‖fderiv ℝ f (coord t w)‖ₑ ^ 2 := by
    refine le_trans ?_ (setLIntegral_le_lintegral (closedBall c2 (r / 8)) _)
    have hconst : ENNReal.ofReal (1 / (2 * r)) * MeasureTheory.volume (closedBall c2 (r / 8)) =
        ∫⁻ _ in closedBall c2 (r / 8), ENNReal.ofReal (1 / (2 * r)) := by
      rw [setLIntegral_const]
    rw [hconst]
    exact setLIntegral_mono' measurableSet_closedBall fun w hw ↦ hslice_ge w hw
  refine le_trans ?_ hball_ge
  have hvol : MeasureTheory.volume (closedBall c2 (r / 8)) =
      ENNReal.ofReal ((r / 8) ^ 2 * v₂) := by
    rw [Measure.addHaar_closedBall MeasureTheory.volume c2 (by positivity),
      Module.finrank_fin_fun ℝ, ← ofReal_measureReal measure_ball_lt_top.ne,
      ← ENNReal.ofReal_mul (pow_nonneg (by positivity) 2)]
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp [hr.ne']; ring

/-- **Planar-disk Wiener criterion in $\mathbb{R}^3$**: if every radius $r \in (0, r_0]$ contains
an equatorial closed disk `{y | y 2 = 0 ∧ dist y c ≤ r / 4}` inside
$\Omega^c \cap \overline{B}_r(x_0)$, then Wiener's dyadic capacity series diverges at $x_0$. -/
theorem hasWienerConditionAt_of_exists_plane_closedBall
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ 2 = 0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hdisk : ∀ r ∈ Set.Ioc 0 r₀, ∃ c : EuclideanSpace ℝ (Fin 3), c 2 = 0 ∧
      {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0 ∧ dist y c ≤ r / 4} ⊆
        Ωᶜ ∩ closedBall x₀ r) :
    HasWienerConditionAt MeasureTheory.volume Ω x₀ := by
  let v₂ : ℝ := MeasureTheory.volume.real (ball (0 : Fin 2 → ℝ) 1)
  have hv₂_pos : 0 < v₂ :=
    ENNReal.toReal_pos (measure_ball_pos MeasureTheory.volume (0 : Fin 2 → ℝ) one_pos).ne'
      measure_ball_lt_top.ne
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_const_dirichletCapacity_closedBall_le_fin3
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hr₀ (by norm_num : (2 : ℝ)⁻¹ < 1)
  let c_low : ℝ := v₂ / 128
  have hc_low_pos : 0 < c_low := by positivity
  have hterm_ge : ∀ k ≥ K,
      ENNReal.ofReal (c_low / C₀) ≤
        dirichletCapacity MeasureTheory.volume (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
        dirichletCapacity MeasureTheory.volume (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ := by
    intro k hk
    let r : ℝ := (2 : ℝ)⁻¹ ^ k
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ r₀ :=
      ((pow_le_pow_of_le_one (by positivity) (by norm_num) hk).trans_lt hK).le
    obtain ⟨c, hc, hsub⟩ := hdisk r ⟨hr_pos, hr_le⟩
    have hnum := capacity_plane_closedBall_lower_bound hx₀ hc hr_pos hsub
    have hden := hC₀ x₀ hr_pos
    have hratio : ENNReal.ofReal (c_low / C₀) =
        ENNReal.ofReal (c_low * r) / ENNReal.ofReal (C₀ * r) := by
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1; field_simp [hC₀_pos.ne', hr_pos.ne']
    rw [hratio]
    exact ENNReal.div_le_div hnum hden
  rw [hasWienerConditionAt_def]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  have hq_pos : 0 < c_low / C₀ := div_pos hc_low_pos hC₀_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / (c_low / C₀))
  let S : Finset ℕ := (Finset.range N).image (· + K)
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ (add_left_injective K), Finset.card_range]
  have hM_le : (M : ℝ≥0∞) ≤ (N : ℝ≥0∞) * ENNReal.ofReal (c_low / C₀) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hq_pos).mp hN).le
  have hsum_ge : (M : ℝ≥0∞) ≤ ∑ k ∈ S,
      dirichletCapacity MeasureTheory.volume (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
        ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
      dirichletCapacity MeasureTheory.volume (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
        ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ := by
    refine hM_le.trans ?_
    calc (N : ℝ≥0∞) * ENNReal.ofReal (c_low / C₀)
        = ∑ _ ∈ S, ENNReal.ofReal (c_low / C₀) := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
          exact hterm_ge (j + K) (Nat.le_add_left K j)
  exact hsum_ge.trans (sum_le_tsum S)

end PlanarWiener

/-! ### 2. Full-Dirichlet weak Robin pairs from Wiener solvability -/

section WienerRobin

variable {n : ℕ} {D D₁ D₂ Γ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin n))}
  {z₀ : EuclideanSpace ℝ (Fin n)}

private lemma notMem_frontier_of_mem_isOpen' {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsOpen s) {x : X} (hx : x ∈ s) : x ∉ frontier s :=
  fun hfr ↦ hfr.2 (hs.interior_eq.symm ▸ hx)

/-- Existence of a full-Dirichlet weak Robin function on any bounded domain ($n \ge 3$) whose
boundary satisfies Wiener's condition everywhere. -/
theorem exists_isRobinFunction_frontier_of_forall_wiener (hn : 3 ≤ n)
    (hD : IsBoundedDomain D)
    (hwiener : ∀ ξ ∈ frontier D, HasWienerConditionAt MeasureTheory.volume D ξ)
    (hz₀ : z₀ ∈ D) :
    ∃ g c, IsRobinFunction D (frontier D) z₀ g c := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fundamentalConst n * ‖x - z₀‖ ^ (2 - (n : ℝ))
  have hφ_cont : ∀ S : Set (EuclideanSpace ℝ (Fin n)), z₀ ∉ S → ContinuousOn φ S :=
    fun S hzS ↦ continuousOn_const.mul (ContinuousOn.rpow_const
      ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn)
      fun x hx ↦ Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hx))))
  have hz₀_nf : z₀ ∉ frontier D := notMem_frontier_of_mem_isOpen' hD.isOpen hz₀
  have hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  obtain ⟨h, hh_harm, hh_cont, hh_eq⟩ :=
    (TauCeti.forall_mem_frontier_hasWienerConditionAt_iff_dirichlet_solvable
      MeasureTheory.volume hdim hD.isOpen hD.isBounded).mp hwiener φ (hφ_cont _ hz₀_nf)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x - h x
  have hcont_sub : ContinuousOn φ (closure D \ {z₀}) := hφ_cont _ fun h ↦ h.2 rfl
  have hg_cont : ContinuousOn g (closure D \ {z₀}) := hcont_sub.sub (hh_cont.mono sdiff_subset)
  have hg_harm : HarmonicOnNhd g (D \ {z₀}) := fun x hx ↦
    (harmonicAt_fundamental_sub hx.2).sub (hh_harm x hx.1)
  have hg_dir : ∀ z ∈ frontier D, g z = 0 := fun z hz ↦ by
    dsimp only [g]; rw [hh_eq hz, sub_self]
  have hg_tend : Filter.Tendsto
      (fun z ↦ g z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)))
      (nhdsWithin z₀ {z₀}ᶜ) (nhds (-h z₀)) := by
    have hfun : (fun z ↦ g z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ))) = fun z ↦ -h z := by
      funext z; dsimp only [g, φ]; ring
    rw [hfun]
    exact (hh_harm z₀ hz₀).1.continuousAt.neg.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨g, -h z₀, isRobinFunction_frontier_of_harmonicOnNhd (by omega) hD hz₀
    hg_harm hg_cont hg_dir hg_tend⟩

/-- The canonical full-Dirichlet `robinFunction` is a weak Robin function whenever Wiener's
condition holds at every point of $\partial D$ ($n \ge 3$). -/
theorem isRobinFunction_frontier_of_forall_wiener (hn : 3 ≤ n)
    (hD : IsBoundedDomain D)
    (hwiener : ∀ ξ ∈ frontier D, HasWienerConditionAt MeasureTheory.volume D ξ)
    (hz₀ : z₀ ∈ D) :
    IsRobinFunction D (frontier D) z₀ (robinFunction D (frontier D) z₀)
      (robinRegularConst D (frontier D) z₀) := by
  rw [← robinFunction_self]
  exact isRobinFunction_robinFunction
    (exists_isRobinFunction_frontier_of_forall_wiener hn hD hwiener hz₀)

/-- Every bounded domain $D \subset \mathbb{R}^n$ ($n \ge 3$) whose boundary satisfies Wiener's
condition everywhere forms a full-Dirichlet weak Robin pair `(D, frontier D)`. -/
theorem isWeakRobinPair_frontier_of_forall_wiener (hn : 3 ≤ n)
    (hD : IsBoundedDomain D)
    (hwiener : ∀ ξ ∈ frontier D, HasWienerConditionAt MeasureTheory.volume D ξ) :
    IsWeakRobinPair D (frontier D) :=
  isWeakRobinPair_iff.mpr ⟨hn, hD, subset_rfl, isClosed_frontier,
    fun _ hz₀ ↦ exists_isRobinFunction_frontier_of_forall_wiener hn hD hwiener hz₀⟩

/-- Every bounded domain $D \subset \mathbb{R}^n$ ($n \ge 3$) whose boundary satisfies Wiener's
condition everywhere forms an admissible pair `(D, frontier D)`. -/
theorem isAdmissiblePair_frontier_of_forall_wiener (hn : 3 ≤ n)
    (hD : IsBoundedDomain D)
    (hwiener : ∀ ξ ∈ frontier D, HasWienerConditionAt MeasureTheory.volume D ξ) :
    IsAdmissiblePair D (frontier D) :=
  (isWeakRobinPair_frontier_of_forall_wiener hn hD hwiener).isAdmissiblePair_frontier

end WienerRobin

/-! ### 3. Maximum principle and subdomain comparison for full-Dirichlet Robin functions -/

section Comparison

variable {n : ℕ} {D D₁ D₂ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin n))}
  {z₀ : EuclideanSpace ℝ (Fin n)}

private lemma le_of_harmonicOnNhd_le_frontier_of_isOpen (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ}
    (hharm : HarmonicOnNhd h U) (hcont : ContinuousOn h (closure U))
    (hbdry : ∀ z ∈ frontier U, h z ≤ m) : ∀ z ∈ closure U, h z ≤ m := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  intro x hx
  by_contra! hlt
  let ε : ℝ := (h x - m) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  let K' : Set (EuclideanSpace ℝ (Fin n)) := closure U ∩ h ⁻¹' Set.Ici (m + ε)
  have hK'_closed : IsClosed K' :=
    hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hK'_cpt : IsCompact K' :=
    hUb.isCompact_closure.of_isClosed_subset hK'_closed Set.inter_subset_left
  have hK'_sub : K' ⊆ U := by
    intro y ⟨hycl, hyval⟩
    by_contra hyU
    have hyfr : y ∈ frontier U := ⟨hycl, fun hyint ↦ hyU (interior_subset hyint)⟩
    have := hbdry y hyfr
    simp only [Set.mem_preimage, Set.mem_Ici] at hyval
    linarith
  have hxK' : x ∈ K' := ⟨hx, by simp [ε]; linarith⟩
  have hbdryK' : ∀ ⦃y⦄, y ∈ frontier K' → h y ≤ m + ε := by
    intro y hyfr
    have hyK' := hK'_closed.frontier_subset hyfr
    have hyU : y ∈ U := hK'_sub hyK'
    by_contra! hgt
    have hy_nhds : U ∈ 𝓝 y := hU.mem_nhds hyU
    have hcont_at : ContinuousAt h y :=
      (hcont y (subset_closure hyU)).continuousAt (Filter.mem_of_superset hy_nhds subset_closure)
    have hy_int : y ∈ interior K' := mem_interior_iff_mem_nhds.mpr <| by
      filter_upwards [hy_nhds, hcont_at.preimage_mem_nhds (Ioi_mem_nhds hgt)] with w hwU hwgt
      exact ⟨subset_closure hwU, hwgt.le⟩
    exact hyfr.2 hy_int
  have hle := TauCeti.le_of_laplacian_nonneg_le_frontier hK'_cpt (hcont.mono Set.inter_subset_left)
    (fun y hy ↦ (hharm y (hK'_sub (interior_subset hy))).1)
    (fun y hy ↦ ((hharm y (hK'_sub (interior_subset hy))).2.self_of_nhds).ge) hbdryK' hxK'
  dsimp only [ε] at hle; linarith

private lemma frontier_sdiff_closedBall_subset {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (z₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    frontier (U \ closedBall z₀ r) ⊆ frontier U ∪ sphere z₀ r := by
  intro y hy
  have hy_clU : y ∈ closure U := closure_mono sdiff_subset hy.1
  have hy_nball : y ∉ ball z₀ r := by
    have hsub : U \ closedBall z₀ r ⊆ (ball z₀ r)ᶜ :=
      fun _ hx hb ↦ hx.2 (ball_subset_closedBall hb)
    exact (closure_minimal hsub isOpen_ball.isClosed_compl) hy.1
  rw [mem_ball, not_lt] at hy_nball
  by_cases hy_cb : y ∈ closedBall z₀ r
  · exact Or.inr (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hy_cb) hy_nball))
  · refine Or.inl ⟨hy_clU, fun hy_int ↦ hy.2 ?_⟩
    rw [hU.interior_eq] at hy_int
    rw [(hU.sdiff isClosed_closedBall).interior_eq]
    exact ⟨hy_int, hy_cb⟩

/-- Any full-Dirichlet weak Robin function ($n \ge 3$) is nonnegative on
$\overline{D} \setminus \{z_0\}$. -/
theorem IsRobinFunction.nonneg_of_frontier (hn : 3 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hg : IsRobinFunction D (frontier D) z₀ g c) :
    ∀ x ∈ closure D \ {z₀}, 0 ≤ g x := by
  have hD := hg.isBoundedDomain
  have hexp_neg : 2 - (n : ℝ) < 0 := sub_neg.mpr (by exact_mod_cast (show 2 < n by omega))
  have htend_norm : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - z₀‖)
      (nhdsWithin z₀ {z₀}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - z₀‖) z₀ := by fun_prop
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have htend_fund : Filter.Tendsto
      (fun y ↦ fundamentalConst n * ‖y - z₀‖ ^ (2 - (n : ℝ)))
      (nhdsWithin z₀ {z₀}ᶜ) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero hexp_neg).comp htend_norm).const_mul_atTop
      (fundamentalConst_pos hn)
  have htend_g : Filter.Tendsto g (nhdsWithin z₀ {z₀}ᶜ) atTop := by
    have hsum : Filter.Tendsto
        (fun y ↦ (g y - fundamentalConst n * ‖y - z₀‖ ^ (2 - (n : ℝ))) +
          fundamentalConst n * ‖y - z₀‖ ^ (2 - (n : ℝ)))
        (nhdsWithin z₀ {z₀}ᶜ) atTop :=
      Filter.Tendsto.add_atTop hg.tendsto_sub htend_fund
    simpa [sub_add_cancel] using hsum
  obtain ⟨δ₁, hδ₁, hδ₁_nn⟩ :=
    Metric.mem_nhdsWithin_iff.mp (htend_g (Filter.eventually_ge_atTop (0 : ℝ)))
  let r₀ : ℝ := δ₁ / 2
  have hr₀ : 0 < r₀ := half_pos hδ₁
  have hcb_nn : ∀ y ∈ closedBall z₀ r₀ \ {z₀}, 0 ≤ g y := fun y hy ↦
    hδ₁_nn ⟨closedBall_subset_ball (half_lt_self hδ₁) hy.1, hy.2⟩
  intro z ⟨hz_cl, hz_ne⟩
  let r : ℝ := min r₀ (dist z z₀ / 2)
  have hr_pos : 0 < r := lt_min hr₀ (half_pos (dist_pos.mpr hz_ne))
  have hr_le : r ≤ r₀ := min_le_left _ _
  let U : Set (EuclideanSpace ℝ (Fin n)) := D \ closedBall z₀ r
  have hU_open : IsOpen U := hD.isOpen.sdiff isClosed_closedBall
  have hU_bdd : Bornology.IsBounded U := hD.isBounded.subset sdiff_subset
  have hU_harm : HarmonicOnNhd (-g) U := fun x hx ↦
    (hg.harmonicOnNhd x ⟨hx.1, fun h ↦ hx.2 (h ▸ mem_closedBall_self hr_pos.le)⟩).neg
  have hcl_sub : closure U ⊆ closure D \ {z₀} := by
    have h1 : U ⊆ closure D \ ball z₀ r :=
      fun x hx ↦ ⟨subset_closure hx.1, fun hb ↦ hx.2 (ball_subset_closedBall hb)⟩
    have h2 : closure U ⊆ closure D \ ball z₀ r :=
      closure_minimal h1 (isClosed_closure.sdiff isOpen_ball)
    exact h2.trans fun x hx ↦ ⟨hx.1, fun h ↦ hx.2 (h ▸ mem_ball_self hr_pos)⟩
  have hU_cont : ContinuousOn (-g) (closure U) := (hg.continuousOn.neg).mono hcl_sub
  have hU_bdry : ∀ y ∈ frontier U, (-g) y ≤ 0 := fun y hy ↦ by
    rcases frontier_sdiff_closedBall_subset hD.isOpen z₀ r hy with hy_fr | hy_sph
    · simp [hg.eq_zero_on y hy_fr]
    · have hy_cb : y ∈ closedBall z₀ r₀ \ {z₀} := by
        have hdist : dist y z₀ = r := mem_sphere.mp hy_sph
        exact ⟨mem_closedBall.mpr (hdist.le.trans hr_le),
          fun h ↦ hr_pos.ne' (by rw [h, dist_self] at hdist; exact hdist.symm)⟩
      exact neg_nonpos.mpr (hcb_nn y hy_cb)
  have hz_clU : z ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min ε (dist z z₀ / 2)
    have hδ_pos : 0 < δ := lt_min hε (half_pos (dist_pos.mpr hz_ne))
    obtain ⟨w, hwD, hw_dist⟩ := Metric.mem_closure_iff.mp hz_cl δ hδ_pos
    refine ⟨w, ⟨hwD, ?_⟩, hw_dist.trans_le (min_le_left _ _)⟩
    rw [mem_closedBall, not_le]
    have htri := dist_triangle z w z₀
    have hw_lt : dist z w < dist z z₀ / 2 := hw_dist.trans_le (min_le_right _ _)
    have hr_lt : r ≤ dist z z₀ / 2 := min_le_right _ _
    linarith
  have hneg_le := le_of_harmonicOnNhd_le_frontier_of_isOpen hn hU_open hU_bdd
    hU_harm hU_cont hU_bdry z hz_clU
  exact neg_nonpos.mp hneg_le

/-- The canonical full-Dirichlet `robinFunction` of a weak Robin pair is nonnegative on
$\overline{D} \setminus \{z_0\}$. -/
theorem robinFunction_nonneg_of_frontier (hpair : IsWeakRobinPair D (frontier D))
    (hz₀ : z₀ ∈ D) :
    ∀ x ∈ closure D \ {z₀}, 0 ≤ robinFunction D (frontier D) z₀ x :=
  (hpair.isRobinFunction_robinFunction hz₀).nonneg_of_frontier hpair.dim_ge_three

/-- **General boundary-comparison maximum principle for punctured fundamental-pole functions**:
if $g_1, g_2$ are harmonic on $D_1 \setminus \{z_0\}$, continuous on $\overline{D_1} \setminus
\{z_0\}$, have regular constants $c_1, c_2$ at $z_0$, and $g_1 \le g_2 + M_0$ on $\partial D_1$,
then $g_1 \le g_2 + M_0$ on $\overline{D_1} \setminus \{z_0\}$ and $c_1 \le c_2 + M_0$. -/
theorem le_add_of_harmonicOnNhd_sub_fundamental_le_frontier (hn : 3 ≤ n)
    (hD₁ : IsBoundedDomain D₁) (hz₀ : z₀ ∈ D₁)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ M₀ : ℝ}
    (hharm₁ : HarmonicOnNhd g₁ (D₁ \ {z₀})) (hcont₁ : ContinuousOn g₁ (closure D₁ \ {z₀}))
    (htend₁ : Filter.Tendsto (fun z ↦ g₁ z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)))
      (nhdsWithin z₀ {z₀}ᶜ) (nhds c₁))
    (hharm₂ : HarmonicOnNhd g₂ (D₁ \ {z₀})) (hcont₂ : ContinuousOn g₂ (closure D₁ \ {z₀}))
    (htend₂ : Filter.Tendsto (fun z ↦ g₂ z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)))
      (nhdsWithin z₀ {z₀}ᶜ) (nhds c₂))
    (hbdry : ∀ x ∈ frontier D₁, g₁ x ≤ g₂ x + M₀) :
    (∀ x ∈ closure D₁ \ {z₀}, g₁ x ≤ g₂ x + M₀) ∧ c₁ ≤ c₂ + M₀ := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ := Function.update (g₁ - g₂) z₀ (c₁ - c₂)
  obtain ⟨R, hR, hball_sub⟩ := Metric.isOpen_iff.mp hD₁.isOpen z₀ hz₀
  have hharm_punct : HarmonicOnNhd (g₁ - g₂) (D₁ \ {z₀}) :=
    fun x hx ↦ (hharm₁ x hx).sub (hharm₂ x hx)
  have htend_diff : Filter.Tendsto (g₁ - g₂) (nhdsWithin z₀ {z₀}ᶜ) (nhds (c₁ - c₂)) := by
    refine (htend₁.sub htend₂).congr fun x ↦ ?_
    rw [Pi.sub_apply]; ring
  have hharm_ball : HarmonicOnNhd u (ball z₀ R) :=
    harmonicOnNhd_of_tendsto_nhdsWithin hn hR
      (hharm_punct.mono fun x hx ↦ ⟨hball_sub hx.1, hx.2⟩) htend_diff
  have hharm_D₁ : HarmonicOnNhd u D₁ := fun x hx ↦ by
    rcases eq_or_ne x z₀ with hx0 | hxne
    · subst hx0; exact hharm_ball x (mem_ball_self hR)
    · have heq : g₁ - g₂ =ᶠ[𝓝 x] u :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hxne)
          fun y hy ↦ (Function.update_of_ne hy (c₁ - c₂) (g₁ - g₂)).symm
      exact ⟨(hharm_punct x ⟨hx, hxne⟩).1.congr_of_eventuallyEq heq.symm,
        ((hharm_punct x ⟨hx, hxne⟩).2.and (laplacian_congr_nhds heq)).mono
          fun _ ⟨hy₁, hy₂⟩ ↦ hy₂ ▸ hy₁⟩
  have hcont_D₁ : ContinuousOn u (closure D₁) := fun x hx ↦ by
    rcases eq_or_ne x z₀ with hx0 | hxne
    · subst hx0; exact (hharm_D₁ x hz₀).1.continuousAt.continuousWithinAt
    · have hcont_sub := (hcont₁.sub hcont₂) x ⟨hx, hxne⟩
      have hsub_nhds : closure D₁ \ {z₀} ∈ nhdsWithin x (closure D₁) :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hxne)) self_mem_nhdsWithin)
          fun y hy ↦ ⟨hy.2, hy.1⟩
      have heq_nhds : u =ᶠ[nhdsWithin x (closure D₁)] g₁ - g₂ :=
        Filter.eventually_of_mem hsub_nhds fun y hy ↦
          Function.update_of_ne hy.2 (c₁ - c₂) (g₁ - g₂)
      exact (hcont_sub.mono_of_mem_nhdsWithin hsub_nhds).congr_of_eventuallyEq heq_nhds
        (Function.update_of_ne hxne (c₁ - c₂) (g₁ - g₂))
  have hz₀_nf : z₀ ∉ frontier D₁ := notMem_frontier_of_mem_isOpen' hD₁.isOpen hz₀
  have hbdry_u : ∀ x ∈ frontier D₁, u x ≤ M₀ := fun x hx ↦ by
    have hne : x ≠ z₀ := fun h ↦ hz₀_nf (h ▸ hx)
    simp only [u, Function.update_of_ne hne, Pi.sub_apply]
    linarith [hbdry x hx]
  have hle_u := le_of_harmonicOnNhd_le_frontier hn hD₁ hharm_D₁ hcont_D₁ hbdry_u
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have h := hle_u x hx.1
    simp only [u, Function.update_of_ne hx.2, Pi.sub_apply] at h
    linarith
  · have h := hle_u z₀ (subset_closure hz₀)
    simp only [u, Function.update_self] at h
    linarith

/-- Boundary-comparison upper bound for explicit `IsRobinFunction` witnesses when
$D_1 \subseteq D_2$. -/
theorem isRobinFunction_le_add_of_frontier_le (hn : 3 ≤ n)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ M₀ : ℝ}
    (hg₁ : IsRobinFunction D₁ Γ₁ z₀ g₁ c₁) (hg₂ : IsRobinFunction D₂ Γ₂ z₀ g₂ c₂)
    (hsub : D₁ ⊆ D₂) (hbdry : ∀ x ∈ frontier D₁, g₁ x ≤ g₂ x + M₀) :
    (∀ x ∈ closure D₁ \ {z₀}, g₁ x ≤ g₂ x + M₀) ∧ c₁ ≤ c₂ + M₀ :=
  le_add_of_harmonicOnNhd_sub_fundamental_le_frontier hn hg₁.isBoundedDomain hg₁.mem
    hg₁.harmonicOnNhd hg₁.continuousOn hg₁.tendsto_sub
    (hg₂.harmonicOnNhd.mono fun _ hx ↦ ⟨hsub hx.1, hx.2⟩)
    (hg₂.continuousOn.mono fun _ hx ↦ ⟨closure_mono hsub hx.1, hx.2⟩)
    hg₂.tendsto_sub hbdry

/-- Symmetric boundary-comparison lower bound for explicit `IsRobinFunction` witnesses when
$D_1 \subseteq D_2$. -/
theorem isRobinFunction_sub_le_of_frontier_le (hn : 3 ≤ n)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ M₀ : ℝ}
    (hg₁ : IsRobinFunction D₁ Γ₁ z₀ g₁ c₁) (hg₂ : IsRobinFunction D₂ Γ₂ z₀ g₂ c₂)
    (hsub : D₁ ⊆ D₂) (hbdry : ∀ x ∈ frontier D₁, g₂ x - M₀ ≤ g₁ x) :
    (∀ x ∈ closure D₁ \ {z₀}, g₂ x - M₀ ≤ g₁ x) ∧ c₂ - M₀ ≤ c₁ := by
  have h := le_add_of_harmonicOnNhd_sub_fundamental_le_frontier hn
    hg₁.isBoundedDomain hg₁.mem
    (hg₂.harmonicOnNhd.mono fun _ hx ↦ ⟨hsub hx.1, hx.2⟩)
    (hg₂.continuousOn.mono fun _ hx ↦ ⟨closure_mono hsub hx.1, hx.2⟩)
    hg₂.tendsto_sub hg₁.harmonicOnNhd hg₁.continuousOn hg₁.tendsto_sub
    fun x hx ↦ by linarith [hbdry x hx]
  exact ⟨fun x hx ↦ by linarith [h.1 x hx], by linarith [h.2]⟩

/-- Boundary-comparison upper bound for canonical `robinFunction` and `robinRegularConst` when
$D_1 \subseteq D_2$. -/
theorem robinFunction_le_add_of_frontier_le
    (hpair₁ : IsWeakRobinPair D₁ Γ₁) (hpair₂ : IsWeakRobinPair D₂ Γ₂)
    (hsub : D₁ ⊆ D₂) (hz₀ : z₀ ∈ D₁) (M₀ : ℝ)
    (hbdry : ∀ x ∈ frontier D₁, robinFunction D₁ Γ₁ z₀ x ≤ robinFunction D₂ Γ₂ z₀ x + M₀) :
    (∀ x ∈ closure D₁ \ {z₀},
      robinFunction D₁ Γ₁ z₀ x ≤ robinFunction D₂ Γ₂ z₀ x + M₀) ∧
    robinRegularConst D₁ Γ₁ z₀ ≤ robinRegularConst D₂ Γ₂ z₀ + M₀ := by
  have hg₁ := hpair₁.isRobinFunction_robinFunction hz₀
  have hg₂ := hpair₂.isRobinFunction_robinFunction (hsub hz₀)
  rw [robinFunction_self] at hg₁ hg₂
  exact isRobinFunction_le_add_of_frontier_le hpair₁.dim_ge_three hg₁ hg₂ hsub hbdry

/-- Symmetric boundary-comparison lower bound for canonical `robinFunction` and `robinRegularConst`
when $D_1 \subseteq D_2$. -/
theorem robinFunction_sub_le_of_frontier_le
    (hpair₁ : IsWeakRobinPair D₁ Γ₁) (hpair₂ : IsWeakRobinPair D₂ Γ₂)
    (hsub : D₁ ⊆ D₂) (hz₀ : z₀ ∈ D₁) (M₀ : ℝ)
    (hbdry : ∀ x ∈ frontier D₁, robinFunction D₂ Γ₂ z₀ x - M₀ ≤ robinFunction D₁ Γ₁ z₀ x) :
    (∀ x ∈ closure D₁ \ {z₀},
      robinFunction D₂ Γ₂ z₀ x - M₀ ≤ robinFunction D₁ Γ₁ z₀ x) ∧
    robinRegularConst D₂ Γ₂ z₀ - M₀ ≤ robinRegularConst D₁ Γ₁ z₀ := by
  have hg₁ := hpair₁.isRobinFunction_robinFunction hz₀
  have hg₂ := hpair₂.isRobinFunction_robinFunction (hsub hz₀)
  rw [robinFunction_self] at hg₁ hg₂
  exact isRobinFunction_sub_le_of_frontier_le hpair₁.dim_ge_three hg₁ hg₂ hsub hbdry

/-- **Domain monotonicity of full-Dirichlet Robin functions and regular constants**: if
$D_1 \subseteq D_2$ are full-Dirichlet weak Robin pairs and $z_0 \in D_1$, then
$g_{\partial D_1}(x, z_0, D_1) \le g_{\partial D_2}(x, z_0, D_2)$ on
$\overline{D_1} \setminus \{z_0\}$ and
$g_{\partial D_1}(z_0, z_0, D_1) \le g_{\partial D_2}(z_0, z_0, D_2)$. -/
theorem robinFunction_mono_of_subset_frontier
    (hpair₁ : IsWeakRobinPair D₁ (frontier D₁)) (hpair₂ : IsWeakRobinPair D₂ (frontier D₂))
    (hsub : D₁ ⊆ D₂) (hz₀ : z₀ ∈ D₁) :
    (∀ x ∈ closure D₁ \ {z₀},
      robinFunction D₁ (frontier D₁) z₀ x ≤ robinFunction D₂ (frontier D₂) z₀ x) ∧
    robinRegularConst D₁ (frontier D₁) z₀ ≤ robinRegularConst D₂ (frontier D₂) z₀ := by
  have h₁ := hpair₁.isRobinFunction_robinFunction hz₀
  have hz₀_nf : z₀ ∉ frontier D₁ :=
    notMem_frontier_of_mem_isOpen' hpair₁.isBoundedDomain.isOpen hz₀
  have hbdry : ∀ x ∈ frontier D₁,
      robinFunction D₁ (frontier D₁) z₀ x ≤ robinFunction D₂ (frontier D₂) z₀ x + 0 := by
    intro x hx
    rw [h₁.eq_zero_on x hx, add_zero]
    exact robinFunction_nonneg_of_frontier hpair₂ (hsub hz₀) x
      ⟨closure_mono hsub (frontier_subset_closure hx), fun h ↦ hz₀_nf (h ▸ hx)⟩
  simpa only [add_zero] using robinFunction_le_add_of_frontier_le hpair₁ hpair₂ hsub hz₀ 0 hbdry

/-- **Domain monotonicity of the harmonic radius** for full-Dirichlet weak Robin pairs: if
$D_1 \subseteq D_2$ and $z_0 \in D_1$, then $r(D_1, z_0) \le r(D_2, z_0)$. -/
theorem harmonicRadius_mono_of_subset_frontier
    (hpair₁ : IsWeakRobinPair D₁ (frontier D₁)) (hpair₂ : IsWeakRobinPair D₂ (frontier D₂))
    (hsub : D₁ ⊆ D₂) (hz₀ : z₀ ∈ D₁) :
    harmonicRadius D₁ z₀ ≤ harmonicRadius D₂ z₀ := by
  have hn := hpair₁.dim_ge_three
  have hadm₁ := hpair₁.isAdmissiblePair_frontier
  have hadm₂ := hpair₂.isAdmissiblePair_frontier
  obtain ⟨hr₁, hdiag₁⟩ := hadm₁.robinFunction_self_eq hz₀
  obtain ⟨hr₂, hdiag₂⟩ := hadm₂.robinFunction_self_eq (hsub hz₀)
  have hreg := (robinFunction_mono_of_subset_frontier hpair₁ hpair₂ hsub hz₀).2
  rw [← robinFunction_self, hdiag₁] at hreg
  rw [← robinFunction_self, hdiag₂] at hreg
  simp only [← harmonicRadius_apply] at hreg
  have hpow : (harmonicRadius D₂ z₀) ^ (2 - (n : ℝ)) ≤
      (harmonicRadius D₁ z₀) ^ (2 - (n : ℝ)) := by
    have hlam : 0 < fundamentalConst n := fundamentalConst_pos hn
    rw [neg_mul, neg_mul, neg_le_neg_iff] at hreg
    exact (mul_le_mul_iff_right₀ hlam).mp hreg
  have hexp_neg : 2 - (n : ℝ) < 0 := sub_neg.mpr (by exact_mod_cast (show 2 < n by omega))
  by_contra! hlt
  rw [← harmonicRadius_apply] at hr₂
  have hlt_pow : (harmonicRadius D₁ z₀) ^ (2 - (n : ℝ)) <
      (harmonicRadius D₂ z₀) ^ (2 - (n : ℝ)) :=
    Real.rpow_lt_rpow_of_neg hr₂ hlt hexp_neg
  exact not_le_of_gt hlt_pow hpow

end Comparison

end Papers.arxiv_1511_01662

end
