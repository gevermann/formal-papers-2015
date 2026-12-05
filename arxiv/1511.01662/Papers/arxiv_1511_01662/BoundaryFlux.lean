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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Master Weak Boundary-Flux Identity for Multipole Potentials

This module establishes the spherical flux functional and the master weak boundary-flux identity on
punctured bounded domains in $\mathbb{R}^n$ without boundary smoothness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1511_01662.sphereFlux`, `Papers.arxiv_1511_01662.sphereFlux_def`:
  spherical normal-flux integral $\int_{S(c, \rho)} w(y) \langle \nabla u(y), \rho^{-1}(y - c)
  \rangle \, d\mathcal{H}^{n-1}(y)$.
* `Papers.arxiv_1511_01662.setIntegral_inner_gradient_potentialFunWith_w1p`:
  master weak boundary-flux identity on punctured domains without boundary smoothness.

## Source correspondence

* Section 2: Green's identity integration-by-parts step (Eq. (6) and Lemma 2.2) of
  `arXiv:1511.01662v1` for weak Robin functions on arbitrary bounded domains.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### Master weak boundary-flux identity -/

section BoundaryFlux

variable {n m : ℕ} {D Γ : Set (EuclideanSpace ℝ (Fin n))}
  {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}

/-- Existence of a separation radius $r_0 > 0$ such that the closed balls $\overline{B}(z_k, 2r_0)$
are pairwise disjoint subsets of $D$. -/
theorem exists_disjoint_closedBall_subset (hD : IsBoundedDomain D)
    (hz : IsValidPoleConfig D Γ z δ) :
    ∃ r₀ > 0, (∀ k : Fin m, closedBall (z k) (2 * r₀) ⊆ D) ∧
      Pairwise fun k l ↦ Disjoint (closedBall (z k) (2 * r₀)) (closedBall (z l) (2 * r₀)) := by
  classical
  choose r₁ hr₁_pos hr₁_sub using fun k : Fin m ↦ Metric.isOpen_iff.mp hD.isOpen (z k) (hz.mem k)
  let R_D : Finset ℝ := insert 1 (Finset.univ.image fun k ↦ r₁ k / 4)
  let R_sep : Finset ℝ := insert 1 ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).image
    fun p ↦ dist (z p.1) (z p.2) / 8)
  let r₀ := min (R_D.min' (Finset.insert_nonempty _ _)) (R_sep.min' (Finset.insert_nonempty _ _))
  have hr₀_pos : 0 < r₀ := lt_min
    ((Finset.lt_min'_iff R_D (Finset.insert_nonempty _ _)).mpr fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy'; · exact zero_lt_one
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy'; exact div_pos (hr₁_pos k) (by norm_num))
    ((Finset.lt_min'_iff R_sep (Finset.insert_nonempty _ _)).mpr fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy'; · exact zero_lt_one
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy'
      exact div_pos (dist_pos.mpr (hz.ne_of_ne (Finset.mem_filter.mp hp).2)) (by norm_num))
  refine ⟨r₀, hr₀_pos, fun k ↦ ?_, fun k l hkl ↦ ?_⟩
  · have hle : r₀ ≤ r₁ k / 4 := (min_le_left _ _).trans (Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
    exact (closedBall_subset_ball (by linarith)).trans (hr₁_sub k)
  · have hle : r₀ ≤ dist (z k) (z l) / 8 := (min_le_right _ _).trans (Finset.min'_le _ _
      (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (k, l), hkl⟩))))
    dsimp only; rw [Set.disjoint_left]; intro x hxk hxl; rw [mem_closedBall, dist_comm] at hxk hxl
    have := dist_triangle_right (z k) (z l) x; have := dist_pos.mpr (hz.ne_of_ne hkl); linarith

private lemma contDiff_smoothTransition_radial (c : EuclideanSpace ℝ (Fin n))
    {r ε : ℝ} (_hr : 0 < r) (hε : 0 < ε) :
    ContDiff ℝ ∞ fun x ↦ Real.smoothTransition ((‖x - c‖ - (r + ε)) / ε) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ ball c (r + ε)
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le)) hε.le)
  · have hne : x - c ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ mem_ball_self (by positivity))
    exact Real.smoothTransition.contDiff.contDiffAt.comp x
      ((((contDiffAt_norm ℝ hne).comp x (contDiffAt_id.sub contDiffAt_const)).sub
        contDiffAt_const).div_const ε)

/-- Riesz dual inverse of `innerSL ℝ v` is `v`. -/
theorem toDual_symm_innerSL (v : EuclideanSpace ℝ (Fin n)) :
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (innerSL ℝ v) = v :=
  ext_inner_right ℝ fun y ↦ by rw [toDual_symm_apply, innerSL_apply_apply]

private lemma gradient_smoothTransition_radial_eq (c : EuclideanSpace ℝ (Fin n))
    {r ε : ℝ} (_hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ c) :
    ∇ (fun y ↦ Real.smoothTransition ((‖y - c‖ - (r + ε)) / ε)) x =
      (ε⁻¹ * deriv Real.smoothTransition ((‖x - c‖ - (r + ε)) / ε)) •
        (‖x - c‖⁻¹ • (x - c)) := by
  have hnorm : HasFDerivAt (fun y ↦ ‖y - c‖) (‖x - c‖⁻¹ • innerSL ℝ (x - c)) x := by
    simpa [Function.comp_def] using
      (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hx)).comp x ((hasFDerivAt_id x).sub_const c)
  have haff : HasFDerivAt (fun y ↦ (‖y - c‖ - (r + ε)) / ε)
      (ε⁻¹ • (‖x - c‖⁻¹ • innerSL ℝ (x - c))) x := by
    simpa only [div_eq_inv_mul, smul_smul] using (hnorm.sub_const (r + ε)).const_mul ε⁻¹
  have hd : HasFDerivAt (fun y ↦ Real.smoothTransition ((‖y - c‖ - (r + ε)) / ε))
      ((ε⁻¹ * deriv Real.smoothTransition ((‖x - c‖ - (r + ε)) / ε)) •
        (‖x - c‖⁻¹ • innerSL ℝ (x - c))) x := by
    convert haff.smoothTransition using 1; ext v; simp only [smul_apply, smul_eq_mul]; ring
  rw [gradient, hd.fderiv, map_smul, map_smul, toDual_symm_innerSL]

private lemma deriv_smoothTransition_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · exact IsLocalMax.deriv_eq_zero <| Filter.Eventually.of_forall fun y ↦
      (Real.smoothTransition.le_one y).trans_eq (Real.smoothTransition.one_of_one_le le_rfl).symm
  · exact Real.smoothTransition.deriv_of_one_lt hgt

private lemma gradient_smoothTransition_radial_eq_zero_of_lt (c : EuclideanSpace ℝ (Fin n))
    {r ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x - c‖ < r + ε) :
    ∇ (fun y ↦ Real.smoothTransition ((‖y - c‖ - (r + ε)) / ε)) x = 0 := by
  have heq : (fun y ↦ Real.smoothTransition ((‖y - c‖ - (r + ε)) / ε)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr (by rw [dist_eq_norm]; exact hx))] with y hy
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le)) hε.le)
  rw [gradient, heq.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv, map_zero]

private lemma gradient_smoothTransition_radial_eq_zero_of_le (c : EuclideanSpace ℝ (Fin n))
    {r ε : ℝ} (_hr : 0 < r) (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)}
    (hx : r + 2 * ε ≤ ‖x - c‖) :
    ∇ (fun y ↦ Real.smoothTransition ((‖y - c‖ - (r + ε)) / ε)) x = 0 := by
  have hne : x ≠ c := fun h ↦ by rw [h, sub_self, norm_zero] at hx; linarith
  rw [gradient_smoothTransition_radial_eq c hε hne,
    deriv_smoothTransition_of_one_le ((one_le_div hε).mpr (by linarith)), mul_zero, zero_smul]

private lemma intervalIntegral_deriv_smoothTransition :
    ∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hzero : ∀ x ∈ Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1, deriv Real.smoothTransition x = 0 := by
    intro x ⟨hx_icc, hx_ioo⟩; rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx_ioo
    rcases hx_ioo with hx0 | hx1
    · rw [le_antisymm hx0 hx_icc.1]
      exact IsLocalMin.deriv_eq_zero <| Filter.Eventually.of_forall fun y ↦ by
        simpa using Real.smoothTransition.nonneg y
    · exact deriv_smoothTransition_of_one_le hx1
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    Ioo_subset_Icc_self hzero]
  exact Real.smoothTransition.setIntegral_Icc_deriv le_rfl le_rfl

/-- Spherical normal-flux integral
$\int_{S(c, \rho)} w(y) \langle \nabla u(y), \rho^{-1}(y - c) \rangle \, d\mathcal{H}^{n-1}(y)$. -/
def sphereFlux (n : ℕ) (u w : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) : ℝ :=
  ∫ y in sphere c ρ, w y * ⟪∇ u y, ρ⁻¹ • (y - c)⟫_ℝ ∂μHE[n - 1]

/-- Unfolding lemma for `sphereFlux`. -/
theorem sphereFlux_def (n : ℕ) (u w : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    sphereFlux n u w c ρ = ∫ y in sphere c ρ, w y * ⟪∇ u y, ρ⁻¹ • (y - c)⟫_ℝ ∂μHE[n - 1] := by
  rfl

private lemma continuousOn_sphereFlux {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (_hR : 0 < R)
    (hw : ContinuousOn w (ball c R \ {c})) (hgu : ContinuousOn (∇ u) (ball c R \ {c})) :
    ContinuousOn (sphereFlux n u w c) (Ioo 0 R) := by
  intro ρ₀ ⟨hρ₀_pos, hρ₀_lt⟩
  let a := ρ₀ / 2; let b := (ρ₀ + R) / 2
  have ha_pos : 0 < a := half_pos hρ₀_pos; have ha_lt : a < ρ₀ := half_lt_self hρ₀_pos
  have hb_gt : ρ₀ < b := by dsimp [b]; linarith
  have hb_lt : b < R := by dsimp [b]; linarith
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := sphere 0 1
  let K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc a b ×ˢ S₁
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    w (c + p.1 • p.2) * ⟪∇ u (c + p.1 • p.2), p.2⟫_ℝ
  have hK_maps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ c + p.1 • p.2) K
      (ball c R \ {c}) := fun ⟨ρ, y₀⟩ ⟨hρ, hy₀⟩ ↦ by
    rw [mem_sphere, dist_zero_right] at hy₀
    have hdist : ‖(c + ρ • y₀) - c‖ = ρ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (lt_of_lt_of_le ha_pos hρ.1).le,
        hy₀, mul_one]
    refine ⟨mem_ball.mpr (by rw [dist_eq_norm, hdist]; exact hρ.2.trans_lt hb_lt), fun heq ↦ ?_⟩
    dsimp only at heq; rw [mem_singleton_iff.mp heq, sub_self, norm_zero] at hdist
    linarith [lt_of_lt_of_le ha_pos hρ.1]
  have hΦ_cont : ContinuousOn Φ K :=
    let hm : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ c + p.1 • p.2 :=
      continuous_const.add (continuous_fst.smul continuous_snd)
    (hw.comp hm.continuousOn hK_maps).mul
      ((hgu.comp hm.continuousOn hK_maps).inner continuous_snd.continuousOn)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_sphere 0 1)).exists_bound_of_continuousOn hΦ_cont
  have : IsFiniteMeasure (μHE[n - 1].restrict S₁) := by
    rw [isFiniteMeasure_restrict]
    exact (euclideanHausdorffMeasure_unitSphere n ▸ ENNReal.ofReal_lt_top).ne
  have hlim_int : Tendsto (fun ρ ↦ ∫ y₀ in S₁, Φ (ρ, y₀) ∂μHE[n - 1])
      (nhdsWithin ρ₀ (Ioo 0 R)) (nhds (∫ y₀ in S₁, Φ (ρ₀, y₀) ∂μHE[n - 1])) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ha_lt hb_gt)] with ρ hρ
      exact (hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun y₀ hy₀ ↦ ⟨Ioo_subset_Icc_self hρ, hy₀⟩).aestronglyMeasurable
        isClosed_sphere.measurableSet
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ha_lt hb_gt)] with ρ hρ
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y₀ hy₀
      exact (hC (ρ, y₀) ⟨Ioo_subset_Icc_self hρ, hy₀⟩).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y₀ hy₀
      exact ((hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ρ hρ ↦ ⟨hρ, hy₀⟩).continuousWithinAt ⟨ha_lt.le, hb_gt.le⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (nhdsWithin_le_nhds
          (mem_of_superset (Ioo_mem_nhds ha_lt hb_gt) Ioo_subset_Icc_self)))
  have hformula : ∀ ρ ∈ Ioo 0 R,
      sphereFlux n u w c ρ = ρ ^ (n - 1) * ∫ y₀ in S₁, Φ (ρ, y₀) ∂μHE[n - 1] := fun ρ hρ ↦ by
    rw [sphereFlux, TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) c hρ.1,
      smul_eq_mul]
    congr 1; refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y₀ _ ↦ ?_
    simp [Φ, hρ.1.ne']
  rw [ContinuousWithinAt, hformula ρ₀ ⟨hρ₀_pos, hρ₀_lt⟩]
  exact (((continuous_pow (n - 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
    hlim_int).congr' (eventually_mem_nhdsWithin.mono fun ρ hρ ↦ (hformula ρ hρ).symm)

/-- Punctured ball `ball (z k) (2 * r₀) \ {z k}` lies inside `D \ Set.range z` when the closed
balls `closedBall (z j) (2 * r₀)` are pairwise disjoint subsets of `D`. -/
theorem ball_sdiff_singleton_subset_sdiff_range {D : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀_sub : ∀ j : Fin m, closedBall (z j) (2 * r₀) ⊆ D)
    (hr₀_disj : Pairwise fun i j ↦
      Disjoint (closedBall (z i) (2 * r₀)) (closedBall (z j) (2 * r₀))) (k : Fin m) :
    ball (z k) (2 * r₀) \ {z k} ⊆ D \ Set.range z := by
  intro y ⟨hyb, hyne⟩; refine ⟨(ball_subset_closedBall.trans (hr₀_sub k)) hyb, ?_⟩
  rintro ⟨j, rfl⟩; rcases eq_or_ne j k with rfl | hjk
  · exact hyne rfl
  · exact Set.disjoint_left.mp (hr₀_disj hjk.symm) (ball_subset_closedBall hyb)
      (mem_closedBall_self (by positivity))

private lemma integrableOn_annulus_cutoff {D : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    {r r₀ ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (h2r₀ : r + 2 * ε < 2 * r₀)
    (hr₀_sub : ∀ j : Fin m, closedBall (z j) (2 * r₀) ⊆ D)
    (hr₀_disj : Pairwise fun i j ↦
      Disjoint (closedBall (z i) (2 * r₀)) (closedBall (z j) (2 * r₀)))
    (hw_cont : ContinuousOn w (closure D \ Set.range z))
    (hgu_cont : ContinuousOn (∇ u) (D \ Set.range z)) (k : Fin m) :
    Integrable ((closedBall (z k) (r + 2 * ε) \ ball (z k) (r + ε)).indicator (fun x ↦
      w x * ⟪∇ u x, ∇ (fun y ↦ Real.smoothTransition ((‖y - z k‖ - (r + ε)) / ε)) x⟫_ℝ))
      volume := by
  have hK_cpt : IsCompact (closedBall (z k) (r + 2 * ε) \ ball (z k) (r + ε)) :=
    (isCompact_closedBall (z k) (r + 2 * ε)).of_isClosed_subset
      (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
  have hK_sub : closedBall (z k) (r + 2 * ε) \ ball (z k) (r + ε) ⊆ D \ Set.range z := by
    intro x ⟨hxcb, hxnb⟩; refine ⟨(closedBall_subset_closedBall h2r₀.le).trans (hr₀_sub k) hxcb, ?_⟩
    rintro ⟨j, rfl⟩; rcases eq_or_ne j k with rfl | hjk
    · exact hxnb (mem_ball_self (by positivity))
    · exact Set.disjoint_left.mp (hr₀_disj hjk.symm) ((closedBall_subset_closedBall h2r₀.le) hxcb)
        (mem_closedBall_self (by linarith))
  have hgradψ : Continuous (∇ fun y ↦ Real.smoothTransition ((‖y - z k‖ - (r + ε)) / ε)) :=
    ((contDiff_smoothTransition_radial (z k) hr hε).gradient_right (m := 1) (by simp)).continuous
  exact (integrable_indicator_iff
    (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet)).mpr
    (((hw_cont.mono fun _ hx ↦ ⟨subset_closure (hK_sub hx).1, (hK_sub hx).2⟩).mul
      ((hgu_cont.mono hK_sub).inner hgradψ.continuousOn)).integrableOn_compact hK_cpt)

private lemma setIntegral_radial_cutoff_eq_interval (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsBoundedDomain D)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    {k : Fin m} {r r₀ ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (h2r₀ : r + 2 * ε < 2 * r₀)
    (hr₀_sub : ∀ j : Fin m, closedBall (z j) (2 * r₀) ⊆ D)
    (hr₀_disj : Pairwise fun i j ↦
      Disjoint (closedBall (z i) (2 * r₀)) (closedBall (z j) (2 * r₀)))
    (hw_cont : ContinuousOn w (closure D \ Set.range z))
    (hgu_cont : ContinuousOn (∇ u) (D \ Set.range z)) :
    ∫ x in closedPuncturedDomain D z r,
        w x * ⟪∇ u x, ∇ (fun y ↦ Real.smoothTransition ((‖y - z k‖ - (r + ε)) / ε)) x⟫_ℝ =
      ∫ s in (0 : ℝ)..1,
        deriv Real.smoothTransition s * sphereFlux n u w (z k) (r + ε + ε * s) := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ Real.smoothTransition ((‖y - z k‖ - (r + ε)) / ε)
  let H : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ if x ∈ ball (z k) (r + ε) then 0 else w x * ⟪∇ u x, ∇ ψ x⟫_ℝ
  have hball_sub : ball (z k) (r + 2 * ε) ⊆ D :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (x := z k) h2r₀.le)).trans
      (hr₀_sub k)
  have hball_disj : ∀ j ≠ k, Disjoint (ball (z k) (r + 2 * ε)) (closedBall (z j) r) := fun j hjk ↦
    (hr₀_disj hjk.symm).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall h2r₀.le))
      (closedBall_subset_closedBall (by linarith))
  have hΩ_eq_ball :
      ∫ x in closedPuncturedDomain D z r, w x * ⟪∇ u x, ∇ ψ x⟫_ℝ =
        ∫ x in ball (z k) (r + 2 * ε), H x := by
    let A := ball (z k) (r + 2 * ε) \ closedBall (z k) r
    have hA_sub : A ⊆ closedPuncturedDomain D z r := fun x ⟨hxb, hxnc⟩ ↦ by
      rw [mem_closedPuncturedDomain_iff]; refine ⟨hball_sub hxb, fun j ↦ ?_⟩
      rcases eq_or_ne j k with rfl | hjk
      · exact not_le.mp (mem_closedBall.not.mp hxnc)
      · exact not_le.mp (mem_closedBall.not.mp (Set.disjoint_left.mp (hball_disj j hjk) hxb))
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
        (f := fun x ↦ w x * ⟪∇ u x, ∇ ψ x⟫_ℝ)
        (isOpen_closedPuncturedDomain hD.isOpen z r).measurableSet hA_sub fun x ⟨hxΩ, hxA⟩ ↦ by
          have hxout : r + 2 * ε ≤ ‖x - z k‖ := by
            rw [← dist_eq_norm]; by_contra! hlt
            exact hxA ⟨hlt, not_le.mpr ((mem_closedPuncturedDomain_iff.mp hxΩ).2 k)⟩
          simp [ψ, gradient_smoothTransition_radial_eq_zero_of_le (z k) hr hε hxout],
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := H)
        isOpen_ball.measurableSet (sdiff_subset : A ⊆ ball (z k) (r + 2 * ε)) fun x ⟨hxb, hxA⟩ ↦
          ite_eq_left_iff.mpr fun hnot ↦ absurd ((closedBall_subset_ball (by linarith) :
            closedBall (z k) r ⊆ ball (z k) (r + ε)) (by_contra fun h ↦ hxA ⟨hxb, h⟩)) hnot]
    refine setIntegral_congr_fun
      (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet) fun x _ ↦ ?_
    by_cases hxin : x ∈ ball (z k) (r + ε)
    · have hnorm : ‖x - z k‖ < r + ε := by rw [← dist_eq_norm]; exact mem_ball.mp hxin
      simp only [H, ψ, hxin, ↓reduceIte,
        gradient_smoothTransition_radial_eq_zero_of_lt (z k) hε hnorm, inner_zero_right, mul_zero]
    · simp only [H, hxin, ↓reduceIte]
  have hH_int : IntegrableOn H (ball (z k) (r + 2 * ε)) volume := by
    refine (integrableOn_annulus_cutoff hr hε h2r₀ hr₀_sub hr₀_disj hw_cont hgu_cont k
      ).integrableOn.congr_fun (fun x hx ↦ ?_) isOpen_ball.measurableSet
    by_cases hxin : x ∈ ball (z k) (r + ε)
    · rw [indicator_of_notMem (by simp [hxin])]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hxin h).symm
    · rw [indicator_of_mem (by simp [ball_subset_closedBall hx, hxin])]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hxin).symm
  rw [hΩ_eq_ball,
    TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (z k) (r + 2 * ε) hH_int,
    finrank_euclideanSpace_fin]
  have hIoo_eq : ∫ ρ in Ioo 0 (r + 2 * ε), ∫ y in sphere (z k) ρ, H y ∂μHE[n - 1] =
      ∫ ρ in Ioo (r + ε) (r + 2 * ε),
        ε⁻¹ * deriv Real.smoothTransition ((ρ - (r + ε)) / ε) * sphereFlux n u w (z k) ρ := by
    have hzero : ∀ ρ ∈ Ioo 0 (r + 2 * ε) \ Ioo (r + ε) (r + 2 * ε),
        ∫ y in sphere (z k) ρ, H y ∂μHE[n - 1] = 0 := fun ρ ⟨hρ_in, hρ_not⟩ ↦ by
      have hρ_le : ρ ≤ r + ε := by by_contra! hgt; exact hρ_not ⟨hgt, hρ_in.2⟩
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [mem_sphere, dist_eq_norm] at hy
      rcases eq_or_lt_of_le hρ_le with rfl | hlt
      · by_cases hyb : y ∈ ball (z k) (r + ε)
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hyb h
        · have hne : y ≠ z k := fun h ↦ hyb (h ▸ mem_ball_self (by positivity))
          have hmin : IsLocalMin Real.smoothTransition 0 :=
            Filter.Eventually.of_forall fun t ↦ by simpa using Real.smoothTransition.nonneg t
          simp only [H, hyb, ↓reduceIte]; dsimp only [ψ]
          rw [gradient_smoothTransition_radial_eq (z k) hε hne, hy, sub_self, zero_div,
            hmin.deriv_eq_zero, mul_zero, zero_smul, inner_zero_right, mul_zero]
      · exact ite_eq_left_iff.mpr fun h ↦
          absurd (mem_ball.mpr (by rw [dist_eq_norm, hy]; exact hlt)) h
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun ρ ↦ ∫ y in sphere (z k) ρ, H y ∂μHE[n - 1]) measurableSet_Ioo
      (fun _ hρ ↦ ⟨by linarith [hρ.1], hρ.2⟩ : Ioo (r + ε) (r + 2 * ε) ⊆ Ioo 0 (r + 2 * ε))
      hzero]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    have hsphere_eq : ∫ y in sphere (z k) ρ, H y ∂μHE[n - 1] = ∫ y in sphere (z k) ρ,
        (ε⁻¹ * deriv Real.smoothTransition ((ρ - (r + ε)) / ε)) *
          (w y * ⟪∇ u y, ρ⁻¹ • (y - z k)⟫_ℝ) ∂μHE[n - 1] := by
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
      rw [mem_sphere, dist_eq_norm] at hy
      have hy_nb : y ∉ ball (z k) (r + ε) := by
        rw [mem_ball, dist_eq_norm, hy]; exact not_lt.mpr hρ.1.le
      have hne : y ≠ z k := fun h ↦ by rw [h, sub_self, norm_zero] at hy; linarith [hρ.1]
      simp only [H, hy_nb, ↓reduceIte]; dsimp only [ψ]
      rw [gradient_smoothTransition_radial_eq (z k) hε hne, hy, inner_smul_right, inner_smul_right]
      ring
    rw [hsphere_eq, integral_const_mul, sphereFlux]
  have hcomp := intervalIntegral.integral_comp_add_mul
    (fun ρ ↦ deriv Real.smoothTransition ((ρ - (r + ε)) / ε) * sphereFlux n u w (z k) ρ)
    (a := (0 : ℝ)) (b := 1) hε.ne' (r + ε)
  have hsimp : (fun s : ℝ ↦ deriv Real.smoothTransition ((r + ε + ε * s - (r + ε)) / ε) *
      sphereFlux n u w (z k) (r + ε + ε * s)) =
      fun s : ℝ ↦ deriv Real.smoothTransition s * sphereFlux n u w (z k) (r + ε + ε * s) := by
    funext s; congr 2; field_simp [hε.ne']; ring
  rw [hsimp] at hcomp
  rw [hIoo_eq, hcomp, smul_eq_mul, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, show r + ε + ε * 0 = r + ε by ring,
    show r + ε + ε * 1 = r + 2 * ε by ring, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

/-- Continuity of `∇ (potentialFunWith g δ)` away from the poles `Set.range z` inside `D`. -/
theorem continuousOn_gradient_potentialFunWith {D Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedDomain D) {z : Fin m → EuclideanSpace ℝ (Fin n)} (δ : Fin m → ℝ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) :
    ContinuousOn (∇ (potentialFunWith g δ)) (D \ Set.range z) := by
  have hopen : IsOpen (D \ Set.range z) := hD.isOpen.sdiff (Set.finite_range z).isClosed
  have hc2 : ContDiffOn ℝ 2 (potentialFunWith g δ) (D \ Set.range z) := by
    rw [potentialFunWith_def]
    exact ContDiffOn.sum fun k _ ↦ ContDiffOn.const_smul (δ k)
      ((hg k).contDiffOn.mono fun x hx ↦ ⟨hx.1, fun h ↦ hx.2 ⟨k, h.symm⟩⟩)
  exact fun x hx ↦ ((hc2.contDiffAt (hopen.mem_nhds hx)).gradient_right (m := 1)
    le_rfl).continuousAt.continuousWithinAt

private def radialCutoff (z : Fin m → EuclideanSpace ℝ (Fin n)) (r ε : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - ∑ k : Fin m, (1 - Real.smoothTransition ((‖y - z k‖ - (r + ε)) / ε))

private lemma contDiff_radialCutoff (z : Fin m → EuclideanSpace ℝ (Fin n)) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) : ContDiff ℝ ∞ (radialCutoff z r ε) :=
  contDiff_const.sub (ContDiff.sum fun k _ ↦
    contDiff_const.sub (contDiff_smoothTransition_radial (z k) hr hε))

private lemma radialCutoff_eq_of_mem_ball {z : Fin m → EuclideanSpace ℝ (Fin n)} {r r₀ ε : ℝ}
    (hε : 0 < ε) (h2r₀ : r + 2 * ε < 2 * r₀)
    (hr₀_disj : Pairwise fun k l ↦
      Disjoint (closedBall (z k) (2 * r₀)) (closedBall (z l) (2 * r₀)))
    {k : Fin m} {y : EuclideanSpace ℝ (Fin n)} (hk : y ∈ ball (z k) (r + 2 * ε)) :
    radialCutoff z r ε y = Real.smoothTransition ((‖y - z k‖ - (r + ε)) / ε) := by
  have hsum : ∑ j : Fin m, (1 - Real.smoothTransition ((‖y - z j‖ - (r + ε)) / ε)) =
      1 - Real.smoothTransition ((‖y - z k‖ - (r + ε)) / ε) :=
    Finset.sum_eq_single k (fun j _ hjk ↦ by
      have hnot : y ∉ closedBall (z j) (2 * r₀) := Set.disjoint_left.mp (hr₀_disj hjk.symm)
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (x := z k) h2r₀.le) hk)
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith)), sub_self])
      fun hk' ↦ False.elim (hk' (Finset.mem_univ k))
  dsimp [radialCutoff]; rw [hsum]; ring

private lemma radialCutoff_mem {z : Fin m → EuclideanSpace ℝ (Fin n)} {r r₀ ε : ℝ}
    (hε : 0 < ε) (h2r₀ : r + 2 * ε < 2 * r₀)
    (hr₀_disj : Pairwise fun k l ↦
      Disjoint (closedBall (z k) (2 * r₀)) (closedBall (z l) (2 * r₀)))
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ radialCutoff z r ε y ∧ radialCutoff z r ε y ≤ 1 := by
  by_cases hball : ∃ k : Fin m, y ∈ ball (z k) (r + 2 * ε)
  · obtain ⟨k, hk⟩ := hball; rw [radialCutoff_eq_of_mem_ball hε h2r₀ hr₀_disj hk]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · push Not at hball
    have hsum : ∑ j : Fin m, (1 - Real.smoothTransition ((‖y - z j‖ - (r + ε)) / ε)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hge : r + 2 * ε ≤ ‖y - z j‖ := by
          have := hball j; rwa [mem_ball, dist_eq_norm, not_lt] at this
        rw [Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith)), sub_self]
    rw [show radialCutoff z r ε y = 1 by dsimp [radialCutoff]; rw [hsum, sub_zero]]
    exact ⟨zero_le_one, le_rfl⟩

private lemma radialCutoff_eq_zero_of_mem_ball {z : Fin m → EuclideanSpace ℝ (Fin n)} {r r₀ ε : ℝ}
    (hε : 0 < ε) (h2r₀ : r + 2 * ε < 2 * r₀)
    (hr₀_disj : Pairwise fun k l ↦
      Disjoint (closedBall (z k) (2 * r₀)) (closedBall (z l) (2 * r₀)))
    {k : Fin m} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball (z k) (r + ε)) :
    radialCutoff z r ε y = 0 := by
  rw [radialCutoff_eq_of_mem_ball hε h2r₀ hr₀_disj (ball_subset_ball (by linarith) hy)]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le)) hε.le)

private lemma integrableOn_inner_of_sq {S : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_m : Measurable f) (hg_m : Measurable g)
    (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) S volume)
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) S volume) :
    IntegrableOn (fun x ↦ ⟪f x, g x⟫_ℝ) S volume := by
  refine ((hf.add hg).div_const 2).mono'
    (continuous_inner.measurable.comp (hf_m.prodMk hg_m)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; change |⟪f x, g x⟫_ℝ| ≤ (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2
  exact (abs_real_inner_le_norm _ _).trans (by linarith [sq_nonneg (‖f x‖ - ‖g x‖)])

/-- Integrability of `⟪∇ (potentialFunWith g δ) x, TauCeti.W1p.gradient W x⟫_ℝ` on
`closedPuncturedDomain D z r` for any $W \in W^{1,2}(D_r)$. -/
theorem integrableOn_inner_gradient_potentialFunWith_w1p (hn : 1 ≤ n)
    {D Γ : Set (EuclideanSpace ℝ (Fin n))} (hD : IsBoundedDomain D)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) {r : ℝ} (hr : 0 < r)
    (W : TauCeti.W1p MeasureTheory.volume
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩ 2) :
    IntegrableOn (fun x ↦ ⟪∇ (potentialFunWith g δ) x, TauCeti.W1p.gradient W x⟫_ℝ)
      (closedPuncturedDomain D z r) MeasureTheory.volume :=
  integrableOn_inner_of_sq (TauCeti.measurable_gradient _) (Lp.stronglyMeasurable _).measurable
    (by
      change Integrable _ (volume.restrict _); rw [restrict_closedPuncturedDomain_eq hn]
      exact (isAdmissibleFunc_potentialFunWith hD hz hg
        ).integrableOn_norm_gradient_sq_puncturedDomain hn hr)
    (Lp.memLp (TauCeti.W1p.gradient W)).norm.integrable_sq

private lemma inner_gradient_cutoff_eq_interval (hn : 1 ≤ n)
    {D Γ : Set (EuclideanSpace ℝ (Fin n))} (hD : IsBoundedDomain D)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : ContinuousOn w (closure D \ Set.range z))
    (hw_dir : ∀ x ∈ Γ, w x = 0) {r₀ r ε : ℝ} (_hr₀ : 0 < r₀)
    (hr₀_sub : ∀ k : Fin m, closedBall (z k) (2 * r₀) ⊆ D)
    (hr₀_disj : Pairwise fun k l ↦
      Disjoint (closedBall (z k) (2 * r₀)) (closedBall (z l) (2 * r₀)))
    (hr : 0 < r) (hε : 0 < ε) (h2r₀ : r + 2 * ε < 2 * r₀)
    (W : TauCeti.W1p volume
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩ 2)
    (hW_val : TauCeti.W1p.value W =ᵐ[volume.restrict (closedPuncturedDomain D z r)] w) :
    ∫ x in closedPuncturedDomain D z r,
        radialCutoff z r ε x * ⟪∇ (potentialFunWith g δ) x, TauCeti.W1p.gradient W x⟫_ℝ =
      -∑ k : Fin m, ∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s *
        sphereFlux n (potentialFunWith g δ) w (z k) (r + ε + ε * s) := by
  classical
  let u := potentialFunWith g δ
  let ψ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k y ↦ Real.smoothTransition ((‖y - z k‖ - (r + ε)) / ε)
  have hψ_cd : ∀ k, ContDiff ℝ ∞ (ψ k) := fun k ↦ contDiff_smoothTransition_radial (z k) hr hε
  have hΨ_cd := contDiff_radialCutoff z hr hε
  have hΨ_mem := radialCutoff_mem hε h2r₀ hr₀_disj
  have hΨ_zero : ∀ k : Fin m, ∀ y ∈ ball (z k) (r + ε), radialCutoff z r ε y = 0 :=
    fun _ _ hy ↦ radialCutoff_eq_zero_of_mem_ball hε h2r₀ hr₀_disj hy
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨D, hD.isOpen⟩
  let Ω_r : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩
  have hle : Ω_r ≤ Ω := fun _ hx ↦ (mem_closedPuncturedDomain_iff.mp hx).1
  have hsupp : (Ω : Set _) ∩ tsupport (radialCutoff z r ε) ⊆ Ω_r := fun x ⟨hxD, hxts⟩ ↦ by
    change x ∈ closedPuncturedDomain D z r; rw [mem_closedPuncturedDomain_iff]
    refine ⟨hxD, fun k ↦ ?_⟩; by_contra! hle_k
    exact (notMem_tsupport_iff_eventuallyEq.mpr (eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball.mpr (by linarith))) (hΨ_zero k))) hxts
  have hgrad_Ψ : ∀ x, ∇ (radialCutoff z r ε) x = ∑ k : Fin m, ∇ (ψ k) x := fun x ↦ by
    have hdk : ∀ k, HasFDerivAt (fun y ↦ 1 - ψ k y) (-fderiv ℝ (ψ k) x) x := fun k ↦ by
      simpa only [zero_sub] using
        (hasFDerivAt_const (1 : ℝ) x).fun_sub ((hψ_cd k).differentiable (by simp) x).hasFDerivAt
    have hsum : HasFDerivAt (fun y ↦ 1 - ∑ k : Fin m, (1 - ψ k y))
        (-(∑ k : Fin m, -fderiv ℝ (ψ k) x)) x := by
      simpa only [zero_sub] using
        (hasFDerivAt_const (1 : ℝ) x).fun_sub (HasFDerivAt.fun_sum fun k _ ↦ hdk k)
    simp only [Finset.sum_neg_distrib, neg_neg] at hsum
    change (toDual ℝ _).symm (fderiv ℝ (fun y ↦ 1 - ∑ k : Fin m, (1 - ψ k y)) x) = _
    rw [hsum.fderiv, map_sum]; rfl
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hgrad_ψ_bdd : ∀ k x, ‖∇ (ψ k) x‖ ≤ ε⁻¹ * L := fun k x ↦ by
    by_cases hxin : ‖x - z k‖ < r + ε
    · rw [gradient_smoothTransition_radial_eq_zero_of_lt (z k) hε hxin, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hε.le) ((norm_nonneg _).trans (hL 0))
    · have hne : x ≠ z k := fun h ↦ hxin (by rw [h, sub_self, norm_zero]; positivity)
      have hpos : 0 < ‖x - z k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [gradient_smoothTransition_radial_eq (z k) hε hne, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', mul_one,
        norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      exact mul_le_mul_of_nonneg_left (hL _) (inv_nonneg.mpr hε.le)
  let M : ℝ := max 1 ((m : ℝ) * (ε⁻¹ * L))
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hΨM : ∀ x ∈ Ω_r, |radialCutoff z r ε x| ≤ M := fun x _ ↦
    (abs_of_nonneg (hΨ_mem x).1).le.trans ((hΨ_mem x).2.trans (le_max_left _ _))
  have hgM : ∀ x ∈ Ω_r, ‖∇ (radialCutoff z r ε) x‖ ≤ M := fun x _ ↦ by
    rw [hgrad_Ψ]; exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hgrad_ψ_bdd k x).trans
      (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact le_max_right _ _))
  let φ := TauCeti.W1p.localizeL hle (radialCutoff z r ε) hΨ_cd hM0 hΨM hgM hsupp W
  let φ₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ if x ∈ Set.range z then 0 else radialCutoff z r ε x * w x
  have hφ₀_cont : ContinuousOn φ₀ (closure D) := fun x hx ↦ by
    by_cases hxz : x ∈ Set.range z
    · obtain ⟨k, rfl⟩ := hxz
      refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r + ε))] with y hy
      dsimp only [φ₀]; split_ifs <;> simp [hΨ_zero k y hy]
    · have hsub_n : closure D \ Set.range z ∈ nhdsWithin x (closure D) := mem_of_superset
        (inter_mem (nhdsWithin_le_nhds ((Set.finite_range z).isClosed.isOpen_compl.mem_nhds hxz))
          self_mem_nhdsWithin) fun y hy ↦ ⟨hy.2, hy.1⟩
      refine (((hΨ_cd.continuous.continuousOn.mul hw_cont) x ⟨hx, hxz⟩).mono_of_mem_nhdsWithin
        hsub_n).congr_of_eventuallyEq (eventually_of_mem hsub_n fun y hy ↦ by
          simp only [φ₀, hy.2, ↓reduceIte, Pi.mul_apply]) (by simp only [φ₀, hxz, ↓reduceIte]; rfl)
  have hW_ind := (ae_eq_restrict_iff_indicator_ae_eq Ω_r.isOpen.measurableSet).mp hW_val
  have hφ_val : TauCeti.W1p.value φ =ᵐ[volume.restrict D] φ₀ := by
    filter_upwards [TauCeti.W1p.value_localizeL_ae hle hΨ_cd hM0 hΨM hgM hsupp W,
      ae_restrict_of_ae hW_ind, ae_restrict_mem hD.isOpen.measurableSet] with x h1 h2 hxD
    rw [h1]; by_cases hxΩ : x ∈ (Ω_r : Set _)
    · have hxn : x ∉ Set.range z := fun ⟨k, hzk⟩ ↦ by
        have hk := (mem_closedPuncturedDomain_iff.mp hxΩ).2 k; rw [hzk, dist_self] at hk; linarith
      simp only [indicator_of_mem hxΩ] at h2 ⊢; simp only [φ₀, hxn, ↓reduceIte, smul_eq_mul, h2]
    · rw [indicator_of_notMem hxΩ]
      have hΨ0 : radialCutoff z r ε x = 0 := by
        change x ∉ closedPuncturedDomain D z r at hxΩ
        rw [mem_closedPuncturedDomain_iff, not_and_or, not_forall] at hxΩ
        rcases hxΩ with hnD | ⟨k, hk⟩
        · exact False.elim (hnD hxD)
        · exact hΨ_zero k x (mem_ball.mpr (lt_of_le_of_lt (not_lt.mp hk) (by linarith)))
      dsimp only [φ₀]; split_ifs <;> simp [hΨ0]
  have hφ₀_dir : ∀ x ∈ Γ, φ₀ x = 0 := fun x hx ↦ by
    dsimp only [φ₀]; split_ifs <;> simp [hw_dir x hx]
  have hφ₀_pole : ∀ l : Fin m, ∀ x ∈ closedBall (z l) r, φ₀ x = 0 := fun l x hx ↦ by
    dsimp only [φ₀]; split_ifs <;> simp [hΨ_zero l x (closedBall_subset_ball (by linarith) hx)]
  have hsum_l : ∑ l : Fin m,
      δ l * ∫ x in D \ ball (z l) r, ⟪∇ (g l) x, TauCeti.W1p.gradient φ x⟫_ℝ = 0 := by
    rcases Γ.eq_empty_or_nonempty with rfl | hΓne
    · have hconst := fun l : Fin m ↦
        (hg l).integral_inner_gradient_eq_of_empty rfl hr φ hφ₀_cont hφ_val (hφ₀_pole l)
      simp_rw [hconst, ← Finset.sum_mul, hz.sum_eq_zero rfl, zero_mul]
    · exact Finset.sum_eq_zero fun l _ ↦ by
        rw [(hg l).integral_inner_gradient_eq_zero hΓne hr φ hφ₀_cont hφ_val hφ₀_dir (hφ₀_pole l),
          mul_zero]
  have hφ_grad : TauCeti.W1p.gradient φ =ᵐ[volume.restrict D] (Ω_r : Set _).indicator
      fun x ↦ radialCutoff z r ε x • TauCeti.W1p.gradient W x + w x • ∇ (radialCutoff z r ε) x := by
    filter_upwards [TauCeti.W1p.gradient_localizeL_ae hle hΨ_cd hM0 hΨM hgM hsupp W,
      ae_restrict_of_ae hW_ind] with x h1 h2
    rw [h1]; by_cases hxΩ : x ∈ (Ω_r : Set _)
    · simp only [indicator_of_mem hxΩ] at h2 ⊢; rw [h2]
    · simp [hxΩ]
  have hΩ_sub : ∀ l : Fin m, (Ω_r : Set _) ⊆ D \ ball (z l) r := fun l x hx ↦
    ⟨(mem_closedPuncturedDomain_iff.mp hx).1, fun hb ↦
      (not_lt.mpr (mem_ball.mp hb).le) ((mem_closedPuncturedDomain_iff.mp hx).2 l)⟩
  have hl_to_Ω : ∀ l : Fin m, ∫ x in D \ ball (z l) r, ⟪∇ (g l) x, TauCeti.W1p.gradient φ x⟫_ℝ =
      ∫ x in (Ω_r : Set _), ⟪∇ (g l) x, TauCeti.W1p.gradient φ x⟫_ℝ := fun l ↦ by
    have h_ae : (fun x ↦ ⟪∇ (g l) x, TauCeti.W1p.gradient φ x⟫_ℝ) =ᵐ[
        volume.restrict (D \ ball (z l) r)]
        (Ω_r : Set _).indicator (fun x ↦ ⟪∇ (g l) x, TauCeti.W1p.gradient φ x⟫_ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hφ_grad] with x hx
      by_cases hxΩ : x ∈ (Ω_r : Set _)
      · rw [indicator_of_mem hxΩ]
      · rw [indicator_of_notMem hxΩ, hx, indicator_of_notMem hxΩ, inner_zero_right]
    rw [integral_congr_ae h_ae, setIntegral_indicator Ω_r.isOpen.measurableSet,
      inter_eq_right.mpr (hΩ_sub l)]
  have hint_gl : ∀ l : Fin m, IntegrableOn (fun x ↦ ⟪∇ (g l) x, TauCeti.W1p.gradient φ x⟫_ℝ)
      (Ω_r : Set _) volume := fun l ↦ integrableOn_inner_of_sq (TauCeti.measurable_gradient _)
    (Lp.stronglyMeasurable _).measurable
    (((hg l).integrableOn_norm_gradient_sq_sdiff_ball hr).mono_set (hΩ_sub l))
    (IntegrableOn.mono_set (Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq hle)
  have hgrad_u : ∀ x ∈ (Ω_r : Set _), ∇ u x = ∑ l : Fin m, δ l • ∇ (g l) x := fun x hx ↦ by
    have hc1 : ∀ l : Fin m, DifferentiableAt ℝ (g l) x := fun l ↦
      ((hg l).harmonicOnNhd x ⟨(hΩ_sub l hx).1,
        fun h ↦ (hΩ_sub l hx).2 (h ▸ mem_ball_self hr)⟩).1.differentiableAt (by norm_num)
    change (toDual ℝ _).symm (fderiv ℝ (potentialFunWith g δ) x) = _
    rw [potentialFunWith_def, fderiv_fun_sum fun l _ ↦ (hc1 l).const_mul (δ l), map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [fderiv_const_mul (hc1 l) (δ l), map_smul]; rfl
  have hu_φ : ∫ x in (Ω_r : Set _), ⟪∇ u x, TauCeti.W1p.gradient φ x⟫_ℝ = 0 := by
    have hcongr : ∫ x in (Ω_r : Set _), ⟪∇ u x, TauCeti.W1p.gradient φ x⟫_ℝ =
        ∫ x in (Ω_r : Set _), ∑ l : Fin m, δ l * ⟪∇ (g l) x, TauCeti.W1p.gradient φ x⟫_ℝ := by
      refine setIntegral_congr_fun Ω_r.isOpen.measurableSet fun x hx ↦ ?_
      rw [hgrad_u x hx, sum_inner]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [inner_smul_left, starRingEnd_apply, star_trivial]
    rw [hcongr, integral_finsetSum _ fun l _ ↦ (hint_gl l).const_mul (δ l)]
    simp_rw [integral_const_mul, ← hl_to_Ω]; exact hsum_l
  have hint_uW : IntegrableOn (fun x ↦ radialCutoff z r ε x * ⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ)
      (Ω_r : Set _) volume :=
    (integrableOn_inner_gradient_potentialFunWith_w1p hn hD hz hg hr W).bdd_mul
      hΨ_cd.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact (abs_of_nonneg (hΨ_mem x).1).le.trans (hΨ_mem x).2)
  have hgu_cont := continuousOn_gradient_potentialFunWith hD δ hg
  have hint_wk : ∀ k : Fin m, IntegrableOn (fun x ↦ w x * ⟪∇ u x, ∇ (ψ k) x⟫_ℝ)
      (Ω_r : Set _) volume := fun k ↦ by
    refine (integrableOn_annulus_cutoff hr hε h2r₀ hr₀_sub hr₀_disj hw_cont hgu_cont k
      ).integrableOn.congr_fun (fun x _ ↦ ?_) Ω_r.isOpen.measurableSet
    by_cases hxK : x ∈ closedBall (z k) (r + 2 * ε) \ ball (z k) (r + ε)
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK]
      rw [Set.mem_sdiff, not_and_or, mem_closedBall, mem_ball, dist_eq_norm,
        not_le, not_not] at hxK
      rcases hxK with hgt | hlt
      · dsimp only [ψ]; rw [gradient_smoothTransition_radial_eq_zero_of_le (z k) hr hε hgt.le,
          inner_zero_right, mul_zero]
      · dsimp only [ψ]; rw [gradient_smoothTransition_radial_eq_zero_of_lt (z k) hε hlt,
          inner_zero_right, mul_zero]
  have hsplit_int : ∫ x in (Ω_r : Set _), ⟪∇ u x, TauCeti.W1p.gradient φ x⟫_ℝ =
      (∫ x in (Ω_r : Set _), radialCutoff z r ε x * ⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ) +
        ∑ k : Fin m, ∫ x in (Ω_r : Set _), w x * ⟪∇ u x, ∇ (ψ k) x⟫_ℝ := by
    have h_ae : (fun x ↦ ⟪∇ u x, TauCeti.W1p.gradient φ x⟫_ℝ) =ᵐ[volume.restrict (Ω_r : Set _)]
        fun x ↦ radialCutoff z r ε x * ⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ +
          ∑ k : Fin m, w x * ⟪∇ u x, ∇ (ψ k) x⟫_ℝ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hle hφ_grad,
        ae_restrict_mem Ω_r.isOpen.measurableSet] with x hx hmx
      rw [hx, indicator_of_mem hmx, inner_add_right, inner_smul_right, inner_smul_right,
        hgrad_Ψ, inner_sum, Finset.mul_sum]
    rw [integral_congr_ae h_ae, integral_add hint_uW (integrable_finsetSum _ fun k _ ↦ hint_wk k),
      integral_finsetSum _ fun k _ ↦ hint_wk k]
  change ∫ x in (Ω_r : Set _), radialCutoff z r ε x * ⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ = _
  rw [show ∫ x in (Ω_r : Set _), radialCutoff z r ε x * ⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ =
      -∑ k : Fin m, ∫ x in (Ω_r : Set _), w x * ⟪∇ u x, ∇ (ψ k) x⟫_ℝ by linarith [hu_φ, hsplit_int]]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦
    setIntegral_radial_cutoff_eq_interval hn hD hr hε h2r₀ hr₀_sub hr₀_disj hw_cont hgu_cont

private lemma tendsto_interval_sphereFlux
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hr₀_sub : ∀ j : Fin m, closedBall (z j) (2 * r₀) ⊆ D)
    (hr₀_disj : Pairwise fun i j ↦
      Disjoint (closedBall (z i) (2 * r₀)) (closedBall (z j) (2 * r₀)))
    (hw_cont : ContinuousOn w (closure D \ Set.range z))
    (hgu_cont : ContinuousOn (∇ u) (D \ Set.range z)) (k : Fin m) :
    Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..1,
        deriv Real.smoothTransition s * sphereFlux n u w (z k) (r + ε + ε * s))
      (nhdsWithin 0 (Ioi 0)) (nhds (sphereFlux n u w (z k) r)) := by
  have hε₀ : 0 < (2 * r₀ - r) / 4 := by linarith
  have hsub := ball_sdiff_singleton_subset_sdiff_range (by linarith [hr, hrr₀]) hr₀_sub hr₀_disj k
  have hcont_F : ContinuousOn (sphereFlux n u w (z k)) (Ioo 0 (2 * r₀)) :=
    continuousOn_sphereFlux (by linarith [hr, hrr₀])
      (hw_cont.mono fun _ hy ↦ ⟨subset_closure (hsub hy).1, (hsub hy).2⟩) (hgu_cont.mono hsub)
  let b_hi := (r + 2 * r₀) / 2
  have hb_lt : b_hi < 2 * r₀ := by dsimp [b_hi]; linarith
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_F.mono fun _ ⟨h1, h2⟩ ↦
    ⟨lt_of_lt_of_le hr h1, lt_of_le_of_lt h2 hb_lt⟩)
  have hF_r : ContinuousAt (sphereFlux n u w (z k)) r :=
    (hcont_F r ⟨hr, by linarith⟩).continuousAt (isOpen_Ioo.mem_nhds ⟨hr, by linarith⟩)
  have hlim_Ioc : Tendsto (fun ε ↦ ∫ s in Ioc (0 : ℝ) 1,
        deriv Real.smoothTransition s * sphereFlux n u w (z k) (r + ε + ε * s))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ s in Ioc (0 : ℝ) 1, deriv Real.smoothTransition s * sphereFlux n u w (z k) r)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ deriv Real.smoothTransition s * max B 0) ?_ ?_
      (Real.smoothTransition.integrable_deriv.integrableOn.mul_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      have hmaps : MapsTo (fun s : ℝ ↦ r + ε + ε * s) (Ioc 0 1) (Ioo 0 (2 * r₀)) :=
        fun s hs ↦ ⟨by nlinarith [hs.1, hε.1], by nlinarith [hs.2, hε.1, hε.2]⟩
      exact (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn.mul
        (hcont_F.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          hmaps)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hd0 : 0 ≤ deriv Real.smoothTransition s := Real.smoothTransition.monotone.deriv_nonneg
      rw [norm_mul, Real.norm_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_left ((hB _ ⟨by nlinarith [hs.1, hε.1],
        by dsimp [b_hi]; nlinarith [hs.2, hε.1, hε.2]⟩).trans (le_max_left _ _)) hd0
    · filter_upwards with s
      have hc : Continuous fun ε : ℝ ↦ r + ε + ε * s :=
        (continuous_const.add continuous_id).add (continuous_id.mul continuous_const)
      exact tendsto_const_nhds.mul (hF_r.tendsto.comp
        (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds))
  rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_deriv_smoothTransition, one_mul] at hlim_Ioc
  exact hlim_Ioc.congr fun ε ↦ (intervalIntegral.integral_of_le zero_le_one).symm

/-- **Master Weak Boundary-Flux Identity**: for any $u = \mathrm{potentialFunWith}\, g\, \delta$,
any $0 < r < r_0$ separating the poles inside $D$, and any Sobolev function $W \in W^{1,2}(D_r)$
with boundary-vanishing continuous trace $w$ on $\overline{D} \setminus Z$,
$$\int_{D_r} \langle \nabla u, \nabla W \rangle =
  -\sum_{k=1}^m \int_{S(z_k, r)} w(y) \langle \nabla u(y), r^{-1}(y - z_k) \rangle
  \, d\mathcal{H}^{n-1}(y).$$ -/
theorem setIntegral_inner_gradient_potentialFunWith_w1p (hn : 1 ≤ n)
    {D Γ : Set (EuclideanSpace ℝ (Fin n))} (hD : IsBoundedDomain D)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : ContinuousOn w (closure D \ Set.range z))
    (hw_dir : ∀ x ∈ Γ, w x = 0) {r₀ r : ℝ} (hr₀ : 0 < r₀)
    (hr₀_sub : ∀ k : Fin m, Metric.closedBall (z k) (2 * r₀) ⊆ D)
    (hr₀_disj : Pairwise fun k l ↦
      Disjoint (Metric.closedBall (z k) (2 * r₀)) (Metric.closedBall (z l) (2 * r₀)))
    (hr : 0 < r) (hrr₀ : r < r₀)
    (W : TauCeti.W1p MeasureTheory.volume
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩ 2)
    (hW_val : TauCeti.W1p.value W =ᵐ[
      MeasureTheory.volume.restrict (closedPuncturedDomain D z r)] w) :
    ∫ x in puncturedDomain D z r,
        ⟪∇ (potentialFunWith g δ) x, TauCeti.W1p.gradient W x⟫_ℝ =
      -∑ k : Fin m, ∫ y in Metric.sphere (z k) r,
        w y * ⟪∇ (potentialFunWith g δ) y, r⁻¹ • (y - z k)⟫_ℝ ∂μHE[n - 1] := by
  let u := potentialFunWith g δ; let Ω_r := closedPuncturedDomain D z r
  have hgu_cont := continuousOn_gradient_potentialFunWith hD δ hg
  have hint_prod := integrableOn_inner_gradient_potentialFunWith_w1p hn hD hz hg hr W
  have hε₀ : 0 < (2 * r₀ - r) / 4 := by linarith
  have hlim_lhs : Tendsto
      (fun ε ↦ ∫ x in Ω_r, radialCutoff z r ε x * ⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ x in Ω_r, ⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ‖) ?_ ?_ hint_prod.norm ?_
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact (contDiff_radialCutoff z hr hε.1).continuous.aestronglyMeasurable.mul
        hint_prod.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε; filter_upwards with x
      have hmem := radialCutoff_mem hε.1 (by linarith [hε.2]) hr₀_disj x
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ((abs_of_nonneg hmem.1).le.trans hmem.2)
    · filter_upwards [ae_restrict_mem (isOpen_closedPuncturedDomain hD.isOpen z r).measurableSet]
        with x hx
      have hterm : ∀ k : Fin m, Tendsto
          (fun ε ↦ 1 - Real.smoothTransition ((‖x - z k‖ - (r + ε)) / ε))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := fun k ↦ by
        have hgt : r < ‖x - z k‖ := by
          rw [← dist_eq_norm]; exact (mem_closedPuncturedDomain_iff.mp hx).2 k
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hgt))] with ε hε
        rw [Real.smoothTransition.one_of_one_le ((one_le_div hε.1).mpr (by linarith [hε.2])),
          sub_self]
      have hcut_lim : Tendsto (fun ε ↦ radialCutoff z r ε x) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
        simpa [radialCutoff] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_finsetSum Finset.univ fun k _ ↦ hterm k)
      simpa using hcut_lim.mul_const ⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ
  have hlim_rhs : Tendsto (fun ε ↦ -∑ k : Fin m, ∫ s in (0 : ℝ)..1,
      deriv Real.smoothTransition s * sphereFlux n u w (z k) (r + ε + ε * s))
      (nhdsWithin 0 (Ioi 0)) (nhds (-∑ k : Fin m, sphereFlux n u w (z k) r)) :=
    (tendsto_finsetSum Finset.univ fun k _ ↦
      tendsto_interval_sphereFlux hr hrr₀ hr₀_sub hr₀_disj hw_cont hgu_cont k).neg
  have heq_ev : (fun ε ↦ ∫ x in Ω_r, radialCutoff z r ε x * ⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ) =ᶠ[
      nhdsWithin 0 (Ioi 0)] (fun ε ↦ -∑ k : Fin m, ∫ s in (0 : ℝ)..1,
        deriv Real.smoothTransition s * sphereFlux n u w (z k) (r + ε + ε * s)) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact inner_gradient_cutoff_eq_interval hn hD hz hg hw_cont hw_dir hr₀ hr₀_sub hr₀_disj
      hr hε.1 (by linarith [hε.2]) W hW_val
  rw [← restrict_closedPuncturedDomain_eq hn]
  exact tendsto_nhds_unique (hlim_lhs.congr' heq_ev) hlim_rhs

end BoundaryFlux

end Papers.arxiv_1511_01662

end
