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
public import Papers.arxiv_1511_01662.BallRobin

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Concrete 3D Half-Ball Domains and Mixed Robin Regular-Constant Witnesses

This module constructs the upper and lower unit half-balls in $\mathbb{R}^3$ with closed
equatorial unit disk Dirichlet boundary, computes their explicit mixed Robin functions and regular
constants from the 3D unit-ball Neumann function, exhibits a strictly positive regular constant
`c > 0` for Eq. (3) of `arXiv:1511.01662v1`, and certifies positive Robin-radius poles at
`(0, 0, 1/5)` and `(0, 0, 49/100)`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1511_01662.upperHalfBall3D`, `Papers.arxiv_1511_01662.lowerHalfBall3D`,
  `Papers.arxiv_1511_01662.equatorDisk3D`, `Papers.arxiv_1511_01662.reflectZ3D`,
  `Papers.arxiv_1511_01662.halfBallMixedRobin`:
  3D half-balls, equatorial Dirichlet disk, reflection, and mixed Robin function.
* `Papers.arxiv_1511_01662.isWeakRobinPair_upperHalfBall3D_equator`,
  `Papers.arxiv_1511_01662.isWeakRobinPair_lowerHalfBall3D_equator`,
  `Papers.arxiv_1511_01662.halfBallMixedRobin_regularConst_single`:
  weak Robin pair verification and explicit regular-constant formula on the symmetry axis.
* `Papers.arxiv_1511_01662.robinRegularConst_upperHalfBall3D_equator_pos`,
  `Papers.arxiv_1511_01662.not_isAdmissiblePair_upperHalfBall3D_equator`:
  positive regular-constant counterexample at `(0, 0, 4/5)` where `c > 0`.
* `Papers.arxiv_1511_01662.robinRegularConst_upperHalfBall3D_equator_one_fifth_neg`,
  `Papers.arxiv_1511_01662.exists_hasRobinRadius_upperHalfBall3D_equator_one_fifth`,
  `Papers.arxiv_1511_01662.robinRegularConst_upperHalfBall3D_equator_49_100_neg`,
  `Papers.arxiv_1511_01662.exists_hasRobinRadius_upperHalfBall3D_equator_49_100`:
  concrete poles with negative regular constant and positive Robin radius.

## Source correspondence

* Section 1 (Eq. (3) of `arXiv:1511.01662v1`): counterexample showing that the regular constant can
  satisfy `c > 0` when $\emptyset \subsetneq \Gamma \subsetneq \partial D$ in $\mathbb{R}^3$.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### Concrete 3D half-ball domains and mixed Robin regular-constant witnesses -/

section HalfBall3D

/-- Upper unit half-ball `{x ∈ B(0, 1) | 0 < x₂}` in `ℝ³`. -/
def upperHalfBall3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < x 2}
theorem upperHalfBall3D_def : upperHalfBall3D =
    {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < x 2} := by rfl
@[simp, grind =]
theorem mem_upperHalfBall3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ upperHalfBall3D ↔ ‖x‖ < 1 ∧ 0 < x 2 := by
  simp [upperHalfBall3D, mem_ball, dist_zero_right]

/-- Lower unit half-ball `{x ∈ B(0, 1) | x₂ < 0}` in `ℝ³`. -/
def lowerHalfBall3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | x 2 < 0}
theorem lowerHalfBall3D_def : lowerHalfBall3D =
    {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | x 2 < 0} := by rfl
@[simp, grind =]
theorem mem_lowerHalfBall3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ lowerHalfBall3D ↔ ‖x‖ < 1 ∧ x 2 < 0 := by
  simp [lowerHalfBall3D, mem_ball, dist_zero_right]

/-- Closed equatorial unit disk `{x ∈ closedBall 0 1 | x₂ = 0}` in `ℝ³`. -/
def equatorDisk3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | x 2 = 0}
theorem equatorDisk3D_def : equatorDisk3D =
    {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | x 2 = 0} := by rfl
@[simp, grind =]
theorem mem_equatorDisk3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ equatorDisk3D ↔ ‖x‖ ≤ 1 ∧ x 2 = 0 := by
  simp [equatorDisk3D, mem_closedBall, dist_zero_right]

/-- Reflection across the equatorial plane `{x₂ = 0}` in `ℝ³`. -/
def reflectZ3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x - (2 * x 2) • EuclideanSpace.single 2 (1 : ℝ)
theorem reflectZ3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    reflectZ3D x = x - (2 * x 2) • EuclideanSpace.single 2 (1 : ℝ) := by rfl
@[simp, grind =]
theorem reflectZ3D_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    reflectZ3D x i = if i = 2 then -x i else x i := by
  fin_cases i <;> simp [reflectZ3D_def]; ring
@[simp, grind =]
theorem reflectZ3D_reflectZ3D (x : EuclideanSpace ℝ (Fin 3)) : reflectZ3D (reflectZ3D x) = x := by
  ext i; simp [reflectZ3D_apply]; split_ifs <;> simp
@[simp, grind =]
theorem norm_reflectZ3D (x : EuclideanSpace ℝ (Fin 3)) : ‖reflectZ3D x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, reflectZ3D_apply]
theorem inner_reflectZ3D_left (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪reflectZ3D x, y⟫_ℝ = ⟪x, reflectZ3D y⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, reflectZ3D_apply,
    RCLike.inner_apply, conj_trivial]; norm_num

/-- Mixed Dirichlet-Neumann Robin function candidate `N(y, x) - N(y*, x)` for 3D half-balls. -/
def halfBallMixedRobin (y x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  unitBallNeumann3D y x - unitBallNeumann3D (reflectZ3D y) x
theorem halfBallMixedRobin_def (y x : EuclideanSpace ℝ (Fin 3)) :
    halfBallMixedRobin y x = unitBallNeumann3D y x - unitBallNeumann3D (reflectZ3D y) x := by rfl

private lemma unitBallNeumann3D_reflectZ3D_left (y x : EuclideanSpace ℝ (Fin 3)) :
    unitBallNeumann3D (reflectZ3D y) x = unitBallNeumann3D y (reflectZ3D x) := by
  have hdist : ‖x - reflectZ3D y‖ = ‖reflectZ3D x - y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
      norm_reflectZ3D, norm_reflectZ3D, inner_reflectZ3D_left]
  have hP : reflectionPoly3D x (reflectZ3D y) = reflectionPoly3D (reflectZ3D x) y := by
    rw [reflectionPoly3D_def, reflectionPoly3D_def, norm_reflectZ3D, norm_reflectZ3D,
      inner_reflectZ3D_left]
  rw [unitBallNeumann3D_def, unitBallNeumann3D_def, hdist, hP, inner_reflectZ3D_left]

theorem halfBallMixedRobin_eq_zero_of_mem_equatorDisk3D {y z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ equatorDisk3D) : halfBallMixedRobin y z = 0 := by
  have href : reflectZ3D z = z := by
    ext i; rw [reflectZ3D_apply]; split_ifs with h
    · rw [h, (mem_equatorDisk3D_iff.mp hz).2, neg_zero]
    · rfl
  rw [halfBallMixedRobin_def, unitBallNeumann3D_reflectZ3D_left, href, sub_self]

private lemma isBoundedDomain_halfBall {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsBoundedDomain {x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < s * x 2} := by
  have hsq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine isBoundedDomain_iff.mpr ⟨isOpen_ball.inter (isOpen_lt continuous_const
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))),
    ⟨EuclideanSpace.single 2 (s / 2), by
      rw [mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
      rcases hs with rfl | rfl <;> norm_num, by simp [mul_div_assoc', hsq]⟩,
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).inter
      (show Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | 0 < s * x 2} from
        fun x (hx : 0 < s * x 2) y (hy : 0 < s * y 2) a b ha hb hab ↦ by
          rcases eq_or_lt_of_le ha with rfl | ha0
          · simpa [show b = 1 by linarith] using hy
          · change 0 < s * (a • x + b • y) 2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith)).isPreconnected,
    isBounded_ball.subset fun _ h ↦ h.1⟩

/-- `upperHalfBall3D` is a bounded domain in `ℝ³`. -/
theorem isBoundedDomain_upperHalfBall3D : IsBoundedDomain upperHalfBall3D := by
  convert isBoundedDomain_halfBall (Or.inl rfl) using 2; ext x; simp

/-- `lowerHalfBall3D` is a bounded domain in `ℝ³`. -/
theorem isBoundedDomain_lowerHalfBall3D : IsBoundedDomain lowerHalfBall3D := by
  convert isBoundedDomain_halfBall (Or.inr rfl) using 2; ext x; simp

private lemma isClosed_equatorDisk3D : IsClosed equatorDisk3D :=
  isClosed_closedBall.inter
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2) continuous_const)

private lemma isRobinFunction_halfBall_sign {s : ℝ} (hs : s = 1 ∨ s = -1)
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_eq : D = {x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < s * x 2})
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ D) :
    IsRobinFunction D equatorDisk3D y (halfBallMixedRobin y)
      (unitBallNeumann3D_regularConst y - unitBallNeumann3D (reflectZ3D y) y) := by
  subst hD_eq
  let B : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < s * x 2}
  have hD := isBoundedDomain_halfBall hs
  have hD_sub : ∀ x ∈ B, ‖x‖ < 1 := fun x hx ↦ by simpa [mem_ball, dist_zero_right] using hx.1
  have hy1 : ‖y‖ < 1 := hD_sub y hy
  have hcl_sub : closure B ⊆
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ closedBall 0 1 ∧ 0 ≤ s * x 2} :=
    closure_minimal (fun x hx ↦ ⟨ball_subset_closedBall hx.1, hx.2.le⟩)
      (isClosed_closedBall.inter (isClosed_le continuous_const
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))))
  have hmem_cl : ∀ z ∈ equatorDisk3D, z ∈ closure B := fun z hz ↦
    mem_closure_iff.mpr fun ε hε ↦ by
      rw [mem_equatorDisk3D_iff] at hz
      let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 s
      have he_norm : ‖e‖ = 1 := by
        rw [PiLp.norm_single, Real.norm_eq_abs]; rcases hs with rfl | rfl <;> norm_num
      let δ : ℝ := min (1 / 2) (ε / 2)
      have hδ0 : 0 < δ := lt_min one_half_pos (half_pos hε)
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      let x : EuclideanSpace ℝ (Fin 3) := (1 - δ) • z + (δ / 2) • e
      refine ⟨x, ⟨mem_ball.mpr (by
        rw [dist_zero_right]
        exact (norm_add_le _ _).trans_lt (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_smul,
            Real.norm_of_nonneg (by positivity), he_norm, mul_one]; nlinarith [hz.1])),
        by
          have hsq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
          change 0 < s * x 2
          simp only [x, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz.2, mul_zero, zero_add,
            PiLp.single_apply, ↓reduceIte]
          rw [← mul_assoc, mul_comm s (δ / 2), mul_assoc, hsq, mul_one]; positivity⟩, ?_⟩
      rw [dist_eq_norm, show z - x = δ • z - (δ / 2) • e by simp [x, sub_smul]; abel]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg hδ0.le, norm_smul,
        Real.norm_of_nonneg (by positivity), he_norm, mul_one]
      nlinarith [hz.1, min_le_right (1 / 2) (ε / 2)]
  have hfr_eq : equatorDisk3D ⊆ frontier B := fun z hz ↦ ⟨hmem_cl z hz, fun hzi ↦ by
    rw [hD.isOpen.interior_eq] at hzi
    have := hzi.2; rw [(mem_equatorDisk3D_iff.mp hz).2, mul_zero] at this; exact lt_irrefl 0 this⟩
  have hfr_or : ∀ z ∈ frontier B, z ∉ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      z ∈ equatorDisk3D := fun z hz hns ↦ by
    have hzcl := hcl_sub (frontier_subset_closure hz)
    have hz_lt : ‖z‖ < 1 := lt_of_le_of_ne (by simpa [mem_closedBall, dist_zero_right]
      using hzcl.1) fun heq ↦ hns (by simpa [mem_sphere, dist_zero_right] using heq)
    have hz2 : ¬ 0 < s * z 2 := fun hpos ↦ hz.2 (by
      rw [hD.isOpen.interior_eq]
      exact ⟨by simpa [mem_ball, dist_zero_right] using hz_lt, hpos⟩)
    exact mem_equatorDisk3D_iff.mpr ⟨hz_lt.le,
      (mul_eq_zero.mp (le_antisymm (not_lt.mp hz2) hzcl.2)).resolve_left
        (by rcases hs with rfl | rfl <;> norm_num)⟩
  let d : ℝ := min ((s * y 2) / 2) ((1 - ‖y‖) / 2)
  have hd0 : 0 < d := lt_min (half_pos hy.2) (half_pos (sub_pos.mpr hy1))
  have hs_ball : ∀ z ∈ ball (reflectZ3D y) d, ‖z‖ < 1 := fun z hz ↦ by
    have h1 := dist_triangle z (reflectZ3D y) 0
    rw [dist_zero_right, dist_zero_right, norm_reflectZ3D] at h1
    linarith [mem_ball.mp hz, min_le_right ((s * y 2) / 2) ((1 - ‖y‖) / 2)]
  have hs_disj : Disjoint (ball (reflectZ3D y) d) (closure B) :=
    disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hcoord := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z - reflectZ3D y) 2
      have h1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hlt : |s * z 2 + s * y 2| < (s * y 2) / 2 := by
        rw [show s * z 2 + s * y 2 = s * (z 2 - (reflectZ3D y) 2) by
          simp [reflectZ3D_apply]; ring, abs_mul, h1, one_mul]
        exact hcoord.trans_lt ((mem_ball.mp hz1).trans_le (min_le_left _ _))
      rw [abs_lt] at hlt; linarith [(hcl_sub hz2).2]
  have href_nmem : reflectZ3D y ∉ closure B :=
    fun h ↦ hs_disj.notMem_of_mem_left (mem_ball_self hd0) h
  have hharm_cb : ∀ z ∈ closure B \ {y}, HarmonicAt (halfBallMixedRobin y) z :=
    fun z ⟨hz_cl, hz_ne⟩ ↦ by
      have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using (hcl_sub hz_cl).1
      have hm1 := (mul_le_of_le_one_left (norm_nonneg y) hz1).trans_lt hy1
      exact (harmonicAt_unitBallNeumann3D hm1 hz_ne).sub
        (harmonicAt_unitBallNeumann3D (norm_reflectZ3D y ▸ hm1) fun h ↦ href_nmem (h ▸ hz_cl))
  have htend : Tendsto
      (fun x ↦ halfBallMixedRobin y x - fundamentalConst 3 * ‖x - y‖ ^ (2 - (3 : ℝ)))
      (𝓝[≠] y) (𝓝 (unitBallNeumann3D_regularConst y - unitBallNeumann3D (reflectZ3D y) y)) := by
    have hcont_ref : ContinuousAt (unitBallNeumann3D (reflectZ3D y)) y :=
      (harmonicAt_unitBallNeumann3D (by rw [norm_reflectZ3D]; nlinarith [norm_nonneg y])
        (fun h ↦ href_nmem (by rw [← h]; exact subset_closure hy))).1.continuousAt
    rw [show (fun x ↦ halfBallMixedRobin y x - fundamentalConst 3 * ‖x - y‖ ^ (2 - (3 : ℝ))) =
        fun x ↦ (unitBallNeumann3D y x - fundamentalConst 3 * ‖x - y‖ ^ (2 - (3 : ℝ))) -
          unitBallNeumann3D (reflectZ3D y) x from funext fun x ↦ by
        rw [halfBallMixedRobin_def]; ring]
    exact (tendsto_unitBallNeumann3D_sub hy1).sub (hcont_ref.tendsto.mono_left nhdsWithin_le_nhds)
  rw [isRobinFunction_iff]
  refine ⟨hD, hfr_eq, isClosed_equatorDisk3D, hy,
    fun z hz ↦ hharm_cb z ⟨subset_closure hz.1, hz.2⟩,
    fun z hz ↦ (hharm_cb z hz).1.continuousAt.continuousWithinAt,
    fun _ hz ↦ halfBallMixedRobin_eq_zero_of_mem_equatorDisk3D hz, htend,
    integrableOn_norm_grad_sq_of_harmonicOnNhd_closure hD hharm_cb,
    fun _ r hr φ φ₀ hφ₀_cont hφ_val hφ₀_dir hφ₀_pole ↦ ?_,
    fun h ↦ False.elim (Nonempty.ne_empty ⟨0, by simp⟩ h)⟩
  obtain ⟨R, hR, hR_mul⟩ := exists_radius_gt_one_mul_lt_one y hy1
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hD.isOpen y hy
  let r₂ : ℝ := min (r / 2) (r₁ / 2)
  have hr₂ : 0 < r₂ := lt_min (half_pos hr) (half_pos hr₁)
  have hcb₂_D : closedBall y r₂ ⊆ B :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁))).trans hr₁_sub
  obtain ⟨ψ₁, hψ₁_cd, _, hψ₁_one, _, hψ₁_ts⟩ :=
    (isCompact_closedBall y (r₂ / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (half_lt_self hr₂))
  obtain ⟨ψ₂, hψ₂_cd, _, hψ₂_one, _, hψ₂_ts⟩ :=
    (isCompact_closedBall (reflectZ3D y) (d / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (half_lt_self hd0))
  let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦
    (1 - ψ₁ z) * unitBallNeumann3D y z - (1 - ψ₂ z) * unitBallNeumann3D (reflectZ3D y) z
  have hw_eq : ∀ z, z ∉ ball y r₂ → z ∉ ball (reflectZ3D y) d →
      w =ᶠ[𝓝 z] halfBallMixedRobin y := fun z hz1 hz2 ↦
    ((notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz1 (hψ₁_ts h)).and
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz2 (hψ₂_ts h))).mono fun u ⟨hu1, hu2⟩ ↦ by
        simp [w, halfBallMixedRobin_def, hu1, hu2]
  have hlim := radialShell_sdiff_ball_tendsto hD (fun _ h ↦ h.1) hR (w := w)
    (fun z hz ↦ ((contDiffAt_cutoff_mul_unitBallNeumann3D hr₂ hψ₁_cd hψ₁_one
      (hR_mul z hz)).sub (contDiffAt_cutoff_mul_unitBallNeumann3D hd0 hψ₂_cd hψ₂_one
        (norm_reflectZ3D y ▸ hR_mul z hz))).contDiffWithinAt)
    hharm_cb hr ((min_le_left _ _).trans (half_le_self hr.le))
    (fun z hz hz1 ↦ hw_eq z hz1 (fun h ↦ hs_disj.notMem_of_mem_left h hz))
    (fun z hz ↦ hw_eq z
      (fun h ↦ by
        have hzn : ‖z‖ = 1 := by simpa [dist_zero_right] using mem_sphere.mp hz
        linarith [hD_sub z (hcb₂_D (ball_subset_closedBall h))])
      (fun h ↦ by
        have hzn : ‖z‖ = 1 := by simpa [dist_zero_right] using mem_sphere.mp hz
        linarith [hs_ball z h]))
    φ hφ₀_cont hφ_val (fun z hz hns ↦ hφ₀_dir z (hfr_or z hz hns)) hφ₀_pole fun z hz ↦ by
      have hzn : ‖z‖ = 1 := by simpa [dist_zero_right] using mem_sphere.mp hz
      have hd1 := (harmonicAt_unitBallNeumann3D (x := z) (y := y) (by rw [hzn, one_mul]; exact hy1)
        (fun h ↦ by subst h; linarith)).1.differentiableAt (by norm_num)
      have hd2 := (harmonicAt_unitBallNeumann3D (x := z) (y := reflectZ3D y)
        (by rw [hzn, one_mul, norm_reflectZ3D]; exact hy1)
        (fun h ↦ by subst h; rw [norm_reflectZ3D] at hzn; linarith)).1.differentiableAt
          (by norm_num)
      have hfun : halfBallMixedRobin y =
          fun u ↦ unitBallNeumann3D y u - unitBallNeumann3D (reflectZ3D y) u :=
        funext (halfBallMixedRobin_def y)
      simp only [gradient, hfun]; rw [fderiv_fun_sub hd1 hd2, map_sub, inner_sub_left]
      change ⟪∇ (unitBallNeumann3D y) z, z⟫_ℝ - ⟪∇ (unitBallNeumann3D (reflectZ3D y)) z, z⟫_ℝ = 0
      rw [inner_gradient_unitBallNeumann3D_sphere hy1 hzn,
        inner_gradient_unitBallNeumann3D_sphere (norm_reflectZ3D y ▸ hy1) hzn, sub_self]
  simp only [zero_mul] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- `halfBallMixedRobin y` is a weak Robin function on `(upperHalfBall3D, equatorDisk3D)`. -/
theorem isRobinFunction_upperHalfBall3D_equator {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ upperHalfBall3D) :
    IsRobinFunction upperHalfBall3D equatorDisk3D y (halfBallMixedRobin y)
      (unitBallNeumann3D_regularConst y - unitBallNeumann3D (reflectZ3D y) y) :=
  isRobinFunction_halfBall_sign (Or.inl rfl) (by ext x; simp) hy

/-- `halfBallMixedRobin y` is a weak Robin function on `(lowerHalfBall3D, equatorDisk3D)`. -/
theorem isRobinFunction_lowerHalfBall3D_equator {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ lowerHalfBall3D) :
    IsRobinFunction lowerHalfBall3D equatorDisk3D y (halfBallMixedRobin y)
      (unitBallNeumann3D_regularConst y - unitBallNeumann3D (reflectZ3D y) y) :=
  isRobinFunction_halfBall_sign (Or.inr rfl) (by ext x; simp) hy

/-- `(upperHalfBall3D, equatorDisk3D)` is a weak Robin pair. -/
theorem isWeakRobinPair_upperHalfBall3D_equator :
    IsWeakRobinPair upperHalfBall3D equatorDisk3D :=
  isWeakRobinPair_iff.mpr ⟨le_rfl, isBoundedDomain_upperHalfBall3D,
    (isRobinFunction_upperHalfBall3D_equator isBoundedDomain_upperHalfBall3D.nonempty.some_mem
      ).subset_frontier, isClosed_equatorDisk3D, fun y hy ↦ ⟨halfBallMixedRobin y, _,
      isRobinFunction_upperHalfBall3D_equator hy⟩⟩

/-- `(lowerHalfBall3D, equatorDisk3D)` is a weak Robin pair. -/
theorem isWeakRobinPair_lowerHalfBall3D_equator :
    IsWeakRobinPair lowerHalfBall3D equatorDisk3D :=
  isWeakRobinPair_iff.mpr ⟨le_rfl, isBoundedDomain_lowerHalfBall3D,
    (isRobinFunction_lowerHalfBall3D_equator isBoundedDomain_lowerHalfBall3D.nonempty.some_mem
      ).subset_frontier, isClosed_equatorDisk3D, fun y hy ↦ ⟨halfBallMixedRobin y, _,
      isRobinFunction_lowerHalfBall3D_equator hy⟩⟩

/-- Exact regular constant of `(upperHalfBall3D, equatorDisk3D)` at `(0, 0, t)` for `0 < t < 1`. -/
theorem halfBallMixedRobin_regularConst_single {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    robinRegularConst upperHalfBall3D equatorDisk3D (EuclideanSpace.single 2 t) =
      (4 * Real.pi)⁻¹ * ((1 - t ^ 2)⁻¹ - (1 + t ^ 2)⁻¹ - (2 * t)⁻¹ +
        Real.log ((1 + t ^ 2) / (1 - t ^ 2))) := by
  let a : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 t
  have ha_norm : ‖a‖ = t := by simp [a, PiLp.norm_single, abs_of_pos ht0]
  have ha_mem : a ∈ upperHalfBall3D :=
    mem_upperHalfBall3D_iff.mpr ⟨ha_norm ▸ ht1, by simpa [a, PiLp.single_apply] using ht0⟩
  have heq := ((isWeakRobinPair_upperHalfBall3D_equator.isRobinFunction_robinFunction
    ha_mem).eq_of_nonempty le_rfl ⟨0, by simp⟩
    (isRobinFunction_upperHalfBall3D_equator ha_mem)).2
  rw [← robinFunction_self, heq]
  have href : reflectZ3D a = EuclideanSpace.single 2 (-t) := by
    ext i; fin_cases i <;> simp [a, reflectZ3D_apply]
  have hdiff : ‖a - reflectZ3D a‖ = 2 * t := by
    have hsub : a - reflectZ3D a = EuclideanSpace.single 2 (2 * t) := by
      ext i; fin_cases i <;> simp [a, href]; ring
    rw [hsub, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hinner : ⟪a, reflectZ3D a⟫_ℝ = -t ^ 2 := by
    rw [href, EuclideanSpace.inner_single_left]; simp; ring
  have hsqrt : Real.sqrt (reflectionPoly3D a (reflectZ3D a)) = 1 + t ^ 2 := by
    rw [show reflectionPoly3D a (reflectZ3D a) = (1 + t ^ 2) ^ 2 by
      rw [reflectionPoly3D_def, norm_reflectZ3D, ha_norm, hinner]; ring,
      Real.sqrt_sq (by positivity)]
  have hlog : Real.log (2 * (1 + t ^ 2)) - Real.log (2 * (1 - t ^ 2)) =
      Real.log ((1 + t ^ 2) / (1 - t ^ 2)) := by
    rw [← Real.log_div (by positivity) (by nlinarith)]; congr 1; field_simp
  rw [unitBallNeumann3D_regularConst_def, unitBallNeumann3D_def, ha_norm, hdiff, hsqrt, hinner,
    show 1 - -t ^ 2 + (1 + t ^ 2) = 2 * (1 + t ^ 2) by ring]
  linear_combination (4 * Real.pi)⁻¹ * hlog

/-- Positive regular-constant witness for Eq. (3): at `(0, 0, 4/5) ∈ upperHalfBall3D`, the regular
constant for `equatorDisk3D` is strictly positive. -/
theorem robinRegularConst_upperHalfBall3D_equator_pos :
    0 < robinRegularConst upperHalfBall3D equatorDisk3D (EuclideanSpace.single 2 (4 / 5 : ℝ)) := by
  rw [halfBallMixedRobin_regularConst_single (by norm_num) (by norm_num)]
  have hrat : (0 : ℝ) <
      (1 - (4 / 5 : ℝ) ^ 2)⁻¹ - (1 + (4 / 5 : ℝ) ^ 2)⁻¹ - (2 * (4 / 5 : ℝ))⁻¹ := by norm_num
  have hlog := Real.log_pos (show (1 : ℝ) < (1 + (4 / 5 : ℝ) ^ 2) / (1 - (4 / 5 : ℝ) ^ 2) by
    norm_num)
  exact mul_pos (inv_pos.mpr (by positivity)) (by linarith)

/-- Mixed Robin sign counterexample for Eq. (3): `(upperHalfBall3D, equatorDisk3D)` is not an
`IsAdmissiblePair`, showing that a mixed weak-Robin pair can have `c > 0` in Eq. (3). -/
theorem not_isAdmissiblePair_upperHalfBall3D_equator :
    ¬ IsAdmissiblePair upperHalfBall3D equatorDisk3D := by
  intro hadm
  let a : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (4 / 5 : ℝ)
  have ha_mem : a ∈ upperHalfBall3D := by
    rw [mem_upperHalfBall3D_iff, PiLp.norm_single, PiLp.single_apply]; norm_num
  obtain ⟨hr, hdiag⟩ := hadm.robinFunction_self_eq ha_mem
  rw [robinFunction_self] at hdiag
  have hneg : robinRegularConst upperHalfBall3D equatorDisk3D a < 0 := by
    rw [hdiag, neg_mul, neg_lt_zero]
    exact mul_pos (fundamentalConst_pos le_rfl) (Real.rpow_pos_of_pos hr _)
  linarith [robinRegularConst_upperHalfBall3D_equator_pos]

private lemma exists_hasRobinRadius_of_neg_regularConst {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hneg : robinRegularConst upperHalfBall3D equatorDisk3D (EuclideanSpace.single 2 t) < 0) :
    ∃ r > 0, HasRobinRadius upperHalfBall3D equatorDisk3D (EuclideanSpace.single 2 t) r := by
  let a : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 t
  have ha_mem : a ∈ upperHalfBall3D := by
    rw [mem_upperHalfBall3D_iff, PiLp.norm_single, PiLp.single_apply]
    exact ⟨by simpa [abs_of_pos ht0] using ht1, by simpa using ht0⟩
  have hrob := isWeakRobinPair_upperHalfBall3D_equator.isRobinFunction_robinFunction ha_mem
  rw [robinFunction_self] at hrob
  let c := robinRegularConst upperHalfBall3D equatorDisk3D a
  let r : ℝ := (-(4 * Real.pi * c))⁻¹
  have hc0 : 0 < -(4 * Real.pi * c) := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hneg)
  have hr0 : 0 < r := inv_pos.mpr hc0
  have hcr : -fundamentalConst 3 * r ^ (2 - (3 : ℝ)) = c := by
    rw [fundamentalConst_three, show (2 : ℝ) - (3 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
    field_simp [Real.pi_pos.ne']
  refine ⟨r, hr0, ?_⟩; rw [hasRobinRadius_iff]
  exact ⟨hr0, robinFunction upperHalfBall3D equatorDisk3D a, hcr ▸ hrob⟩

/-- At `(0, 0, 1/5) ∈ upperHalfBall3D`, the regular constant for `equatorDisk3D` is negative. -/
theorem robinRegularConst_upperHalfBall3D_equator_one_fifth_neg :
    robinRegularConst upperHalfBall3D equatorDisk3D (EuclideanSpace.single 2 (1 / 5 : ℝ)) < 0 := by
  rw [halfBallMixedRobin_regularConst_single (by norm_num) (by norm_num)]
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) <
    (1 + (1 / 5 : ℝ) ^ 2) / (1 - (1 / 5 : ℝ) ^ 2) by norm_num)
  have hsum : (1 - (1 / 5 : ℝ) ^ 2)⁻¹ - (1 + (1 / 5 : ℝ) ^ 2)⁻¹ - (2 * (1 / 5 : ℝ))⁻¹ +
      ((1 + (1 / 5 : ℝ) ^ 2) / (1 - (1 / 5 : ℝ) ^ 2) - 1) < 0 := by norm_num
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (by positivity)) (by linarith)

/-- Existence of a positive Robin radius on `(upperHalfBall3D, equatorDisk3D)` at `(0, 0, 1/5)`. -/
theorem exists_hasRobinRadius_upperHalfBall3D_equator_one_fifth :
    ∃ r > 0, HasRobinRadius upperHalfBall3D equatorDisk3D (EuclideanSpace.single 2 (1 / 5 : ℝ)) r :=
  exists_hasRobinRadius_of_neg_regularConst (by norm_num) (by norm_num)
    robinRegularConst_upperHalfBall3D_equator_one_fifth_neg

/-- At `(0, 0, 49/100) ∈ upperHalfBall3D`, the regular constant for `equatorDisk3D` is negative. -/
theorem robinRegularConst_upperHalfBall3D_equator_49_100_neg :
    robinRegularConst upperHalfBall3D equatorDisk3D
      (EuclideanSpace.single 2 (49 / 100 : ℝ)) < 0 := by
  rw [halfBallMixedRobin_regularConst_single (by norm_num) (by norm_num)]
  have hexp : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
  have hlog : Real.log ((1 + (49 / 100 : ℝ) ^ 2) / (1 - (49 / 100 : ℝ) ^ 2)) < 1 / 2 := by
    have h1 := Real.log_lt_log (by positivity)
      (lt_of_lt_of_le (by norm_num : ((1 + (49 / 100 : ℝ) ^ 2) /
        (1 - (49 / 100 : ℝ) ^ 2)) ^ 2 < 163 / 60) hexp)
    rw [Real.log_pow, Real.log_exp] at h1; norm_num at h1; linarith
  have hsum : (1 - (49 / 100 : ℝ) ^ 2)⁻¹ - (1 + (49 / 100 : ℝ) ^ 2)⁻¹ -
      (2 * (49 / 100 : ℝ))⁻¹ + (1 / 2 : ℝ) < 0 := by norm_num
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (by positivity)) (by linarith)

/-- Existence of a positive Robin radius on `(upperHalfBall3D, equatorDisk3D)` at `(0, 0, 49/100)`.
-/
theorem exists_hasRobinRadius_upperHalfBall3D_equator_49_100 :
    ∃ r > 0, HasRobinRadius upperHalfBall3D equatorDisk3D
      (EuclideanSpace.single 2 (49 / 100 : ℝ)) r :=
  exists_hasRobinRadius_of_neg_regularConst (by norm_num) (by norm_num)
    robinRegularConst_upperHalfBall3D_equator_49_100_neg

end HalfBall3D

end Papers.arxiv_1511_01662

end
