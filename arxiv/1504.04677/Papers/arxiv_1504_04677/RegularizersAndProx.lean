/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Regularizers, Proximal Operators, and PQN Convex Quadratic Subproblems (`arXiv:1504.04677v1`)

Formalization of *Method and Theory* (*Generalized Formulations* and *Algorithmic Framework*) from
Stephen Becker, Lior Horesh, Aleksandr Aravkin, and Sergiy Zhuk,
*General Optimization Framework for Robust and Regularized 3D Full Waveform Inversion*
(`arXiv:1504.04677v1`, `OptimizationFormulations_ext.tex`).
All public declarations live in `namespace Papers.arxiv_1504_04677`.

1. **Indicator regularizer (Eq. (4))**: properness (`isProper_charIndicator_iff`),
   constraint–indicator equivalence (`isMinOn_add_charIndicator_iff`), infimum identity
   (`iInf_add_charIndicator_eq`), and empty-set sharpness (`isMinOn_add_charIndicator_empty`).
2. **Prox of indicator = metric / Hilbert projection**: `mem_moreauYosidaResolvent_one_iff_isMinOn`,
   `mem_moreauYosidaResolvent_charIndicator_iff_mem_metricProjSet`,
   `hilbertProjection_mem_metricProjSet`, and `proximalMap_charIndicator_eq_hilbertProjection`.
3. **Lasso, $\ell_1$-ball, and soft thresholding**: `lassoRegularizer` (`isProper_lassoRegularizer`,
   `convex_epigraph_lassoRegularizer`, `lowerSemicontinuous_lassoRegularizer`,
   `not_differentiableAt_lassoRegularizer_zero`), `l1BallSet` (`l1BallSet_nonempty_iff`,
   `isClosed_l1BallSet`, `convex_l1BallSet`, `proximalMap_charIndicator_l1Ball_eq_projL1Ball`),
   `signMaxSoftThreshold` (`signMaxSoftThreshold_eq_softThreshold`), closed-form Lasso prox
   (`moreauYosidaResolvent_lassoRegularizer_eq_singleton`,
   `proximalMap_lassoRegularizer_eq_softThreshold`, `proximalMap_lassoRegularizer_one_apply`), and
   negative-`lam` sharpness counterexamples.
4. **PQN subproblem (*Algorithmic Framework*)**: `convexQuadModel` (`hasFDerivAt_convexQuadModel`,
   `hasLipschitzGrad_convexQuadModel`, `convexOn_convexQuadModel`), `pqnSubproblem_optimality_tfae`,
   indicator/SPG and Lasso specializations, unique minimizer
   (`existsUnique_pqnSubproblem_minimizer`), and a `Fin 2` witness.

## Main declarations

* Indicator: `isProper_charIndicator_iff`, `coe_add_charIndicator_of_mem`,
  `coe_add_charIndicator_of_notMem`, `isMinOn_add_charIndicator_iff`,
  `iInf_add_charIndicator_eq`, `isMinOn_add_charIndicator_empty`.
* Projection: `mem_moreauYosidaResolvent_one_iff_isMinOn`,
  `mem_moreauYosidaResolvent_charIndicator_iff_mem_metricProjSet`,
  `proximalMap_charIndicator_eq_hilbertProjection`.
* Lasso & $\ell_1$-ball: `lassoRegularizer`, `l1BallSet`,
  `proximalMap_charIndicator_l1Ball_eq_projL1Ball`, `signMaxSoftThreshold`,
  `signMaxSoftThreshold_eq_softThreshold`, `moreauYosidaResolvent_lassoRegularizer_eq_singleton`,
  `proximalMap_lassoRegularizer_eq_softThreshold`, `proximalMap_lassoRegularizer_one_apply`.
* PQN subproblem: `convexQuadModel`, `hasFDerivAt_convexQuadModel`,
  `hasLipschitzGrad_convexQuadModel`, `convexOn_convexQuadModel`, `pqnSubproblem_optimality_tfae`,
  `pqnSubproblem_charIndicator_optimality_tfae`, `pqnSubproblem_lasso_optimality_tfae`,
  `existsUnique_pqnSubproblem_minimizer`.

## Source correspondence

Anchored to `OptimizationFormulations_ext.tex` (`arXiv:1504.04677v1`):
* *Generalized Formulations* (lines 97–148): Eq. (4) (100–108), Lasso and $\ell_1$-ball (110–113),
  Assumption 2 and `prox` characterizations (121–140).
* *Algorithmic Framework* (lines 150–166): PQN auxiliary convex quadratic subproblem.
-/

public section

open Filter Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_1504_04677

/-! ### 1. Extended-real indicator regularizer and constraint equivalence (Eq. (4)) -/

section IndicatorRegularizer

/-- Properness of `VariationalAnalysis.charIndicator B` is equivalent to nonemptiness of `B`. -/
theorem isProper_charIndicator_iff {Y : Type*} {B : Set Y} :
    TauCeti.IsProper (VariationalAnalysis.charIndicator B) ↔ B.Nonempty := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun ⟨_, y₀, hy₀⟩ ↦ ⟨y₀, ?_⟩, fun ⟨y₀, hy₀⟩ ↦
    ⟨VariationalAnalysis.charIndicator_ne_bot B, y₀, ?_⟩⟩
  · by_contra hnot
    exact hy₀ (VariationalAnalysis.charIndicator_of_notMem hnot)
  · simp [hy₀]

/-- Real-plus-indicator characterization inside the feasible set `B`. -/
theorem coe_add_charIndicator_of_mem {Y : Type*} (f : Y → ℝ) {B : Set Y} {y : Y} (hy : y ∈ B) :
    (f y : EReal) + VariationalAnalysis.charIndicator B y = (f y : EReal) := by simp [hy]

/-- Real-plus-indicator characterization outside the feasible set `B`. -/
theorem coe_add_charIndicator_of_notMem {Y : Type*} (f : Y → ℝ) {B : Set Y} {y : Y}
    (hy : y ∉ B) : (f y : EReal) + VariationalAnalysis.charIndicator B y = ⊤ := by
  rw [VariationalAnalysis.charIndicator_of_notMem hy, EReal.coe_add_top]

/-- **Constraint–indicator equivalence**: for any real objective `f : Y → ℝ` and any nonempty
constraint set `B : Set Y`, a point `yStar` globally minimizes `(f · : EReal) + charIndicator B` on
`Set.univ` if and only if `yStar ∈ B` and `yStar` minimizes `f` on `B`. -/
theorem isMinOn_add_charIndicator_iff {Y : Type*} (f : Y → ℝ) {B : Set Y} (hB : B.Nonempty)
    (yStar : Y) :
    IsMinOn (fun y ↦ (f y : EReal) + VariationalAnalysis.charIndicator B y) Set.univ yStar ↔
      yStar ∈ B ∧ IsMinOn f B yStar := by
  rw [isMinOn_univ_iff, isMinOn_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨hyStar, hmin⟩ y ↦ ?_⟩
  · have hyStar : yStar ∈ B := by
      by_contra hnot
      obtain ⟨y₀, hy₀⟩ := hB
      have hle := hmin y₀
      rw [coe_add_charIndicator_of_notMem f hnot, coe_add_charIndicator_of_mem f hy₀,
        top_le_iff] at hle
      exact EReal.coe_ne_top (f y₀) hle
    refine ⟨hyStar, fun y hy ↦ ?_⟩
    have hle := hmin y
    rwa [coe_add_charIndicator_of_mem f hyStar, coe_add_charIndicator_of_mem f hy,
      EReal.coe_le_coe_iff] at hle
  · by_cases hy : y ∈ B
    · rw [coe_add_charIndicator_of_mem f hyStar, coe_add_charIndicator_of_mem f hy,
        EReal.coe_le_coe_iff]
      exact hmin y hy
    · rw [coe_add_charIndicator_of_notMem f hy]; exact le_top

/-- **Constrained infimum via indicator regularizer**: minimizing
`(f y : EReal) + charIndicator B y` over `Y` equals minimizing `(f y : EReal)` over `B`. -/
theorem iInf_add_charIndicator_eq {Y : Type*} (f : Y → ℝ) (B : Set Y) :
    (⨅ y : Y, ((f y : EReal) + VariationalAnalysis.charIndicator B y)) =
      ⨅ y ∈ B, (f y : EReal) := by
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun y hy ↦ by
      simpa only [coe_add_charIndicator_of_mem f hy] using
        iInf_le (fun z ↦ (f z : EReal) + VariationalAnalysis.charIndicator B z) y
  · refine le_iInf fun y ↦ ?_
    by_cases hy : y ∈ B
    · simpa only [coe_add_charIndicator_of_mem f hy] using iInf₂_le y hy
    · rw [coe_add_charIndicator_of_notMem f hy]; exact le_top

/-- **Sharpness of nonemptiness in constraint–indicator equivalence**: when `B = ∅`, every point
`yStar : Y` trivially minimizes `(f · : EReal) + charIndicator ∅` (which is identically `⊤`),
whereas `yStar ∈ ∅ ∧ IsMinOn f ∅ yStar` is impossible. -/
theorem isMinOn_add_charIndicator_empty {Y : Type*} (f : Y → ℝ) (yStar : Y) :
    IsMinOn (fun y ↦ (f y : EReal) + VariationalAnalysis.charIndicator (∅ : Set Y) y)
        Set.univ yStar ∧ ¬ (yStar ∈ (∅ : Set Y) ∧ IsMinOn f ∅ yStar) := by
  refine ⟨isMinOn_univ_iff.2 fun y ↦ ?_, fun ⟨hy, _⟩ ↦ Set.notMem_empty yStar hy⟩
  rw [coe_add_charIndicator_of_notMem f (Set.notMem_empty y)]; exact le_top

end IndicatorRegularizer

/-! ### 2. Proximal operator of an indicator as metric and Hilbert projection -/

section IndicatorProximal

/-- **Assumption 2 variational characterization at `τ = 1`**: on any real normed space `H`, `p`
belongs to the unit-step Moreau–Yosida resolvent `moreauYosidaResolvent R 1 y` iff `p` minimizes
`g ↦ (1 / 2) * ‖g - y‖ ^ 2 + R g` globally on `H`. -/
theorem mem_moreauYosidaResolvent_one_iff_isMinOn {H : Type*} [NormedAddCommGroup H]
    (R : H → EReal) (y p : H) :
    p ∈ TauCeti.moreauYosidaResolvent R 1 y ↔
      IsMinOn (fun g ↦ ((1 / 2 * ‖g - y‖ ^ 2 : ℝ) : EReal) + R g) Set.univ p := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun g ↦ ?_
  have hrew : ∀ z : H, R z + ((edist y z ^ 2 / (2 * ((1 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
      ((1 / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal) + R z := fun z ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm, norm_sub_rev,
      NNReal.coe_one, mul_one, add_comm, div_eq_inv_mul, one_div]
  rw [hrew p, hrew g]

/-- **Resolvent of indicator equals metric projection**: for nonempty `B : Set H` on a pseudometric
space `H`, membership in `moreauYosidaResolvent (charIndicator B) τ y` (`0 < τ`) coincides with
membership in `NormedSpace.metricProjSet B y`. -/
theorem mem_moreauYosidaResolvent_charIndicator_iff_mem_metricProjSet {H : Type*}
    [PseudoMetricSpace H] {B : Set H} (hB : B.Nonempty)
    {τ : ℝ≥0} (hτ : 0 < τ) (y p : H) :
    p ∈ TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator B) τ y ↔
      p ∈ NormedSpace.metricProjSet B y := by
  rw [VariationalAnalysis.moreauYosidaResolvent_charIndicator_eq_metricProjSet hB hτ y]

/-- `GameTheory.hilbertProjection B` lies in `NormedSpace.metricProjSet B y`. -/
theorem hilbertProjection_mem_metricProjSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {B : Set H} (hne : B.Nonempty) (hcomp : IsComplete B)
    (hconv : Convex ℝ B) (y : H) :
    GameTheory.hilbertProjection B hne hcomp hconv y ∈ NormedSpace.metricProjSet B y := by
  set p := GameTheory.hilbertProjection B hne hcomp hconv y
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le hne]
  refine ⟨GameTheory.hilbertProjection_mem B hne hcomp hconv y, fun z hz ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv y hz
  have hid : ‖y - z‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * inner ℝ (y - p) (z - p) + ‖z - p‖ ^ 2 := by
    rw [show y - z = (y - p) - (z - p) by abel, norm_sub_sq_real]
  linarith [sq_nonneg ‖z - p‖]

/-- **Prox of indicator equals Hilbert projection**: on a complete real inner product space `H`, for
any nonempty closed convex set `B : Set H` and `0 < τ`, the proximal operator of
`VariationalAnalysis.charIndicator B` equals `GameTheory.hilbertProjection B`. -/
theorem proximalMap_charIndicator_eq_hilbertProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : Set H} (hne : B.Nonempty) (hcl : IsClosed B)
    (hconv : Convex ℝ B) {τ : ℝ≥0} (hτ : 0 < τ) (y : H) :
    TauCeti.proximalMap (VariationalAnalysis.charIndicator B) τ y =
      GameTheory.hilbertProjection B hne hcl.isComplete hconv y := by
  have hproper : TauCeti.IsProper (VariationalAnalysis.charIndicator B) :=
    isProper_charIndicator_iff.2 hne
  have hepi : Convex ℝ {p : H × ℝ | VariationalAnalysis.charIndicator B p.1 ≤ (p.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator B) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hcl
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hproper hepi hlsc hτ,
    mem_moreauYosidaResolvent_charIndicator_iff_mem_metricProjSet hne hτ]
  exact hilbertProjection_mem_metricProjSet hne hcl.isComplete hconv y

end IndicatorProximal

/-! ### 3. Lasso regularizer, $\ell_1$-ball constraint, and soft thresholding -/

section LassoAndL1Ball

/-- The finite-dimensional Lasso $\ell_1$ penalty $R_{\mathrm{lasso}}(y) = \lambda \|y\|_1 =
\lambda \sum_i |y_i|$ coerced into `EReal`. -/
@[expose]
def lassoRegularizer {ι : Type*} [Fintype ι] (lam : ℝ) (y : EuclideanSpace ℝ ι) : EReal :=
  ((lam * ∑ i, |y i| : ℝ) : EReal)

/-- Definitional unfolding of `lassoRegularizer`. -/
theorem lassoRegularizer_def {ι : Type*} [Fintype ι] (lam : ℝ) :
    lassoRegularizer (ι := ι) lam = fun y ↦ ((lam * ∑ i, |y i| : ℝ) : EReal) := rfl

/-- Pointwise evaluation formula for `lassoRegularizer`. -/
@[simp, grind =]
theorem lassoRegularizer_apply {ι : Type*} [Fintype ι] (lam : ℝ) (y : EuclideanSpace ℝ ι) :
    lassoRegularizer lam y = ((lam * ∑ i, |y i| : ℝ) : EReal) := rfl

/-- Real value of `lassoRegularizer`. -/
theorem lassoRegularizer_toReal {ι : Type*} [Fintype ι] (lam : ℝ) (y : EuclideanSpace ℝ ι) :
    (lassoRegularizer lam y).toReal = lam * ∑ i, |y i| := by
  rw [lassoRegularizer_apply, EReal.toReal_coe]

/-- `lassoRegularizer lam` is proper for every `lam : ℝ`. -/
theorem isProper_lassoRegularizer {ι : Type*} [Fintype ι] (lam : ℝ) :
    TauCeti.IsProper (lassoRegularizer (ι := ι) lam) := TauCeti.isProper_coe _

/-- For `0 ≤ lam`, `lassoRegularizer lam` has convex real epigraph. -/
theorem convex_epigraph_lassoRegularizer {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | lassoRegularizer lam p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    lassoRegularizer_apply, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  have htri : ∑ i : ι, |(a • x₁ + b • x₂) i| ≤ a * ∑ i, |x₁ i| + b * ∑ i, |x₂ i| := by
    calc ∑ i : ι, |a * x₁ i + b * x₂ i|
        ≤ ∑ i : ι, (|a * x₁ i| + |b * x₂ i|) := Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
      _ = a * ∑ i, |x₁ i| + b * ∑ i, |x₂ i| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (by assumption)]
  have hmul := mul_le_mul_of_nonneg_left htri hlam
  linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]

/-- `lassoRegularizer lam` is lower semicontinuous for every `lam : ℝ`. -/
theorem lowerSemicontinuous_lassoRegularizer {ι : Type*} [Fintype ι] (lam : ℝ) :
    LowerSemicontinuous (lassoRegularizer (ι := ι) lam) := by
  have hcont : Continuous fun y : EuclideanSpace ℝ ι ↦ lam * ∑ i, |y i| :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).abs)
  simpa only [lassoRegularizer_def] using
    (EReal.continuous_coe_iff.2 hcont).lowerSemicontinuous

/-- **Non-smoothness of the Lasso regularizer**: whenever `lam ≠ 0` and `ι` is nonempty,
`y ↦ (lassoRegularizer lam y).toReal` is not Fréchet differentiable at `0`. -/
theorem not_differentiableAt_lassoRegularizer_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ DifferentiableAt ℝ (fun y : EuclideanSpace ℝ ι ↦ (lassoRegularizer lam y).toReal) 0 := by
  classical
  intro hdiff
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  have hγ : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const e
  have hval : ∀ t : ℝ, (lassoRegularizer lam (t • e)).toReal = lam * |t| := fun t ↦ by
    simp only [lassoRegularizer_toReal, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
    simp
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ lam * |t|) 0 := by
    have hcomp : DifferentiableAt ℝ
        ((fun y : EuclideanSpace ℝ ι ↦ (lassoRegularizer lam y).toReal) ∘ fun t : ℝ ↦ t • e) 0 :=
      DifferentiableAt.comp (0 : ℝ) (by simpa using hdiff) hγ.differentiableAt
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hval t).symm)
  have hslope_lim := hasDerivAt_iff_tendsto_slope.1 hline.hasDerivAt
  have hpos_lim : Tendsto (slope (fun t : ℝ ↦ lam * |t|) 0) (𝓝[>] 0) (𝓝 lam) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [slope_def_field, sub_zero, abs_zero, mul_zero, sub_zero, abs_of_pos ht,
      mul_div_cancel_right₀ lam ht.ne']
  have hneg_lim : Tendsto (slope (fun t : ℝ ↦ lam * |t|) 0) (𝓝[<] 0) (𝓝 (-lam)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [slope_def_field, sub_zero, abs_zero, mul_zero, sub_zero, abs_of_neg ht,
      mul_neg, neg_div, mul_div_cancel_right₀ lam ht.ne]
  have h1 := tendsto_nhds_unique
    (hslope_lim.mono_left (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ h ↦ h.ne')))
    hpos_lim
  have h2 := tendsto_nhds_unique
    (hslope_lim.mono_left (nhdsWithin_mono 0 (show Set.Iio (0 : ℝ) ⊆ {0}ᶜ from fun _ h ↦ h.ne)))
    hneg_lim
  exact hlam (by linarith)

/-- The closed $\ell_1$-ball constraint set $\{y : \|y\|_1 \le \tau\}$ on `EuclideanSpace ℝ ι`,
reusing `Optimization.l1Ball`. -/
@[expose]
def l1BallSet {ι : Type*} [Fintype ι] (tau : ℝ) : Set (EuclideanSpace ℝ ι) :=
  Optimization.l1Ball tau

/-- Definitional unfolding of `l1BallSet`. -/
theorem l1BallSet_def {ι : Type*} [Fintype ι] (tau : ℝ) :
    l1BallSet (ι := ι) tau = Optimization.l1Ball tau := rfl

/-- Membership characterization for `l1BallSet`. -/
@[simp, grind =]
theorem mem_l1BallSet_iff {ι : Type*} [Fintype ι] {tau : ℝ} {y : EuclideanSpace ℝ ι} :
    y ∈ l1BallSet tau ↔ ∑ i, |y i| ≤ tau := Optimization.mem_l1Ball_iff

/-- `l1BallSet tau` is nonempty if and only if `0 ≤ tau`. -/
theorem l1BallSet_nonempty_iff {ι : Type*} [Fintype ι] (tau : ℝ) :
    (l1BallSet (ι := ι) tau).Nonempty ↔ 0 ≤ tau := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun htau ↦ ⟨0, ?_⟩⟩
  · rw [mem_l1BallSet_iff] at hy
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hy
  · simp [htau]

/-- `l1BallSet tau` is closed. -/
theorem isClosed_l1BallSet {ι : Type*} [Fintype ι] (tau : ℝ) :
    IsClosed (l1BallSet (ι := ι) tau) := Optimization.isClosed_l1Ball tau

/-- `l1BallSet tau` is convex. -/
theorem convex_l1BallSet {ι : Type*} [Fintype ι] (tau : ℝ) :
    Convex ℝ (l1BallSet (ι := ι) tau) := Optimization.convex_l1Ball tau

/-- **Prox of $\ell_1$-ball indicator equals `Optimization.projL1Ball`**: for `0 ≤ tau`,
`[Nonempty ι]`, and `0 < τ`, the proximal operator of `charIndicator (l1BallSet tau)` coincides
with `Optimization.projL1Ball tau`. -/
theorem proximalMap_charIndicator_l1Ball_eq_projL1Ball {ι : Type*} [Fintype ι] [Nonempty ι]
    {tau : ℝ} (htau : 0 ≤ tau) {τ : ℝ≥0} (hτ : 0 < τ) (y : EuclideanSpace ℝ ι) :
    TauCeti.proximalMap (VariationalAnalysis.charIndicator (l1BallSet tau)) τ y =
      Optimization.projL1Ball tau y := by
  have hne : (l1BallSet (ι := ι) tau).Nonempty := (l1BallSet_nonempty_iff tau).2 htau
  have hcl : IsClosed (l1BallSet (ι := ι) tau) := isClosed_l1BallSet tau
  have hconv : Convex ℝ (l1BallSet (ι := ι) tau) := convex_l1BallSet tau
  rw [proximalMap_charIndicator_eq_hilbertProjection hne hcl hconv hτ y]
  symm
  rw [GameTheory.eq_hilbertProjection_iff hne hcl.isComplete hconv]
  exact (Optimization.eq_projL1Ball_iff htau).1 rfl

/-- Closed-form sign-and-max soft-thresholding formula from `OptimizationFormulations_ext.tex`:
`S_lam(x) = sign(x) * max(0, |x| - lam)`. -/
@[expose]
noncomputable def signMaxSoftThreshold (lam x : ℝ) : ℝ :=
  Real.sign x * max 0 (|x| - lam)

/-- Definitional unfolding of `signMaxSoftThreshold`. -/
theorem signMaxSoftThreshold_def (lam : ℝ) :
    signMaxSoftThreshold lam = fun x ↦ Real.sign x * max 0 (|x| - lam) := rfl

/-- Pointwise evaluation formula for `signMaxSoftThreshold`. -/
@[simp, grind =]
theorem signMaxSoftThreshold_apply (lam x : ℝ) :
    signMaxSoftThreshold lam x = Real.sign x * max 0 (|x| - lam) := rfl

/-- **Exact soft-thresholding identity**: for `0 ≤ lam`, the `Real.sign`-times-`max` formula
`Real.sign x * max 0 (|x| - lam)` equals `Real.softThreshold lam x` everywhere. -/
theorem signMaxSoftThreshold_eq_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    signMaxSoftThreshold lam x = Real.softThreshold lam x := by
  rw [signMaxSoftThreshold_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]
    rcases le_or_gt (-x) lam with hle | hgt
    · have habs : |x| ≤ lam := by rwa [abs_of_neg hx]
      rw [max_eq_left (by linarith), mul_zero, Real.softThreshold_of_abs_le habs]
    · rw [max_eq_right (by linarith), Real.softThreshold_of_le_neg hlam (by linarith)]
      ring
  · rw [Real.sign_zero, zero_mul, Real.softThreshold_zero_right_of_nonneg hlam]
  · rw [Real.sign_of_pos hx, one_mul, abs_of_pos hx]
    rcases le_or_gt x lam with hle | hgt
    · have habs : |x| ≤ lam := by rwa [abs_of_pos hx]
      rw [max_eq_left (by linarith), Real.softThreshold_of_abs_le habs]
    · rw [max_eq_right (by linarith), Real.softThreshold_of_ge hlam hgt.le]

/-- **Negative counterexample when `lam < 0`**: `signMaxSoftThreshold lam` and
`Real.softThreshold lam` disagree whenever `lam < 0` (at `x = -lam / 2 > 0`). -/
theorem exists_signMaxSoftThreshold_ne_softThreshold_of_neg {lam : ℝ} (hlam : lam < 0) :
    ∃ x : ℝ, signMaxSoftThreshold lam x ≠ Real.softThreshold lam x := by
  refine ⟨-lam / 2, ?_⟩
  have hx_pos : 0 < -lam / 2 := by linarith
  rw [signMaxSoftThreshold_apply, Real.sign_of_pos hx_pos, one_mul, abs_of_pos hx_pos,
    Real.softThreshold_def, max_eq_right (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  linarith

/-- **Closed-form Lasso resolvent**: for `0 ≤ lam` and `0 < τ`, the resolvent of
`lassoRegularizer lam` at `y` is `{EuclideanSpace.softThreshold ((τ : ℝ) * lam) y}`. -/
theorem moreauYosidaResolvent_lassoRegularizer_eq_singleton {ι : Type*} [Fintype ι]
    {lam : ℝ} (hlam : 0 ≤ lam) {τ : ℝ≥0} (hτ : 0 < τ) (y : EuclideanSpace ℝ ι) :
    TauCeti.moreauYosidaResolvent (lassoRegularizer lam) τ y =
      {EuclideanSpace.softThreshold ((τ : ℝ) * lam) y} := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  ext p
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, Set.mem_singleton_iff,
    ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold (mul_nonneg hτ_pos.le hlam) y p]
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm,
    lassoRegularizer_apply, lassoRegularizer_apply, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff, ← mul_le_mul_iff_right₀ hτ_pos]
  have hid : ∀ w : EuclideanSpace ℝ ι,
      (τ : ℝ) * (lam * ∑ i, |w i| + ‖y - w‖ ^ 2 / (2 * (τ : ℝ))) =
        (1 / 2) * ‖y - w‖ ^ 2 + ((τ : ℝ) * lam) * ∑ i, |w i| := fun w ↦ by
    have hτ_ne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
    field_simp
    ring
  rw [hid p, hid z]

/-- **Prox of Lasso regularizer equals coordinatewise soft thresholding**: for `0 ≤ lam` and
`0 < τ`, `TauCeti.proximalMap (lassoRegularizer lam) τ y` equals
`EuclideanSpace.softThreshold ((τ : ℝ) * lam) y`. -/
theorem proximalMap_lassoRegularizer_eq_softThreshold {ι : Type*} [Fintype ι]
    {lam : ℝ} (hlam : 0 ≤ lam) {τ : ℝ≥0} (hτ : 0 < τ) (y : EuclideanSpace ℝ ι) :
    TauCeti.proximalMap (lassoRegularizer lam) τ y =
      EuclideanSpace.softThreshold ((τ : ℝ) * lam) y := by
  have hres := moreauYosidaResolvent_lassoRegularizer_eq_singleton hlam hτ y
  have hmem := TauCeti.proximalMap_mem_of_nonempty (hres ▸ Set.singleton_nonempty _)
  rwa [hres, Set.mem_singleton_iff] at hmem

/-- **Entrywise `signMaxSoftThreshold` formula at `τ = 1`**: for `0 ≤ lam`, the `i`-th coordinate
of `TauCeti.proximalMap (lassoRegularizer lam) 1 y` equals `signMaxSoftThreshold lam (y i)`. -/
theorem proximalMap_lassoRegularizer_one_apply {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ ι) (i : ι) :
    TauCeti.proximalMap (lassoRegularizer lam) 1 y i = signMaxSoftThreshold lam (y i) := by
  rw [proximalMap_lassoRegularizer_eq_softThreshold hlam zero_lt_one y, NNReal.coe_one, one_mul,
    EuclideanSpace.softThreshold_apply, signMaxSoftThreshold_eq_softThreshold hlam]

/-- **Sharpness of `0 ≤ lam` for the Lasso proximal problem at `y = 0`**: when `lam < 0` and `ι`
is nonempty, `EuclideanSpace.softThreshold lam 0 = 0` (and equally `signMaxSoftThreshold lam 0 = 0`)
fails to minimize the unit-step Lasso proximal objective at `y = 0`. -/
theorem not_softThreshold_mem_moreauYosidaResolvent_zero_of_neg {ι : Type*} [Fintype ι]
    [Nonempty ι] {lam : ℝ} (hlam : lam < 0) :
    EuclideanSpace.softThreshold lam (0 : EuclideanSpace ℝ ι) ∉
      TauCeti.moreauYosidaResolvent (lassoRegularizer lam) 1 0 := by
  classical
  intro hmem
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : EuclideanSpace.softThreshold lam (0 : EuclideanSpace ℝ ι) = 0 := by
    ext i
    rw [EuclideanSpace.softThreshold_apply, PiLp.zero_apply, Real.softThreshold_def, zero_sub,
      neg_zero, zero_sub, sub_self]
  rw [h0, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hmem
  let z : EuclideanSpace ℝ ι := (-lam) • EuclideanSpace.single i₀ (1 : ℝ)
  have hle := hmem z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_zero_left, dist_zero_left,
    norm_zero, zero_pow two_ne_zero, zero_div, NNReal.coe_one, mul_one,
    lassoRegularizer_apply, lassoRegularizer_apply, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  have hsum0 : ∑ i : ι, |(0 : EuclideanSpace ℝ ι) i| = 0 := by simp
  have hnorm_z : ‖z‖ = -lam := by
    simp only [z, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (neg_pos.2 hlam)]
  have hsum_z : ∑ i : ι, |z i| = -lam := by
    simp only [z, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
    simp [abs_of_pos (neg_pos.2 hlam)]
  rw [hsum0, mul_zero, add_zero, hsum_z, hnorm_z] at hle
  nlinarith [sq_pos_of_pos (neg_pos.2 hlam)]

end LassoAndL1Ball

/-! ### 4. PQN convex quadratic subproblem theory (*Algorithmic Framework*) -/

section PqnSubproblem

/-- Auxiliary convex quadratic model `Q(y) = q₀ + ⟪g, y⟫ + (1 / 2) * ⟪y, B y⟫` of a PQN step. -/
@[expose]
noncomputable def convexQuadModel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q₀ : ℝ) (g : H) (B : H →L[ℝ] H) (y : H) : ℝ :=
  q₀ + ⟪g, y⟫_ℝ + (1 / 2 : ℝ) * ⟪y, B y⟫_ℝ

/-- Definitional unfolding of `convexQuadModel`. -/
theorem convexQuadModel_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q₀ : ℝ) (g : H) (B : H →L[ℝ] H) :
    convexQuadModel q₀ g B = fun y ↦ q₀ + ⟪g, y⟫_ℝ + (1 / 2 : ℝ) * ⟪y, B y⟫_ℝ :=
  rfl

/-- Pointwise evaluation formula for `convexQuadModel`. -/
@[simp, grind =]
theorem convexQuadModel_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q₀ : ℝ) (g : H) (B : H →L[ℝ] H) (y : H) :
    convexQuadModel q₀ g B y = q₀ + ⟪g, y⟫_ℝ + (1 / 2 : ℝ) * ⟪y, B y⟫_ℝ :=
  rfl

section QuadModelCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact Fréchet derivative of `convexQuadModel q₀ g B` when `B` is symmetric: its gradient at
`y` is `g + B y`. -/
theorem hasFDerivAt_convexQuadModel (q₀ : ℝ) (g : H) {B : H →L[ℝ] H}
    (hB_symm : ∀ u v : H, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ) (y : H) :
    HasFDerivAt (convexQuadModel q₀ g B) (innerSL ℝ (g + B y)) y := by
  have hlin : HasFDerivAt (fun z : H ↦ q₀ + ⟪g, z⟫_ℝ) (innerSL ℝ g) y :=
    (innerSL ℝ g).hasFDerivAt.const_add q₀
  have hquad : HasFDerivAt (fun z : H ↦ ⟪z, B z⟫_ℝ)
      ((fderivInnerCLM ℝ (y, B y)).comp ((ContinuousLinearMap.id ℝ H).prod B)) y :=
    (hasFDerivAt_id y).inner ℝ B.hasFDerivAt
  refine (hlin.add (hquad.const_smul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, inner_add_left]
  rw [hB_symm y v, real_inner_comm (B y) v]
  ring

/-- Global `‖B‖`-smoothness of `convexQuadModel q₀ g B` with gradient `y ↦ g + B y` whenever `B` is
symmetric. -/
theorem hasLipschitzGrad_convexQuadModel (q₀ : ℝ) (g : H) {B : H →L[ℝ] H}
    (hB_symm : ∀ u v : H, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ) :
    TauCeti.HasLipschitzGrad ‖B‖ (convexQuadModel q₀ g B) (fun y ↦ g + B y) := by
  refine ⟨norm_nonneg B, hasFDerivAt_convexQuadModel q₀ g hB_symm, fun x y ↦ ?_⟩
  rw [show (g + B x) - (g + B y) = B (x - y) by rw [map_sub]; abel]
  exact B.le_opNorm (x - y)

private lemma convex_combination_sub_convexQuadModel (q₀ : ℝ) (g : H) (B : H →L[ℝ] H)
    {x y : H} {a b : ℝ} (hab : a + b = 1) :
    a * convexQuadModel q₀ g B x + b * convexQuadModel q₀ g B y -
        convexQuadModel q₀ g B (a • x + b • y) =
      (1 / 2 : ℝ) * a * b * ⟪x - y, B (x - y)⟫_ℝ := by
  simp only [convexQuadModel_apply, map_add, map_smul, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  linear_combination (q₀ - (1 / 2 : ℝ) * ⟪x, B x⟫_ℝ * a - (1 / 2 : ℝ) * ⟪y, B y⟫_ℝ * b) * hab

/-- Global convexity of `convexQuadModel q₀ g B` whenever `B` is positive semidefinite. -/
theorem convexOn_convexQuadModel (q₀ : ℝ) (g : H) {B : H →L[ℝ] H}
    (hB_psd : ∀ v : H, 0 ≤ ⟪v, B v⟫_ℝ) :
    ConvexOn ℝ Set.univ (convexQuadModel q₀ g B) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid := convex_combination_sub_convexQuadModel q₀ g B (x := x) (y := y) hab
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * a * b * ⟪x - y, B (x - y)⟫_ℝ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha) hb) (hB_psd (x - y))
  linarith

/-- Strong convexity of `convexQuadModel q₀ g B` whenever `B` is `μ`-coercive. -/
theorem strongConvexOn_convexQuadModel (q₀ : ℝ) (g : H) {B : H →L[ℝ] H} {μ : ℝ}
    (hB_coer : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ) :
    StrongConvexOn Set.univ μ (convexQuadModel q₀ g B) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid := convex_combination_sub_convexQuadModel q₀ g B (x := x) (y := y) hab
  have hcoer := mul_le_mul_of_nonneg_left (hB_coer (x - y))
    (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) ha) hb)
  linarith

end QuadModelCalculus

section PqnOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **PQN subproblem optimality equivalence (`List.TFAE`)**: for symmetric positive semidefinite
`B`, proper lower semicontinuous convex `R`, and step size `0 < γ`, global minimization of
`erealCompositeObj (convexQuadModel q₀ g B) R`, the proximal-gradient fixed-point equation
`proxGradStep (fun y ↦ g + B y) R γ yStar = yStar`, vanishing of the gradient mapping, and the
subdifferential inclusion `-(g + B yStar) ∈ ∂R(yStar)` are equivalent. -/
theorem pqnSubproblem_optimality_tfae {q₀ : ℝ} {g : H} {B : H →L[ℝ] H}
    (hB_symm : ∀ u v : H, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ) (hB_psd : ∀ v : H, 0 ≤ ⟪v, B v⟫_ℝ)
    {R : H → EReal} (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ (p.2 : EReal)}) {γ : ℝ≥0} (hγ : 0 < γ)
    (yStar : H) :
    List.TFAE [
      IsMinOn (TauCeti.erealCompositeObj (convexQuadModel q₀ g B) R) Set.univ yStar,
      TauCeti.proxGradStep (fun y ↦ g + B y) R γ yStar = yStar,
      TauCeti.gradMapping (fun y ↦ g + B y) R γ yStar = 0,
      -(g + B yStar) ∈ TauCeti.subdifferential (innerₗ H) R yStar] := by
  have htfae := TauCeti.proxGradStep_fixedPoint_tfae hR_proper hR_lsc hR_conv hγ
    (convexOn_convexQuadModel q₀ g hB_psd) (hasFDerivAt_convexQuadModel q₀ g hB_symm) yStar
  tfae_have 1 ↔ 4 := by
    rw [isMinOn_univ_iff]
    exact htfae.out 4 3
  tfae_have 2 ↔ 4 := htfae.out 1 3
  tfae_have 3 ↔ 4 := htfae.out 2 3
  tfae_finish

/-- **SPG / indicator-constrained PQN subproblem equivalence (`List.TFAE`)**: when `R =
charIndicator K` for a nonempty closed convex set `K`, minimizing the PQN subproblem is equivalent
to constrained minimization of `convexQuadModel` on `K`, to the projected-gradient fixed point
`hilbertProjection K ... (yStar - γ • (g + B yStar)) = yStar`, and to the Stampacchia variational
inequality `IsVariationalInequalitySol K (fun y ↦ g + B y) yStar`. -/
theorem pqnSubproblem_charIndicator_optimality_tfae {q₀ : ℝ} {g : H} {B : H →L[ℝ] H}
    (hB_symm : ∀ u v : H, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ) (hB_psd : ∀ v : H, 0 ≤ ⟪v, B v⟫_ℝ)
    {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    {γ : ℝ≥0} (hγ : 0 < γ) (yStar : H) :
    List.TFAE [
      IsMinOn (TauCeti.erealCompositeObj (convexQuadModel q₀ g B)
        (VariationalAnalysis.charIndicator K)) Set.univ yStar,
      yStar ∈ K ∧ IsMinOn (convexQuadModel q₀ g B) K yStar,
      GameTheory.hilbertProjection K hne hcl.isComplete hconv
        (yStar - (γ : ℝ) • (g + B yStar)) = yStar,
      GameTheory.IsVariationalInequalitySol K (fun y ↦ g + B y) yStar] := by
  have hR_proper : TauCeti.IsProper (VariationalAnalysis.charIndicator K) :=
    isProper_charIndicator_iff.2 hne
  have hR_lsc : LowerSemicontinuous (VariationalAnalysis.charIndicator K) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hcl
  have hR_conv : Convex ℝ {p : H × ℝ | VariationalAnalysis.charIndicator K p.1 ≤ (p.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv
  have htfae := pqnSubproblem_optimality_tfae (q₀ := q₀) (g := g) hB_symm hB_psd
    hR_proper hR_lsc hR_conv hγ yStar
  tfae_have 1 ↔ 2 := by
    rw [show TauCeti.erealCompositeObj (convexQuadModel q₀ g B)
        (VariationalAnalysis.charIndicator K) =
        fun y ↦ (convexQuadModel q₀ g B y : EReal) + VariationalAnalysis.charIndicator K y from
      funext fun y ↦ TauCeti.erealCompositeObj_def _ _ y]
    exact isMinOn_add_charIndicator_iff (convexQuadModel q₀ g B) hne yStar
  tfae_have 1 ↔ 3 := by
    have hstep : TauCeti.proxGradStep (fun y ↦ g + B y)
        (VariationalAnalysis.charIndicator K) γ yStar =
        GameTheory.hilbertProjection K hne hcl.isComplete hconv
          (yStar - (γ : ℝ) • (g + B yStar)) := by
      rw [TauCeti.proxGradStep_def,
        proximalMap_charIndicator_eq_hilbertProjection hne hcl hconv hγ]
    rw [← hstep]
    exact htfae.out 1 2
  tfae_have 1 ↔ 4 := by
    refine (htfae.out 1 4).trans ?_
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff,
      GameTheory.isVariationalInequalitySol_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm, neg_nonpos]
  tfae_finish

/-- **Variational inequality form of indicator-constrained PQN subproblem optimality**. -/
theorem pqnSubproblem_charIndicator_iff_vi {q₀ : ℝ} {g : H} {B : H →L[ℝ] H}
    (hB_symm : ∀ u v : H, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ) (hB_psd : ∀ v : H, 0 ≤ ⟪v, B v⟫_ℝ)
    {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) (yStar : H) :
    IsMinOn (TauCeti.erealCompositeObj (convexQuadModel q₀ g B)
        (VariationalAnalysis.charIndicator K)) Set.univ yStar ↔
      yStar ∈ K ∧ ∀ z ∈ K, 0 ≤ ⟪g + B yStar, z - yStar⟫_ℝ :=
  ((pqnSubproblem_charIndicator_optimality_tfae hB_symm hB_psd hne hcl hconv
    zero_lt_one yStar).out 1 4).trans GameTheory.isVariationalInequalitySol_iff

/-- **Soft-thresholding PQN subproblem equivalence (`List.TFAE`)**: for `R = lassoRegularizer lam`
(`0 ≤ lam`) and `0 < γ`, global minimization of the Lasso PQN subproblem is equivalent to the
coordinatewise soft-thresholding fixed point
`yStar = EuclideanSpace.softThreshold (γ * lam) (yStar - γ • (g + B yStar))` and to the
subdifferential condition `-(g + B yStar) ∈ ∂R(yStar)`. -/
theorem pqnSubproblem_lasso_optimality_tfae {ι : Type*} [Fintype ι] {q₀ : ℝ}
    {g : EuclideanSpace ℝ ι} {B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hB_symm : ∀ u v, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ) (hB_psd : ∀ v, 0 ≤ ⟪v, B v⟫_ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {γ : ℝ≥0} (hγ : 0 < γ) (yStar : EuclideanSpace ℝ ι) :
    List.TFAE [
      IsMinOn (TauCeti.erealCompositeObj (convexQuadModel q₀ g B)
        (lassoRegularizer lam)) Set.univ yStar,
      yStar = EuclideanSpace.softThreshold ((γ : ℝ) * lam)
        (yStar - (γ : ℝ) • (g + B yStar)),
      -(g + B yStar) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (lassoRegularizer lam) yStar] := by
  have htfae := pqnSubproblem_optimality_tfae (q₀ := q₀) (g := g) hB_symm hB_psd
    (isProper_lassoRegularizer lam) (lowerSemicontinuous_lassoRegularizer lam)
    (convex_epigraph_lassoRegularizer hlam) hγ yStar
  tfae_have 1 ↔ 2 := by
    have hstep : TauCeti.proxGradStep (fun y ↦ g + B y) (lassoRegularizer lam) γ yStar =
        EuclideanSpace.softThreshold ((γ : ℝ) * lam) (yStar - (γ : ℝ) • (g + B yStar)) := by
      rw [TauCeti.proxGradStep_def, proximalMap_lassoRegularizer_eq_softThreshold hlam hγ]
    rw [eq_comm, ← hstep]
    exact htfae.out 1 2
  tfae_have 1 ↔ 3 := htfae.out 1 4
  tfae_finish

private lemma norm_sub_smul_op_sq_le {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] {B : H' →L[ℝ] H'} {μ L γ : ℝ} (hγ : 0 ≤ γ)
    (hcoer : ∀ v : H', μ * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ) (hL : ∀ v : H', ‖B v‖ ≤ L * ‖v‖) (v : H') :
    ‖v - γ • B v‖ ^ 2 ≤ (1 - 2 * γ * μ + γ ^ 2 * L ^ 2) * ‖v‖ ^ 2 := by
  have hBv : ‖B v‖ ^ 2 ≤ L ^ 2 * ‖v‖ ^ 2 := by
    have h1 := hL v
    nlinarith [norm_nonneg (B v)]
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ, mul_pow]
  have h1 := hcoer v
  nlinarith [sq_nonneg γ]

/-- **Existence and uniqueness of the PQN subproblem minimizer**: when `B : H →L[ℝ] H` is
symmetric and strongly coercive (`∃ μ > 0, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ`) on a complete real
inner product space `H`, and `R` is proper, lower semicontinuous, and convex, the composite PQN
subproblem `erealCompositeObj (convexQuadModel q₀ g B) R` admits a unique global minimizer. -/
theorem existsUnique_pqnSubproblem_minimizer {q₀ : ℝ} {g : H} {B : H →L[ℝ] H}
    (hB_symm : ∀ u v : H, ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ)
    (hB_coer : ∃ μ : ℝ, 0 < μ ∧ ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ)
    {R : H → EReal} (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ (p.2 : EReal)}) :
    ∃! yStar : H,
      IsMinOn (TauCeti.erealCompositeObj (convexQuadModel q₀ g B) R) Set.univ yStar := by
  obtain ⟨μ, hμ, hcoer⟩ := hB_coer
  have hB_psd : ∀ v : H, 0 ≤ ⟪v, B v⟫_ℝ := fun v ↦
    le_trans (mul_nonneg hμ.le (sq_nonneg ‖v‖)) (hcoer v)
  let L : ℝ := max ‖B‖ μ
  have hμL : μ ≤ L := le_max_right _ _
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hμL
  have hB_lip : ∀ v : H, ‖B v‖ ≤ L * ‖v‖ := fun v ↦
    (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  let γ : ℝ≥0 := ⟨μ / L ^ 2, div_nonneg hμ.le (sq_nonneg L)⟩
  have hγ : 0 < γ := NNReal.coe_pos.1 (div_pos hμ (sq_pos_of_pos hL_pos))
  let T : H → H := TauCeti.proxGradStep (fun y ↦ g + B y) R γ
  have hrad : 0 ≤ 1 - μ ^ 2 / L ^ 2 :=
    sub_nonneg.2 ((div_le_one (sq_pos_of_pos hL_pos)).2 (pow_le_pow_left₀ hμ.le hμL 2))
  let c : ℝ≥0 := ⟨Real.sqrt (1 - μ ^ 2 / L ^ 2), Real.sqrt_nonneg _⟩
  have hc_lt : c < 1 := by
    change Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1
    have hdiv_pos : 0 < μ ^ 2 / L ^ 2 := div_pos (sq_pos_of_pos hμ) (sq_pos_of_pos hL_pos)
    exact (Real.sqrt_lt_sqrt hrad (by linarith)).trans_eq Real.sqrt_one
  have hlip_T : LipschitzWith c T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hprox := (TauCeti.lipschitzWith_proximalMap hR_proper hR_conv hR_lsc hγ).dist_le_mul
      (x - (γ : ℝ) • (g + B x)) (y - (γ : ℝ) • (g + B y))
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hprox
    have hsub : (x - (γ : ℝ) • (g + B x)) - (y - (γ : ℝ) • (g + B y)) =
        (x - y) - (γ : ℝ) • B (x - y) := by rw [map_sub, smul_add, smul_add, smul_sub]; abel
    have hT_le : ‖T x - T y‖ ≤ ‖(x - y) - (γ : ℝ) • B (x - y)‖ := by
      simpa only [T, TauCeti.proxGradStep_def, hsub] using hprox
    have hsq := norm_sub_smul_op_sq_le (NNReal.coe_nonneg γ) hcoer hB_lip (x - y)
    have hcoef : 1 - 2 * (γ : ℝ) * μ + (γ : ℝ) ^ 2 * L ^ 2 = 1 - μ ^ 2 / L ^ 2 := by
      have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
      change 1 - 2 * (μ / L ^ 2) * μ + (μ / L ^ 2) ^ 2 * L ^ 2 = 1 - μ ^ 2 / L ^ 2
      field_simp; ring
    have hc_sq : ((c : ℝ) * ‖x - y‖) ^ 2 = (1 - μ ^ 2 / L ^ 2) * ‖x - y‖ ^ 2 := by
      change (Real.sqrt (1 - μ ^ 2 / L ^ 2) * ‖x - y‖) ^ 2 = _; rw [mul_pow, Real.sq_sqrt hrad]
    have hT_sq : ‖T x - T y‖ ^ 2 ≤ ((c : ℝ) * ‖x - y‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hT_le 2).trans ((hcoef ▸ hsq).trans_eq hc_sq.symm)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg c) (norm_nonneg _))).1 hT_sq
  have hcontract : ContractingWith c T := ⟨hc_lt, hlip_T⟩
  obtain ⟨yStar, hy_fix, -, -⟩ := hcontract.exists_fixedPoint (0 : H) (edist_ne_top _ _)
  have hy_min : IsMinOn (TauCeti.erealCompositeObj (convexQuadModel q₀ g B) R) Set.univ yStar :=
    ((pqnSubproblem_optimality_tfae hB_symm hB_psd hR_proper hR_lsc hR_conv hγ yStar).out 2 1).1
      hy_fix.eq
  refine ⟨yStar, hy_min, fun y' hy' ↦ ?_⟩
  have hy'_fix : Function.IsFixedPt T y' :=
    ((pqnSubproblem_optimality_tfae hB_symm hB_psd hR_proper hR_lsc hR_conv hγ y').out 1 2).1 hy'
  exact (hcontract.eq_or_edist_eq_top_of_fixedPoints hy'_fix hy_fix).resolve_right
    (edist_ne_top _ _)

/-- **Active `EuclideanSpace ℝ (Fin 2)` PQN–Lasso witness**: concrete strongly coercive PQN
subproblem with nonzero gradient and nonzero `lassoRegularizer 1` penalty admitting a unique
global minimizer, characterized by the soft-thresholding fixed-point equation. -/
theorem existsUnique_pqnSubproblem_lasso_fin2_witness :
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1 / 2]
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    ∃! yStar : EuclideanSpace ℝ (Fin 2),
      IsMinOn (TauCeti.erealCompositeObj (convexQuadModel 0 g B) (lassoRegularizer 1))
        Set.univ yStar ∧
      yStar = EuclideanSpace.softThreshold 1 (yStar - (g + B yStar)) := by
  intro g B
  have hB_symm : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, B v⟫_ℝ = ⟪B u, v⟫_ℝ := fun u v ↦ by
    simp [B, real_inner_smul_left, real_inner_smul_right]
  have hB_psd : ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪v, B v⟫_ℝ := fun v ↦ by
    simp only [B, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right]
    exact mul_nonneg (by norm_num) real_inner_self_nonneg
  have hB_coer : ∃ μ : ℝ, 0 < μ ∧ ∀ v : EuclideanSpace ℝ (Fin 2), μ * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ :=
    ⟨2, by norm_num, fun v ↦ by simp [B, real_inner_smul_right]⟩
  obtain ⟨yStar, hy_min, hy_uniq⟩ := existsUnique_pqnSubproblem_minimizer (q₀ := 0) (g := g)
    hB_symm hB_coer (isProper_lassoRegularizer 1) (lowerSemicontinuous_lassoRegularizer 1)
    (convex_epigraph_lassoRegularizer zero_le_one)
  have hfp : yStar = EuclideanSpace.softThreshold 1 (yStar - (g + B yStar)) := by
    have htfae := pqnSubproblem_lasso_optimality_tfae (q₀ := 0) (g := g) hB_symm hB_psd
      zero_le_one zero_lt_one yStar
    have hfp_raw := (htfae.out 1 2).1 hy_min
    simpa using hfp_raw
  exact ⟨yStar, ⟨hy_min, hfp⟩, fun z ⟨hz_min, _⟩ ↦ hy_uniq z hz_min⟩

end PqnOptimality

end PqnSubproblem

end Papers.arxiv_1504_04677
