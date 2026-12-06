module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Q. An, D. V. Cuong, N. T. M. Duyen,
   D. T. Hieu, T. L. Nam, "On entire $f$-maximal graphs in the Lorentzian product $\Bbb
   G^n\times\Bbb R_1$", arXiv:1512.05129, https://arxiv.org/abs/1512.05129. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Papers.arxiv_1512_05129.HyperboloidGaussian

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Volume Comparison (Lemma 2) and Calabi–Bernstein Theorem (Theorem 4)
in $\mathbb{G}^n \times \mathbb{R}_1$

Formalizes the main results of Section 3 of An–Cuong–Duyen–Hieu–Nam (arXiv:1512.05129):

- **$f$-volume maximization on compact graphical domains**:
  `fVolumeGraphOn_le_of_eq_on_frontier` (over any bounded Lipschitz domain $\Omega$) and
  `fVolumeGraphOn_ball_le_of_eq_on_sphere` (over Euclidean balls $B^n_R$).
- **Lemma 2**: `fVolumeGraph_hyperboloid_le_of_isFMaximalGraph` proves that for
  any $C^2$ entire $f$-maximal graph $\Sigma$ over $\mathbb{G}^n$ whose gradient is bounded away
  from $1$ (`HasGradBoundedAwayFromOne u`), $\mathrm{Vol}_f(H_r^+) \le \mathrm{Vol}_f(\Sigma)$ for
  every $r > 0$, derived from the exact divergence/Stokes calibration identity over $B^n_R$ and
  the Gaussian sphere boundary decay bound `tendsto_gaussBoundary_decay`.
- **Theorem 4** (Calabi–Bernstein theorem in $\mathbb{G}^n \times \mathbb{R}_1$):
  `isFMaximalGraph_iff_isHorizontalHyperplane_of_gradBounded` establishes that a $C^2$ entire
  graph with gradient bounded away from $1$ is $f$-maximal if and only if $u$ is constant (a
  horizontal spacelike slice $\mathbb{G}^n \times \{t_0\}$).
- **Non-vacuity & sharpness checks**: `calibration_3d_nonvacuous_witness` (non-degenerate 3D
  spacetime check with $n = 2$, $r = 1$, $\Sigma_0$, and a horizontal slice), and
  `theorem4_sharpness_witnesses` showing why both `HasGradBoundedAwayFromOne` (counterexample
  $\Sigma_0$) and the horizontal restriction (counterexample $u(x) = \frac{1}{2} x_1$) are
  indispensable.

## Main declarations

- `calibration_flux_identity`, `calibration_ball_integral_identity`,
  `calibration_lipschitzDomain_integral_eq`, `fVolumeGraphOn_le_of_eq_on_frontier`,
  `fVolumeGraphOn_ball_le_of_eq_on_sphere`, `fVolumeGraphOn_ball_hyperboloid_le`,
  `fVolumeGraph_hyperboloid_le_of_isFMaximalGraph` (Lemma 2).
- `fVolumeGraph_eq_one_of_isFMaximalGraph`,
  `isHorizontalHyperplane_of_isFMaximalGraph_of_gradBounded`,
  `isFMaximalGraph_iff_isHorizontalHyperplane_of_gradBounded`,
  `isFMaximalGraph_iff_isHorizontalHyperplane_of_bddAbove_hyperbolicAngle` (Theorem 4).
- `calibration_3d_nonvacuous_witness`, `theorem4_sharpness_witnesses`.

## Source correspondence

- `BP_in_Lorentzian__product_revise2.tex`:
  - Section 3, p. 5 (line 190): $f$-volume maximizing property on compact graphical portions
    (`fVolumeGraphOn_le_of_eq_on_frontier`, `fVolumeGraphOn_ball_le_of_eq_on_sphere`).
  - Section 3, pp. 5–7 (lines 195–254): Lemma 2 and Theorem 4.

## Formalization notes

- Section 3, Theorem 4 (line 239) states "if and only if $u$ is constant, i.e., $\Sigma$ is a
  spacelike hyperplane". The equivalence holds for constant functions (`IsHorizontalHyperplane u`,
  i.e., horizontal spacelike slices $\mathbb{G}^n \times \{t_0\}$), whereas non-horizontal
  spacelike affine hyperplanes $u(x) = \langle a, x\rangle + c$ with $0 < \|a\| < 1$ have
  gradient bounded away from $1$ but are not $f$-maximal
  (`tiltedHyperplane_isSpacelike_hasGradBounded_not_fMaximal`).
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1512_05129

section Lemma2
variable {n : ℕ}

private theorem continuous_lorentzGraphFlux_of_contDiff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hsp : IsSpacelikeGraph u) :
    Continuous (lorentzGraphFlux u) :=
  (contDiff_lorentzGraphFlux hu hsp).continuous

private theorem continuous_lorentzGraphFactor_of_contDiff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) : Continuous (lorentzGraphFactor u) := by
  have hgrad : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hu.continuous_fderiv one_ne_zero)
  rw [lorentzGraphFactor_def]
  exact (continuous_const.sub (hgrad.norm.pow 2)).sqrt

private theorem continuous_weightedCalibrationPullback {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hsp : IsSpacelikeGraph u) (hv : ContDiff ℝ 1 v) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) *
        ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x)) := by
  have hgrad_u : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hu.continuous_fderiv (by norm_num))
  have hgrad_v : Continuous (∇ v) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hv.continuous_fderiv one_ne_zero)
  have hfac_ne : ∀ y : EuclideanSpace ℝ (Fin n), lorentzGraphFactor u y ≠ 0 :=
    fun y ↦ lorentzGraphFactor_ne_zero ((isSpacelikeGraph_iff.mp hsp) y)
  exact (Real.continuous_exp.comp
    (contDiff_gaussSpacePotential (n := n) (k := 0)).continuous.neg).mul
    ((continuous_const.sub (hgrad_u.inner hgrad_v)).div
      (continuous_lorentzGraphFactor_of_contDiff (hu.of_le (by norm_num))) hfac_ne)

/-- Weighted $f$-volume integrand $e^{-f(x)} \sqrt{1 - \|\nabla u(x)\|^2}$ is integrable on
$\mathbb{R}^n$ for any $C^1$ function $u$. -/
theorem integrable_fVolumeGraph_of_contDiff_one {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussProductPotential (TauCeti.graphImmersion u x)) *
        lorentzGraphFactor u x) volume := by
  have hcont_f : Continuous (gaussSpacePotential (n := n)) :=
    (contDiff_gaussSpacePotential (n := n) (k := 0)).continuous
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) :=
    (Real.continuous_exp.comp hcont_f.neg).mul (continuous_lorentzGraphFactor_of_contDiff hu)
  refine integrable_exp_neg_gaussSpacePotential.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · simpa [gaussProductPotential_apply, spatialProj_graphImmersion] using hcont.aestronglyMeasurable
  · simp only [gaussProductPotential_apply, spatialProj_graphImmersion]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (lorentzGraphFactor_nonneg u x))]
    exact mul_le_of_le_one_right (exp_neg_gaussSpacePotential_pos x).le
      (lorentzGraphFactor_le_one u x)

/-- Weighted $f$-volume integrand $e^{-f(x)} \sqrt{1 - \|\nabla u(x)\|^2}$ is integrable on
$\mathbb{R}^n$ for any $C^2$ function $u$. -/
theorem integrable_fVolumeGraph_of_contDiff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussProductPotential (TauCeti.graphImmersion u x)) *
        lorentzGraphFactor u x) volume :=
  integrable_fVolumeGraph_of_contDiff_one (hu.of_le (by norm_num))

/-- Pointwise calibration-divergence identity between the graphs of $u$ and $v$:
$e^{-f(x)} \frac{1 - \langle \nabla u(x), \nabla v(x)\rangle}{\sqrt{1 - \|\nabla u(x)\|^2}}
- e^{-f(x)} \sqrt{1 - \|\nabla u(x)\|^2}
= \langle e^{-f(x)} \frac{\nabla u(x)}{\sqrt{1 - \|\nabla u(x)\|^2}}, \nabla(u - v)(x)\rangle$. -/
theorem calibration_flux_identity {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hx : ‖∇ u x‖ < 1) :
    Real.exp (-gaussSpacePotential x) *
        ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x) -
      Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x =
      ⟪Real.exp (-gaussSpacePotential x) • lorentzGraphFlux u x, ∇ (fun y ↦ u y - v y) x⟫_ℝ := by
  have hpos : 0 < lorentzGraphFactor u x := lorentzGraphFactor_pos hx
  have hsq : lorentzGraphFactor u x ^ 2 = 1 - ‖∇ u x‖ ^ 2 := sq_lorentzGraphFactor hx
  have hgrad_sub : ∇ (fun y ↦ u y - v y) x = ∇ u x - ∇ v x := by
    refine ext_inner_right ℝ fun w ↦ ?_
    have hsub_fd : fderiv ℝ (fun y ↦ u y - v y) x = fderiv ℝ u x - fderiv ℝ v x :=
      (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
    rw [inner_gradient_left, hsub_fd, _root_.sub_apply, inner_sub_left, inner_gradient_left,
      inner_gradient_left]
  rw [hgrad_sub, real_inner_smul_left, lorentzGraphFlux_def, real_inner_smul_left,
    inner_sub_right, real_inner_self_eq_norm_sq]
  have hfac_ne : lorentzGraphFactor u x ≠ 0 := hpos.ne'
  calc Real.exp (-gaussSpacePotential x) *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x) -
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x
      = Real.exp (-gaussSpacePotential x) *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ - lorentzGraphFactor u x ^ 2) / lorentzGraphFactor u x) := by
        field_simp [hfac_ne]
    _ = Real.exp (-gaussSpacePotential x) *
          ((‖∇ u x‖ ^ 2 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x) := by
        rw [hsq]; ring_nf
    _ = Real.exp (-gaussSpacePotential x) *
          ((lorentzGraphFactor u x)⁻¹ * (‖∇ u x‖ ^ 2 - ⟪∇ u x, ∇ v x⟫_ℝ)) := by
        ring

/-- **Stokes / Gauss–Green calibration identity on $B^n_R$**: for a $C^2$ entire $f$-maximal
graph $u$ over $\mathbb{G}^n$ ($n \ge 1$) and any $C^1$ height function $v : \mathbb{R}^n \to
\mathbb{R}$,
$\int_{B^n_R} e^{-f(x)} \frac{1 - \langle \nabla u(x), \nabla v(x)\rangle}
{\sqrt{1 - \|\nabla u(x)\|^2}}\,dx
= \int_{B^n_R} e^{-f(x)} \sqrt{1 - \|\nabla u(x)\|^2}\,dx +
\int_{S^{n-1}_R} e^{-f(y)} (u(y) - v(y)) \langle \frac{\nabla u(y)}{\sqrt{1 - \|\nabla u(y)\|^2}},
R^{-1} y\rangle\,d\mu^{n-1}_H(y)$. -/
theorem calibration_ball_integral_identity (hn : 0 < n) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmax : IsFMaximalGraph gaussProductPotential u)
    (hv : ContDiff ℝ 1 v) {R : ℝ} (hR : 0 < R) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        Real.exp (-gaussSpacePotential x) *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x) =
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) +
        ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
          (u y - v y) *
            ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ
            ∂μHE[n - 1] := by
  have hsp : IsSpacelikeGraph u := (isFMaximalGraph_iff.mp hmax).1
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Real.exp (-gaussSpacePotential x) • lorentzGraphFlux u x
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - v x
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ w x • V x
  have hw_cd : ContDiff ℝ 1 w := (hu.of_le (by norm_num)).sub hv
  have hexp_cd : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-gaussSpacePotential x)) :=
    Real.contDiff_exp.comp (contDiff_gaussSpacePotential.neg)
  have hV_cd : ContDiff ℝ 1 V := hexp_cd.smul (contDiff_lorentzGraphFlux hu hsp)
  have hΦ_cd : ContDiff ℝ 1 Φ := hw_cd.smul hV_cd
  have hGG := TauCeti.setIntegral_ball_trace_fderiv_eq_sphere
    (by rw [finrank_euclideanSpace_fin]; exact hn) (0 : EuclideanSpace ℝ (Fin n)) hR hΦ_cd
  rw [finrank_euclideanSpace_fin] at hGG
  have htr_pt (x : EuclideanSpace ℝ (Fin n)) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ Φ x : _ →ₗ[ℝ] _) =
        Real.exp (-gaussSpacePotential x) *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x) -
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x := by
    have hΦ_diff : DifferentiableAt ℝ Φ x := hΦ_cd.differentiable one_ne_zero x
    have hw_diff : DifferentiableAt ℝ w x := hw_cd.differentiable one_ne_zero x
    have hV_diff : DifferentiableAt ℝ V x := hV_cd.differentiable one_ne_zero x
    rw [← euclideanDiv_eq_trace_fderiv hΦ_diff, euclideanDiv_smul hw_diff hV_diff,
      euclideanDiv_weightedLorentzGraphFlux_eq_zero hu hmax x, mul_zero, add_zero,
      real_inner_comm]
    exact (calibration_flux_identity (hu.differentiable (by norm_num) x)
      (hv.differentiable one_ne_zero x) ((isSpacelikeGraph_iff.mp hsp) x)).symm
  have hcont_lhs := continuous_weightedCalibrationPullback hu hsp hv
  have hcont_rhs : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) :=
    (Real.continuous_exp.comp
      (contDiff_gaussSpacePotential (n := n) (k := 0)).continuous.neg).mul
      (continuous_lorentzGraphFactor_of_contDiff (hu.of_le (by norm_num)))
  have hint_lhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) *
        ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) R) volume :=
    (hcont_lhs.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hint_rhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x)
      (ball (0 : EuclideanSpace ℝ (Fin n)) R) volume :=
    (hcont_rhs.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hLHS_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ Φ x : _ →ₗ[ℝ] _) =
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        Real.exp (-gaussSpacePotential x) *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x)) -
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x := by
    rw [setIntegral_congr_fun measurableSet_ball fun x _ ↦ htr_pt x,
      integral_sub hint_lhs hint_rhs]
  have hRHS_eq : ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
        ⟪Φ y, R⁻¹ • (y - 0)⟫_ℝ ∂μHE[n - 1] =
      ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
        (u y - v y) * ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ
        ∂μHE[n - 1] := by
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y _ ↦ ?_
    simp [Φ, w, V, real_inner_smul_left]
  have heq : (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        Real.exp (-gaussSpacePotential x) *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x)) -
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x =
      ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
        (u y - v y) *
          ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ
          ∂μHE[n - 1] := by
    rw [← hLHS_eq, ← hRHS_eq, hGG]
  exact (eq_add_of_sub_eq heq).trans (add_comm _ _)

/-- **Gauss–Green calibration identity on bounded Lipschitz domains**: for a $C^2$ entire
$f$-maximal graph $u$ over $\mathbb{G}^n$, a bounded Lipschitz domain $\Omega \subset \mathbb{R}^n$,
and any $C^1$ height function $v : \mathbb{R}^n \to \mathbb{R}$ agreeing with $u$ on
$\partial\Omega$,
$\int_\Omega e^{-f(x)} \frac{1 - \langle \nabla u(x), \nabla v(x)\rangle}
{\sqrt{1 - \|\nabla u(x)\|^2}}\,dx = \int_\Omega e^{-f(x)} \sqrt{1 - \|\nabla u(x)\|^2}\,dx$. -/
theorem calibration_lipschitzDomain_integral_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain Ω) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmax : IsFMaximalGraph gaussProductPotential u)
    (hv : ContDiff ℝ 1 v) (hbdry : ∀ y ∈ frontier Ω, v y = u y) :
    ∫ x in Ω,
        Real.exp (-gaussSpacePotential x) *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x) =
      ∫ x in Ω, Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x := by
  have hsp : IsSpacelikeGraph u := (isFMaximalGraph_iff.mp hmax).1
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Real.exp (-gaussSpacePotential x) • lorentzGraphFlux u x
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - v x
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ w x • V x
  have hw_cd : ContDiff ℝ 1 w := (hu.of_le (by norm_num)).sub hv
  have hexp_cd : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-gaussSpacePotential x)) :=
    Real.contDiff_exp.comp (contDiff_gaussSpacePotential.neg)
  have hV_cd : ContDiff ℝ 1 V := hexp_cd.smul (contDiff_lorentzGraphFlux hu hsp)
  have hΦ_cd : ContDiff ℝ 1 Φ := hw_cd.smul hV_cd
  have hGG := hΩ.abs_integral_trace_fderiv_le_frontier hΦ_cd
  have hbdry0 : ∫ y in frontier Ω, ‖Φ y‖ ∂μHE[n - 1] = 0 := by
    have heq0 : ∀ y ∈ frontier Ω, ‖Φ y‖ = 0 := fun y hy ↦ by
      simp [Φ, w, hbdry y hy]
    rw [setIntegral_congr_fun isClosed_frontier.measurableSet heq0, integral_zero]
  rw [hbdry0] at hGG
  have htr_int0 : ∫ x in Ω,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ Φ x : _ →ₗ[ℝ] _) = 0 :=
    abs_nonpos_iff.mp hGG
  have htr_pt (x : EuclideanSpace ℝ (Fin n)) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ Φ x : _ →ₗ[ℝ] _) =
        Real.exp (-gaussSpacePotential x) *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x) -
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x := by
    have hΦ_diff : DifferentiableAt ℝ Φ x := hΦ_cd.differentiable one_ne_zero x
    have hw_diff : DifferentiableAt ℝ w x := hw_cd.differentiable one_ne_zero x
    have hV_diff : DifferentiableAt ℝ V x := hV_cd.differentiable one_ne_zero x
    rw [← euclideanDiv_eq_trace_fderiv hΦ_diff, euclideanDiv_smul hw_diff hV_diff,
      euclideanDiv_weightedLorentzGraphFlux_eq_zero hu hmax x, mul_zero, add_zero,
      real_inner_comm]
    exact (calibration_flux_identity (hu.differentiable (by norm_num) x)
      (hv.differentiable one_ne_zero x) ((isSpacelikeGraph_iff.mp hsp) x)).symm
  obtain ⟨R, hsub⟩ := (isBoundedLipschitzDomain_iff.mp hΩ).1.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  have hcont_lhs := continuous_weightedCalibrationPullback hu hsp hv
  have hcont_rhs : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) :=
    (Real.continuous_exp.comp
      (contDiff_gaussSpacePotential (n := n) (k := 0)).continuous.neg).mul
      (continuous_lorentzGraphFactor_of_contDiff (hu.of_le (by norm_num)))
  have hint_lhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) *
        ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x)) Ω volume :=
    (hcont_lhs.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hsub
  have hint_rhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) Ω volume :=
    (hcont_rhs.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hsub
  have hLHS_eq : ∫ x in Ω,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ Φ x : _ →ₗ[ℝ] _) =
      (∫ x in Ω, Real.exp (-gaussSpacePotential x) *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x)) -
        ∫ x in Ω, Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ htr_pt x,
      integral_sub hint_lhs hint_rhs]
  linarith

/-- **Graphical $f$-volume maximization on bounded Lipschitz domains**: every $C^2$ entire
$f$-maximal graph $u$ in $\mathbb{G}^n \times \mathbb{R}_1$ maximizes $f$-volume over any bounded
Lipschitz domain $\Omega \subset \mathbb{R}^n$ among all $C^1$ spacelike graphs $v$ over $\Omega$
with the same boundary values $v|_{\partial\Omega} = u|_{\partial\Omega}$. -/
theorem fVolumeGraphOn_le_of_eq_on_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain Ω) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmax : IsFMaximalGraph gaussProductPotential u)
    (hv : ContDiff ℝ 1 v) (hv_sp : IsSpacelikeGraphOn Ω v)
    (hbdry : ∀ y ∈ frontier Ω, v y = u y) :
    fVolumeGraphOn gaussProductPotential Ω v ≤ fVolumeGraphOn gaussProductPotential Ω u := by
  have hsp : IsSpacelikeGraph u := (isFMaximalGraph_iff.mp hmax).1
  have hid := calibration_lipschitzDomain_integral_eq hΩ hu hmax hv hbdry
  obtain ⟨R, hsub⟩ := (isBoundedLipschitzDomain_iff.mp hΩ).1.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  have hcont2 := continuous_weightedCalibrationPullback hu hsp hv
  have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussProductPotential (TauCeti.graphImmersion v x)) *
        lorentzGraphFactor v x) Ω volume :=
    (integrable_fVolumeGraph_of_contDiff_one hv).integrableOn
  have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) *
        ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x)) Ω volume :=
    (hcont2.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hsub
  have hLHS : fVolumeGraphOn gaussProductPotential Ω v ≤
      ∫ x in Ω, Real.exp (-gaussSpacePotential x) *
        ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x) := by
    rw [fVolumeGraphOn_def]
    refine setIntegral_mono_on hint1 hint2 hΩ.isOpen.measurableSet fun x hx ↦ ?_
    rw [gaussProductPotential_apply, spatialProj_graphImmersion]
    exact mul_le_mul_of_nonneg_left
      (lorentzGraphFactor_le_calibrationPullback ((isSpacelikeGraph_iff.mp hsp) x)
        ((isSpacelikeGraphOn_iff.mp hv_sp) x hx))
      (exp_neg_gaussSpacePotential_pos x).le
  have hRHS : fVolumeGraphOn gaussProductPotential Ω u =
      ∫ x in Ω, Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x := by
    rw [fVolumeGraphOn_def]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
      rw [gaussProductPotential_apply, spatialProj_graphImmersion]
  linarith

/-- **Graphical $f$-volume maximization on balls**: every $C^2$ entire $f$-maximal graph $u$ in
$\mathbb{G}^n \times \mathbb{R}_1$ maximizes $f$-volume over $B^n_R$ among all $C^1$ spacelike
graphs $v$ over $B^n_R$ with the same boundary values $v|_{S^{n-1}_R} = u|_{S^{n-1}_R}$. -/
theorem fVolumeGraphOn_ball_le_of_eq_on_sphere {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmax : IsFMaximalGraph gaussProductPotential u)
    (hv : ContDiff ℝ 1 v) {R : ℝ} (hR : 0 < R)
    (hv_sp : IsSpacelikeGraphOn (ball 0 R) v)
    (hbdry : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R, v y = u y) :
    fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R) v ≤
      fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R) u := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [fVolumeGraphOn_def, fVolumeGraphOn_def]
    refine setIntegral_mono_on (integrable_fVolumeGraph_of_contDiff_one hv).integrableOn
      (integrable_fVolumeGraph_of_contDiff hu).integrableOn measurableSet_ball fun x _ ↦ ?_
    have hgu : ∇ u x = 0 := Subsingleton.elim _ _
    have hgv : ∇ v x = 0 := Subsingleton.elim _ _
    simp [gaussProductPotential_apply, spatialProj_graphImmersion, lorentzGraphFactor_apply,
      hgu, hgv]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hsp : IsSpacelikeGraph u := (isFMaximalGraph_iff.mp hmax).1
    have hid := calibration_ball_integral_identity hn hu hmax hv hR
    have hbdry0 : ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
          (u y - v y) *
            ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ
            ∂μHE[n - 1] = 0 := by
      have heq0 : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R,
          (u y - v y) *
            ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ = 0 :=
        fun y hy ↦ by rw [hbdry y hy, sub_self, zero_mul]
      rw [setIntegral_congr_fun isClosed_sphere.measurableSet heq0, integral_zero]
    rw [hbdry0, add_zero] at hid
    have hcont2 := continuous_weightedCalibrationPullback hu hsp hv
    have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-gaussProductPotential (TauCeti.graphImmersion v x)) *
          lorentzGraphFactor v x) (ball 0 R) volume :=
      (integrable_fVolumeGraph_of_contDiff_one hv).integrableOn
    have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-gaussSpacePotential x) *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x)) (ball 0 R) volume :=
      (hcont2.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall
    have hLHS : fVolumeGraphOn gaussProductPotential (ball 0 R) v ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          Real.exp (-gaussSpacePotential x) *
            ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x) := by
      rw [fVolumeGraphOn_def]
      refine setIntegral_mono_on hint1 hint2 measurableSet_ball fun x hx ↦ ?_
      rw [gaussProductPotential_apply, spatialProj_graphImmersion]
      exact mul_le_mul_of_nonneg_left
        (lorentzGraphFactor_le_calibrationPullback ((isSpacelikeGraph_iff.mp hsp) x)
          ((isSpacelikeGraphOn_iff.mp hv_sp) x hx))
        (exp_neg_gaussSpacePotential_pos x).le
    have hRHS : fVolumeGraphOn gaussProductPotential (ball 0 R) u =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x := by
      rw [fVolumeGraphOn_def]
      exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
        rw [gaussProductPotential_apply, spatialProj_graphImmersion]
    linarith

/-- **Local ball comparison**: for $u$ $C^2$ entire $f$-maximal with $u(0) = 0$ and bounded
gradient $\|\nabla u(x)\| \le \delta < 1$,
$\mathrm{Vol}_f(H_r^+|_{B^n_R}) \le \mathrm{Vol}_f(\Sigma|_{B^n_R}) +
2 C_\delta e^{-R^2/2} \sqrt{R^2 + r^2}\,\mu_H^{n-1}(S^{n-1}_R)$. -/
theorem fVolumeGraphOn_ball_hyperboloid_le {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmax : IsFMaximalGraph gaussProductPotential u)
    (hu0 : u 0 = 0) {δ r : ℝ} (hδ : δ < 1) (hle : ∀ x, ‖∇ u x‖ ≤ δ) (hr : 0 < r)
    {R : ℝ} (hR : 0 < R) :
    let C : ℝ := 2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * (max δ 0 / √(1 - (max δ 0) ^ 2))
    fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R)
        (hyperboloidHeight r) ≤
      fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R) u +
        C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) *
          (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
  intro C
  by_cases hn0 : n = 0
  · subst hn0
    have hpt (x : EuclideanSpace ℝ (Fin 0)) :
        Real.exp (-gaussProductPotential
            (TauCeti.graphImmersion (hyperboloidHeight r) x)) *
          lorentzGraphFactor (hyperboloidHeight r) x ≤
        Real.exp (-gaussProductPotential (TauCeti.graphImmersion u x)) *
          lorentzGraphFactor u x := by
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      have hgrad0 : ∇ u 0 = 0 := Subsingleton.elim _ _
      have hgrad_g0 : ∇ (hyperboloidHeight (n := 0) r) 0 = 0 := Subsingleton.elim _ _
      simp only [gaussProductPotential_apply, spatialProj_graphImmersion,
        lorentzGraphFactor_apply, hgrad0, hgrad_g0, norm_zero]
      exact le_rfl
    have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 0) ↦
        Real.exp (-gaussProductPotential (TauCeti.graphImmersion (hyperboloidHeight r) x)) *
          lorentzGraphFactor (hyperboloidHeight r) x) (ball 0 R) volume :=
      (integrable_fVolumeGraph_of_contDiff (contDiff_hyperboloidHeight hr)).integrableOn
    have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 0) ↦
        Real.exp (-gaussProductPotential (TauCeti.graphImmersion u x)) *
          lorentzGraphFactor u x) (ball 0 R) volume :=
      (integrable_fVolumeGraph_of_contDiff hu).integrableOn
    have hle_ball : fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin 0)) R)
          (hyperboloidHeight r) ≤
        fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin 0)) R) u := by
      rw [fVolumeGraphOn_def, fVolumeGraphOn_def]
      exact setIntegral_mono_on hint1 hint2 measurableSet_ball fun x _ ↦ hpt x
    have hsph_empty : sphere (0 : EuclideanSpace ℝ (Fin 0)) R = ∅ := by
      ext x; simp only [mem_sphere_zero_iff_norm, mem_empty_iff_false, iff_false]
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx; rw [norm_zero]; linarith
    rw [hsph_empty, measure_empty, ENNReal.toReal_zero, mul_zero, add_zero]
    exact hle_ball
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hsp : IsSpacelikeGraph u := (isFMaximalGraph_iff.mp hmax).1
    have hsp_hr : IsSpacelikeGraph (hyperboloidHeight (n := n) r) :=
      isSpacelikeGraph_hyperboloidHeight hr
    have hid := calibration_ball_integral_identity hn hu hmax (contDiff_hyperboloidHeight hr) hR
    have hLHS_ge : fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R)
          (hyperboloidHeight r) ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          Real.exp (-gaussSpacePotential x) *
            ((1 - ⟪∇ u x, ∇ (hyperboloidHeight r) x⟫_ℝ) / lorentzGraphFactor u x) := by
      rw [fVolumeGraphOn_def]
      have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-gaussProductPotential (TauCeti.graphImmersion (hyperboloidHeight r) x)) *
            lorentzGraphFactor (hyperboloidHeight r) x) (ball 0 R) volume :=
        (integrable_fVolumeGraph_of_contDiff (contDiff_hyperboloidHeight hr)).integrableOn
      have hcont2 := continuous_weightedCalibrationPullback hu hsp (contDiff_hyperboloidHeight hr)
      have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-gaussSpacePotential x) *
            ((1 - ⟪∇ u x, ∇ (hyperboloidHeight r) x⟫_ℝ) / lorentzGraphFactor u x))
          (ball 0 R) volume :=
        (hcont2.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
          ball_subset_closedBall
      refine setIntegral_mono_on hint1 hint2 measurableSet_ball fun x _ ↦ ?_
      rw [gaussProductPotential_apply, spatialProj_graphImmersion]
      exact mul_le_mul_of_nonneg_left
        (lorentzGraphFactor_le_calibrationPullback ((isSpacelikeGraph_iff.mp hsp) x)
          ((isSpacelikeGraph_iff.mp hsp_hr) x))
        (exp_neg_gaussSpacePotential_pos x).le
    have hB_le : ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
          (u y - hyperboloidHeight r y) *
            ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ
            ∂μHE[n - 1] ≤
        C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) *
          (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
      let δ₀ := max δ 0
      have hδ₀_nonneg : 0 ≤ δ₀ := le_max_right _ _
      have hδ₀_lt : δ₀ < 1 := max_lt hδ one_pos
      have hfac_pos : 0 < √(1 - δ₀ ^ 2) := by
        refine Real.sqrt_pos.mpr ?_
        have : δ₀ ^ 2 < 1 := by nlinarith
        linarith
      have hflux_bound (y : EuclideanSpace ℝ (Fin n)) :
          ‖lorentzGraphFlux u y‖ ≤ δ₀ / √(1 - δ₀ ^ 2) := by
        have hy : ‖∇ u y‖ ≤ δ₀ := (hle y).trans (le_max_left _ _)
        have hfac_ge : √(1 - δ₀ ^ 2) ≤ lorentzGraphFactor u y := by
          rw [lorentzGraphFactor_apply]
          exact Real.sqrt_le_sqrt (by
            have : ‖∇ u y‖ ^ 2 ≤ δ₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
            linarith)
        rw [lorentzGraphFlux_def, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (lorentzGraphFactor_pos ((isSpacelikeGraph_iff.mp hsp) y)), inv_mul_eq_div]
        exact div_le_div₀ hδ₀_nonneg hy hfac_pos hfac_ge
      have hsph_fin : μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) R) ≠ (⊤ : ℝ≥0∞) := by
        have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
          rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hn
        have hsph := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin n)) hR
        rw [finrank_euclideanSpace_fin] at hsph
        rw [hsph]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          measure_ball_lt_top.ne) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      have hpt_sph : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R,
          (u y - hyperboloidHeight r y) *
            ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ ≤
            C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) := by
        intro y hy
        rw [mem_sphere_zero_iff_norm] at hy
        have hu_lip : |u y| ≤ R := by
          have h1 : ∀ z, ‖fderiv ℝ u z‖ ≤ 1 := fun z ↦ by
            have hle1 : ‖∇ u z‖ ≤ 1 := ((isSpacelikeGraph_iff.mp hsp) z).le
            have hnorm_fd : ‖fderiv ℝ u z‖ = ‖∇ u z‖ := by
              rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map
                (fderiv ℝ u z)]
              rfl
            linarith
          have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
          have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ hu_diff z) (fun z _ ↦ h1 z) convex_univ (mem_univ 0) (mem_univ y)
          simpa [hu0, Real.norm_eq_abs, hy] using hm
        have hR_le : R ≤ √(R ^ 2 + r ^ 2) := by
          have := Real.sqrt_le_sqrt (show R ^ 2 ≤ R ^ 2 + r ^ 2 by linarith [sq_nonneg r])
          rwa [Real.sqrt_sq hR.le] at this
        have hgr : hyperboloidHeight r y = √(R ^ 2 + r ^ 2) := by
          rw [hyperboloidHeight_apply, hy]
        have hdiff_le : |u y - hyperboloidHeight r y| ≤ 2 * √(R ^ 2 + r ^ 2) := by
          calc |u y - hyperboloidHeight r y|
              ≤ |u y| + |hyperboloidHeight r y| := abs_sub _ _
            _ = |u y| + √(R ^ 2 + r ^ 2) := by
                rw [hgr, abs_of_nonneg (Real.sqrt_nonneg _)]
            _ ≤ R + √(R ^ 2 + r ^ 2) := by linarith
            _ ≤ √(R ^ 2 + r ^ 2) + √(R ^ 2 + r ^ 2) := by linarith
            _ = 2 * √(R ^ 2 + r ^ 2) := by ring
        have hinner_le : |⟪lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ| ≤ δ₀ / √(1 - δ₀ ^ 2) := by
          calc |⟪lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ|
              ≤ ‖lorentzGraphFlux u y‖ * ‖R⁻¹ • y‖ := abs_real_inner_le_norm _ _
            _ = ‖lorentzGraphFlux u y‖ * 1 := by
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, hy, inv_mul_cancel₀ hR.ne']
            _ ≤ δ₀ / √(1 - δ₀ ^ 2) := by rw [mul_one]; exact hflux_bound y
        have hexp_y : Real.exp (-gaussSpacePotential y) =
            (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-R ^ 2 / 2) := by
          rw [exp_neg_gaussSpacePotential_eq_rpow_mul, hy]
        have hprod_abs : |(u y - hyperboloidHeight r y) *
              ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ| ≤
            C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) := by
          rw [real_inner_smul_left, hexp_y, abs_mul, abs_mul,
            abs_of_nonneg (mul_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _)
              (Real.exp_pos _).le)]
          calc |u y - hyperboloidHeight r y| *
                  (((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-R ^ 2 / 2)) *
                    |⟪lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ|)
              ≤ (2 * √(R ^ 2 + r ^ 2)) *
                  (((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-R ^ 2 / 2)) *
                    (δ₀ / √(1 - δ₀ ^ 2))) := by
                gcongr
            _ = C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) := by
                dsimp only [C, δ₀]; ring
        exact (le_abs_self _).trans hprod_abs
      let g_sph : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        (u y - hyperboloidHeight r y) *
          ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ
      have hg_cont : Continuous g_sph := by
        have hv_cont : Continuous (hyperboloidHeight (n := n) r) :=
          (contDiff_hyperboloidHeight (n := n) hr (k := 0)).continuous
        have hexp_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
            Real.exp (-gaussSpacePotential y)) :=
          Real.continuous_exp.comp (contDiff_gaussSpacePotential (n := n) (k := 0)).continuous.neg
        exact (hu.continuous.sub hv_cont).mul
          ((hexp_cont.smul (continuous_lorentzGraphFlux_of_contDiff hu hsp)).inner
            (continuous_id.const_smul R⁻¹))
      have hg_int : IntegrableOn g_sph (sphere (0 : EuclideanSpace ℝ (Fin n)) R)
          μHE[n - 1] := by
        obtain ⟨M, hM⟩ :=
          (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
            hg_cont.norm.continuousOn
        exact Measure.integrableOn_of_bounded hsph_fin hg_cont.aestronglyMeasurable (M := M)
          ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy ↦ by
            simpa using hM y hy)
      have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦
            C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2))
          (sphere (0 : EuclideanSpace ℝ (Fin n)) R) μHE[n - 1] :=
        integrableOn_const hsph_fin
      have hmono := setIntegral_mono_on hg_int hc_int isClosed_sphere.measurableSet hpt_sph
      simpa [g_sph, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def] using hmono
    have hRHS_eq : fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R) u =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x := by
      rw [fVolumeGraphOn_def]
      refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      rw [gaussProductPotential_apply, spatialProj_graphImmersion]
    calc fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R)
          (hyperboloidHeight r)
        ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
            Real.exp (-gaussSpacePotential x) *
              ((1 - ⟪∇ u x, ∇ (hyperboloidHeight r) x⟫_ℝ) / lorentzGraphFactor u x) := hLHS_ge
      _ = (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
            Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) +
          ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
            (u y - hyperboloidHeight r y) *
              ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ
              ∂μHE[n - 1] := hid
      _ = fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R) u +
          ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) R,
            (u y - hyperboloidHeight r y) *
              ⟪Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y, R⁻¹ • y⟫_ℝ
              ∂μHE[n - 1] := congrArg (· + _) hRHS_eq.symm
      _ ≤ fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R) u +
            C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) *
              (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by gcongr

private theorem tendsto_fVolumeGraphOn_ball_atTop {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussProductPotential (TauCeti.graphImmersion u x)) *
        lorentzGraphFactor u x) volume) :
    Tendsto (fun R : ℝ ↦
        fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R) u)
      atTop (𝓝 (fVolumeGraph gaussProductPotential u)) := by
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun R x ↦
    (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
      (fun y ↦ Real.exp (-gaussProductPotential (TauCeti.graphImmersion u y)) *
        lorentzGraphFactor u y) x
  have hF_meas : ∀ᶠ R in atTop, AEStronglyMeasurable (F R) volume :=
    Eventually.of_forall fun R ↦ hu_int.aestronglyMeasurable.indicator measurableSet_ball
  have hbound : ∀ᶠ R in atTop, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖F R x‖ ≤ ‖Real.exp (-gaussProductPotential (TauCeti.graphImmersion u x)) *
        lorentzGraphFactor u x‖ := by
    refine Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
    · simp [F, hx]
    · simp only [F, indicator_of_notMem hx, norm_zero, norm_nonneg]
  have hlim : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun R ↦ F R x) atTop (𝓝 (Real.exp (-gaussProductPotential
        (TauCeti.graphImmersion u x)) * lorentzGraphFactor u x)) := by
    refine ae_of_all _ fun x ↦ ?_
    have hev : (fun R ↦ F R x) =ᶠ[atTop] fun _ ↦
        Real.exp (-gaussProductPotential (TauCeti.graphImmersion u x)) *
          lorentzGraphFactor u x := by
      refine eventually_atTop.2 ⟨‖x‖ + 1, fun R hR ↦ ?_⟩
      have hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        rw [mem_ball_zero_iff]; linarith
      simp [F, hx]
    exact tendsto_const_nhds.congr' hev.symm
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖Real.exp (-gaussProductPotential (TauCeti.graphImmersion u x)) *
      lorentzGraphFactor u x‖) hF_meas hbound hu_int.norm hlim
  simpa [F, fVolumeGraphOn_def, fVolumeGraph_def, integral_indicator measurableSet_ball] using hdom

/-- **Gaussian $f$-volume comparison with upper hyperboloids**: if $u : \mathbb{R}^n \to \mathbb{R}$
is a $C^2$ entire $f$-maximal graph in $\mathbb{G}^n \times \mathbb{R}_1$ whose gradient is bounded
away from $1$, then for every $r > 0$, $\mathrm{Vol}_f(H_r^+) \le \mathrm{Vol}_f(\Sigma)$. -/
theorem fVolumeGraph_hyperboloid_le_of_isFMaximalGraph {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmax : IsFMaximalGraph gaussProductPotential u)
    (hbdd : HasGradBoundedAwayFromOne u) {r : ℝ} (hr : 0 < r) :
    fVolumeGraph gaussProductPotential (hyperboloidHeight (n := n) r) ≤
      fVolumeGraph gaussProductPotential u := by
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - u 0
  have hu₀_cd : ContDiff ℝ 2 u₀ := hu.sub contDiff_const
  have hu₀_0 : u₀ 0 = 0 := sub_self (u 0)
  have hu₀_max : IsFMaximalGraph gaussProductPotential u₀ := by
    have : u₀ = fun x ↦ u x + (-u 0) := by ext x; ring
    rw [this, isFMaximalGraph_gaussProduct_add_const_iff]
    exact hmax
  have hvol_eq : fVolumeGraph gaussProductPotential u₀ = fVolumeGraph gaussProductPotential u := by
    have : u₀ = fun x ↦ u x + (-u 0) := by ext x; ring
    rw [this, fVolumeGraph_gaussProduct_add_const]
  rw [← hvol_eq]
  rcases hasGradBoundedAwayFromOne_iff.mp hbdd with ⟨δ, hδ, hle⟩
  have hle₀ : ∀ x, ‖∇ u₀ x‖ ≤ δ := by
    intro x
    have hgrad_eq : ∇ u₀ x = ∇ u x := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, inner_gradient_left, show u₀ = fun y ↦ u y - u 0 from rfl,
        fderiv_sub_const]
    rw [hgrad_eq]; exact hle x
  let C : ℝ := 2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * (max δ 0 / √(1 - (max δ 0) ^ 2))
  have hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussProductPotential (TauCeti.graphImmersion (hyperboloidHeight r) x)) *
        lorentzGraphFactor (hyperboloidHeight r) x) volume :=
    integrable_fVolumeGraph_of_contDiff (contDiff_hyperboloidHeight hr)
  have hint_u₀ : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussProductPotential (TauCeti.graphImmersion u₀ x)) *
        lorentzGraphFactor u₀ x) volume :=
    integrable_fVolumeGraph_of_contDiff hu₀_cd
  have hlim_g := tendsto_fVolumeGraphOn_ball_atTop hint_g
  have hlim_u₀ := tendsto_fVolumeGraphOn_ball_atTop hint_u₀
  have hlim_dec := tendsto_gaussBoundary_decay n C r
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R) u₀ +
        C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) *
          (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) R)).toReal)
      atTop (𝓝 (fVolumeGraph gaussProductPotential u₀ + 0)) :=
    hlim_u₀.add hlim_dec
  rw [add_zero] at hlim_rhs
  have hev_le : ∀ᶠ R : ℝ in atTop,
      fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R)
        (hyperboloidHeight r) ≤
      fVolumeGraphOn gaussProductPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R) u₀ +
        C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) *
          (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) R)).toReal :=
    eventually_atTop.2 ⟨1, fun R hR ↦
      fVolumeGraphOn_ball_hyperboloid_le hu₀_cd hu₀_max hu₀_0 hδ hle₀ hr
        (zero_lt_one.trans_le hR)⟩
  exact le_of_tendsto_of_tendsto hlim_g hlim_rhs hev_le

end Lemma2

section Theorem4
variable {n : ℕ}

/-- Every $C^2$ entire $f$-maximal graph in $\mathbb{G}^n \times \mathbb{R}_1$ with gradient
bounded away from $1$ has exact Gaussian $f$-volume $\mathrm{Vol}_f(\Sigma) = 1$. -/
theorem fVolumeGraph_eq_one_of_isFMaximalGraph {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmax : IsFMaximalGraph gaussProductPotential u)
    (hbdd : HasGradBoundedAwayFromOne u) :
    fVolumeGraph gaussProductPotential u = 1 := by
  have hle_one : fVolumeGraph gaussProductPotential u ≤ 1 :=
    fVolumeGraph_gaussProduct_le_one (by
      have hcont_f : Continuous (gaussSpacePotential (n := n)) :=
        (contDiff_gaussSpacePotential (n := n) (k := 0)).continuous
      exact ((Real.continuous_exp.comp hcont_f.neg).mul
        (continuous_lorentzGraphFactor_of_contDiff (hu.of_le (by norm_num)))).aestronglyMeasurable)
  have hev_le : ∀ᶠ r : ℝ in atTop,
      fVolumeGraph gaussProductPotential (hyperboloidHeight (n := n) r) ≤
        fVolumeGraph gaussProductPotential u :=
    eventually_atTop.2 ⟨1, fun r hr ↦
      fVolumeGraph_hyperboloid_le_of_isFMaximalGraph hu hmax hbdd (zero_lt_one.trans_le hr)⟩
  have hge_one : 1 ≤ fVolumeGraph gaussProductPotential u :=
    le_of_tendsto_of_tendsto tendsto_fVolumeGraph_hyperboloid_atTop tendsto_const_nhds hev_le
  linarith

/-- In $\mathbb{G}^n \times \mathbb{R}_1$, if $u : \mathbb{R}^n \to \mathbb{R}$ is a $C^2$ entire
$f$-maximal graph whose gradient $\|\nabla u\|$ is bounded away from $1$, then $u$ is constant
(i.e., a horizontal spacelike slice $\mathbb{G}^n \times \{t_0\}$). -/
theorem isHorizontalHyperplane_of_isFMaximalGraph_of_gradBounded
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hmax : IsFMaximalGraph gaussProductPotential u) (hbdd : HasGradBoundedAwayFromOne u) :
    IsHorizontalHyperplane u := by
  have hvol1 := fVolumeGraph_eq_one_of_isFMaximalGraph hu hmax hbdd
  have hdiff_zero : ∫ x : EuclideanSpace ℝ (Fin n),
      (Real.exp (-gaussSpacePotential x) -
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) = 0 := by
    have h1 : fVolumeGraph gaussProductPotential u =
        ∫ x : EuclideanSpace ℝ (Fin n),
          Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x := by
      rw [fVolumeGraph_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [gaussProductPotential_apply, spatialProj_graphImmersion]
    have hint_u : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) volume := by
      simpa [gaussProductPotential_apply, spatialProj_graphImmersion] using
        integrable_fVolumeGraph_of_contDiff hu
    rw [integral_sub integrable_exp_neg_gaussSpacePotential hint_u,
       fVolumeGraph_gaussSpace_eq_one, ← h1, hvol1, sub_self]
  have hdiff_nonneg : ∀ x : EuclideanSpace ℝ (Fin n),
      0 ≤ Real.exp (-gaussSpacePotential x) -
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x := fun x ↦ by
    have := mul_le_of_le_one_right (exp_neg_gaussSpacePotential_pos x).le
      (lorentzGraphFactor_le_one u x)
    linarith
  have hdiff_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) -
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) volume := by
    refine integrable_exp_neg_gaussSpacePotential.sub ?_
    simpa [gaussProductPotential_apply, spatialProj_graphImmersion] using
      integrable_fVolumeGraph_of_contDiff hu
  have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) -
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hdiff_nonneg hdiff_int).mp hdiff_zero
  have hcont_diff : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) -
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x) := by
    have hcont_f : Continuous (gaussSpacePotential (n := n)) :=
      (contDiff_gaussSpacePotential (n := n) (k := 0)).continuous
    exact (Real.continuous_exp.comp hcont_f.neg).sub
      ((Real.continuous_exp.comp hcont_f.neg).mul
        (continuous_lorentzGraphFactor_of_contDiff (hu.of_le (by norm_num))))
  have hall_zero : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.exp (-gaussSpacePotential x) -
        Real.exp (-gaussSpacePotential x) * lorentzGraphFactor u x = 0 :=
    fun x ↦ congrFun (MeasureTheory.Measure.eq_of_ae_eq hae hcont_diff continuous_zero) x
  have hgrad_zero : ∀ x : EuclideanSpace ℝ (Fin n), ∇ u x = 0 := by
    intro x
    have hx := hall_zero x
    have hfac_eq1 : lorentzGraphFactor u x = 1 := by
      have hexp_pos : Real.exp (-gaussSpacePotential x) ≠ 0 :=
        (exp_neg_gaussSpacePotential_pos x).ne'
      have hmul : Real.exp (-gaussSpacePotential x) * (1 - lorentzGraphFactor u x) = 0 := by
        linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left hexp_pos]
    have hsq1 := congrArg (· ^ 2) hfac_eq1
    rw [sq_lorentzGraphFactor ((isSpacelikeGraph_iff.mp (isFMaximalGraph_iff.mp hmax).1) x),
      one_pow] at hsq1
    have hnorm0 : ‖∇ u x‖ = 0 := by
      have hnsq : ‖∇ u x‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hnsq
    exact norm_eq_zero.mp hnorm0
  have hfderiv_zero : ∀ x : EuclideanSpace ℝ (Fin n), fderiv ℝ u x = 0 := by
    intro x
    ext v
    rw [← inner_gradient_left, hgrad_zero x, inner_zero_left, _root_.zero_apply]
  refine isHorizontalHyperplane_iff.mpr ⟨u 0, fun x ↦ ?_⟩
  exact is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num)) hfderiv_zero x 0

/-- **Calabi–Bernstein theorem in $\mathbb{G}^n \times \mathbb{R}_1$**: a $C^2$ entire graph
$\Sigma$ of $u : \mathbb{R}^n \to \mathbb{R}$ with gradient $\|\nabla u\|$ bounded away from $1$
is $f$-maximal in $\mathbb{G}^n \times \mathbb{R}_1$ if and only if $u$ is constant (a horizontal
spacelike hyperplane $\mathbb{G}^n \times \{t_0\}$). -/
theorem isFMaximalGraph_iff_isHorizontalHyperplane_of_gradBounded
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hbdd : HasGradBoundedAwayFromOne u) :
    IsFMaximalGraph gaussProductPotential u ↔ IsHorizontalHyperplane u := by
  constructor
  · exact fun hmax ↦ isHorizontalHyperplane_of_isFMaximalGraph_of_gradBounded hu hmax hbdd
  · rw [isHorizontalHyperplane_iff]
    rintro ⟨c, hc⟩
    have hu_eq : u = fun _ ↦ c := funext hc
    rw [hu_eq]
    exact isFMaximalGraph_gaussProduct_const c

/-- Hyperbolic-angle formulation of the Calabi–Bernstein theorem in
$\mathbb{G}^n \times \mathbb{R}_1$: a $C^2$ entire spacelike graph with bounded hyperbolic angle
function is $f$-maximal if and only if it is a horizontal hyperplane. -/
theorem isFMaximalGraph_iff_isHorizontalHyperplane_of_bddAbove_hyperbolicAngle
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hsp : IsSpacelikeGraph u)
    (hbdd : BddAbove (Set.range (graphHyperbolicAngle u))) :
    IsFMaximalGraph gaussProductPotential u ↔ IsHorizontalHyperplane u := by
  exact isFMaximalGraph_iff_isHorizontalHyperplane_of_gradBounded hu
    (hasGradBoundedAwayFromOne_iff_bddAbove_hyperbolicAngle.mpr ⟨hsp, hbdd⟩)

end Theorem4

section NonVacuityAndSharpness

/-- **Non-vacuity benchmark in 3D spacetime** ($n = 2$, $\mathbb{G}^2 \times \mathbb{R}_1$):
1. Horizontal slices $u \equiv 3$ satisfy `IsFMaximalGraph`, `HasGradBoundedAwayFromOne`,
   `IsHorizontalHyperplane`, and `fVolumeGraph gaussProductPotential u = 1`.
2. Upper hyperboloid $H_1^+$ has $\mathrm{Vol}_f(H_1^+) \le 1$.
3. $\Sigma_0$ (`sigmaZeroFun`) in $\mathbb{G}^2 \times \mathbb{R}_1$ satisfies
   `IsFMaximalGraph` and `¬ TauCeti.IsAffineGraphFun` (non-planar entire $f$-maximal). -/
theorem calibration_3d_nonvacuous_witness :
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 3
    IsFMaximalGraph gaussProductPotential u₀ ∧
    HasGradBoundedAwayFromOne u₀ ∧
    IsHorizontalHyperplane u₀ ∧
    fVolumeGraph gaussProductPotential u₀ = 1 ∧
    fVolumeGraph gaussProductPotential (hyperboloidHeight (n := 2) 1) ≤ 1 ∧
    IsFMaximalGraph gaussProductPotential (sigmaZeroFun (n := 2) (by norm_num)) ∧
    ¬ TauCeti.IsAffineGraphFun (sigmaZeroFun (n := 2) (by norm_num)) := by
  intro u₀
  have hu₀_max := isFMaximalGraph_gaussProduct_const (n := 2) 3
  have hu₀_bdd : HasGradBoundedAwayFromOne u₀ :=
    hasGradBoundedAwayFromOne_iff.mpr ⟨0, zero_lt_one, fun x ↦ by simp [u₀, gradient_fun_const]⟩
  have hu₀_hor : IsHorizontalHyperplane u₀ := isHorizontalHyperplane_iff.mpr ⟨3, fun _ ↦ rfl⟩
  have hu₀_vol :=
    fVolumeGraph_eq_one_of_isFMaximalGraph (n := 2) contDiff_const hu₀_max hu₀_bdd
  have hg1_le := fVolumeGraph_hyperboloid_le_of_isFMaximalGraph contDiff_const hu₀_max hu₀_bdd
    zero_lt_one
  refine ⟨hu₀_max, hu₀_bdd, hu₀_hor, hu₀_vol, hg1_le.trans hu₀_vol.le,
    isFMaximalGraph_sigmaZeroFun (by norm_num),
    not_isAffineGraphFun_sigmaZeroFun (by norm_num)⟩

/-- **Sharpness of gradient boundedness and horizontal hyperplane rigidity**:
for every $n > 0$:
1. Dropping `HasGradBoundedAwayFromOne` admits the smooth non-planar entire $f$-maximal graph
   $\Sigma_0$ (`contDiff_two_sigmaZeroFun`, `isFMaximalGraph_sigmaZeroFun`,
   `¬ HasGradBoundedAwayFromOne (sigmaZeroFun hn)`, `¬ IsHorizontalHyperplane (sigmaZeroFun hn)`).
2. Relaxing `IsHorizontalHyperplane` (constant height) to `IsSpacelikeAffineHyperplane`
   (arbitrary spacelike affine hyperplane) fails the reverse implication, since
   $u(x) = \frac{1}{2} x_1$ is a $C^2$ spacelike affine hyperplane with gradient bounded away from
   $1$ that is not $f$-maximal. -/
theorem theorem4_sharpness_witnesses {n : ℕ} (hn : 0 < n) :
    (ContDiff ℝ 2 (sigmaZeroFun hn) ∧
      IsFMaximalGraph gaussProductPotential (sigmaZeroFun hn) ∧
      ¬ HasGradBoundedAwayFromOne (sigmaZeroFun hn) ∧
      ¬ IsHorizontalHyperplane (sigmaZeroFun hn)) ∧
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 u ∧
      IsSpacelikeAffineHyperplane u ∧
      HasGradBoundedAwayFromOne u ∧
      ¬ IsFMaximalGraph gaussProductPotential u) := by
  have hnot_bdd : ¬ HasGradBoundedAwayFromOne (sigmaZeroFun hn) := by
    rw [hasGradBoundedAwayFromOne_iff]
    rintro ⟨δ, hδ, hle⟩
    have htend := tendsto_norm_grad_sigmaZeroFun_firstAxis hn
    have hev : ∀ᶠ s : ℝ in atTop,
        ‖∇ (sigmaZeroFun hn) (s • EuclideanSpace.single ⟨0, hn⟩ 1)‖ ≤ δ :=
      Eventually.of_forall fun s ↦ hle _
    have h1_le : (1 : ℝ) ≤ δ := le_of_tendsto htend hev
    linarith
  have hnot_hor : ¬ IsHorizontalHyperplane (sigmaZeroFun hn) := by
    rw [isHorizontalHyperplane_iff]
    rintro ⟨c, hc⟩
    have haff : TauCeti.IsAffineGraphFun (sigmaZeroFun hn) :=
      (TauCeti.isAffineGraphFun_iff).mpr ⟨c, 0, fun x ↦ by rw [hc x, inner_zero_left, add_zero]⟩
    exact not_isAffineGraphFun_sigmaZeroFun hn haff
  refine ⟨⟨contDiff_two_sigmaZeroFun hn, isFMaximalGraph_sigmaZeroFun hn, hnot_bdd, hnot_hor⟩, ?_⟩
  rcases tiltedHyperplane_isSpacelike_hasGradBounded_not_fMaximal hn with
    ⟨hu_cd, hsp_aff, hbdd, _, hnot_max⟩
  exact ⟨_, hu_cd.of_le (by simp), hsp_aff, hbdd, hnot_max⟩

end NonVacuityAndSharpness

end Papers.arxiv_1512_05129
